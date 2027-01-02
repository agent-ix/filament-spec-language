// SPDX-License-Identifier: AGPL-3.0-or-later
//! Builder-bounded checked occurrences awaiting canonical delivery.

use super::*;
use filament_exact::{Integer, StorageLease};
use fsl_eval_kernel::row_view::RowField;
use fsl_semantics::model::object_environment::ReferenceOriginIndices;
use std::collections::BinaryHeap;
use triomphe::Arc as TicketArc;

mod frame;
mod results;
use frame::CheckedFrame;
use results::{CheckedResults, ResultChoice};

// Exercise fanouts around the former rescan boundary.
pub(super) const WINDOW_EDGES: usize = 256;

#[derive(Default)]
pub(super) struct CheckedOrder {
    entries: Scratch<Entry>,
    groups: Scratch<Group>,
    compact: Scratch<CompactStep>,
    retained: Scratch<Option<TicketArc<StagedStep>>>,
    anchor: Option<(Vec<u8>, StorageLease)>,
    key_bytes: Scratch<u8>,
}

struct Entry {
    group: u32,
    saved: u32,
    source: u32,
    key: KeySlice,
}

const COMPACT_BIT: u32 = 1 << 31;

struct KeySlice {
    prefix: u32,
    suffix: u32,
    start: u32,
    end: u32,
}

impl KeySlice {
    fn bytes<'a>(&self, anchor: &'a [u8], middle: &'a [u8]) -> impl Iterator<Item = u8> + 'a {
        anchor[..self.prefix as usize]
            .iter()
            .chain(&middle[self.start as usize..self.end as usize])
            .chain(&anchor[anchor.len() - self.suffix as usize..])
            .copied()
    }
}

struct Group {
    binding: u128,
    transition: Arc<[u8]>,
    fields: Option<Scratch<Field>>,
    runs: Scratch<MembershipRun>,
    checked_base: Option<u128>,
    _key_lease: StorageLease,
}

struct Field {
    population: DeclarationKey,
    object: ObjectReference,
    declaration: DeclarationKey,
    handle: RowField,
}

struct MembershipEdit {
    population: DeclarationKey,
    object: ObjectReference,
    create: bool,
}

impl MembershipEdit {
    fn update(&self) -> RowUpdate<'_> {
        if self.create {
            RowUpdate::Create {
                population: &self.population,
                object: &self.object,
            }
        } else {
            RowUpdate::Remove {
                population: &self.population,
                object: &self.object,
            }
        }
    }

    fn effect(&self) -> preflight::Effect {
        if self.create {
            preflight::Effect::Create(self.population.clone(), self.object.clone())
        } else {
            preflight::Effect::Remove(self.population.clone(), self.object.clone())
        }
    }
}

struct Projection<'a> {
    membership: &'a [MembershipEdit],
    fields: &'a [Field],
    origins: Option<&'a ReferenceOriginIndices>,
}

struct MembershipRun {
    base: u128,
    membership: Scratch<MembershipEdit>,
    fields: Scratch<Field>,
    frame: CheckedFrame,
    results: CheckedResults,
    origins: Option<ReferenceOriginIndices>,
    deferred_key_validation: bool,
}

impl MembershipRun {
    fn projection(&self) -> Projection<'_> {
        Projection {
            membership: &self.membership,
            fields: &self.fields,
            origins: self.origins.as_ref(),
        }
    }

    fn row<'a>(
        &self,
        choice: u64,
        relation: &BorrowedRelation<'_, '_>,
        parent: RowRef<'a>,
        values: &mut Scratch<FieldValue>,
        out: &'a mut CheckedRowBuffer,
        eval: &EvalContext<'_>,
        admit_payload: impl FnMut(usize, usize) -> Result<(), ExpansionFailure>,
    ) -> Result<RowRef<'a>, ExpansionFailure> {
        if self.membership.is_empty() && self.fields.is_empty() {
            return Ok(parent);
        }
        self.frame.write(
            self.projection(),
            choice,
            relation,
            parent,
            values,
            out,
            eval,
            admit_payload,
        )?;
        out.try_row(relation.layout.row_schema())
            .map_err(|_| stop(BROKEN))
    }
}

struct CompactStep {
    choice: u64,
    post: [u8; 8],
}

impl TransitionLabel for Group {
    fn encode(&self, _: &EvalContext<'_>) -> Result<Arc<[u8]>, ModelKeyExpansionError> {
        Ok(self.transition.clone())
    }
}

impl Group {
    fn bind_fields(
        &mut self,
        layout: &PackedLayout,
        frame: &Frame<'_>,
        capacity: &mut StageCapacity<'_>,
        eval: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        if self.fields.is_some() {
            return Ok(());
        }
        self.fields = Some(bind_fields(layout, frame, capacity, eval)?);
        Ok(())
    }
}

fn bind_fields(
    layout: &PackedLayout,
    frame: &Frame<'_>,
    capacity: &mut StageCapacity<'_>,
    eval: &EvalContext<'_>,
) -> Result<Scratch<Field>, ExpansionFailure> {
    let mut fields = Scratch::default();
    for dimension in frame.dimensions.iter() {
        let (population, object) = dimension.member;
        let declaration = &dimension.field.key;
        let id = layout
            .field_id(population, object, declaration)
            .map_err(read_failure)?;
        let handle = layout.field(id).map_err(read_failure)?;
        capacity.add(
            0,
            preflight::declaration_payload(population)
                .saturating_add(preflight::declaration_payload(declaration)) as u128,
        )?;
        capacity.push(
            &mut fields,
            Field {
                population: population.clone(),
                object: object.clone(),
                declaration: declaration.clone(),
                handle,
            },
            false,
            eval,
        )?;
    }
    Ok(fields)
}

fn replays_inline(
    action: &ActionBinding<'_>,
    layout: &PackedLayout,
    frame: &Frame<'_>,
) -> Result<bool, ExpansionFailure> {
    if !action.arguments.iter().all(frame::replays_inline) {
        return Ok(false);
    }
    for dimension in frame.dimensions.iter() {
        let (population, object) = dimension.member;
        let id = layout
            .field_id(population, object, &dimension.field.key)
            .map_err(read_failure)?;
        if !layout.field_replays_inline(id) {
            return Ok(false);
        }
    }
    Ok(true)
}

impl CheckedOrder {
    pub(super) fn holds_runs(&self) -> bool {
        self.groups.iter().any(|group| !group.runs.is_empty())
    }

    // A structural proof for an unconditional scalar frame. This
    // descriptor can regenerate checked row/key projections without an
    // evaluator, while the parent cursor retains its original attempt charge.
    pub(super) fn stage_unconditional(
        &mut self,
        relation: &BorrowedRelation<'_, '_>,
        invocation: &Invocation<'_>,
        frame: &mut Frame<'_>,
        capacity: &mut StageCapacity<'_>,
        eval: &EvalContext<'_>,
    ) -> Result<Option<u64>, ExpansionFailure> {
        // This proof postpones the row-key demand until the first page.
        // With siblings, keep those demands in the original semantic pass.
        if relation.general.actions.len() != 1
            || invocation.action.bindings.end != 1
            || relation.general.can_report_findings
            || relation.layout.has_reference_fields()
            || invocation.action.application.declaration.result().is_some()
            || !replays_inline(invocation.action, &relation.layout, frame)?
        {
            return Ok(None);
        }
        let Ok(width) = u64::try_from(frame.width()) else {
            return Ok(None);
        };
        if width == 0 {
            return Ok(None);
        }
        let Some(mut checked) = CheckedFrame::bind(frame, false, capacity, eval)? else {
            return Ok(None);
        };
        let group = capacity.with_transient_merge(|capacity| {
            let transition =
                action_label(relation.system, invocation).funded_identity(eval, capacity)?;
            self.group(invocation.rank, transition, capacity, eval)
        })?;
        let group = &mut self.groups.as_mut_slice()[group as usize];
        let fields = bind_fields(&relation.layout, frame, capacity, eval)?;
        capacity.reserve(&mut group.runs, 1, true, eval)?;
        checked.take_domains(frame)?;
        checked.accept_all(width);
        group.runs.push(
            MembershipRun {
                base: 0,
                membership: Scratch::default(),
                fields,
                frame: checked,
                results: CheckedResults::default(),
                origins: None,
                deferred_key_validation: true,
            },
            eval,
        )?;
        group.checked_base = Some(0);
        Ok(Some(width))
    }

    pub(super) fn finish_frame(
        &mut self,
        binding: u128,
        base: u128,
        frame: &mut Frame<'_>,
    ) -> Result<(), ExpansionFailure> {
        if let Some(group) = self
            .groups
            .as_mut_slice()
            .last_mut()
            .filter(|group| group.binding == binding)
        {
            if let Some(run) = group
                .runs
                .as_mut_slice()
                .last_mut()
                .filter(|run| run.base == base)
            {
                run.frame.take_domains(frame)?;
            }
        }
        Ok(())
    }

    #[implements("FR-101-AC-1", "FR-1070-AC-13", "FR-1097-AC-9")]
    pub(super) fn stage(
        &mut self,
        relation: &BorrowedRelation<'_, '_>,
        invocation: &Invocation<'_>,
        frame: &Frame<'_>,
        base: u128,
        occurrence: ActionOccurrence,
        choice: u128,
        parent: RowRef<'_>,
        post: RowRef<'_>,
        transition: Arc<[u8]>,
        result_space: &InvocationResults<'_>,
        result_rank: u128,
        result: Option<Value>,
        effects: FrameEffects<'_>,
        origins: Option<&fsl_semantics::model::object_environment::ReferenceOriginIndices>,
        capacity: &mut StageCapacity<'_>,
        eval: &mut EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let group = self.group(invocation.rank, transition, capacity, eval)?;
        let layout = &*relation.layout;
        let effect = invocation.action.application.declaration.effect();
        let fixed_membership = effect.creates.is_empty()
            && effect.deletes.is_empty()
            && effect.deletes_arguments.is_empty()
            && !effect.deletes_receiver;
        let replays_inline = replays_inline(invocation.action, layout, frame)?;
        if let Some(choice) = choice
            .checked_sub(base)
            .and_then(|choice| u64::try_from(choice).ok())
            .filter(|_| occurrence.result_rank() == NativeRank::Absent)
            .filter(|_| replays_inline && CheckedResults::replays_without_copy(result.as_ref()))
        {
            let group = &mut self.groups.as_mut_slice()[group as usize];
            if group.checked_base != Some(base) {
                group.checked_base = Some(base);
                let boolean_result = matches!(
                    invocation.action.application.declaration.result(),
                    Some(ValueType::Boolean)
                );
                if let Some(checked) = CheckedFrame::bind(frame, boolean_result, capacity, eval)? {
                    let fields = bind_fields(layout, frame, capacity, eval)?;
                    let mut membership = Scratch::default();
                    for ((population, object), create) in effects
                        .removed
                        .iter()
                        .map(|member| (member, false))
                        .chain(effects.created.iter().map(|member| (member, true)))
                    {
                        capacity.add(0, preflight::declaration_payload(population) as u128)?;
                        capacity.push(
                            &mut membership,
                            MembershipEdit {
                                population: (*population).clone(),
                                object: (*object).clone(),
                                create,
                            },
                            false,
                            eval,
                        )?;
                    }
                    capacity.push(
                        &mut group.runs,
                        MembershipRun {
                            base,
                            membership,
                            fields,
                            frame: checked,
                            results: CheckedResults::default(),
                            origins: origins.cloned(),
                            deferred_key_validation: false,
                        },
                        true,
                        eval,
                    )?;
                }
            }
            if let Some(run) = group
                .runs
                .as_mut_slice()
                .last_mut()
                .filter(|run| run.base == base)
            {
                funded_validate_post(relation, post, capacity, eval)?;
                let result =
                    run.results
                        .accept(result_space, result_rank, result, capacity, eval)?;
                return run.frame.accept(choice, result, capacity, eval);
            }
        }
        let (key, lease) = capacity.with_transient_merge(|capacity| {
            let (key, lease) = funded_post_key(relation, post, capacity, eval)?;
            capacity.add(0, u128::from(lease.bytes()))?;
            Ok((key, lease))
        })?;
        let key = self.store_key(key, Some(lease), capacity, eval)?;
        let needed = self.entries.len() + 1;
        capacity.reserve(&mut self.entries, needed, true, eval)?;
        let choice_word = u64::try_from(choice).ok().filter(|_| {
            fixed_membership
                && replays_inline
                && origins.is_none()
                && !layout.has_reference_fields()
                && result.is_none()
                && post.bytes().len() <= 8
                && post.retention_bytes() == Some(post.bytes().len())
        });
        let saved = if let Some(choice) = choice_word {
            let group = &mut self.groups.as_mut_slice()[group as usize];
            group.bind_fields(layout, frame, capacity, eval)?;
            let mut bytes = [0; 8];
            bytes[..post.bytes().len()].copy_from_slice(post.bytes());
            let saved = saved_index(self.compact.len())?;
            capacity.push(
                &mut self.compact,
                CompactStep {
                    choice,
                    post: bytes,
                },
                false,
                eval,
            )?;
            saved | COMPACT_BIT
        } else {
            let unchanged = layout
                .equivalent_rows(parent, layout, post)
                .map_err(read_failure)?;
            let bytes = StagedStep::capture_bytes(
                invocation,
                parent,
                post,
                &effects,
                result.as_ref(),
                origins,
                eval,
            )?;
            capacity.add(0, bytes as u128)?;
            let step = StagedStep::capture(
                invocation,
                occurrence,
                choice,
                parent,
                post,
                unchanged,
                result,
                effects,
                origins,
                Some(bytes),
                eval,
            )?;
            let saved = saved_index(self.retained.len())?;
            capacity.push(
                &mut self.retained,
                Some(TicketArc::try_new(step).map_err(|_| allocation::<StagedStep>())?),
                false,
                eval,
            )?;
            saved
        };
        let source = index(self.entries.len())?;
        self.entries.push(
            Entry {
                group,
                saved,
                source,
                key,
            },
            eval,
        )
    }

    fn group(
        &mut self,
        binding: u128,
        transition: Arc<[u8]>,
        capacity: &mut StageCapacity<'_>,
        eval: &EvalContext<'_>,
    ) -> Result<u32, ExpansionFailure> {
        if let Some(last) = self.groups.last() {
            if binding == last.binding {
                return index(self.groups.len() - 1);
            }
            if binding < last.binding {
                return Err(stop(BROKEN));
            }
        }
        let group = index(self.groups.len())?;
        capacity.add(
            0,
            super::super::super::retained::arc_allocation(transition.as_ref()) as u128,
        )?;
        let _key_lease = eval
            .builder()
            .reserve(transition.len() as u64)
            .map_err(ExpansionFailure::from_stop)?;
        capacity.push(
            &mut self.groups,
            Group {
                binding,
                transition,
                fields: None,
                runs: Scratch::default(),
                checked_base: None,
                _key_lease,
            },
            false,
            eval,
        )?;
        Ok(group)
    }

    // Keep common state-key bytes once. Comparison still sees the original
    // unsigned serialization, even when one key is a prefix of another.
    fn store_key(
        &mut self,
        key: Vec<u8>,
        lease: Option<StorageLease>,
        capacity: &mut StageCapacity<'_>,
        eval: &EvalContext<'_>,
    ) -> Result<KeySlice, ExpansionFailure> {
        let Some((anchor, _)) = self.anchor.as_ref() else {
            let prefix = index(key.len())?;
            let lease = match lease {
                Some(lease) => lease,
                None => {
                    capacity.add(0, key.capacity() as u128)?;
                    eval.builder()
                        .reserve(key.capacity() as u64)
                        .map_err(ExpansionFailure::from_stop)?
                }
            };
            self.anchor = Some((key, lease));
            return Ok(KeySlice {
                prefix,
                suffix: 0,
                start: 0,
                end: 0,
            });
        };
        let prefix = anchor.iter().zip(&key).take_while(|(a, b)| a == b).count();
        let suffix = anchor[prefix..]
            .iter()
            .rev()
            .zip(key[prefix..].iter().rev())
            .take_while(|(a, b)| a == b)
            .count();
        let start = index(self.key_bytes.len())?;
        let differing = &key[prefix..key.len() - suffix];
        let needed = self.key_bytes.len().saturating_add(differing.len());
        capacity.reserve(&mut self.key_bytes, needed, false, eval)?;
        for &byte in differing {
            self.key_bytes.push(byte, eval)?;
        }
        if let Some(lease) = lease {
            let bytes = lease.bytes();
            drop(lease);
            drop(key);
            capacity.release(0, u128::from(bytes))?;
        }
        Ok(KeySlice {
            prefix: index(prefix)?,
            suffix: index(suffix)?,
            start,
            end: index(self.key_bytes.len())?,
        })
    }

    pub(super) fn publish<S: SuccessorSink>(
        &mut self,
        relation: &BorrowedRelation<'_, '_>,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        out: &mut CheckedRowBuffer,
        eval: &mut EvalContext<'_>,
        sink: &mut S,
        mut usage: ResidentUsage,
    ) -> Result<(), S::Error> {
        let anchor = self
            .anchor
            .as_ref()
            .map_or(&[][..], |(key, _)| key.as_slice());
        let groups = &self.groups;
        let bytes = &self.key_bytes;
        self.entries.as_mut_slice().sort_unstable_by(|left, right| {
            groups[left.group as usize]
                .transition
                .cmp(&groups[right.group as usize].transition)
                .then_with(|| {
                    left.key
                        .bytes(anchor, bytes)
                        .cmp(right.key.bytes(anchor, bytes))
                })
                .then_with(|| left.source.cmp(&right.source))
        });
        let mut group_order = Scratch::default();
        let prior = usage.merge_workspace_bytes;
        group_order.reserve_admitted(groups.len(), eval, |bytes| {
            usage.merge_workspace_bytes = prior + u128::from(bytes);
            sink.resize_producer(usage)
        })?;
        group_order.replace(0..groups.len(), eval)?;
        group_order
            .as_mut_slice()
            .sort_unstable_by(|&a, &b| groups[a].transition.cmp(&groups[b].transition));
        let mut delivery = Delivery {
            usage,
            groups,
            compact: &self.compact,
            retained: self.retained.as_mut_slice(),
            anchor,
            bytes,
            relation,
            parent,
            context,
        };
        let mut stored = self.entries.as_mut_slice();
        for same_label in
            group_order.chunk_by(|&a, &b| groups[a].transition == groups[b].transition)
        {
            let label = &groups[same_label[0]].transition;
            let split =
                stored.partition_point(|entry| &groups[entry.group as usize].transition <= label);
            let (entries, later) = stored.split_at_mut(split);
            stored = later;
            if same_label
                .iter()
                .any(|&group| !groups[group].runs.is_empty())
            {
                let result = delivery.publish_pages(same_label, entries, out, eval, sink);
                let released = sink.resize_producer(usage);
                result?;
                released?;
            } else {
                for entry in entries {
                    delivery.publish_saved(entry, usage, eval, sink)?;
                }
            }
        }
        Ok(())
    }
}

fn index(len: usize) -> Result<u32, ExpansionFailure> {
    u32::try_from(len).map_err(|_| ExpansionFailure::allocation(len))
}

fn saved_index(len: usize) -> Result<u32, ExpansionFailure> {
    let slot = index(len)?;
    if slot & COMPACT_BIT != 0 {
        return Err(ExpansionFailure::allocation(len));
    }
    Ok(slot)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("TC-1169", "FR-1070-AC-15", "FR-1097-AC-9")]
    fn generated_replay_admits_field_workspace_before_builder_growth() {
        use fsl_foundation::native_execution_limits::{
            NativeExecutionBudget, NativeExecutionLimit, NativeExecutionLimitsV1, ResidentLease,
        };

        struct Sink<'a>(ResidentLease<'a>);
        impl SuccessorSink for Sink<'_> {
            type Error = ExpansionFailure;

            fn resize_producer(&mut self, usage: ResidentUsage) -> Result<(), Self::Error> {
                self.0
                    .resize(usage)
                    .map_err(|stop| ExpansionFailure::Stopped(*stop))
            }

            fn observe(
                &mut self,
                _: ExpansionEvent<'_>,
                _: &mut EvalContext<'_>,
            ) -> Result<(), Self::Error> {
                panic!("reserving replay scratch must not deliver a position")
            }
        }

        crate::simulation::test_route::with_ctx(|eval| {
            let base = ResidentUsage {
                merge_workspace_bytes: 8,
                ..ResidentUsage::default()
            };
            let fields = 4;
            let bytes = fields * std::mem::size_of::<FieldValue>();
            for (limit, admitted) in [(8 + bytes - 1, false), (8 + bytes, true)] {
                let budget = NativeExecutionBudget::new(NativeExecutionLimitsV1 {
                    merge_workspace_bytes: limit as u64,
                    ..NativeExecutionLimitsV1::default()
                });
                let mut sink = Sink(budget.reserve(base).unwrap());
                let before = eval.builder().live();
                let result = replay_field_workspace(fields, base, eval, &mut sink);
                if admitted {
                    let (values, usage) = result.unwrap();
                    assert_eq!(values.retained_bytes(), bytes as u64);
                    assert_eq!(usage.merge_workspace_bytes, limit as u128);
                    drop(values);
                } else {
                    let Err(ExpansionFailure::Stopped(record)) = result else {
                        panic!("expected the merge workspace limit");
                    };
                    assert_eq!(
                        NativeExecutionLimit::from_stop(&record),
                        Some(NativeExecutionLimit::MergeWorkspaceBytes)
                    );
                    assert_eq!(
                        sink.0.available().merge_workspace_bytes,
                        (limit - 8) as u128
                    );
                }
                assert_eq!(eval.builder().live(), before);
            }
        });
    }

    #[test]
    #[trace("TC-1169", "FR-1070-AC-14", "FR-1097-AC-9")]
    fn checked_page_keeps_the_boundary_key_while_admitting_the_next_slot() {
        use fsl_foundation::native_execution_limits::{
            NativeExecutionBudget, NativeExecutionLimit, NativeExecutionLimitsV1, ResidentLease,
        };
        struct PageOwner<'a>(ResidentLease<'a>);

        impl SuccessorSink for PageOwner<'_> {
            type Error = ExpansionFailure;
            fn producer_room(&self) -> Option<ResidentUsage> {
                Some(self.0.available())
            }
            fn resize_producer(&mut self, usage: ResidentUsage) -> Result<(), ExpansionFailure> {
                self.0
                    .resize(usage)
                    .map_err(|record| ExpansionFailure::Stopped(*record))
            }
            fn observe(
                &mut self,
                _: ExpansionEvent<'_>,
                _: &mut EvalContext<'_>,
            ) -> Result<(), ExpansionFailure> {
                panic!("ordering cannot publish before the page is admitted")
            }
        }
        crate::simulation::test_route::with_ctx(|eval| {
            let item = std::mem::size_of::<PageItem>() as u64;
            for workspace in [item * 2, item * 2 + 1] {
                let budget = NativeExecutionBudget::new(NativeExecutionLimitsV1 {
                    staged_output_slots: 1,
                    staged_output_bytes: 1,
                    merge_workspace_bytes: workspace,
                    ..NativeExecutionLimitsV1::default()
                });
                let mut owner = PageOwner(budget.reserve(ResidentUsage::default()).unwrap());
                let base = ResidentUsage::default();
                let mut page = CheckedPage::new(eval, base, None, &mut owner).unwrap();
                assert_eq!(page.slots, 1);
                for key in [3_u8, 1, 2] {
                    page.offer(
                        vec![key],
                        u128::from(key),
                        PageStep::Stored(0),
                        None,
                        eval,
                        &mut owner,
                    )
                    .unwrap();
                }
                assert!(page.more);
                assert_eq!(owner.0.available().staged_output_bytes, 0);
                let boundary = page.items.pop().unwrap();
                assert_eq!(boundary.key, [1]);
                drop(page);
                let next = CheckedPage::new(eval, base, Some(&boundary), &mut owner);
                if workspace == item * 2 {
                    let Err(ExpansionFailure::Stopped(record)) = next else {
                        panic!("the previous key still occupies one byte");
                    };
                    assert_eq!(
                        NativeExecutionLimit::from_stop(&record),
                        Some(NativeExecutionLimit::MergeWorkspaceBytes)
                    );
                } else {
                    let mut page = next.unwrap();
                    for key in [3_u8, 1, 2] {
                        page.offer(
                            vec![key],
                            u128::from(key),
                            PageStep::Stored(0),
                            Some(&boundary),
                            eval,
                            &mut owner,
                        )
                        .unwrap();
                    }
                    assert_eq!(page.items.pop().unwrap().key, [2]);
                    assert_eq!(owner.0.available().merge_workspace_bytes, 0);
                }
            }
        });
    }

    #[test]
    #[trace("FR-101-AC-1", "FR-1097-AC-9")]
    fn compressed_keys_preserve_unsigned_order_and_prefix_ties() {
        crate::simulation::test_route::with_ctx(|ctx| {
            let mut order = CheckedOrder::default();
            let mut capacity = StageCapacity {
                usage: &mut ResidentUsage::default(),
                resize: &mut |_| Ok(()),
            };
            let keys: [&[u8]; 5] = [b"aabbzz", b"aab", b"\xffzz", b"aabczz", b"aabbzz"];
            let slices: Vec<_> = keys
                .iter()
                .map(|key| {
                    order
                        .store_key(key.to_vec(), None, &mut capacity, ctx)
                        .unwrap()
                })
                .collect();
            let anchor = &order.anchor.as_ref().unwrap().0;
            for (left, expected) in slices.iter().zip(keys) {
                assert!(left
                    .bytes(anchor, &order.key_bytes)
                    .eq(expected.iter().copied()));
                for (right, other) in slices.iter().zip(keys) {
                    assert_eq!(
                        left.bytes(anchor, &order.key_bytes)
                            .cmp(right.bytes(anchor, &order.key_bytes)),
                        expected.cmp(other)
                    );
                }
            }
        });
    }
}

impl CompactStep {
    fn reopen(
        &self,
        group: &Group,
        relation: &BorrowedRelation<'_, '_>,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        admit: impl FnMut(usize) -> Result<(), ExpansionFailure>,
        eval: &EvalContext<'_>,
    ) -> Result<TicketArc<StagedStep>, ExpansionFailure> {
        let post = relation
            .layout
            .validate(&self.post[..parent.bytes().len()])
            .map_err(read_failure)?;
        let fields = group.fields.as_ref().ok_or_else(|| stop(BROKEN))?;
        let projection = Projection {
            membership: &[],
            fields,
            origins: None,
        };
        group.reopen(
            u128::from(self.choice),
            None,
            projection,
            relation,
            parent,
            post,
            context,
            admit,
            eval,
        )
    }
}

impl Group {
    fn reopen(
        &self,
        choice: u128,
        result: Option<Value>,
        projection: Projection<'_>,
        relation: &BorrowedRelation<'_, '_>,
        parent: RowRef<'_>,
        post: RowRef<'_>,
        context: &ObservationContext<'_>,
        mut admit: impl FnMut(usize) -> Result<(), ExpansionFailure>,
        eval: &EvalContext<'_>,
    ) -> Result<TicketArc<StagedStep>, ExpansionFailure> {
        let (binding, parent_id, visit, _) = context.relation.ok_or_else(|| stop(BROKEN))?;
        let ordinal = self
            .binding
            .checked_mul(relation.general.frame_stride)
            .and_then(|rank| rank.checked_add(choice))
            .ok_or_else(|| stop(BROKEN))?;
        let occurrence =
            ActionOccurrence::general(binding, parent_id, visit, NativeRowOrdinal(ordinal));
        let action = relation.general.action_at(self.binding)?;
        let arguments = action.arguments_at_admitted(self.binding, eval, Some(&mut admit))?;
        let unchanged = relation
            .layout
            .equivalent_rows(parent, &relation.layout, post)
            .map_err(read_failure)?;
        let writes = projection.fields.iter().map(|write| {
            let value = relation
                .layout
                .materialize_field(post, &write.handle, eval)
                .map_err(read_failure)?;
            Ok(preflight::Effect::Field(
                write.population.clone(),
                write.object.clone(),
                write.declaration.clone(),
                value,
            ))
        });
        let effects = projection
            .membership
            .iter()
            .map(|member| Ok(member.effect()))
            .chain(writes);
        let count = projection
            .membership
            .len()
            .checked_add(projection.fields.len())
            .ok_or_else(|| stop(BROKEN))?;
        let declaration = preflight::declaration_payload;
        // A cloned ObjectReference shares its three identity allocations;
        // the handles themselves are charged in the Effect vector.
        let effect_identity_bytes = projection
            .membership
            .iter()
            .map(|member| declaration(&member.population))
            .chain(projection.fields.iter().map(|write| {
                declaration(&write.population).saturating_add(declaration(&write.declaration))
            }))
            .fold(0usize, usize::saturating_add);
        let step = StagedStep::capture_projected(
            occurrence,
            self.binding,
            choice,
            arguments,
            post,
            unchanged,
            result,
            projection.origins,
            effects,
            count,
            effect_identity_bytes,
            admit,
            eval,
        )?;
        TicketArc::try_new(step).map_err(|_| allocation::<StagedStep>())
    }
}

struct Delivery<'a, 'row, 's, 'm> {
    usage: ResidentUsage,
    groups: &'a [Group],
    compact: &'a [CompactStep],
    retained: &'a mut [Option<TicketArc<StagedStep>>],
    anchor: &'a [u8],
    bytes: &'a [u8],
    relation: &'a BorrowedRelation<'s, 'm>,
    parent: RowRef<'row>,
    context: &'a ObservationContext<'row>,
}

impl Delivery<'_, '_, '_, '_> {
    fn saved_ordinal(&self, entry: &Entry) -> Result<Option<u128>, ExpansionFailure> {
        if entry.saved & COMPACT_BIT != 0 {
            let group = &self.groups[entry.group as usize];
            let choice = self.compact[(entry.saved & !COMPACT_BIT) as usize].choice;
            return self.ordinal(group, u128::from(choice)).map(Some);
        }
        Ok(self.retained[entry.saved as usize]
            .as_ref()
            .map(|step| step.occurrence.ordinal().0))
    }

    fn ordinal(&self, group: &Group, choice: u128) -> Result<u128, ExpansionFailure> {
        group
            .binding
            .checked_mul(self.relation.general.frame_stride)
            .and_then(|start| start.checked_add(choice))
            .ok_or_else(|| stop(BROKEN))
    }

    fn publish_saved<S: SuccessorSink>(
        &mut self,
        entry: &Entry,
        usage: ResidentUsage,
        eval: &mut EvalContext<'_>,
        sink: &mut S,
    ) -> Result<(), S::Error> {
        eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
        let group = &self.groups[entry.group as usize];
        let reconstructed = entry.saved & COMPACT_BIT != 0;
        let mut live = usage;
        let step = if reconstructed {
            self.compact[(entry.saved & !COMPACT_BIT) as usize].reopen(
                group,
                self.relation,
                self.parent,
                self.context,
                |bytes| admit_reconstructed(&mut live, usage.staged_output_bytes, bytes, sink),
                eval,
            )?
        } else {
            self.retained[entry.saved as usize]
                .take()
                .ok_or_else(|| stop(BROKEN))?
        };
        let result = StagedStep::publish_labeled(
            &step,
            self.relation,
            self.parent,
            self.context,
            group,
            live,
            eval,
            sink,
        );
        drop(step);
        if reconstructed {
            let released = sink.resize_producer(usage);
            result?;
            released?;
            Ok(())
        } else {
            result
        }
    }

    #[implements("FR-1070-AC-14", "FR-1097-AC-9")]
    fn publish_pages<S: SuccessorSink>(
        &mut self,
        same_label: &[usize],
        stored: &[Entry],
        out: &mut CheckedRowBuffer,
        eval: &mut EvalContext<'_>,
        sink: &mut S,
    ) -> Result<(), S::Error> {
        let mut boundary = None;
        let fields = same_label
            .iter()
            .flat_map(|&group| &self.groups[group].runs[..])
            .map(|run| run.fields.len())
            .max()
            .unwrap_or(0);
        let (mut values, usage) = replay_field_workspace(fields, self.usage, eval, sink)?;
        if stored.is_empty()
            && same_label.iter().all(|&group| {
                self.groups[group]
                    .runs
                    .iter()
                    .all(|run| !run.deferred_key_validation)
            })
        {
            let mut accepted = same_label.iter().flat_map(|&group| {
                self.groups[group]
                    .runs
                    .iter()
                    .enumerate()
                    .flat_map(move |(run, frame)| {
                        frame
                            .frame
                            .accepted()
                            .map(move |(choice, result)| PageStep::Generated {
                                group,
                                run,
                                choice,
                                result,
                            })
                    })
            });
            let only = accepted.next();
            if accepted.next().is_none() {
                if let Some(step) = only {
                    // The semantic pass validated this row's key. A singleton
                    // label group has no post-key or occurrence tie to order.
                    return self.publish_generated(step, &mut values, out, usage, eval, sink);
                }
                return Ok(());
            }
        }
        loop {
            let mut page = CheckedPage::new(eval, usage, boundary.as_ref(), sink)?;
            for &group_index in same_label {
                let group = &self.groups[group_index];
                for (run_index, run) in group.runs.iter().enumerate() {
                    for (choice, result) in run.frame.accepted() {
                        eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
                        let base = page.usage;
                        let offered = (|| {
                            let row = run.row(
                                choice,
                                self.relation,
                                self.parent,
                                &mut values,
                                out,
                                eval,
                                |bytes, scratch| {
                                    page.resize_candidate(
                                        base.candidate_tile_bytes + bytes as u128,
                                        base.merge_workspace_bytes + scratch as u128,
                                        sink,
                                    )
                                },
                            )?;
                            let (key, _scratch) = funded_post_key(
                                self.relation,
                                row,
                                &mut StageCapacity {
                                    usage: &mut page.live_usage(),
                                    resize: &mut |next| sink.resize_producer(next),
                                },
                                eval,
                            )?;
                            let absolute = run
                                .base
                                .checked_add(u128::from(choice))
                                .ok_or_else(|| stop(BROKEN))?;
                            let ordinal = self.ordinal(group, absolute)?;
                            page.offer(
                                key,
                                ordinal,
                                PageStep::Generated {
                                    group: group_index,
                                    run: run_index,
                                    choice,
                                    result,
                                },
                                boundary.as_ref(),
                                eval,
                                sink,
                            )
                        })();
                        if page.usage.candidate_tile_bytes != base.candidate_tile_bytes {
                            out.discard_candidate_payloads();
                        }
                        let released = page.resize_candidate(
                            base.candidate_tile_bytes,
                            base.merge_workspace_bytes,
                            sink,
                        );
                        offered?;
                        released?;
                    }
                }
            }
            for (index, entry) in stored.iter().enumerate() {
                eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
                let Some(ordinal) = self.saved_ordinal(entry)? else {
                    continue;
                };
                let len = usize::try_from(
                    u64::from(entry.key.prefix)
                        + u64::from(entry.key.suffix)
                        + u64::from(entry.key.end - entry.key.start),
                )
                .map_err(|_| allocation::<u8>())?;
                let offered = (|| {
                    let mut usage = page.live_usage();
                    usage.merge_workspace_bytes += len as u128;
                    sink.resize_producer(usage)?;
                    let _scratch = eval
                        .builder()
                        .reserve(len as u64)
                        .map_err(ExpansionFailure::from_stop)?;
                    let mut key = Vec::new();
                    key.try_reserve_exact(len)
                        .map_err(|_| ExpansionFailure::allocation(len))?;
                    key.extend(entry.key.bytes(self.anchor, self.bytes));
                    page.offer(
                        key,
                        ordinal,
                        PageStep::Stored(index),
                        boundary.as_ref(),
                        eval,
                        sink,
                    )
                })();
                let released = sink.resize_producer(page.live_usage());
                offered?;
                released?;
            }
            let page_usage = page.live_usage();
            let mut items = page.items.into_sorted_vec().into_iter();
            let Some(last) = items.next_back() else {
                return Ok(());
            };
            for item in items.chain(std::iter::once(last)) {
                eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
                match item.step {
                    PageStep::Stored(index) => {
                        self.publish_saved(&stored[index], page_usage, eval, sink)?
                    }
                    step => {
                        self.publish_generated(step, &mut values, out, page_usage, eval, sink)?
                    }
                }
                boundary = Some(item);
            }
            if !page.more {
                return Ok(());
            }
        }
    }

    fn publish_generated<S: SuccessorSink>(
        &self,
        step: PageStep,
        values: &mut Scratch<FieldValue>,
        out: &mut CheckedRowBuffer,
        usage: ResidentUsage,
        eval: &mut EvalContext<'_>,
        sink: &mut S,
    ) -> Result<(), S::Error> {
        let PageStep::Generated {
            group,
            run,
            choice,
            result,
        } = step
        else {
            return Err(stop(BROKEN).into());
        };
        eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
        let group = &self.groups[group];
        let run = &group.runs[run];
        let mut live = usage;
        let published = (|| {
            let post = run.row(
                choice,
                self.relation,
                self.parent,
                values,
                out,
                eval,
                |bytes, scratch| {
                    let mut next = live;
                    next.candidate_tile_bytes = usage.candidate_tile_bytes + bytes as u128;
                    next.merge_workspace_bytes = usage.merge_workspace_bytes + scratch as u128;
                    sink.resize_producer(next)?;
                    live = next;
                    Ok(())
                },
            )?;
            let absolute = run
                .base
                .checked_add(u128::from(choice))
                .ok_or_else(|| stop(BROKEN))?;
            let action = self.relation.general.action_at(group.binding)?;
            let result = run.results.value(result, action, eval)?;
            let step = group.reopen(
                absolute,
                result,
                run.projection(),
                self.relation,
                self.parent,
                post,
                self.context,
                |bytes| admit_reconstructed(&mut live, usage.staged_output_bytes, bytes, sink),
                eval,
            )?;
            StagedStep::publish_labeled(
                &step,
                self.relation,
                self.parent,
                self.context,
                group,
                live,
                eval,
                sink,
            )
        })();
        if live.candidate_tile_bytes != usage.candidate_tile_bytes {
            out.discard_candidate_payloads();
        }
        let released = sink.resize_producer(usage);
        published?;
        released?;
        Ok(())
    }
}

fn admit_reconstructed(
    usage: &mut ResidentUsage,
    staged: u128,
    bytes: usize,
    sink: &mut impl SuccessorSink,
) -> Result<(), ExpansionFailure> {
    let mut next = *usage;
    next.staged_output_bytes = staged + bytes as u128;
    sink.resize_producer(next)?;
    *usage = next;
    Ok(())
}

fn replay_field_workspace(
    fields: usize,
    base: ResidentUsage,
    eval: &EvalContext<'_>,
    sink: &mut impl SuccessorSink,
) -> Result<(Scratch<FieldValue>, ResidentUsage), ExpansionFailure> {
    let mut values = Scratch::default();
    let mut usage = base;
    values.reserve_admitted(fields, eval, |bytes| {
        usage.merge_workspace_bytes += u128::from(bytes);
        sink.resize_producer(usage)
    })?;
    usage.merge_workspace_bytes = base.merge_workspace_bytes + u128::from(values.retained_bytes());
    Ok((values, usage))
}

#[derive(Clone, Copy)]
enum PageStep {
    Generated {
        group: usize,
        run: usize,
        choice: u64,
        result: ResultChoice,
    },
    Stored(usize),
}

struct PageItem {
    key: Vec<u8>,
    ordinal: u128,
    step: PageStep,
    lease: StorageLease,
}

impl PageItem {
    fn order(&self) -> (&[u8], u128) {
        (&self.key, self.ordinal)
    }
}

impl Ord for PageItem {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.order().cmp(&other.order())
    }
}
impl PartialOrd for PageItem {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl PartialEq for PageItem {
    fn eq(&self, other: &Self) -> bool {
        self.order() == other.order()
    }
}
impl Eq for PageItem {}

struct CheckedPage {
    usage: ResidentUsage,
    items: BinaryHeap<PageItem>,
    slots: usize,
    key_bytes: u64,
    budget: u64,
    backing: StorageLease,
    more: bool,
}

impl CheckedPage {
    fn resize_candidate(
        &mut self,
        bytes: u128,
        merge: u128,
        sink: &mut impl SuccessorSink,
    ) -> Result<(), ExpansionFailure> {
        let mut usage = self.live_usage();
        usage.candidate_tile_bytes = bytes;
        usage.merge_workspace_bytes = merge;
        sink.resize_producer(usage)?;
        self.usage.candidate_tile_bytes = bytes;
        self.usage.merge_workspace_bytes = merge;
        Ok(())
    }

    fn live_usage(&self) -> ResidentUsage {
        let mut usage = self.usage;
        usage.staged_output_bytes += u128::from(self.key_bytes);
        usage
    }

    fn new(
        eval: &EvalContext<'_>,
        mut usage: ResidentUsage,
        boundary: Option<&PageItem>,
        sink: &mut impl SuccessorSink,
    ) -> Result<Self, ExpansionFailure> {
        let free = eval.builder().bound().saturating_sub(eval.builder().live());
        // Leave the other half available for row construction and key encoding.
        let budget = free / 2;
        let slot = std::mem::size_of::<PageItem>() as u64;
        // The previous heap is gone. Only the final item and its owned
        // key survive while the next bounded page is constructed.
        if let Some(last) = boundary {
            usage.merge_workspace_bytes += u128::from(slot) + last.key.capacity() as u128;
        }
        sink.resize_producer(usage)?;
        let mut slots = (budget / slot).clamp(1, WINDOW_EDGES as u64) as usize;
        if let Some(room) = sink.producer_room() {
            let fitting = room
                .staged_output_slots
                .min(room.merge_workspace_bytes / u128::from(slot));
            slots = slots.min(usize::try_from(fitting).unwrap_or(usize::MAX).max(1));
        }
        usage.staged_output_slots += slots as u128;
        usage.merge_workspace_bytes += slots as u128 * u128::from(slot);
        sink.resize_producer(usage)?;
        let backing = eval
            .builder()
            .reserve(slots as u64 * slot)
            .map_err(ExpansionFailure::from_stop)?;
        let mut items = BinaryHeap::new();
        items
            .try_reserve_exact(slots)
            .map_err(|_| allocation::<PageItem>())?;
        Ok(Self {
            usage,
            items,
            slots,
            key_bytes: 0,
            budget,
            backing,
            more: false,
        })
    }

    fn offer(
        &mut self,
        key: Vec<u8>,
        ordinal: u128,
        step: PageStep,
        boundary: Option<&PageItem>,
        eval: &EvalContext<'_>,
        sink: &mut impl SuccessorSink,
    ) -> Result<(), ExpansionFailure> {
        let order = (key.as_slice(), ordinal);
        if boundary.is_some_and(|item| order <= item.order()) {
            return Ok(());
        }
        if self.more && self.items.peek().is_some_and(|item| order >= item.order()) {
            return Ok(());
        }
        let bytes = key.capacity() as u64;
        let free = sink.producer_room().map(|room| room.staged_output_bytes);
        let key_limit = free.map_or(u128::MAX, |bytes| bytes + u128::from(self.key_bytes));
        while !self.items.is_empty()
            && (self.items.len() == self.slots
                || u128::from(self.key_bytes) + u128::from(bytes) > key_limit
                || self
                    .backing
                    .bytes()
                    .saturating_add(self.key_bytes)
                    .saturating_add(bytes)
                    > self.budget)
        {
            self.more = true;
            if self.items.peek().is_some_and(|item| order >= item.order()) {
                return Ok(());
            }
            let evicted = self.items.pop().ok_or_else(|| stop(BROKEN))?;
            self.key_bytes -= evicted.lease.bytes();
        }
        let mut current = self.usage;
        current.staged_output_bytes += u128::from(self.key_bytes) + u128::from(bytes);
        sink.resize_producer(current)?;
        let lease = eval
            .builder()
            .reserve(bytes)
            .map_err(ExpansionFailure::from_stop)?;
        self.key_bytes += bytes;
        self.items.push(PageItem {
            key,
            ordinal,
            step,
            lease,
        });
        Ok(())
    }
}
