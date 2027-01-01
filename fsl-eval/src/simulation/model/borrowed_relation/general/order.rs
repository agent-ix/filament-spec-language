// SPDX-License-Identifier: AGPL-3.0-or-later
//! Builder-bounded checked occurrences awaiting canonical delivery.

use super::*;
use filament_exact::{Integer, StorageLease};
use fsl_eval_kernel::row_view::RowField;
use std::collections::BinaryHeap;
use triomphe::Arc as TicketArc;

mod frame;
use frame::{CheckedFrame, ScalarResult};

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
    frame: Option<CheckedFrame>,
    frame_checked: bool,
    origins: Option<fsl_semantics::model::object_environment::ReferenceOriginIndices>,
    _key_lease: StorageLease,
}

struct Field {
    population: DeclarationKey,
    object: ObjectReference,
    declaration: DeclarationKey,
    handle: RowField,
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
        eval: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        if self.fields.is_some() {
            return Ok(());
        }
        let mut fields = Scratch::default();
        for dimension in frame.dimensions.iter() {
            let (population, object) = dimension.member;
            let declaration = &dimension.field.key;
            let id = layout
                .field_id(population, object, declaration)
                .map_err(read_failure)?;
            let handle = layout.field(id).map_err(read_failure)?;
            fields.push(
                Field {
                    population: population.clone(),
                    object: object.clone(),
                    declaration: declaration.clone(),
                    handle,
                },
                eval,
            )?;
        }
        self.fields = Some(fields);
        Ok(())
    }
}

impl CheckedOrder {
    // A structural proof for an unconditional scalar frame. This
    // descriptor can regenerate checked row/key projections without an
    // evaluator, while the parent cursor retains its original attempt charge.
    pub(super) fn stage_unconditional(
        &mut self,
        relation: &BorrowedRelation<'_, '_>,
        invocation: &Invocation<'_>,
        frame: &mut Frame<'_>,
        eval: &EvalContext<'_>,
    ) -> Result<Option<u64>, ExpansionFailure> {
        // This proof postpones the row-key demand until the first page.
        // With siblings, keep those demands in the original semantic pass.
        if relation.general.actions.len() != 1
            || invocation.action.bindings.end != 1
            || relation.general.can_report_findings
            || relation.layout.has_reference_fields()
            || invocation.action.application.declaration.result().is_some()
        {
            return Ok(None);
        }
        let Ok(width) = u64::try_from(frame.width()) else {
            return Ok(None);
        };
        if width == 0 {
            return Ok(None);
        }
        let Some(mut checked) = CheckedFrame::bind(frame, eval)? else {
            return Ok(None);
        };
        let transition = action_label(relation.system, invocation)
            .encode(eval)
            .map_err(|failure| super::super::canonical::expansion_failure(failure.into()))?;
        let group = self.group(invocation.rank, transition, eval)?;
        let group = &mut self.groups.as_mut_slice()[group as usize];
        group.bind_fields(&relation.layout, frame, eval)?;
        checked.take_domains(frame)?;
        checked.accept_all(width);
        group.frame = Some(checked);
        group.frame_checked = true;
        Ok(Some(width))
    }

    pub(super) fn finish_frame(
        &mut self,
        binding: u128,
        frame: &mut Frame<'_>,
    ) -> Result<(), ExpansionFailure> {
        if let Some(group) = self
            .groups
            .as_mut_slice()
            .last_mut()
            .filter(|group| group.binding == binding)
        {
            if let Some(checked) = group.frame.as_mut() {
                checked.take_domains(frame)?;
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
        occurrence: ActionOccurrence,
        choice: u128,
        parent: RowRef<'_>,
        post: RowRef<'_>,
        transition: Arc<[u8]>,
        result: Option<Value>,
        effects: FrameEffects<'_>,
        origins: Option<&fsl_semantics::model::object_environment::ReferenceOriginIndices>,
        eval: &mut EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let group = self.group(invocation.rank, transition, eval)?;
        let layout = &*relation.layout;
        let effect = invocation.action.application.declaration.effect();
        let reconstructible = effect.creates.is_empty()
            && effect.deletes.is_empty()
            && effect.deletes_arguments.is_empty()
            && !effect.deletes_receiver;
        if let (Some(choice), Some(result)) = (
            u64::try_from(choice).ok().filter(|_| reconstructible),
            ScalarResult::bind(result.as_ref()),
        ) {
            let group = &mut self.groups.as_mut_slice()[group as usize];
            if !group.frame_checked {
                group.frame = CheckedFrame::bind(frame, eval)?;
                group.frame_checked = true;
                // A fixed frame writes the same fields under the same parent
                // origin index, including fields whose value stays equal.
                group.origins = origins.cloned();
            }
            if group.frame.is_some() {
                group.bind_fields(layout, frame, eval)?;
                relation
                    .validate_canonical_key(post, eval)
                    .map_err(super::super::canonical::expansion_failure)?;
                let Some(checked) = group.frame.as_mut() else {
                    return Err(stop(BROKEN));
                };
                return checked.accept(choice, result, eval);
            }
        }
        let key = relation
            .canonical_key_bytes(post, eval)
            .map_err(super::super::canonical::expansion_failure)?;
        let key = self.store_key(key, eval)?;
        let choice_word = u64::try_from(choice).ok().filter(|_| {
            reconstructible
                && origins.is_none()
                && !layout.has_reference_fields()
                && result.is_none()
                && post.bytes().len() <= 8
                && post.retention_bytes() == Some(post.bytes().len())
        });
        let saved = if let Some(choice) = choice_word {
            let group = &mut self.groups.as_mut_slice()[group as usize];
            group.bind_fields(layout, frame, eval)?;
            let mut bytes = [0; 8];
            bytes[..post.bytes().len()].copy_from_slice(post.bytes());
            let saved = saved_index(self.compact.len())?;
            self.compact.push(
                CompactStep {
                    choice,
                    post: bytes,
                },
                eval,
            )?;
            saved | COMPACT_BIT
        } else {
            let unchanged = layout
                .equivalent_rows(parent, layout, post)
                .map_err(read_failure)?;
            let step = StagedStep::capture(
                invocation, occurrence, choice, parent, post, unchanged, result, effects, origins,
                eval,
            )?;
            let saved = saved_index(self.retained.len())?;
            self.retained.push(
                Some(TicketArc::try_new(step).map_err(|_| allocation::<StagedStep>())?),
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
        let _key_lease = eval
            .builder()
            .reserve(transition.len() as u64)
            .map_err(ExpansionFailure::from_stop)?;
        self.groups.push(
            Group {
                binding,
                transition,
                fields: None,
                frame: None,
                frame_checked: false,
                origins: None,
                _key_lease,
            },
            eval,
        )?;
        Ok(group)
    }

    // Keep common state-key bytes once. Comparison still sees the original
    // unsigned serialization, even when one key is a prefix of another.
    fn store_key(
        &mut self,
        key: Vec<u8>,
        eval: &EvalContext<'_>,
    ) -> Result<KeySlice, ExpansionFailure> {
        let Some((anchor, _)) = self.anchor.as_ref() else {
            let prefix = index(key.len())?;
            let lease = eval
                .builder()
                .reserve(key.capacity() as u64)
                .map_err(ExpansionFailure::from_stop)?;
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
        self.key_bytes
            .reserve(self.key_bytes.len().saturating_add(differing.len()), eval)?;
        for &byte in differing {
            self.key_bytes.push(byte, eval)?;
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
        out: &mut RowBuffer,
        eval: &mut EvalContext<'_>,
        sink: &mut S,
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
        group_order.replace(0..groups.len(), eval)?;
        group_order
            .as_mut_slice()
            .sort_unstable_by(|&a, &b| groups[a].transition.cmp(&groups[b].transition));
        let mut delivery = Delivery {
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
                .any(|&group| groups[group].frame.is_some())
            {
                delivery.publish_pages(same_label, entries, out, eval, sink)?;
            } else {
                for entry in entries {
                    delivery.publish_saved(entry, eval, sink)?;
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
    #[trace("FR-101-AC-1", "FR-1097-AC-9")]
    fn compressed_keys_preserve_unsigned_order_and_prefix_ties() {
        crate::simulation::test_route::with_ctx(|ctx| {
            let mut order = CheckedOrder::default();
            let keys: [&[u8]; 5] = [b"aabbzz", b"aab", b"\xffzz", b"aabczz", b"aabbzz"];
            let slices: Vec<_> = keys
                .iter()
                .map(|key| order.store_key(key.to_vec(), ctx).unwrap())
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
        result: ScalarResult,
        eval: &EvalContext<'_>,
    ) -> Result<TicketArc<StagedStep>, ExpansionFailure> {
        let post = relation
            .layout
            .validate(&self.post[..parent.bytes().len()])
            .map_err(read_failure)?;
        group.reopen(self.choice, result, relation, parent, post, context, eval)
    }
}

impl Group {
    fn reopen(
        &self,
        choice: u64,
        result: ScalarResult,
        relation: &BorrowedRelation<'_, '_>,
        parent: RowRef<'_>,
        post: RowRef<'_>,
        context: &ObservationContext<'_>,
        eval: &EvalContext<'_>,
    ) -> Result<TicketArc<StagedStep>, ExpansionFailure> {
        let (binding, parent_id, visit, _) = context.relation.ok_or_else(|| stop(BROKEN))?;
        let choice = u128::from(choice);
        let ordinal = self
            .binding
            .checked_mul(relation.general.frame_stride)
            .and_then(|rank| rank.checked_add(choice))
            .ok_or_else(|| stop(BROKEN))?;
        let occurrence =
            ActionOccurrence::general(binding, parent_id, visit, NativeRowOrdinal(ordinal));
        let action = relation.general.action_at(self.binding)?;
        let arguments = action.arguments_at(self.binding, eval)?;
        let fields = self.fields.as_ref().ok_or_else(|| stop(BROKEN))?;
        let unchanged = relation
            .layout
            .equivalent_rows(parent, &relation.layout, post)
            .map_err(read_failure)?;
        let step = StagedStep::capture_projected(
            occurrence,
            self.binding,
            choice,
            arguments,
            post,
            unchanged,
            result.value(),
            self.origins.as_ref(),
            fields.iter().map(|write| {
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
            }),
            eval,
        )?;
        TicketArc::try_new(step).map_err(|_| allocation::<StagedStep>())
    }
}

struct Delivery<'a, 'row, 's, 'm> {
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
            return self.ordinal(group, choice).map(Some);
        }
        Ok(self.retained[entry.saved as usize]
            .as_ref()
            .map(|step| step.occurrence.ordinal().0))
    }

    fn ordinal(&self, group: &Group, choice: u64) -> Result<u128, ExpansionFailure> {
        group
            .binding
            .checked_mul(self.relation.general.frame_stride)
            .and_then(|start| start.checked_add(u128::from(choice)))
            .ok_or_else(|| stop(BROKEN))
    }

    fn publish_saved<S: SuccessorSink>(
        &mut self,
        entry: &Entry,
        eval: &mut EvalContext<'_>,
        sink: &mut S,
    ) -> Result<(), S::Error> {
        eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
        let group = &self.groups[entry.group as usize];
        let step = if entry.saved & COMPACT_BIT != 0 {
            self.compact[(entry.saved & !COMPACT_BIT) as usize].reopen(
                group,
                self.relation,
                self.parent,
                self.context,
                ScalarResult::None,
                eval,
            )?
        } else {
            self.retained[entry.saved as usize]
                .take()
                .ok_or_else(|| stop(BROKEN))?
        };
        StagedStep::publish_labeled(
            &step,
            self.relation,
            self.parent,
            self.context,
            group,
            eval,
            sink,
        )
    }

    #[implements("FR-1070-AC-14", "FR-1097-AC-9")]
    fn publish_pages<S: SuccessorSink>(
        &mut self,
        same_label: &[usize],
        stored: &[Entry],
        out: &mut RowBuffer,
        eval: &mut EvalContext<'_>,
        sink: &mut S,
    ) -> Result<(), S::Error> {
        let mut boundary = None;
        let mut values = Scratch::default();
        loop {
            let mut page = CheckedPage::new(eval)?;
            for &group_index in same_label {
                let group = &self.groups[group_index];
                let Some(frame) = &group.frame else { continue };
                let fields = group.fields.as_ref().ok_or_else(|| stop(BROKEN))?;
                for (choice, result) in frame.accepted() {
                    eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
                    let row = if fields.is_empty() {
                        self.parent
                    } else {
                        frame.write(
                            fields,
                            choice,
                            self.relation,
                            self.parent,
                            &mut values,
                            out,
                            eval,
                        )?;
                        out.try_row(self.relation.layout.row_schema())
                            .map_err(|_| stop(BROKEN))?
                    };
                    let key = self
                        .relation
                        .canonical_key_bytes(row, eval)
                        .map_err(super::super::canonical::expansion_failure)?;
                    let ordinal = self.ordinal(group, choice)?;
                    page.offer(
                        key,
                        ordinal,
                        PageStep::Generated {
                            group: group_index,
                            choice,
                            result,
                        },
                        boundary.as_ref(),
                        eval,
                    )?;
                }
            }
            for (index, entry) in stored.iter().enumerate() {
                eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
                let Some(ordinal) = self.saved_ordinal(entry)? else {
                    continue;
                };
                let key = try_collect(entry.key.bytes(self.anchor, self.bytes))?;
                page.offer(
                    key,
                    ordinal,
                    PageStep::Stored(index),
                    boundary.as_ref(),
                    eval,
                )?;
            }
            let mut items = page.items.into_sorted_vec().into_iter();
            let Some(last) = items.next_back() else {
                return Ok(());
            };
            for item in items.chain(std::iter::once(last)) {
                eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
                match &item.step {
                    PageStep::Stored(index) => self.publish_saved(&stored[*index], eval, sink)?,
                    PageStep::Generated {
                        group,
                        choice,
                        result,
                    } => {
                        let group = &self.groups[*group];
                        let frame = group.frame.as_ref().ok_or_else(|| stop(BROKEN))?;
                        let fields = group.fields.as_ref().ok_or_else(|| stop(BROKEN))?;
                        let post = if fields.is_empty() {
                            self.parent
                        } else {
                            frame.write(
                                fields,
                                *choice,
                                self.relation,
                                self.parent,
                                &mut values,
                                out,
                                eval,
                            )?;
                            out.try_row(self.relation.layout.row_schema())
                                .map_err(|_| stop(BROKEN))?
                        };
                        let step = group.reopen(
                            *choice,
                            *result,
                            self.relation,
                            self.parent,
                            post,
                            self.context,
                            eval,
                        )?;
                        StagedStep::publish_labeled(
                            &step,
                            self.relation,
                            self.parent,
                            self.context,
                            group,
                            eval,
                            sink,
                        )?;
                    }
                }
                boundary = Some(item);
            }
            if !page.more {
                return Ok(());
            }
        }
    }
}

enum PageStep {
    Generated {
        group: usize,
        choice: u64,
        result: ScalarResult,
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
    items: BinaryHeap<PageItem>,
    slots: usize,
    key_bytes: u64,
    budget: u64,
    backing: StorageLease,
    more: bool,
}

impl CheckedPage {
    fn new(eval: &EvalContext<'_>) -> Result<Self, ExpansionFailure> {
        let free = eval.builder().bound().saturating_sub(eval.builder().live());
        // Leave the other half available for row construction and key encoding.
        let budget = free / 2;
        let slot = std::mem::size_of::<PageItem>() as u64;
        let slots = (budget / slot).clamp(1, WINDOW_EDGES as u64) as usize;
        let backing = eval
            .builder()
            .reserve(slots as u64 * slot)
            .map_err(ExpansionFailure::from_stop)?;
        let mut items = BinaryHeap::new();
        items
            .try_reserve_exact(slots)
            .map_err(|_| allocation::<PageItem>())?;
        Ok(Self {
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
    ) -> Result<(), ExpansionFailure> {
        let order = (key.as_slice(), ordinal);
        if boundary.is_some_and(|item| order <= item.order()) {
            return Ok(());
        }
        if self.more && self.items.peek().is_some_and(|item| order >= item.order()) {
            return Ok(());
        }
        let bytes = key.capacity() as u64;
        while !self.items.is_empty()
            && (self.items.len() == self.slots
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
