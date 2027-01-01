// SPDX-License-Identifier: AGPL-3.0-or-later
//! Builder-bounded checked occurrences awaiting canonical delivery.

use super::*;
use filament_exact::{Integer, StorageLease};
use fsl_eval_kernel::row_view::RowField;
use std::collections::BinaryHeap;
use triomphe::Arc as TicketArc;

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
    run: Option<ScalarRun>,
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

struct ScalarRun {
    values: Domain,
    width: u64,
}

impl TransitionLabel for Group {
    fn encode(&self, _: &EvalContext<'_>) -> Result<Arc<[u8]>, ModelKeyExpansionError> {
        Ok(self.transition.clone())
    }
}

impl CheckedOrder {
    // A structural proof for an unconditional single-field frame. This
    // descriptor can regenerate checked row/key projections without an
    // evaluator, while the parent cursor retains its original attempt charge.
    pub(super) fn stage_scalar_run(
        &mut self,
        relation: &BorrowedRelation<'_, '_>,
        invocation: &Invocation<'_>,
        frame: &Frame<'_>,
        eval: &EvalContext<'_>,
    ) -> Result<Option<u64>, ExpansionFailure> {
        if relation.general.actions.len() != 1
            || invocation.action.bindings.end != 1
            || relation.general.can_report_findings
            || relation.layout.has_reference_fields()
            || relation.layout.row_schema().byte_len() > 8
            || invocation.action.application.declaration.result().is_some()
        {
            return Ok(None);
        }
        let [dimension] = &*frame.dimensions else {
            return Ok(None);
        };
        if dimension.field.optional || !matches!(&dimension.allowed, frames::Allowed::All) {
            return Ok(None);
        }
        let values = match &*dimension.values {
            Domain::Boolean => Domain::Boolean,
            Domain::Int { lower, len } => {
                let Some(lower) = lower.to_i128() else {
                    return Ok(None);
                };
                Domain::Int {
                    lower: Integer::from(lower),
                    len: *len,
                }
            }
            _ => return Ok(None),
        };
        let Ok(width) = u64::try_from(frame.width()) else {
            return Ok(None);
        };
        if width == 0 || self.run.is_some() || !self.entries.is_empty() {
            return Ok(None);
        }
        let transition = action_label(relation.system, invocation)
            .encode(eval)
            .map_err(|failure| super::super::canonical::expansion_failure(failure.into()))?;
        let group = self.group(invocation.rank, transition, eval)?;
        let (population, object) = dimension.member;
        let declaration = &dimension.field.key;
        let id = relation
            .layout
            .field_id(population, object, declaration)
            .map_err(read_failure)?;
        let handle = relation.layout.field(id).map_err(read_failure)?;
        let mut fields = Scratch::default();
        fields.push(
            Field {
                population: population.clone(),
                object: object.clone(),
                declaration: declaration.clone(),
                handle,
            },
            eval,
        )?;
        self.groups.as_mut_slice()[group as usize].fields = Some(fields);
        self.run = Some(ScalarRun { values, width });
        Ok(Some(width))
    }

    #[implements("FR-101-AC-1", "FR-1070-AC-13", "FR-1097-AC-9")]
    pub(super) fn stage(
        &mut self,
        relation: &BorrowedRelation<'_, '_>,
        invocation: &Invocation<'_>,
        occurrence: ActionOccurrence,
        choice: u128,
        parent: RowRef<'_>,
        post: RowRef<'_>,
        transition: Arc<[u8]>,
        result: Option<Value>,
        effects: FrameEffects<'_>,
        origins: Option<&fsl_semantics::model::object_environment::ReferenceOriginIndices>,
        eval: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let key = relation
            .canonical_key_bytes(post, eval)
            .map_err(super::super::canonical::expansion_failure)?;
        let key = self.store_key(key, eval)?;
        let group = self.group(invocation.rank, transition, eval)?;
        let layout = &*relation.layout;
        let effect = invocation.action.application.declaration.effect();
        let small = result.is_none()
            && origins.is_none()
            && !layout.has_reference_fields()
            && effect.creates.is_empty()
            && effect.deletes.is_empty()
            && effect.deletes_arguments.is_empty()
            && !effect.deletes_receiver
            && post.bytes().len() <= 8
            && post.retention_bytes() == Some(post.bytes().len());
        let choice_word = u64::try_from(choice).ok().filter(|_| small);
        let saved = if let Some(choice) = choice_word {
            let group = &mut self.groups.as_mut_slice()[group as usize];
            if group.fields.is_none() {
                let mut fields = Scratch::default();
                for update in effects.updates() {
                    let RowUpdate::Field {
                        population,
                        object,
                        field,
                        ..
                    } = update
                    else {
                        return Err(stop(BROKEN));
                    };
                    let id = layout
                        .field_id(population, object, field)
                        .map_err(read_failure)?;
                    let handle = layout.field(id).map_err(read_failure)?;
                    fields.push(
                        Field {
                            population: population.clone(),
                            object: object.clone(),
                            declaration: field.clone(),
                            handle,
                        },
                        eval,
                    )?;
                }
                group.fields = Some(fields);
            }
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
        if let Some(run) = self.run.take() {
            let group = self.groups.first().ok_or_else(|| stop(BROKEN))?;
            return run.publish(group, relation, parent, context, out, eval, sink);
        }
        let Some((anchor, _)) = self.anchor.as_ref() else {
            return Ok(());
        };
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
        self.anchor = None;
        self.key_bytes = Scratch::default();
        for entry in self.entries.drain() {
            eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            let group = &groups[entry.group as usize];
            let step = if entry.saved & COMPACT_BIT != 0 {
                let saved = &self.compact[(entry.saved & !COMPACT_BIT) as usize];
                saved.reopen(group, relation, parent, context, eval)?
            } else {
                self.retained.as_mut_slice()[entry.saved as usize]
                    .take()
                    .ok_or_else(|| stop(BROKEN))?
            };
            StagedStep::publish_labeled(&step, relation, parent, context, group, eval, sink)?;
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
        eval: &EvalContext<'_>,
    ) -> Result<TicketArc<StagedStep>, ExpansionFailure> {
        let (binding, parent_id, visit, _) = context.relation.ok_or_else(|| stop(BROKEN))?;
        let choice = u128::from(self.choice);
        let ordinal = group
            .binding
            .checked_mul(relation.general.frame_stride)
            .and_then(|rank| rank.checked_add(choice))
            .ok_or_else(|| stop(BROKEN))?;
        let occurrence =
            ActionOccurrence::general(binding, parent_id, visit, NativeRowOrdinal(ordinal));
        let post = relation
            .layout
            .validate(&self.post[..parent.bytes().len()])
            .map_err(read_failure)?;
        let action = relation.general.action_at(group.binding)?;
        let arguments = action.arguments_at(group.binding, eval)?;
        let fields = group.fields.as_ref().ok_or_else(|| stop(BROKEN))?;
        let step = StagedStep::capture_compact(
            occurrence,
            group.binding,
            choice,
            arguments,
            parent,
            post,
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

struct PageItem {
    key: Vec<u8>,
    step: CompactStep,
    _lease: StorageLease,
}

impl PageItem {
    fn order(&self) -> (&[u8], u64) {
        (&self.key, self.step.choice)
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

impl ScalarRun {
    #[implements("FR-1070-AC-14", "FR-1097-AC-9")]
    fn publish<S: SuccessorSink>(
        &self,
        group: &Group,
        relation: &BorrowedRelation<'_, '_>,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        out: &mut RowBuffer,
        eval: &mut EvalContext<'_>,
        sink: &mut S,
    ) -> Result<(), S::Error> {
        let field = group
            .fields
            .as_ref()
            .and_then(|fields| fields.first())
            .ok_or_else(|| stop(BROKEN))?;
        let mut last: Option<PageItem> = None;
        loop {
            let free = eval.builder().bound().saturating_sub(eval.builder().live());
            // Retain at most half the available builder workspace so that
            // construction and canonicalization can continue with a page held.
            let page_bytes = free / 2;
            let slot = std::mem::size_of::<PageItem>() as u64;
            let slots = (page_bytes / slot).clamp(1, WINDOW_EDGES as u64) as usize;
            let slot_bytes = slots as u64 * slot;
            let _backing = eval
                .builder()
                .reserve(slot_bytes)
                .map_err(ExpansionFailure::from_stop)?;
            let mut heap = BinaryHeap::<PageItem>::new();
            heap.try_reserve_exact(slots)
                .map_err(|_| allocation::<PageItem>())?;
            let mut key_bytes = 0;
            let mut more = false;
            for choice in 0..self.width {
                eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
                let value = self
                    .values
                    .nth(u128::from(choice), eval)
                    .map_err(construction_stop)?
                    .ok_or_else(|| stop(BROKEN))?;
                let field_value = FieldValue::Present(value);
                let update = RowUpdate::Field {
                    population: &field.population,
                    object: &field.object,
                    field: &field.declaration,
                    value: &field_value,
                };
                checked_write_sequence(
                    &relation.layout,
                    parent,
                    std::iter::once(update),
                    1,
                    out,
                    eval,
                )?;
                let row = out
                    .try_row(relation.layout.row_schema())
                    .map_err(|_| stop(BROKEN))?;
                let key = relation
                    .canonical_key_bytes(row, eval)
                    .map_err(super::super::canonical::expansion_failure)?;
                let order = (key.as_slice(), choice);
                if last.as_ref().is_some_and(|item| order <= item.order()) {
                    continue;
                }
                if more && heap.peek().is_some_and(|item| order >= item.order()) {
                    continue;
                }
                let bytes = key.capacity() as u64;
                let mut omitted = false;
                while !heap.is_empty()
                    && (heap.len() == slots
                        || slot_bytes.saturating_add(key_bytes).saturating_add(bytes) > page_bytes)
                {
                    more = true;
                    if heap.peek().is_some_and(|item| order >= item.order()) {
                        omitted = true;
                        break;
                    }
                    let evicted = heap.pop().ok_or_else(|| stop(BROKEN))?;
                    key_bytes -= evicted._lease.bytes();
                }
                if omitted {
                    continue;
                }
                let _lease = eval
                    .builder()
                    .reserve(bytes)
                    .map_err(ExpansionFailure::from_stop)?;
                key_bytes += bytes;
                let mut post = [0; 8];
                post[..row.bytes().len()].copy_from_slice(row.bytes());
                heap.push(PageItem {
                    key,
                    step: CompactStep { choice, post },
                    _lease,
                });
            }
            let mut page = heap.into_sorted_vec().into_iter();
            let Some(boundary) = page.next_back() else {
                return Ok(());
            };
            for item in page.chain(std::iter::once(boundary)) {
                eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
                let step = item.step.reopen(group, relation, parent, context, eval)?;
                StagedStep::publish_labeled(&step, relation, parent, context, group, eval, sink)?;
                last = Some(item);
            }
            if !more {
                return Ok(());
            }
        }
    }
}
