// SPDX-License-Identifier: AGPL-3.0-or-later
//! Builder-bounded checked occurrences awaiting canonical delivery.

use super::*;
use filament_exact::StorageLease;
use fsl_eval_kernel::row_view::RowField;
use triomphe::Arc as TicketArc;

// Exercise fanouts around the former rescan boundary.
#[cfg(test)]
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

impl CheckedOrder {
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
        eval: &mut EvalContext<'_>,
        sink: &mut S,
    ) -> Result<(), S::Error> {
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
        let (binding, parent_id, visit, _) = context.relation.ok_or_else(|| stop(BROKEN))?;
        for entry in self.entries.drain() {
            eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            let group = &groups[entry.group as usize];
            let step = if entry.saved & COMPACT_BIT != 0 {
                let saved = &self.compact[(entry.saved & !COMPACT_BIT) as usize];
                let choice = u128::from(saved.choice);
                let ordinal = group
                    .binding
                    .checked_mul(relation.general.frame_stride)
                    .and_then(|rank| rank.checked_add(choice))
                    .ok_or_else(|| stop(BROKEN))?;
                let occurrence =
                    ActionOccurrence::general(binding, parent_id, visit, NativeRowOrdinal(ordinal));
                let post = relation
                    .layout
                    .validate(&saved.post[..parent.bytes().len()])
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
                TicketArc::try_new(step).map_err(|_| allocation::<StagedStep>())?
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
