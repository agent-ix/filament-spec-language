// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-120 "Post-states": the applications of one object's operations and the
//! candidate post-states inside each operation's frame, generated lazily.
//!
//! A candidate is one choice of three things, made in this order: which
//! objects the operation deletes, which unused universe keys it creates and
//! under which type, and a value for every field the frame lets it write. Each
//! choice is an odometer, so a candidate is built and dropped one at a time
//! and a product too large to hold is never materialized.

use std::borrow::Cow;
use std::cell::{OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::convert::Infallible;
use std::rc::Rc;
use std::sync::Arc;

use filament_canonical::Limits as CanonicalLimits;
use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::OperationEffect;
use filament_checked::model::operation_clause::CheckedOperationClause;
use filament_checked::model::state_clause::CheckedStateClause;
use filament_checked::model::state_graph::StatePredicate;
use filament_checked::node::{Connective, NodeKind};
use filament_exact::{
    Bounds, FieldValue, IeeeValue, IeeeWidth, Integer, NodeKey, ObjectReference, OrderingOperator,
    Stop, StorageBudget, StorageLease, Value, ValueType,
};
use filament_semantic_value::declaration::EqualityOperator;
use filament_semantic_value::location::OperationClauseKind;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::observation::{
    AdmissionUsage, AdmittedObservations, AdmittedValueOrigins, Observation, SelfKind,
};
use fsl_semantics::model::population::{decide_frame, FrameDecision, FrameObject, FrameStop};
use fsl_semantics::model::state::{ModelState, StateField, StateObject, StateObjects};
use ix_trace_rs::implements;

pub(super) mod judge;
#[cfg(test)]
mod narrowing_tests;

use super::clock_domain::construction_stop;
use super::contracts::{conjunction, operation_conjunction, Conjunction};
use super::domain::{Domain, Odometer};
use super::encode::{self, value_enc, values_equal, Typing};
use super::footprints::ReadCheck;
use super::plan_native::plan_transition;
use super::walk::{
    stop, Applied, CandidateCount, ContractFinding, FindingCase, Row, Selected, Walk,
};
use super::{
    handler_anchor, identity_limits, state_document, Application, ClauseInfo, FieldChange,
    ModelFinding, ModelSystem, StepEffect, WrittenSlots, BROKEN, EXHAUSTED,
};
use crate::context::EvalContext;
use crate::simulation::expansion::ExpansionFailure;
use crate::simulation::footprint::Footprint;
use crate::simulation::key;
use crate::value::{PostField, PostTarget, PostTargets};
use crate::value::{Provenance, WrittenCollection};
use filament_checked::model::timed::CheckedClockCollectionWrite;
use filament_semantic_value::catalog::CatalogCode;
use fsl_semantics::model::object_environment::ReferenceOrigins;

type DiagnosticArguments = (Vec<(String, Value)>, Vec<ReferenceOrigins>);
type ComputedCollection = (Value, ReferenceOrigins, Vec<(Value, Provenance)>);

/// The most values a result domain may hold and still be put in canonical
/// order; a larger one stops the expansion.
pub(super) const RESULT_ORDER_LIMIT: u128 = 1 << 16;

/// A result's canonical key is retained in `keys`; this compact descriptor
/// owns no secondary key allocation. The open-addressed duplicate table stores
/// its descriptor index plus one.
#[derive(Debug)]
struct ResultOrderEntry {
    start: usize,
    length: usize,
    hash: u64,
    value: Value,
}

/// The sorted result entries and the storage admission for their backing array.
#[derive(Debug)]
struct OrderedValues {
    inline: [Option<Value>; 4],
    inline_len: usize,
    entries: Vec<ResultOrderEntry>,
    _lease: Option<StorageLease>,
}

impl OrderedValues {
    fn len(&self) -> usize {
        self.inline_len + self.entries.len()
    }

    fn get(&self, index: usize) -> Option<&Value> {
        if index < self.inline_len {
            self.inline[index].as_ref()
        } else {
            self.entries
                .get(index - self.inline_len)
                .map(|entry| &entry.value)
        }
    }
}

/// Finite authored constants and the backing capacity admitted while building
/// them. The lease stays live while these candidates are ordered.
pub struct CandidateValues {
    inline: [Option<Value>; 4],
    inline_len: usize,
    values: Vec<Value>,
    _lease: Option<StorageLease>,
}

impl CandidateValues {
    /// Number of retained finite candidates.
    #[must_use]
    pub fn len(&self) -> usize {
        self.inline_len + self.values.len()
    }

    /// Whether this finite candidate set is empty.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.inline_len == 0 && self.values.is_empty()
    }

    /// Borrow candidates in their authored order.
    pub fn iter(&self) -> impl Iterator<Item = &Value> {
        self.inline[..self.inline_len]
            .iter()
            .filter_map(Option::as_ref)
            .chain(self.values.iter())
    }
}

struct CandidateBuffer {
    inline: [Option<Value>; 4],
    inline_len: usize,
    values: Vec<Value>,
    lease: Option<StorageLease>,
    reserved: u64,
}

impl CandidateBuffer {
    fn new() -> Self {
        Self {
            inline: std::array::from_fn(|_| None),
            inline_len: 0,
            values: Vec::new(),
            lease: None,
            reserved: 0,
        }
    }

    fn push(&mut self, storage: &StorageBudget, value: Value) -> Result<(), Stop> {
        if self.inline_len < self.inline.len() {
            self.inline[self.inline_len] = Some(value);
            self.inline_len += 1;
            return Ok(());
        }
        if self.values.len() == self.values.capacity() {
            let old_capacity = self.values.capacity();
            let capacity = old_capacity.saturating_mul(2).max(old_capacity + 1);
            let new_bytes = capacity
                .checked_mul(std::mem::size_of::<Value>())
                .and_then(|bytes| u64::try_from(bytes).ok())
                .ok_or_else(|| {
                    Stop::Physical(filament_exact::PhysicalStop::Allocation {
                        requested_bytes: usize::MAX,
                    })
                })?;
            let peak = self.reserved.checked_add(new_bytes).ok_or_else(|| {
                Stop::Physical(filament_exact::PhysicalStop::Allocation {
                    requested_bytes: usize::MAX,
                })
            })?;
            match self.lease.as_mut() {
                Some(lease) => lease.resize(peak)?,
                None => self.lease = Some(storage.reserve(peak)?),
            }
            self.values
                .try_reserve_exact(capacity.saturating_sub(self.values.len()))
                .map_err(|_| {
                    Stop::Physical(filament_exact::PhysicalStop::Allocation {
                        requested_bytes: usize::try_from(new_bytes).unwrap_or(usize::MAX),
                    })
                })?;
            let actual_growth = self
                .values
                .capacity()
                .checked_sub(old_capacity)
                .and_then(|elements| elements.checked_mul(std::mem::size_of::<Value>()))
                .and_then(|bytes| u64::try_from(bytes).ok())
                .ok_or_else(|| {
                    Stop::Physical(filament_exact::PhysicalStop::Allocation {
                        requested_bytes: usize::MAX,
                    })
                })?;
            let actual = self.reserved.checked_add(actual_growth).ok_or_else(|| {
                Stop::Physical(filament_exact::PhysicalStop::Allocation {
                    requested_bytes: usize::MAX,
                })
            })?;
            if let Some(lease) = self.lease.as_mut() {
                lease.resize(actual)?;
            }
            self.reserved = actual;
        }
        self.values.push(value);
        Ok(())
    }

    fn finish(self) -> CandidateValues {
        CandidateValues {
            inline: self.inline,
            inline_len: self.inline_len,
            values: self.values,
            _lease: self.lease,
        }
    }
}

/// One physical backing owner for every allocation used to order result keys:
/// a reusable encoded-key scratch buffer, packed retained key bytes, compact
/// result descriptors and the duplicate table. Each vector's capacity growth
/// is admitted before its allocator is asked to grow it.
struct ResultOrderWorkspace {
    scratch: KeyScratch,
    keys: Vec<u8>,
    entries: Vec<ResultOrderEntry>,
    slots: Vec<usize>,
    lease: Option<StorageLease>,
    reserved: u64,
}

/// Stack-local key scratch covers Boolean and safe-integer canonical tokens
/// without a shared storage admission. Larger keys spill into an admitted Vec.
const INLINE_KEY_BYTES: usize = 16;

struct KeyScratch {
    inline: [u8; INLINE_KEY_BYTES],
    inline_len: usize,
    spill: Vec<u8>,
}

impl Default for KeyScratch {
    fn default() -> Self {
        Self {
            inline: [0; INLINE_KEY_BYTES],
            inline_len: 0,
            spill: Vec::new(),
        }
    }
}

impl KeyScratch {
    fn clear(&mut self) {
        self.inline_len = 0;
        self.spill.clear();
    }

    fn len(&self) -> usize {
        if self.spill.capacity() == 0 {
            self.inline_len
        } else {
            self.spill.len()
        }
    }

    fn as_slice(&self) -> &[u8] {
        if self.spill.capacity() == 0 {
            &self.inline[..self.inline_len]
        } else {
            &self.spill
        }
    }
}

impl Default for ResultOrderWorkspace {
    fn default() -> Self {
        Self {
            scratch: KeyScratch::default(),
            keys: Vec::new(),
            entries: Vec::new(),
            slots: Vec::new(),
            lease: None,
            reserved: 0,
        }
    }
}

impl ResultOrderWorkspace {
    fn ensure_capacity<T>(
        storage: &StorageBudget,
        lease: &mut Option<StorageLease>,
        reserved: &mut u64,
        buffer: &mut Vec<T>,
        needed: usize,
    ) -> Result<(), ExpansionFailure> {
        if needed <= buffer.capacity() {
            return Ok(());
        }
        let old_capacity = buffer.capacity();
        let capacity = old_capacity.saturating_mul(2).max(needed).max(4);
        let element_bytes = std::mem::size_of::<T>();
        let new_bytes = capacity
            .checked_mul(element_bytes)
            .and_then(|bytes| u64::try_from(bytes).ok())
            .ok_or_else(|| stop(EXHAUSTED))?;
        let peak_during_reallocation = reserved
            .checked_add(new_bytes)
            .ok_or_else(|| stop(EXHAUSTED))?;
        Self::admit(storage, lease, peak_during_reallocation)?;
        buffer
            .try_reserve_exact(capacity.saturating_sub(buffer.len()))
            .map_err(|_| stop(EXHAUSTED))?;
        let actual_growth = buffer
            .capacity()
            .checked_sub(old_capacity)
            .and_then(|elements| elements.checked_mul(std::mem::size_of::<T>()))
            .and_then(|bytes| u64::try_from(bytes).ok())
            .ok_or_else(|| stop(EXHAUSTED))?;
        let actual = reserved
            .checked_add(actual_growth)
            .ok_or_else(|| stop(EXHAUSTED))?;
        Self::admit(storage, lease, actual)?;
        *reserved = actual;
        Ok(())
    }

    fn admit(
        storage: &StorageBudget,
        lease: &mut Option<StorageLease>,
        bytes: u64,
    ) -> Result<(), ExpansionFailure> {
        match lease {
            Some(held) if held.bytes() == bytes => Ok(()),
            Some(held) => held.resize(bytes).map_err(ExpansionFailure::from_stop),
            None => {
                *lease = Some(
                    storage
                        .reserve(bytes)
                        .map_err(ExpansionFailure::from_stop)?,
                );
                Ok(())
            }
        }
    }

    fn begin_key<'a>(&'a mut self, storage: &'a StorageBudget) -> KeySink<'a> {
        self.scratch.clear();
        KeySink {
            storage,
            scratch: &mut self.scratch,
            lease: &mut self.lease,
            reserved: &mut self.reserved,
            failure: None,
        }
    }

    fn insert(&mut self, storage: &StorageBudget, value: Value) -> Result<(), ExpansionFailure> {
        let hash = result_key_hash(self.scratch.as_slice());
        if !self.slots.is_empty() {
            let mask = self.slots.len() - 1;
            let mut slot = hash as usize & mask;
            loop {
                let stored = self.slots[slot];
                if stored == 0 {
                    break;
                }
                let entry = &self.entries[stored - 1];
                if entry.hash == hash
                    && &self.keys[entry.start..entry.start + entry.length]
                        == self.scratch.as_slice()
                {
                    return Ok(());
                }
                slot = (slot + 1) & mask;
            }
        }
        if self.entries.len() as u128 >= RESULT_ORDER_LIMIT {
            return Err(stop(EXHAUSTED));
        }

        let next_len = self
            .entries
            .len()
            .checked_add(1)
            .ok_or_else(|| stop(EXHAUSTED))?;
        if self.slots.len() < next_len.saturating_mul(2).max(8) {
            let slots = next_len
                .saturating_mul(2)
                .max(8)
                .checked_next_power_of_two()
                .ok_or_else(|| stop(EXHAUSTED))?;
            Self::ensure_capacity(
                storage,
                &mut self.lease,
                &mut self.reserved,
                &mut self.slots,
                slots,
            )?;
            self.slots.clear();
            self.slots.resize(slots, 0);
            for (index, entry) in self.entries.iter().enumerate() {
                let mask = slots - 1;
                let mut slot = entry.hash as usize & mask;
                while self.slots[slot] != 0 {
                    slot = (slot + 1) & mask;
                }
                self.slots[slot] = index + 1;
            }
        }

        let key_end = self
            .keys
            .len()
            .checked_add(self.scratch.len())
            .ok_or_else(|| stop(EXHAUSTED))?;
        Self::ensure_capacity(
            storage,
            &mut self.lease,
            &mut self.reserved,
            &mut self.keys,
            key_end,
        )?;
        Self::ensure_capacity(
            storage,
            &mut self.lease,
            &mut self.reserved,
            &mut self.entries,
            next_len,
        )?;
        let start = self.keys.len();
        let length = self.scratch.len();
        self.keys.extend_from_slice(self.scratch.as_slice());
        self.entries.push(ResultOrderEntry {
            start,
            length,
            hash,
            value,
        });
        let mask = self.slots.len() - 1;
        let mut slot = hash as usize & mask;
        while self.slots[slot] != 0 {
            slot = (slot + 1) & mask;
        }
        self.slots[slot] = self.entries.len();
        Ok(())
    }
}

struct KeySink<'a> {
    storage: &'a StorageBudget,
    scratch: &'a mut KeyScratch,
    lease: &'a mut Option<StorageLease>,
    reserved: &'a mut u64,
    failure: Option<ExpansionFailure>,
}

/// The key sink owns retained canonical bytes; the one-shot writer scratch is
/// bounded by the existing value/input limits and is dropped after each key.
impl filament_canonical::Sink for KeySink<'_> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), filament_canonical::Error> {
        let needed = self.scratch.len().checked_add(bytes.len()).ok_or(
            filament_canonical::Error::Allocation {
                requested: usize::MAX,
            },
        )?;
        if self.scratch.spill.capacity() == 0 && needed <= self.scratch.inline.len() {
            let start = self.scratch.inline_len;
            self.scratch.inline[start..needed].copy_from_slice(bytes);
            self.scratch.inline_len = needed;
            return Ok(());
        }
        if self.scratch.spill.capacity() == 0 {
            if let Err(failure) = ResultOrderWorkspace::ensure_capacity(
                self.storage,
                self.lease,
                self.reserved,
                &mut self.scratch.spill,
                needed,
            ) {
                self.failure = Some(failure);
                return Err(filament_canonical::Error::Allocation { requested: needed });
            }
            self.scratch
                .spill
                .extend_from_slice(&self.scratch.inline[..self.scratch.inline_len]);
        } else if let Err(failure) = ResultOrderWorkspace::ensure_capacity(
            self.storage,
            self.lease,
            self.reserved,
            &mut self.scratch.spill,
            needed,
        ) {
            self.failure = Some(failure);
            return Err(filament_canonical::Error::Allocation { requested: needed });
        }
        self.scratch.spill.extend_from_slice(bytes);
        Ok(())
    }
}

fn result_key_hash(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |hash, byte| {
        (hash ^ u64::from(*byte)).wrapping_mul(0x0000_0100_0000_01b3)
    })
}

/// Ordinary calls keep the original value vector; paid native diagnostic calls
/// retain the source domain and only its charged ordering indices.
enum OrderedResults {
    Ordinary(OrderedValues),
    Diagnostic(Box<Domain>, Vec<u128>),
}

#[implements("FSpec-FR-804-AC-6", "FSpec-FR-804-AC-9")]
fn order_result_candidates(
    candidates: impl IntoIterator<Item = Value>,
    typing: Typing<'_>,
    ctx: &EvalContext<'_>,
) -> Result<OrderedValues, ExpansionFailure> {
    ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
    let mut candidates = candidates.into_iter();
    let mut inline = std::array::from_fn(|_| None);
    let mut inline_len = 0;
    let Some(first) = candidates.next() else {
        return Ok(OrderedValues {
            inline,
            inline_len,
            entries: Vec::new(),
            _lease: None,
        });
    };
    if let Some(first_scalar) = inline_scalar(&first) {
        inline_insert(&mut inline, &mut inline_len, first, first_scalar)
            .expect("the empty inline set accepts its first scalar");
        let mut visited = 1_u64;
        loop {
            if visited % 256 == 0 {
                ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            }
            let Some(value) = candidates.next() else {
                return Ok(OrderedValues {
                    inline,
                    inline_len,
                    entries: Vec::new(),
                    _lease: None,
                });
            };
            visited = visited.wrapping_add(1);
            let Some(scalar) = inline_scalar(&value) else {
                return order_result_candidates_generic(
                    inline
                        .into_iter()
                        .flatten()
                        .chain(std::iter::once(value))
                        .chain(candidates),
                    typing,
                    ctx,
                );
            };
            if !same_scalar_kind(first_scalar, scalar) {
                return order_result_candidates_generic(
                    inline
                        .into_iter()
                        .flatten()
                        .chain(std::iter::once(value))
                        .chain(candidates),
                    typing,
                    ctx,
                );
            }
            if let Err(value) = inline_insert(&mut inline, &mut inline_len, value, scalar) {
                return order_result_candidates_generic(
                    inline
                        .into_iter()
                        .flatten()
                        .chain(std::iter::once(value))
                        .chain(candidates),
                    typing,
                    ctx,
                );
            }
        }
    }
    order_result_candidates_generic(std::iter::once(first).chain(candidates), typing, ctx)
}

#[derive(Clone, Copy)]
enum InlineScalar {
    Boolean(bool),
    Integer(u64),
}

fn inline_scalar(value: &Value) -> Option<InlineScalar> {
    match value {
        Value::Boolean(value) => Some(InlineScalar::Boolean(*value)),
        // The locked Exact API exposes a checked unsigned conversion. Negative
        // and larger integer values retain the existing checked projection
        // path until Exact provides a public signed inline conversion.
        Value::Integer(value) => value
            .to_u64()
            .filter(|value| *value <= (1_u64 << 53))
            .map(InlineScalar::Integer),
        _ => None,
    }
}

fn same_scalar_kind(left: InlineScalar, right: InlineScalar) -> bool {
    matches!(
        (left, right),
        (InlineScalar::Boolean(_), InlineScalar::Boolean(_))
            | (InlineScalar::Integer(_), InlineScalar::Integer(_))
    )
}

fn inline_order(left: InlineScalar, right: InlineScalar) -> std::cmp::Ordering {
    match (left, right) {
        (InlineScalar::Boolean(left), InlineScalar::Boolean(right)) => left.cmp(&right),
        (InlineScalar::Integer(left), InlineScalar::Integer(right)) => left.cmp(&right),
        _ => std::cmp::Ordering::Equal,
    }
}

fn inline_insert(
    values: &mut [Option<Value>; 4],
    len: &mut usize,
    value: Value,
    scalar: InlineScalar,
) -> Result<(), Value> {
    if values[..*len].iter().any(|entry| {
        entry
            .as_ref()
            .and_then(inline_scalar)
            .is_some_and(|existing| inline_order(existing, scalar).is_eq())
    }) {
        return Ok(());
    }
    let position = values[..*len]
        .iter()
        .position(|entry| {
            entry
                .as_ref()
                .and_then(inline_scalar)
                .is_some_and(|existing| inline_order(existing, scalar).is_gt())
        })
        .unwrap_or(*len);
    if *len == values.len() {
        return Err(value);
    }
    for at in (position..*len).rev() {
        values[at + 1] = values[at].take();
    }
    values[position] = Some(value);
    *len += 1;
    Ok(())
}

fn order_result_candidates_generic(
    candidates: impl IntoIterator<Item = Value>,
    typing: Typing<'_>,
    ctx: &EvalContext<'_>,
) -> Result<OrderedValues, ExpansionFailure> {
    // Retain one packed key buffer, compact descriptors and an open-addressed
    // duplicate index. The buffers grow only after their capacity increase is
    // admitted by the same storage owner.
    let storage = ctx.builder();
    let mut workspace = ResultOrderWorkspace::default();
    for value in candidates {
        ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
        let mut sink = workspace.begin_key(storage);
        let encoded = encode::bounded::write_key_value_into(
            &value,
            typing,
            identity_limits(),
            ctx,
            &mut sink,
        );
        if let Some(failure) = sink.failure.take() {
            return Err(failure);
        }
        drop(sink);
        match encoded {
            Ok(()) => {}
            Err(super::ModelKeyError::Stopped(record)) => {
                return Err(ExpansionFailure::Stopped(record));
            }
            Err(super::ModelKeyError::Encoding(
                fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
            )) => return Err(ExpansionFailure::allocation(requested)),
            Err(_) => return Err(stop(BROKEN)),
        }
        workspace.insert(storage, value)?;
    }

    let mut incomparable = false;
    let keys = &workspace.keys;
    fsl_eval_kernel::try_sort_by(&mut workspace.entries, |left, right| {
        let value_order = match (&left.value, &right.value) {
            (Value::Float(left), Value::Float(right)) => {
                Some(left.total_order_key().cmp(&right.total_order_key()))
            }
            _ => filament_exact::compare_keys_bounded(&left.value, &right.value, ctx.bounds())?,
        };
        incomparable |= value_order.is_none();
        let left_key = &keys[left.start..left.start + left.length];
        let right_key = &keys[right.start..right.start + right.length];
        Ok(value_order
            .unwrap_or(std::cmp::Ordering::Equal)
            .then_with(|| left_key.cmp(right_key)))
    })
    .map_err(ExpansionFailure::from_stop)?;
    if incomparable {
        return Err(stop(BROKEN));
    }

    let entries = std::mem::take(&mut workspace.entries);
    let mut lease = workspace.lease.take();
    drop(workspace);
    let output_bytes = entries
        .capacity()
        .checked_mul(std::mem::size_of::<ResultOrderEntry>())
        .and_then(|bytes| u64::try_from(bytes).ok())
        .ok_or_else(|| stop(EXHAUSTED))?;
    if let Some(lease) = lease.as_mut() {
        if lease.bytes() != output_bytes {
            lease
                .resize(output_bytes)
                .map_err(ExpansionFailure::from_stop)?;
        }
    } else if output_bytes != 0 {
        return Err(stop(BROKEN));
    }
    Ok(OrderedValues {
        inline: std::array::from_fn(|_| None),
        inline_len: 0,
        entries,
        _lease: lease,
    })
}

/// A roomy route context for the tests of this module.
#[cfg(test)]
pub(super) mod test_context {
    use filament_eval::StorageLimits;
    use filament_exact::{Bounds, Cancel, ValueLimits};

    use crate::context::{EvalContext, StorageSettings};

    pub(in crate::simulation::model) fn bounds() -> Bounds {
        Bounds::new(
            ValueLimits {
                integer_bits: 1_000_000,
                decimal_digits: 1_000_000,
                scale_expansion: 1_000_000,
                text_input_bytes: 1_000_000,
                text_scalars: 1_000_000,
                normalized_scalars: 1_000_000,
                unit_edges: 1_000_000,
                value_occurrences: 1_000_000,
            },
            Cancel::new(),
        )
    }

    pub(in crate::simulation::model) fn root(bounds: &Bounds) -> EvalContext<'_> {
        root_with_builder(bounds, 1 << 30)
    }

    pub(in crate::simulation::model) fn root_with_builder(
        bounds: &Bounds,
        builder_bytes: u64,
    ) -> EvalContext<'_> {
        EvalContext::route_root(
            bounds,
            StorageLimits {
                pending_bytes: 1 << 30,
                builder_bytes,
            },
            StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        )
    }
}

#[cfg(test)]
mod result_order_tests {
    use super::super::encode::Typing;
    use super::order_result_candidates;
    use super::test_context;
    use crate::simulation::expansion::ExpansionFailure;
    use filament_exact::{IeeeValue, Value};
    use ix_trace_rs::trace;

    #[trace("FSpec-FR-804-AC-6")]
    #[test]
    fn float32_and_float64_invocation_results_use_total_order() {
        for (values, expected) in [
            (
                vec![
                    Value::Float(IeeeValue::binary32(0x7fc0_0002)),
                    Value::Float(IeeeValue::binary32(0x0000_0000)),
                    Value::Float(IeeeValue::binary32(0x7fc0_0001)),
                    Value::Float(IeeeValue::binary32(0x8000_0000)),
                ],
                vec![0x8000_0000, 0x0000_0000, 0x7fc0_0001, 0x7fc0_0002],
            ),
            (
                vec![
                    Value::Float(IeeeValue::binary64(0x7ff8_0000_0000_0002)),
                    Value::Float(IeeeValue::binary64(0x0000_0000_0000_0000)),
                    Value::Float(IeeeValue::binary64(0x7ff8_0000_0000_0001)),
                    Value::Float(IeeeValue::binary64(0x8000_0000_0000_0000)),
                ],
                vec![
                    0x8000_0000_0000_0000,
                    0x0000_0000_0000_0000,
                    0x7ff8_0000_0000_0001,
                    0x7ff8_0000_0000_0002,
                ],
            ),
        ] {
            let bounds = test_context::bounds();
            let ctx = test_context::root(&bounds);
            let ordered = order_result_candidates(values, Typing::none(), &ctx)
                .expect("the finite IEEE values are comparable");
            let bits: Vec<_> = ordered
                .entries
                .into_iter()
                .map(|entry| match entry.value {
                    Value::Float(value) => value.bits(),
                    other => panic!("expected Float result, got {other:?}"),
                })
                .collect();
            assert_eq!(bits, expected);
        }
    }

    #[trace("FSpec-FR-804-AC-6")]
    #[test]
    fn integer_key_inline_conversion_preserves_signed_and_safe_range_boundaries() {
        use filament_exact::Integer;

        let values = [
            Value::Integer(Integer::from(u64::MAX)),
            Value::Integer(Integer::from(1_i128 << 53)),
            Value::Integer(Integer::from(i128::MIN)),
            Value::Integer(Integer::from(-1_i64)),
            Value::Integer(Integer::from((1_i128 << 53) + 1)),
            Value::Integer(Integer::from(0_i64)),
        ];
        let bounds = test_context::bounds();
        let ctx = test_context::root(&bounds);
        let ordered = order_result_candidates(values, Typing::none(), &ctx)
            .expect("inline and projected integer keys share canonical ordering");
        let expected = [
            i128::MIN,
            -1,
            0,
            1_i128 << 53,
            (1_i128 << 53) + 1,
            i128::from(u64::MAX),
        ];
        for (at, expected) in expected.into_iter().enumerate() {
            let Some(Value::Integer(actual)) = ordered.get(at) else {
                panic!("expected Integer result at index {at}");
            };
            assert_eq!(
                actual,
                &Integer::from(expected),
                "integer order at index {at}"
            );
        }
    }

    #[trace("FSpec-FR-804-AC-9", "FR-255-AC-77")]
    #[test]
    fn small_boolean_results_order_without_shared_storage_admission() {
        let bounds = test_context::bounds();
        let ctx = test_context::root_with_builder(&bounds, 0);
        let ordered = order_result_candidates(
            [
                Value::Boolean(true),
                Value::Boolean(false),
                Value::Boolean(true),
            ],
            Typing::none(),
            &ctx,
        )
        .expect("inline Boolean ordering needs no shared storage lease");
        assert_eq!(ordered.len(), 2);
        assert!(matches!(ordered.get(0), Some(Value::Boolean(false))));
        assert!(matches!(ordered.get(1), Some(Value::Boolean(true))));
    }

    #[trace("FSpec-FR-804-AC-9", "FR-255-AC-77")]
    #[test]
    fn key_scratch_spill_stops_at_the_builder_storage_limit() {
        let bounds = test_context::bounds();
        let ctx = test_context::root_with_builder(&bounds, 0);
        let mut workspace = super::ResultOrderWorkspace::default();
        let mut sink = workspace.begin_key(ctx.builder());
        let inline = [b'x'; super::INLINE_KEY_BYTES];
        filament_canonical::Sink::write_bytes(&mut sink, &inline)
            .expect("the fixed inline prefix is local");
        assert!(matches!(
            filament_canonical::Sink::write_bytes(&mut sink, b"x"),
            Err(filament_canonical::Error::Allocation { .. })
        ));
        let stopped = sink.failure.take().expect("the spill reports its stop");
        assert!(matches!(stopped, ExpansionFailure::Stopped(ref stop)
            if stop.cause == fsl_foundation::stop_record::StopCause::StorageLimit
                && stop.setting == Some("storage.builder_bytes")));
    }

    /// Distinct results past the limit stop the ordering as soon as the
    /// limit is crossed: the source is not read to its end, so no later key
    /// is encoded or retained.
    #[trace("FSpec-FR-804-AC-9")]
    #[test]
    fn ordering_stops_at_the_distinct_result_limit_without_draining_the_source() {
        let mut pulled = 0_u64;
        let source = (0_u64..).map(|n| {
            pulled += 1;
            Value::Integer(filament_exact::Integer::from(n))
        });
        let bounds = test_context::bounds();
        let ctx = test_context::root(&bounds);
        let stopped = order_result_candidates(
            source.take(10 * super::RESULT_ORDER_LIMIT as usize),
            Typing::none(),
            &ctx,
        );
        assert!(stopped.is_err());
        assert_eq!(pulled, super::RESULT_ORDER_LIMIT as u64 + 1);
    }

    /// The limit is on distinct results: duplicates beyond it still order.
    #[trace("FSpec-FR-804-AC-9")]
    #[test]
    fn duplicates_do_not_count_toward_the_distinct_result_limit() {
        let copies = 3 * super::RESULT_ORDER_LIMIT as usize;
        let source = (0..copies).map(|n| Value::Boolean(n % 2 == 0));
        let bounds = test_context::bounds();
        let ctx = test_context::root(&bounds);
        let ordered = order_result_candidates(source, Typing::none(), &ctx)
            .expect("two distinct results fit however often they repeat");
        assert_eq!(ordered.len(), 2);
        assert!(matches!(ordered.get(0), Some(Value::Boolean(false))));
        assert!(matches!(ordered.get(1), Some(Value::Boolean(true))));
    }

    #[trace("FSpec-FR-804-AC-6", "FSpec-FR-804-AC-9")]
    #[test]
    fn duplicate_index_rehash_keeps_each_result_once() {
        use filament_exact::Integer;

        let bounds = test_context::bounds();
        let ctx = test_context::root(&bounds);
        let source = (0_i64..12)
            .chain(0_i64..12)
            .map(|value| Value::Integer(Integer::from(value)));
        let ordered = order_result_candidates(source, Typing::none(), &ctx)
            .expect("the values remain comparable across duplicate-index growth");

        assert_eq!(ordered.len(), 12);
        assert!(ordered
            .entries
            .iter()
            .map(|entry| &entry.value)
            .zip(0_i64..12)
            .all(|(value, expected)| matches!(value, Value::Integer(value) if value == &Integer::from(expected))));
    }
}

#[cfg(test)]
mod charged_build_tests {
    use super::super::walk::CandidateCount;
    use super::charged_build;
    use super::test_context;
    use ix_trace_rs::trace;

    /// An argument vector over the `max_candidates` bound is never built.
    #[trace("FR-226-AC-13")]
    #[test]
    fn a_vector_over_the_candidate_bound_is_not_built() {
        let bounds = test_context::bounds();
        let mut ctx = test_context::root(&bounds);
        let mut budget = CandidateCount::new(2);
        let mut built = 0_u32;
        for _ in 0..2 {
            charged_build(
                || budget.charge(&mut ctx),
                || {
                    built += 1;
                    Ok(())
                },
            )
            .expect("within the bound");
        }
        let refused = charged_build(
            || budget.charge(&mut ctx),
            || {
                built += 1;
                Ok(())
            },
        );
        assert!(refused.is_err());
        assert_eq!(built, 2);
        assert_eq!(budget.used(), 2);
    }

    /// `precondition_cases` over a two-vector parameter domain under a bound
    /// of one builds one vector and refuses the second before building it.
    #[trace("FR-226-AC-13")]
    #[test]
    fn precondition_cases_refuse_the_vector_over_the_bound_unbuilt() {
        use super::super::ModelSystem;
        use super::VECTORS_BUILT;
        use crate::simulation::expansion::ExpansionLimit;
        use crate::simulation::model::contract::ContractClauseKind;
        use crate::simulation::sampled::world::{gate, initial, World};

        let world = World::new(&gate("true", "self.up = x", ""));
        let system: ModelSystem<'_> = world.system_within(1);
        let state = initial(&system);
        let clause = system
            .contract_clauses()
            .into_iter()
            .find(|clause| clause.kind == ContractClauseKind::Precondition)
            .expect("the gate declares a precondition");

        VECTORS_BUILT.with(|built| built.set(0));
        let stopped = crate::simulation::test_route::with_ctx(|ctx| {
            system.precondition_cases(&state, clause.identity, ctx)
        });
        assert_eq!(
            stopped
                .err()
                .and_then(|stop| stop.stop_record().cloned())
                .map(|stop| stop.setting),
            Some(Some("expansion.max_candidates"))
        );
        assert_eq!(
            VECTORS_BUILT.with(std::cell::Cell::get),
            1,
            "the second vector is refused before it is built"
        );
    }
}

/// The complete constant set proved by an operation's checked `ensures`,
/// when a top-level conjunct restricts `result` to one or more typed
/// literals. A returned empty vector proves that no declared result value
/// can satisfy the finite fragment.
#[implements("FSpec-FR-804-AC-7", "FSpec-FR-806-AC-9")]
pub(super) fn finite_result_constants<'a>(
    clauses: impl IntoIterator<Item = &'a CheckedOperationClause>,
    result_type: &ValueType,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<CandidateValues>, Stop> {
    for clause in clauses {
        if clause.kind() != OperationClauseKind::Ensures || !clause.has_result() {
            continue;
        }
        let Some(result_slot) = clause
            .parameters()
            .iter()
            .position(|(name, _)| name == "result")
        else {
            return Ok(None);
        };
        let Some(body) = StatePredicate::body(clause) else {
            return Ok(None);
        };
        if let Some(values) =
            finite_result_conjunct(body, result_slot, result_type, bounds, storage)?
        {
            return Ok(Some(values));
        }
    }
    Ok(None)
}

/// The authored predicate locus of the first checked `ensures` that reads
/// `result`, when one exists.
pub(super) fn result_contract_locus<'a>(
    clauses: impl IntoIterator<Item = &'a CheckedOperationClause>,
) -> Option<filament_semantic_value::location::ExpressionLocation> {
    for clause in clauses {
        if clause.kind() != OperationClauseKind::Ensures || !clause.has_result() {
            continue;
        }
        let result_slot = clause
            .parameters()
            .iter()
            .position(|(name, _)| name == "result")?;
        let root = StatePredicate::body(clause)?;
        let mut pending = vec![root];
        while let Some(node) = pending.pop() {
            if matches!(node.kind(), NodeKind::Local(slot) if *slot == result_slot) {
                return Some(root.location().clone());
            }
            pending.extend(node.children());
        }
    }
    None
}

/// The finite constant set proved by an operation-bound source postcondition.
pub(super) fn finite_state_result_constants<'a>(
    clauses: impl IntoIterator<Item = &'a CheckedStateClause>,
    result_type: &ValueType,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<CandidateValues>, Stop> {
    for clause in clauses {
        if clause.kind() != filament_semantic_value::temporal::StateClauseKind::Postcondition
            || clause.operation().is_none()
            || !clause.binds_result()
        {
            continue;
        }
        let Some(result_slot) = clause
            .parameters()
            .iter()
            .position(|(name, _)| name == "result")
        else {
            return Ok(None);
        };
        if let Some(values) = finite_result_conjunct(
            clause.body().root(),
            result_slot,
            result_type,
            bounds,
            storage,
        )? {
            return Ok(Some(values));
        }
    }
    Ok(None)
}

/// The authored locus of an operation-bound source postcondition that reads
/// `result`, when one exists.
pub(super) fn state_result_contract_locus<'a>(
    clauses: impl IntoIterator<Item = &'a CheckedStateClause>,
) -> Option<filament_semantic_value::location::ExpressionLocation> {
    for clause in clauses {
        if clause.kind() != filament_semantic_value::temporal::StateClauseKind::Postcondition
            || clause.operation().is_none()
            || !clause.binds_result()
        {
            continue;
        }
        let result_slot = clause
            .parameters()
            .iter()
            .position(|(name, _)| name == "result")?;
        let root = clause.body().root();
        let mut pending = vec![root];
        while let Some(node) = pending.pop() {
            if matches!(node.kind(), NodeKind::Local(slot) if *slot == result_slot) {
                return Some(root.location().clone());
            }
            pending.extend(node.children());
        }
    }
    None
}

/// An admitted state predicate proves completeness only when an original
/// conjunct restricts the result slot to a nonempty authored set.
#[implements("FSpec-FR-804-AC-7", "FSpec-FR-806-AC-9", "FR-1012-AC-18")]
pub(super) fn finite_result_conjunct<'a, N: crate::value::plan_nodes::PlanNode<'a>>(
    root: N,
    result_slot: usize,
    result_type: &ValueType,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<CandidateValues>, Stop> {
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        bounds.poll()?;
        if let NodeKind::Connective(Connective::And, _, left, right) = node.kind() {
            pending.push(node.at(*right));
            pending.push(node.at(*left));
            continue;
        }
        if let Some(values) = result_constant_disjunction(node, result_slot, bounds, storage)? {
            let mut admitted = CandidateBuffer::new();
            let CandidateValues {
                inline,
                values,
                _lease: source_lease,
                ..
            } = values;
            for value in inline.into_iter().flatten().chain(values) {
                if result_type.admits(&value, bounds)? {
                    admitted.push(storage, value)?;
                }
            }
            drop(source_lease);
            return Ok(Some(admitted.finish()));
        }
    }
    Ok(None)
}

/// A finite disjunction whose every leaf equates the result slot with a
/// typed literal. Non-literal expressions do not establish completeness.
fn result_constant_disjunction<'a, N: crate::value::plan_nodes::PlanNode<'a>>(
    node: N,
    result_slot: usize,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<CandidateValues>, Stop> {
    let mut pending = vec![node];
    let mut values = CandidateBuffer::new();
    while let Some(node) = pending.pop() {
        bounds.poll()?;
        let constant = match node.kind() {
            NodeKind::Connective(Connective::Or, _, left, right) => {
                pending.push(node.at(*right));
                pending.push(node.at(*left));
                continue;
            }
            NodeKind::Equality(EqualityOperator::Equal, _, left, right)
            | NodeKind::IeeeBitIdentical(left, right) => {
                if result_local(node.at(*left), result_slot) {
                    node.at(*right)
                } else if result_local(node.at(*right), result_slot) {
                    node.at(*left)
                } else {
                    return Ok(None);
                }
            }
            _ => return Ok(None),
        };
        let Some(value) = typed_literal(constant, bounds)? else {
            return Ok(None);
        };
        values.push(storage, value)?;
    }
    Ok((!values.values.is_empty()).then_some(values.finish()))
}

/// The stop a refused native allocation of `count` values of `T` reports.
fn allocation<T>(count: usize) -> Stop {
    Stop::Physical(filament_exact::PhysicalStop::Allocation {
        requested_bytes: count.saturating_mul(std::mem::size_of::<T>()),
    })
}

fn result_local<'a, N: crate::value::plan_nodes::PlanNode<'a>>(
    node: N,
    result_slot: usize,
) -> bool {
    match node.kind() {
        NodeKind::Local(slot) => *slot == result_slot,
        NodeKind::Coerce(inner, _) => result_local(node.at(*inner), result_slot),
        _ => false,
    }
}

fn typed_literal<'a, N: crate::value::plan_nodes::PlanNode<'a>>(
    node: N,
    bounds: &Bounds,
) -> Result<Option<Value>, Stop> {
    let mut node = node;
    loop {
        match node.kind() {
            NodeKind::Literal(value) => {
                let literal = N::literal(value);
                if !node.value_type().admits(literal, bounds)? {
                    return Ok(None);
                }
                return literal.checked_copy(bounds).map(Some);
            }
            NodeKind::Coerce(inner, _) => node = node.at(*inner),
            _ => return Ok(None),
        }
    }
}

#[implements("FR-120-AC-29")]
fn is_scalar_observation_field(value_type: &ValueType) -> bool {
    matches!(
        value_type,
        ValueType::Boolean
            | ValueType::Integer
            | ValueType::Int(_)
            | ValueType::Rational(_)
            | ValueType::Decimal(_)
            | ValueType::Float(_)
            | ValueType::Quantity(_)
            | ValueType::CarriedQuantity(_)
            | ValueType::BoundedQuantity(_)
            | ValueType::Text(_)
            | ValueType::String
            | ValueType::Uuid
            | ValueType::Timestamp
            | ValueType::Enum(_)
    )
}

mod key_findings;

/// The identity limit every canonical text of a step is written under.
pub(super) fn text_limits() -> CanonicalLimits {
    CanonicalLimits::new(text_limit_bytes())
}

pub(super) fn text_limit_bytes() -> u64 {
    identity_limits().input_bytes
}

/// `value`'s canonical text.
pub(super) fn text_of(value: &Value, typing: Typing<'_>) -> Result<String, ExpansionFailure> {
    value_enc(value, typing)
        .canonical_text(text_limits())
        .map_err(|_| stop(BROKEN))
}

/// The transition identity of `application` applied to `args` at `row`
/// (FR-181): the operation, the receiver apart from the arguments, and one
/// canonical text per declared parameter.
fn transition_of(
    row: &Row,
    application: &Application,
    args: &[(String, Value)],
    typing: Typing<'_>,
) -> Result<ModelTransition, ExpansionFailure> {
    let receiver = encode::reference_enc(&row.reference)
        .canonical_text(text_limits())
        .map_err(|_| stop(BROKEN))?;
    let arguments = args
        .iter()
        .map(|(_, value)| text_of(value, typing))
        .collect::<Result<Vec<_>, _>>()?;
    ModelTransition::new(
        application.text.clone(),
        Some(receiver),
        arguments,
        text_limits(),
    )
    .map_err(|_| stop(BROKEN))
}

/// The parameter domains of `application` over the objects of `walk`'s
/// state, one per declared parameter: a random parameter's support, else
/// its type's domain.
#[implements("FR-226-AC-9", "FR-226-AC-13")]
fn argument_domains(
    walk: &Walk<'_, '_, '_>,
    application: &Application,
) -> Result<Vec<Domain>, ExpansionFailure> {
    let system = walk.system;
    let (mut references, populations) = if walk.diagnostic_origin_constructor.is_some() {
        let (references, populations) = walk.diagnostic_reference_choices()?;
        (references, Some(populations))
    } else {
        (walk.references(), None)
    };
    if walk.candidate_visitor.is_some() {
        // Planning uses the complete typed reference identity order, which
        // may differ from population row order or canonical JSON text order.
        for at in 1..references.len() {
            let mut next = at;
            while next > 0 {
                walk.ctx()
                    .bounds()
                    .poll()
                    .map_err(ExpansionFailure::from_stop)?;
                if references[next - 1] <= references[next] {
                    break;
                }
                references.swap(next - 1, next);
                next -= 1;
            }
        }
        references.dedup();
    }
    application
        .declaration
        .parameters()
        .iter()
        .enumerate()
        .map(|(position, (_, value_type))| {
            match system.probabilistic.support(
                application.declaring.clone(),
                &application.name,
                position,
            ) {
                Some(support) => match &populations {
                    Some(_) => walk.diagnostic_support_domain(support).map(Some),
                    None => support
                        .values(&walk.ctx())
                        .map(|values| Some(Domain::Listed(values)))
                        .map_err(ExpansionFailure::from_stop),
                },
                None => match &populations {
                    Some(populations) => {
                        walk.attributed_value_domain(value_type, &references, populations)
                    }
                    None => walk.value_domain(value_type, &references),
                },
            }
        })
        .collect::<Result<Option<Vec<_>>, ExpansionFailure>>()?
        .ok_or_else(|| stop(BROKEN))
}

/// Count one argument vector against `budget`, then build it. Every argument
/// vector counts, enabled or not: a false or undecided precondition would
/// otherwise let one expansion run unbounded. The count comes first, so a
/// vector over the `max_candidates` bound is never built, funded or allocated.
///
/// # Errors
///
/// The candidate-bound stop of [`CandidateCount::charge`], or what `build`
/// returns.
fn charged_build<T>(
    charge: impl FnOnce() -> Result<(), ExpansionFailure>,
    build: impl FnOnce() -> Result<T, ExpansionFailure>,
) -> Result<T, ExpansionFailure> {
    charge()?;
    build()
}

/// The radices of `domains`, counted under the walk's bounds.
fn domain_radices(
    walk: &Walk<'_, '_, '_>,
    domains: &[Domain],
) -> Result<Vec<u128>, ExpansionFailure> {
    let mut radices = Vec::new();
    radices
        .try_reserve_exact(domains.len())
        .map_err(|_| room_stop::<u128>(domains.len()))?;
    for domain in domains {
        let radix = domain.len(&walk.ctx()).map_err(construction_stop)?;
        radices.push(radix);
    }
    Ok(radices)
}

#[cfg(test)]
thread_local! {
    /// How many argument vectors [`arguments_of`] has built on this thread.
    static VECTORS_BUILT: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

/// `value` copied under the walk's bounds and builder storage.
fn copied(walk: &Walk<'_, '_, '_>, value: &Value) -> Result<Value, ExpansionFailure> {
    let ctx = walk.ctx();
    value
        .checked_copy(ctx.bounds())
        .map_err(ExpansionFailure::from_stop)
}

/// `value` retained in a box whose bytes the walk's builder storage holds.
fn boxed(
    walk: &Walk<'_, '_, '_>,
    value: Value,
) -> Result<filament_exact::StorageBox<Value>, ExpansionFailure> {
    let ctx = walk.ctx();
    filament_exact::StorageBox::admitted(value, ctx.bounds(), ctx.builder())
        .map_err(ExpansionFailure::from_stop)
}

/// The values of `args` in order, copied under the walk's bounds.
fn argument_values(
    walk: &Walk<'_, '_, '_>,
    args: &[(String, Value)],
) -> Result<Vec<Value>, ExpansionFailure> {
    let mut values = Vec::new();
    values
        .try_reserve_exact(args.len())
        .map_err(|_| room_stop::<Value>(args.len()))?;
    for (_, value) in args {
        values.push(copied(walk, value)?);
    }
    Ok(values)
}

/// `args` by name in order, each value copied under the walk's bounds.
fn copied_arguments(
    walk: &Walk<'_, '_, '_>,
    args: &[(String, Value)],
) -> Result<Vec<(String, Value)>, ExpansionFailure> {
    let mut copies = Vec::new();
    copies
        .try_reserve_exact(args.len())
        .map_err(|_| room_stop::<(String, Value)>(args.len()))?;
    for (name, value) in args {
        copies.push((name.clone(), copied(walk, value)?));
    }
    Ok(copies)
}

/// The expansion stop of a refused allocation of `count` values of `T`.
fn room_stop<T>(count: usize) -> ExpansionFailure {
    ExpansionFailure::allocation(count.saturating_mul(std::mem::size_of::<T>()))
}

/// The argument vector `digits` selects from `domains`, by parameter name.
fn arguments_of(
    walk: &Walk<'_, '_, '_>,
    application: &Application,
    domains: &[Domain],
    digits: &[u128],
) -> Result<Vec<(String, Value)>, ExpansionFailure> {
    #[cfg(test)]
    VECTORS_BUILT.with(|built| built.set(built.get() + 1));
    let parameters = application.declaration.parameters();
    let mut arguments = Vec::new();
    arguments
        .try_reserve_exact(parameters.len())
        .map_err(|_| room_stop::<(String, Value)>(parameters.len()))?;
    for (((name, _), domain), index) in parameters.iter().zip(domains).zip(digits) {
        let value = domain
            .nth(*index, &walk.ctx())
            .map_err(construction_stop)?
            .ok_or_else(|| stop(BROKEN))?;
        arguments.push((name.clone(), value));
    }
    Ok(arguments)
}

/// Reserve `bytes` from the builder budget; the bytes stay reserved until the
/// lease drops.
fn reserve_builder(
    walk: &Walk<'_, '_, '_>,
    bytes: usize,
) -> Result<filament_exact::StorageLease, ExpansionFailure> {
    let bytes = u64::try_from(bytes).map_err(|_| stop(EXHAUSTED))?;
    walk.ctx()
        .builder()
        .reserve(bytes)
        .map_err(ExpansionFailure::from_stop)
}

#[implements("FR-226-AC-7", "FR-226-AC-9", "FR-226-AC-13")]
fn diagnostic_arguments_of(
    walk: &Walk<'_, '_, '_>,
    application: &Application,
    domains: &[Domain],
    digits: &[u128],
) -> Result<DiagnosticArguments, ExpansionFailure> {
    let count = domains.len();
    let bytes = count
        .checked_mul(std::mem::size_of::<(String, Value)>())
        .and_then(|bytes| {
            count
                .checked_mul(std::mem::size_of::<ReferenceOrigins>())
                .and_then(|origins| bytes.checked_add(origins))
        })
        .ok_or_else(|| stop(EXHAUSTED))?;
    let mut leases = Vec::new();
    leases.push(reserve_builder(walk, bytes)?);
    let mut arguments = Vec::new();
    let mut origins = Vec::new();
    arguments
        .try_reserve_exact(count)
        .map_err(|_| stop(EXHAUSTED))?;
    origins
        .try_reserve_exact(count)
        .map_err(|_| stop(EXHAUSTED))?;
    for (((name, _), domain), index) in application
        .declaration
        .parameters()
        .iter()
        .zip(domains)
        .zip(digits)
    {
        leases.push(reserve_builder(walk, name.len())?);
        let (value, origin) = walk
            .chosen_origins(domain, *index)?
            .ok_or_else(|| stop(BROKEN))?;
        arguments.push((name.clone(), value));
        origins.push(origin);
    }
    Ok((arguments, origins))
}

/// Every transition identity of `application` at `row`, enabled or not
/// (FR-156 "Candidates"): one per argument vector of its parameter domains,
/// each counted against `budget`.
///
/// # Errors
///
/// An [`ExpansionFailure`] when the identities cannot be listed within the
/// candidate bound.
pub(super) fn identities(
    walk: &Walk<'_, '_, '_>,
    row: &Row,
    application: &Application,
    budget: &mut CandidateCount,
    out: &mut Vec<ModelTransition>,
) -> Result<(), ExpansionFailure> {
    let domains = argument_domains(walk, application)?;
    let mut arguments = Odometer::new(domain_radices(walk, &domains)?);
    while let Some(digits) = arguments.next_digits() {
        budget.charge(&mut walk.ctx())?;
        let args = arguments_of(walk, application, &domains, &digits)?;
        out.push(transition_of(
            row,
            application,
            &args,
            walk.system.typing(),
        )?);
    }
    Ok(())
}

/// Apply `application` to `row` for every argument vector of its parameter
/// domains under the `pre` and `post` clauses `clauses` selects: check its
/// effective precondition, and for an enabled application generate its
/// successors. A random parameter ranges over its support in declared order
/// (FR-187, ADR-024 PM-1). This is FR-120's one application rule:
/// `ModelSystem` calls it with every applicable clause, a protocol attempt
/// with the clauses its `contracts` select (ADR-027 TS-3). When `enabled` is
/// given, each argument vector whose precondition holds is recorded there
/// with the successors it generated, none included.
///
/// # Errors
///
/// An [`ExpansionFailure`] when the successor set cannot be known.
pub(super) fn apply(
    walk: &Walk<'_, '_, '_>,
    row: &Row,
    application: &Application,
    clauses: &Selected<'_>,
    budget: &mut CandidateCount,
    mut outputs: Outputs<'_>,
) -> Result<(), ExpansionFailure> {
    let domains = argument_domains(walk, application)?;
    let frames = ArgumentFrames::default();
    let mut arguments = if walk.diagnostic_value_constructor.is_some() {
        walk.diagnostic_odometer(&domains)?
    } else {
        Odometer::new(domain_radices(walk, &domains)?)
    };
    loop {
        let digits = if walk.diagnostic_value_constructor.is_some() {
            walk.diagnostic_next_digits(&mut arguments)?
        } else {
            arguments.next_digits()
        };
        let Some(digits) = digits else {
            break;
        };
        let (args, argument_origins) = charged_build(
            || budget.charge(&mut walk.ctx()),
            || {
                if walk.diagnostic_origin_constructor.is_some() {
                    let (args, origins) =
                        diagnostic_arguments_of(walk, application, &domains, &digits)?;
                    Ok((args, Some(origins)))
                } else {
                    Ok((arguments_of(walk, application, &domains, &digits)?, None))
                }
            },
        )?;
        apply_argument(
            walk,
            ApplicationContext {
                row,
                application,
                clauses,
                argument_origins: argument_origins.as_deref(),
            },
            args,
            &frames,
            budget,
            Outputs {
                contract: &mut *outputs.contract,
                successors: &mut *outputs.successors,
                enabled: outputs.enabled.as_deref_mut(),
                enabled_transitions: outputs.enabled_transitions.as_deref_mut(),
                recommendations: outputs.recommendations.as_deref_mut(),
                selected_transitions: outputs.selected_transitions,
                charged: outputs.charged.as_deref_mut(),
            },
        )?;
    }
    Ok(())
}

/// The receiver, operation and selected clauses shared by its argument vectors.
struct ApplicationContext<'a, 'c> {
    row: &'a Row,
    application: &'a Application<'a>,
    clauses: &'a Selected<'c>,
    argument_origins: Option<&'a [ReferenceOrigins]>,
}

/// Apply one typed argument vector through the same native relation used by
/// every model caller. Enumeration and source-plan cursors share this path.
#[implements("FR-262-AC-14")]
#[implements("FR-226-AC-7", "FR-226-AC-9", "FR-226-AC-13")]
#[implements("FR-226-AC-13", "FR-226-AC-16")]
#[implements("FR-893-AC-6", "FR-940-AC-85")]
fn apply_argument(
    walk: &Walk<'_, '_, '_>,
    context: ApplicationContext<'_, '_>,
    args: Vec<(String, Value)>,
    frames: &ArgumentFrames,
    budget: &mut CandidateCount,
    outputs: Outputs<'_>,
) -> Result<(), ExpansionFailure> {
    let ApplicationContext {
        row,
        application,
        clauses,
        argument_origins,
    } = context;
    let Outputs {
        contract,
        successors,
        enabled,
        enabled_transitions,
        recommendations,
        selected_transitions,
        charged,
    } = outputs;
    let system = walk.system;
    let preconditions = &clauses.preconditions;
    let postconditions = &clauses.postconditions;
    // Selection and footprint checks consume identity before the guard.
    // A diagnostic walk also checks its bounded encoding at this point.
    // Ordinary disabled applications never need a transition.
    let transition = if walk.diagnostic_recommendation_visitor.is_none()
        && (selected_transitions.is_some()
            || walk.enforcement.is_some()
            || walk.diagnostic_value_constructor.is_some())
    {
        Some(key_findings::transition(walk, row, application, &args)?)
    } else {
        None
    };
    if let Some(selected) = selected_transitions {
        let transition = transition.as_ref().ok_or_else(|| stop(BROKEN))?;
        if !selected.contains(transition) {
            return Ok(());
        }
    }
    let transition_bytes = transition
        .as_ref()
        .filter(|_| walk.diagnostic_value_constructor.is_some())
        .map(|transition| key_findings::bytes(walk, transition))
        .transpose()?;
    let footprint = match walk
        .enforcement
        .filter(|_| recommendations.is_none() && walk.diagnostic_recommendation_visitor.is_none())
    {
        Some(enforcement) => Some(enforcement.footprint_of(
            system,
            application,
            &row.reference,
            &args,
            transition.as_ref().ok_or_else(|| stop(BROKEN))?,
            &walk.ctx(),
        )?),
        None => None,
    };
    let check = match walk.enforcement.zip(footprint.as_ref()) {
        Some((enforcement, footprint)) => Some(ReadCheck::new(
            &system.model,
            enforcement,
            footprint,
            transition.as_ref().ok_or_else(|| stop(BROKEN))?,
        )),
        None => None,
    };
    let self_population = argument_origins
        .map(|_| walk.population_choice(&row.population))
        .transpose()?;
    let value_origins = diagnostic_value_origins(walk, &args, argument_origins, None)?;
    let verdict = if walk.diagnostic_value_constructor.is_some() && check.is_none() {
        super::diagnostic_frames::clause_set::conjunction(walk, preconditions, |info| {
            super::diagnostic_frames::pre_observations(
                walk,
                info,
                row,
                &args,
                self_population.as_ref(),
                clone_value_origins(walk, &value_origins)?,
            )
        })?
    } else {
        conjunction(walk, preconditions, |info| {
            let mut observations = pre_observations(walk, info, row, &args)?;
            if self_population.is_some() {
                observations.self_population = self_population.clone();
                observations.value_origins = clone_value_origins(walk, &value_origins)?;
            }
            Ok(match &check {
                Some(check) => check.attach(observations),
                None => observations,
            })
        })?
    };
    if let Some(check) = &check {
        check.verify()?;
    }
    let verdict = super::contracts::requires(
        walk,
        &clauses.operation_preconditions,
        row,
        &args,
        self_population.as_ref(),
        value_origins,
        verdict,
    )?;
    match verdict {
        Conjunction::True => {}
        Conjunction::DiagnosticUndecided(original) => {
            return Err(walk.stop_diagnostic_clause(original))
        }
        Conjunction::False(_) => return Ok(()),
        Conjunction::Undecided(undecided) => {
            let transition = match transition.as_ref() {
                Some(transition) => Cow::Borrowed(transition),
                None => Cow::Owned(key_findings::transition(walk, row, application, &args)?),
            };
            let transition_bytes = match transition_bytes.as_deref() {
                Some(bytes) => Cow::Borrowed(bytes),
                None => Cow::Owned(key_findings::bytes(walk, transition.as_ref())?),
            };
            for (index, (clause, _evaluation)) in undecided.iter().enumerate() {
                let evaluation =
                    super::SharedClauseOutcome::from_owner(Arc::clone(&undecided), index);
                if walk.candidate_visitor.is_some() {
                    walk.visit(super::NativeCandidateEvent::Undetermined {
                        transition: &transition,
                        clause,
                        outcome: evaluation,
                    })?;
                    continue;
                }
                if walk.diagnostic_value_constructor.is_some() {
                    key_findings::push(
                        walk,
                        contract,
                        transition.as_ref(),
                        transition_bytes.as_ref(),
                        None,
                        clause.clone(),
                        evaluation,
                    )?;
                    continue;
                }
                contract.push(ContractFinding {
                    transition: transition_bytes.to_vec(),
                    candidate: None,
                    clause: clause.clone(),
                    finding: ModelFinding::ContractUndetermined {
                        transition: transition.as_ref().clone(),
                        candidate: None,
                        clause: clause.clone(),
                        evaluation,
                    },
                    case: Some(Box::new(FindingCase {
                        receiver: row.reference.clone(),
                        arguments: argument_values(walk, &args)?,
                        post: None,
                    })),
                });
            }
            return Ok(());
        }
    }

    if let Some(visitor) = walk.diagnostic_recommendation_visitor {
        visitor(super::walk::DiagnosticRecommendation)?;
        return Ok(());
    }

    if let Some(recommendations) = recommendations {
        recommendations.push(super::application::RecommendedApplication {
            operation: application.text.clone(),
            receiver: row.reference.clone(),
            arguments: args.into_iter().map(|(_, value)| value).collect(),
        });
        return Ok(());
    }

    let transition = match transition {
        Some(transition) => transition,
        None => key_findings::transition(walk, row, application, &args)?,
    };
    if let Some(visit) = walk.dispatch_visitor {
        if visit(&row.reference, &args, &transition)?.is_break() {
            return Ok(());
        }
    }
    let application_run = Run {
        walk,
        row,
        application,
        args: &args,
        transition: &transition,
        transition_bytes: transition_bytes
            .map_or_else(OnceCell::new, |bytes| OnceCell::from(Ok(bytes))),
        postconditions,
        operation_postconditions: &clauses.operation_postconditions,
        footprint: footprint.as_ref(),
        references: reference_arguments(&args),
        frames,
        argument_origins,
        self_population,
    };

    // FR-220 access classification needs only whether this transition
    // completes when no attempt constraint reads a completed result. Keep
    // the transition only if at least one candidate post-state succeeds.
    let before = budget.used();
    if let Some(transitions) = enabled_transitions {
        let mut first_successor = Vec::new();
        let completes = application_run.first_candidate(budget, contract, &mut first_successor)?;
        if let Some(charged) = charged {
            charged.push((transition.clone(), budget.used() - before));
        }
        if completes {
            transitions.push(transition);
        }
        return Ok(());
    }

    let first = successors.len();
    application_run.candidates(budget, contract, successors)?;
    if let Some(charged) = charged {
        charged.push((transition.clone(), budget.used() - before));
    }
    if let Some(enabled) = enabled {
        enabled.push(EnabledVector {
            transition,
            receiver: row.reference.clone(),
            declaring: application.declaring.clone(),
            name: application.name.clone(),
            operation: application.text.clone(),
            args,
            successors: first..successors.len(),
        });
    }
    Ok(())
}

/// The map-key order of two results under the walk's bounds; results that
/// do not compare are a broken invariant, a kernel stop stays a stop.
fn map_key_order(
    walk: &Walk<'_, '_, '_>,
    left: &Value,
    right: &Value,
) -> Result<std::cmp::Ordering, ExpansionFailure> {
    let ctx = walk.ctx();
    crate::value::compare_map_keys(left, right, ctx.bounds(), ctx.builder())
        .map_err(ExpansionFailure::from_stop)?
        .ok_or_else(|| stop(BROKEN))
}

/// The canonical key bytes of a native outcome's post-state, encoded under
/// the walk's route. A post-state of this system always encodes, so a
/// refusal is a broken invariant; a kernel stop stays a stop.
fn outcome_key(
    walk: &Walk<'_, '_, '_>,
    state: &super::ModelSimState,
) -> Result<Vec<u8>, ExpansionFailure> {
    let ctx = walk.ctx();
    match walk.system.state_key(
        state,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &ctx,
    ) {
        Ok((bytes, _)) => Ok(bytes),
        Err(key::StateKeyError::Stopped(stopped)) => Err(ExpansionFailure::Stopped(stopped)),
        Err(key::StateKeyError::Encoding(_)) => Err(stop(BROKEN)),
        Err(key::StateKeyError::NotAStop(stop)) => Err(ExpansionFailure::from_stop(stop.0)),
    }
}

/// Declaration -> receiver -> typed argument order, reusing apply_argument.
/// The supported scalar domains are indexed lazily rather than collected.
#[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2")]
pub(super) fn visit_operation(
    walk: &Walk<'_, '_, '_>,
    declaring: &filament_exact::EffectiveId,
    name: &str,
    budget: &mut CandidateCount,
) -> Result<(), super::NativeCandidateError> {
    let mut rows: Vec<_> = walk
        .rows
        .iter()
        .filter_map(|row| {
            let application =
                walk.system
                    .applications
                    .get(row.type_id())?
                    .iter()
                    .find(|application| {
                        &application.declaring == declaring && application.name == name
                    })?;
            Some((row, application))
        })
        .collect();
    for at in 1..rows.len() {
        let mut next = at;
        while next > 0 {
            budget.charge(&mut walk.ctx())?;
            if !rows[next - 1]
                .0
                .reference
                .cmp(&rows[next].0.reference)
                .is_gt()
            {
                break;
            }
            rows.swap(next - 1, next);
            next -= 1;
        }
    }
    for (row, application) in rows {
        // Receiver-scoped frame caches must never be reused by another row.
        let frames = ArgumentFrames::default();
        if application
            .declaration
            .parameters()
            .iter()
            .any(|(_, value_type)| {
                !matches!(
                    value_type,
                    ValueType::Boolean
                        | ValueType::Int(_)
                        | ValueType::Reference(_)
                        | ValueType::Enum(_)
                )
            })
        {
            return Err(stop(BROKEN).into());
        }
        let domains = argument_domains(walk, application)?;
        let mut arguments = Odometer::new(domain_radices(walk, &domains)?);
        while let Some(digits) = arguments.next_digits() {
            // Replay selection still accounts for walking the finite
            // invocation identities that precede its selected one.
            let args = charged_build(
                || budget.charge(&mut walk.ctx()),
                || arguments_of(walk, application, &domains, &digits),
            )?;
            let transition =
                plan_transition(walk.system, application, &row.reference, &args, &walk.ctx())?;
            match walk.visit(super::NativeCandidateEvent::Begin(&transition))? {
                super::NativeCandidateControl::Skip => continue,
                super::NativeCandidateControl::Continue => {}
                super::NativeCandidateControl::Stop => return Err(stop(BROKEN).into()),
            }
            walk.retained_occurrences
                .replace(filament_exact::Integer::one());
            let clauses = walk.model_selected(row, application, |identity| {
                !walk
                    .omitted_preconditions
                    .as_ref()
                    .is_some_and(|omitted| omitted.contains(&identity))
            })?;
            let mut contract = Vec::new();
            let mut successors = Vec::new();
            apply_argument(
                walk,
                ApplicationContext {
                    row,
                    application,
                    clauses: &clauses,
                    argument_origins: None,
                },
                args,
                &frames,
                budget,
                Outputs {
                    contract: &mut contract,
                    successors: &mut successors,
                    enabled: None,
                    enabled_transitions: None,
                    recommendations: None,
                    selected_transitions: None,
                    charged: None,
                },
            )?;
            debug_assert!(contract.is_empty());
            // Sort only this already accounted invocation's outcomes. At
            // most two bounded canonical state keys are temporary at once.
            for at in 1..successors.len() {
                let mut next = at;
                while next > 0 {
                    budget.charge(&mut walk.ctx())?;
                    let left = &successors[next - 1];
                    let right = &successors[next];
                    let result = match (&left.result, &right.result) {
                        (None, None) => std::cmp::Ordering::Equal,
                        (Some(left), Some(right)) => map_key_order(walk, left, right)?,
                        (None, Some(_)) | (Some(_), None) => return Err(stop(BROKEN).into()),
                    };
                    let order = if result.is_eq() {
                        let left_key = outcome_key(walk, &left.state)?;
                        let right_key = outcome_key(walk, &right.state)?;
                        left_key.cmp(&right_key)
                    } else {
                        result
                    };
                    if !order.is_gt() {
                        break;
                    }
                    successors.swap(next - 1, next);
                    next -= 1;
                }
            }
            // The ordinal names a distinct (result, post-state) outcome,
            // not duplicate raw assignments that computed the same value.
            let mut at = 0;
            while at + 1 < successors.len() {
                budget.charge(&mut walk.ctx())?;
                let left = &successors[at];
                let right = &successors[at + 1];
                let same_result = match (&left.result, &right.result) {
                    (None, None) => true,
                    (Some(left), Some(right)) => map_key_order(walk, left, right)?.is_eq(),
                    (None, Some(_)) | (Some(_), None) => return Err(stop(BROKEN).into()),
                };
                let same_state = same_result
                    && outcome_key(walk, &left.state)? == outcome_key(walk, &right.state)?;
                if same_state {
                    budget.charge_many(successors.len() - at - 1, &mut walk.ctx())?;
                    successors.remove(at + 1);
                } else {
                    at += 1;
                }
            }
            if successors.is_empty() {
                walk.visit(super::NativeCandidateEvent::Disabled(&transition))?;
            }
            let multiple = successors.len() > 1;
            for (index, applied) in successors.iter().enumerate() {
                let outcome = multiple
                    .then(|| u64::try_from(index))
                    .transpose()
                    .map_err(|_| stop(BROKEN))?;
                walk.visit(super::NativeCandidateEvent::Completed {
                    transition: &applied.transition,
                    receiver: &applied.receiver,
                    arguments: &applied.arguments,
                    state: &applied.state,
                    outcome,
                })?;
            }
        }
    }
    Ok(())
}

/// ADR-027 PD-4: the transition identity of the first argument vector of
/// `application` at `row`, in canonical order, with the first of `clauses`'
/// preconditions, in clause order, that is not true there (`None` when
/// every one is true). `None` for an application with no argument vector.
///
/// # Errors
///
/// An [`ExpansionFailure`] when a precondition's evaluation stops.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn first_precondition(
    walk: &Walk<'_, '_, '_>,
    row: &Row,
    application: &Application,
    clauses: &Selected<'_>,
) -> Result<Option<(ModelTransition, Option<String>)>, ExpansionFailure> {
    let domains = argument_domains(walk, application)?;
    let mut arguments = Odometer::new(domain_radices(walk, &domains)?);
    let Some(digits) = arguments.next_digits() else {
        return Ok(None);
    };
    let args = arguments_of(walk, application, &domains, &digits)?;
    let transition = transition_of(row, application, &args, walk.system.typing())?;
    for clause in &clauses.preconditions {
        let verdict = conjunction(walk, &[*clause], |info| {
            pre_observations(walk, info, row, &args)
        })?;
        let verdict = match verdict {
            Conjunction::DiagnosticUndecided(original) => {
                return Err(walk.stop_diagnostic_clause(original))
            }
            other => other,
        };
        if !matches!(verdict, Conjunction::True) {
            return Ok(Some((transition, Some(clause.name.clone()))));
        }
    }
    Ok(Some((transition, None)))
}

/// One argument vector of an application and how its one precondition
/// read there (FSpec FR-485 "Clause"): `None` when it decided a Boolean,
/// else the outcome that decided none.
pub(super) struct PreconditionCase {
    /// The FR-120 transition identity.
    pub(super) transition: ModelTransition,
    /// The arguments, in parameter order.
    pub(super) arguments: Vec<Value>,
    /// Whether the precondition decided true.
    pub(super) satisfied: bool,
    /// The evaluation that decided no Boolean, if any.
    pub(super) undecided: Option<super::SharedClauseOutcome>,
}

/// FSpec FR-485 "Clause": the precondition `clause` of `application` at
/// `row` evaluated alone at every argument vector, each counted against
/// `budget`, with no candidate post-state built.
///
/// # Errors
///
/// An [`ExpansionFailure`] when the budget runs out or an evaluation stops.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn precondition_cases(
    walk: &Walk<'_, '_, '_>,
    row: &Row,
    application: &Application,
    clause: &ClauseInfo,
    budget: &mut CandidateCount,
) -> Result<Vec<PreconditionCase>, ExpansionFailure> {
    let domains = argument_domains(walk, application)?;
    let mut arguments = Odometer::new(domain_radices(walk, &domains)?);
    let mut cases = Vec::new();
    while let Some(digits) = arguments.next_digits() {
        let args = charged_build(
            || budget.charge(&mut walk.ctx()),
            || arguments_of(walk, application, &domains, &digits),
        )?;
        cases.push(precondition_case(walk, row, application, clause, args)?);
    }
    Ok(cases)
}

/// [`precondition_cases`] at the one recorded argument vector `values` alone
/// (FSpec FR-485 "Replay"): none when `values` is not a vector of the
/// parameter domains.
///
/// # Errors
///
/// An [`ExpansionFailure`] when an evaluation stops.
#[implements("FSpec-FR-485-AC-18")]
pub(super) fn precondition_case_bound(
    walk: &Walk<'_, '_, '_>,
    row: &Row,
    application: &Application,
    clause: &ClauseInfo,
    values: &[Value],
    budget: &mut CandidateCount,
) -> Result<Vec<PreconditionCase>, ExpansionFailure> {
    let Some(args) = bound_arguments(walk, application, values)? else {
        return Ok(Vec::new());
    };
    budget.charge(&mut walk.ctx())?;
    Ok(vec![precondition_case(
        walk,
        row,
        application,
        clause,
        args,
    )?])
}

/// The precondition `clause` of `application` at `row` and the argument
/// vector `args`, which the caller has already counted.
fn precondition_case(
    walk: &Walk<'_, '_, '_>,
    row: &Row,
    application: &Application,
    clause: &ClauseInfo,
    args: Vec<(String, Value)>,
) -> Result<PreconditionCase, ExpansionFailure> {
    let transition = transition_of(row, application, &args, walk.system.typing())?;
    let verdict = conjunction(walk, &[clause], |info| {
        pre_observations(walk, info, row, &args)
    })?;
    let (satisfied, undecided) = match verdict {
        Conjunction::DiagnosticUndecided(original) => {
            return Err(walk.stop_diagnostic_clause(original))
        }
        Conjunction::True => (true, None),
        Conjunction::False(_) => (false, None),
        Conjunction::Undecided(undecided) => {
            let outcome = (!undecided.is_empty())
                .then(|| super::SharedClauseOutcome::from_owner(Arc::clone(&undecided), 0));
            (false, outcome)
        }
    };
    Ok(PreconditionCase {
        transition,
        arguments: args.into_iter().map(|(_, value)| value).collect(),
        satisfied,
        undecided,
    })
}

/// FSpec FR-485 "Replay": the recorded argument vector `values` of
/// `application`, beside its parameter names, when it has one value per
/// parameter and each lies in its parameter's domain (premise 2); `None`
/// otherwise.
///
/// # Errors
///
/// An [`ExpansionFailure`] when a parameter domain cannot be built.
fn bound_arguments(
    walk: &Walk<'_, '_, '_>,
    application: &Application,
    values: &[Value],
) -> Result<Option<Vec<(String, Value)>>, ExpansionFailure> {
    let parameters = application.declaration.parameters();
    if parameters.len() != values.len() {
        return Ok(None);
    }
    let domains = argument_domains(walk, application)?;
    let mut arguments = Vec::new();
    arguments
        .try_reserve_exact(parameters.len())
        .map_err(|_| room_stop::<(String, Value)>(parameters.len()))?;
    for (((name, _), domain), value) in parameters.iter().zip(&domains).zip(values) {
        let held = domain
            .index_of(value, &walk.ctx())
            .map_err(construction_stop)?;
        if held.is_none() {
            return Ok(None);
        }
        arguments.push((name.clone(), copied(walk, value)?));
    }
    Ok(Some(arguments))
}

/// [`apply`] at the one recorded argument vector `values` alone (FSpec
/// FR-485 "Replay"): the recorded application, and every outcome of it; no
/// outcome when `values` is not a vector of the parameter domains.
///
/// # Errors
///
/// An [`ExpansionFailure`] when the candidate bound runs out or an evaluation
/// stops.
#[implements("FSpec-FR-485-AC-18")]
pub(super) fn apply_bound(
    walk: &Walk<'_, '_, '_>,
    row: &Row,
    application: &Application,
    clauses: &Selected<'_>,
    values: &[Value],
    budget: &mut CandidateCount,
    outputs: Outputs<'_>,
) -> Result<(), ExpansionFailure> {
    let Some(args) = bound_arguments(walk, application, values)? else {
        return Ok(());
    };
    // The recorded vector is already in hand; it counts like any other.
    budget.charge(&mut walk.ctx())?;
    apply_argument(
        walk,
        ApplicationContext {
            row,
            application,
            clauses,
            argument_origins: None,
        },
        args,
        &ArgumentFrames::default(),
        budget,
        outputs,
    )
}

/// Apply an already restored, typed operation tuple directly. Unlike
/// [`apply_bound`], this path checks each value against its native domain
/// without enumerating that domain. Replay payloads carry the exact values,
/// so constructing candidate vectors adds no information here.
pub(super) fn apply_exact(
    walk: &Walk<'_, '_, '_>,
    row: &Row,
    application: &Application,
    clauses: &Selected<'_>,
    values: &[Value],
    budget: &mut CandidateCount,
    outputs: Outputs<'_>,
) -> Result<(), ExpansionFailure> {
    let parameters = application.declaration.parameters();
    if parameters.len() != values.len() {
        return Ok(());
    }
    let mut arguments = Vec::new();
    arguments
        .try_reserve_exact(parameters.len())
        .map_err(|_| room_stop::<(String, Value)>(parameters.len()))?;
    let mut references = Vec::new();
    references
        .try_reserve_exact(walk.rows.len())
        .map_err(|_| room_stop::<ObjectReference>(walk.rows.len()))?;
    references.extend(walk.rows.iter().map(|row| row.reference.clone()));
    for (position, ((name, value_type), value)) in parameters.iter().zip(values).enumerate() {
        let admitted = if let Some(support) = walk.system.probabilistic.support(
            application.declaring.clone(),
            &application.name,
            position,
        ) {
            support
                .items
                .iter()
                .any(|item| super::probabilistic::same_value(item.value, value))
        } else if let Some(domain) = walk.value_domain(value_type, &references)? {
            domain
                .index_of(value, &walk.ctx())
                .map_err(construction_stop)?
                .is_some()
        } else {
            if !matches!(value_type, ValueType::Integer) {
                false
            } else {
                let ctx = walk.ctx();
                value_type
                    .admits(value, ctx.bounds())
                    .map_err(ExpansionFailure::from_stop)?
            }
        };
        if !admitted {
            return Ok(());
        }
        arguments.push((name.clone(), copied(walk, value)?));
    }
    budget.charge(&mut walk.ctx())?;
    apply_argument(
        walk,
        ApplicationContext {
            row,
            application,
            clauses,
            argument_origins: None,
        },
        arguments,
        &ArgumentFrames::default(),
        budget,
        outputs,
    )
}

/// Where [`apply`] records what one application found: its contract
/// findings, its successors and, when given, its enabled argument vectors.
pub(super) struct Outputs<'o> {
    /// Preconditions-only calls; when present, no post-state is computed.
    pub(super) recommendations: Option<&'o mut Vec<super::application::RecommendedApplication>>,
    /// The contract findings.
    pub(super) contract: &'o mut Vec<ContractFinding>,
    /// The successors.
    pub(super) successors: &'o mut Vec<Applied>,
    /// Each enabled argument vector, when the caller records them.
    pub(super) enabled: Option<&'o mut Vec<EnabledVector>>,
    /// Enabled transition identities when the caller needs access
    /// classification without enumerating every candidate post-state.
    pub(super) enabled_transitions: Option<&'o mut Vec<ModelTransition>>,
    /// An exact set of candidate transition identities to check. Candidate
    /// enumeration and its budget charges still cover the full domain.
    pub(super) selected_transitions: Option<&'o std::collections::BTreeSet<ModelTransition>>,
    /// The candidates each enabled argument vector charged beyond its own
    /// count, by transition identity, when the caller records them.
    pub(super) charged: Option<&'o mut Vec<(ModelTransition, u64)>>,
}

/// One argument vector of an application whose effective precondition holds
/// at the expanded state, and the successors it generated (FR-187).
pub(super) struct EnabledVector {
    /// The complete identity, retained even when the vector has no successor.
    pub(super) transition: ModelTransition,
    /// The receiver.
    pub(super) receiver: ObjectReference,
    /// The operation's declaring type.
    pub(super) declaring: filament_exact::EffectiveId,
    /// The operation's name.
    pub(super) name: String,
    /// The operation's declaration identity text.
    pub(super) operation: String,
    /// One value per declared parameter, random ones included.
    pub(super) args: Vec<(String, Value)>,
    /// The positions of its successors in the expansion's successor list.
    pub(super) successors: std::ops::Range<usize>,
}

/// The transition identity of an application of the operation `operation`
/// to `receiver` with `arguments`, which may omit some parameters: a
/// scheduled identity's canonical order key (FR-187).
pub(super) fn identity_bytes(
    operation: &str,
    receiver: &ObjectReference,
    arguments: &[Value],
    typing: Typing<'_>,
) -> Result<Vec<u8>, ExpansionFailure> {
    let receiver = encode::reference_enc(receiver)
        .canonical_text(text_limits())
        .map_err(|_| stop(BROKEN))?;
    let arguments = arguments
        .iter()
        .map(|value| text_of(value, typing))
        .collect::<Result<Vec<_>, _>>()?;
    let transition = ModelTransition::new(
        operation.to_owned(),
        Some(receiver),
        arguments,
        text_limits(),
    )
    .map_err(|_| stop(BROKEN))?;
    filament_canonical::to_vec(&transition, text_limits()).map_err(|_| stop(BROKEN))
}

/// Fund the original parameter-name index and each observation's shallow
/// copy before constructing the metadata consumed by selected clauses.
#[implements("FR-226-AC-9", "FR-226-AC-13")]
fn diagnostic_value_origins(
    walk: &Walk<'_, '_, '_>,
    args: &[(String, Value)],
    origins: Option<&[ReferenceOrigins]>,
    result: Option<&ReferenceOrigins>,
) -> Result<AdmittedValueOrigins, ExpansionFailure> {
    let Some(origins) = origins else {
        return Ok(AdmittedValueOrigins::default());
    };
    if args.len() != origins.len() {
        return Err(stop(BROKEN));
    }
    walk.prepare_native_values(&mut |values| {
        let admitted = values.storage(std::mem::size_of::<AdmittedValueOrigins>());
        values.required(admitted)?;
        let mut parameters = BTreeMap::<String, ReferenceOrigins>::new();
        for ((name, _), original) in args.iter().zip(origins) {
            let copied = values.text(name);
            let copied = values.required(copied)?;
            let entry = values.storage(256);
            values.required(entry)?;
            let origins = super::diagnostic_frames::clone_origins(values, original)?;
            parameters.insert(copied, origins);
        }
        let result = result
            .map(|original| super::diagnostic_frames::clone_origins(values, original))
            .transpose()?
            .unwrap_or_default();
        Ok(AdmittedValueOrigins { parameters, result })
    })
}

fn clone_value_origins(
    walk: &Walk<'_, '_, '_>,
    origins: &AdmittedValueOrigins,
) -> Result<AdmittedValueOrigins, ExpansionFailure> {
    if walk.diagnostic_value_constructor.is_some() {
        super::diagnostic_frames::copied_origins(walk, origins)
    } else {
        Ok(origins.clone())
    }
}

/// The observations of a precondition: the state as `pre`, the receiver as
/// `self` and the arguments by declared name (FR-120 "Frame and observation
/// seam").
#[implements("FR-226-AC-13")]
pub(super) fn pre_observations(
    walk: &Walk<'_, '_, '_>,
    clause: &ClauseInfo,
    row: &Row,
    args: &[(String, Value)],
) -> Result<AdmittedObservations, ExpansionFailure> {
    Ok(AdmittedObservations {
        usage: AdmissionUsage::default(),
        clause: clause.identity.clone(),
        current: None,
        pre: Some(walk.observation.as_ref().clone()),
        post: None,
        self_object: row.reference.clone(),
        self_population: walk
            .observation
            .environment
            .population_node(&PopulationKey::from_declaration(&row.population))
            .cloned(),
        invocation: None,
        self_kind: SelfKind::Object,
        receiver_pre: None,
        receiver_post: None,
        parameters: copied_arguments(walk, args)?,
        value_origins: Default::default(),
        result: None,
        created: Vec::new(),
        deleted: Vec::new(),
    })
}

/// One enabled application and what its candidates need.
struct Run<'w, 's, 'a, 'b> {
    walk: &'w Walk<'s, 'a, 'b>,
    row: &'w Row,
    application: &'w Application<'w>,
    args: &'w [(String, Value)],
    argument_origins: Option<&'w [ReferenceOrigins]>,
    self_population: Option<NodeKey>,
    transition: &'w ModelTransition,
    // All post-state candidates of an invocation have the same transition.
    // Only diagnostic requests and retained undecided findings need its bytes.
    transition_bytes: OnceCell<Result<Vec<u8>, ExpansionFailure>>,
    postconditions: &'w [&'w ClauseInfo],
    operation_postconditions: &'w [crate::value::OperationClause<'w>],
    /// The footprint the clauses are held to, when the expansion enforces
    /// footprints.
    footprint: Option<&'w Footprint>,
    /// The argument vector's reference-valued arguments, by parameter name:
    /// the only arguments the frame decision reads.
    references: References,
    /// Canonical result values for the current post-state object universe.
    /// What the frame decision found for the application's argument
    /// vectors.
    frames: &'w ArgumentFrames,
}

/// The reference-valued arguments of `args`, by parameter name.
pub(super) fn reference_arguments(args: &[(String, Value)]) -> References {
    args.iter()
        .filter_map(|(name, value)| match value {
            Value::Reference(bound) => Some((name.clone(), bound.clone())),
            _ => None,
        })
        .collect()
}

/// What the frame decision found for one application at one state, by the
/// reference-valued arguments of an argument vector (the only arguments it
/// reads), so argument vectors that agree on them share it: the fields the
/// frame lets the application write, and the decision for each population
/// a candidate leaves as the state holds it.
#[derive(Default)]
pub(super) struct ArgumentFrames {
    writable: RefCell<BTreeMap<References, Rc<WritableFields>>>,
    unchanged: RefCell<UnchangedPopulations>,
}

/// An argument vector's reference-valued arguments, by parameter name.
type References = Vec<(String, ObjectReference)>;

/// The decision for each population a candidate leaves as the state holds
/// it, by reference-valued arguments.
type UnchangedPopulations = BTreeMap<(References, DeclarationKey), PopulationDecided>;

/// The frame decision for one population: the keys the candidate creates
/// and deletes there, or the refusal.
type PopulationDecided = Result<(Vec<String>, Vec<String>), FrameRefused>;

/// What one application's candidates share: the keys it may create objects
/// under and the fields it may write.
struct Plan<'p> {
    slots: &'p [Slot],
    writable: &'p WritableFields,
    stop_after_first: bool,
    /// Whether the checked postcondition targets prove that result values do
    /// not affect either set of operation postconditions.
    result_independent: bool,
    /// What the postconditions say about the object fields, when the
    /// application is solved and narrowed rather than enumerated.
    narrowing: Option<&'p Narrowing>,
}

/// FR-120 "Directly solved assignments" and FR-851 "Narrowing": what the
/// postconditions of one application say about each object and field slot.
#[derive(Default)]
pub(super) struct Narrowing(BTreeMap<ObjectReference, BTreeMap<DeclarationKey, FieldTargets>>);

impl Narrowing {
    /// Accumulate a checked clause's targets by effective field. A non-solving
    /// clause sends the application back to ordinary enumeration.
    pub(super) fn add_clause<'a>(
        &mut self,
        found: Result<PostTargets, filament_eval::CallFailure>,
        slot: impl Fn(&PostField) -> Option<(&'a ObjectReference, &'a StateField)>,
        mut equation: impl FnMut(&StateField, Option<&Value>) -> Result<(), ExpansionFailure>,
        poll: impl FnOnce() -> Result<(), ExpansionFailure>,
    ) -> Result<bool, ExpansionFailure> {
        let found = match found {
            Ok(found) => found,
            Err(failure) => {
                if let Some(stopped) = call_failure_stop(failure) {
                    return Err(stopped);
                }
                poll()?;
                return Ok(false);
            }
        };
        if found.names_result {
            return Ok(false);
        }
        for target in found.targets {
            let field = match &target {
                PostTarget::Equation { field, .. }
                | PostTarget::OutsideDomain { field }
                | PostTarget::Bound { field, .. } => field,
            };
            let Some((object, field)) = slot(field) else {
                return Ok(false);
            };
            let accumulated = self
                .0
                .entry(object.clone())
                .or_default()
                .entry(field.key.clone())
                .or_default();
            match target {
                PostTarget::Equation { value, .. } => {
                    equation(field, value.as_ref())?;
                    accumulated.equations.push(value);
                }
                PostTarget::OutsideDomain { .. } => accumulated.outside_domain = true,
                PostTarget::Bound {
                    operator, value, ..
                } => accumulated.bounds.push((operator, value)),
            }
        }
        Ok(true)
    }

    pub(super) fn targets(
        &self,
        object: &ObjectReference,
        field: &StateField,
    ) -> Option<&FieldTargets> {
        self.0.get(object)?.get(&field.key)
    }
}

pub(super) fn resolve_target_field<'a>(
    system: &'a ModelSystem<'_>,
    reference: &ObjectReference,
    target: &PostField,
) -> Option<&'a StateField> {
    let attribute = system
        .types
        .attributes(reference.object_type().clone())?
        .into_iter()
        .find(|attribute| attribute.stands_for(&target.declaration))?;
    let field = system
        .fields
        .get(system.type_key_of(reference)?)?
        .iter()
        .find(|field| field.name == attribute.field().name())?;
    if target.argument.is_some() {
        if field.optional {
            return None;
        }
        let mut value_type = &*field.value_type;
        while let ValueType::Option(option) = value_type {
            value_type = option.payload();
        }
        match value_type {
            ValueType::Boolean | ValueType::Enum(_) | ValueType::Int(_) => {}
            ValueType::Reference(owner)
                if !fsl_semantics::model::clock_reference::is_clock_type(owner) => {}
            _ => return None,
        }
    }
    Some(field)
}

pub(super) fn can_narrow(effect: &OperationEffect) -> bool {
    effect.creates.is_empty()
        && effect.deletes.is_empty()
        && !effect.deletes_receiver
        && effect.deletes_arguments.is_empty()
}

/// The equation and bound conjuncts on one field, each with its `e`'s
/// value (`None` when it was not `Completed`).
#[derive(Default)]
pub(super) struct FieldTargets {
    /// Each equation's value.
    equations: Vec<Option<Value>>,
    /// Each bound, the field as its left operand.
    bounds: Vec<(OrderingOperator, Option<Value>)>,
    /// An equation whose `e` is a decimal outside the field's own decimal type:
    /// no candidate equals it (read only for a decimal field).
    outside_domain: bool,
}

/// Which positions of a field's domain a candidate takes, in ascending
/// order.
pub(super) enum Allowed {
    /// Every position: the field is enumerated.
    All,
    /// The `len` positions from `start`: an integer field inside its bounds.
    Range { start: u128, len: u128 },
    /// These positions: a solved field.
    Listed(Vec<u128>),
}

impl Allowed {
    pub(super) fn radix(
        &self,
        domain: &Domain,
        optional: bool,
        scope: &NarrowScope<'_, '_, '_, '_>,
    ) -> Result<u128, ExpansionFailure> {
        match self {
            Self::All => Ok(scope
                .domain_len(domain)?
                .saturating_add(u128::from(optional))),
            Self::Range { len, .. } => Ok(*len),
            Self::Listed(positions) => Ok(positions.len() as u128),
        }
    }

    pub(super) fn domain_index(&self, index: u128, optional: bool) -> Option<Option<u128>> {
        match self {
            Self::All if optional => Some(index.checked_sub(1)),
            Self::All => Some(Some(index)),
            Self::Range { start, .. } => Some(Some(start.checked_add(index)?)),
            Self::Listed(positions) => Some(Some(*positions.get(usize::try_from(index).ok()?)?)),
        }
    }

    /// The positions of `domain`, the domain of a required field the frame
    /// writes on an existing object, that `targets` admits; `None` when the
    /// application is enumerated instead: two equations assign the field,
    /// or an `e` the field reads has no value (FR-120 "Value", FR-851
    /// "Narrowing").
    #[implements("FR-226-AC-13")]
    fn of_selected(
        domain: &Domain,
        targets: &FieldTargets,
        scope: &NarrowScope<'_, '_, '_, '_>,
    ) -> Result<Option<Self>, ExpansionFailure> {
        // FR-851: a bound narrows only an integer field with a finite range;
        // on any other field it is a conjunct like any other.
        let integers = match domain {
            Domain::Int { lower, len } => {
                let Ok(len) = u64::try_from(*len) else {
                    return Ok(None);
                };
                Some((lower, len))
            }
            _ => None,
        };
        let mut bounds = Vec::new();
        if integers.is_some() {
            for (operator, value) in &targets.bounds {
                let Some(Value::Integer(bound)) = value else {
                    return Ok(None);
                };
                narrowing_room(scope, &mut bounds, 1)?;
                bounds.push((*operator, bound));
            }
        }
        let admits = |value: &Integer| -> Result<bool, ExpansionFailure> {
            for (operator, bound) in &bounds {
                if !operator.holds(narrowing_integer_order(scope, value, bound)?) {
                    return Ok(false);
                }
            }
            Ok(true)
        };
        match targets.equations.as_slice() {
            [] => {}
            [Some(equal)] => {
                let mut positions = Vec::new();
                match (integers, equal) {
                    (Some((lower, len)), Value::Integer(value)) => {
                        let difference =
                            narrowing_values(scope, |values| values.integer_sub(value, lower))?;
                        if let Some(offset) = narrowing_integer_u64(scope, &difference)? {
                            if offset < len && admits(value)? {
                                narrowing_room(scope, &mut positions, 1)?;
                                positions.push(u128::from(offset));
                            }
                        }
                    }
                    (Some(_), _) => {}
                    (None, Value::Integer(_)) if matches!(domain, Domain::SizeInteger { .. }) => {
                        let index = scope
                            .with(|ctx| domain.index_of(equal, ctx))
                            .map_err(construction_stop)?;
                        if let Some(index) = index {
                            narrowing_room(scope, &mut positions, 1)?;
                            positions.push(index);
                        }
                    }
                    (None, _) => {
                        // An ordinary walk has no diagnostic constructor: its
                        // domain is counted under its own context.
                        let length = scope.domain_len(domain)?;
                        for index in 0..length {
                            let candidate = scope.value_at(domain, index)?;
                            let Some(candidate) = candidate else { continue };
                            let accepted = match (equal, &candidate) {
                                (Value::Float(target), Value::Float(value)) => {
                                    value.width() == target.width()
                                        && (value.bits() == target.bits()
                                            || (value.bits() & float_magnitude_mask(value.width())
                                                == 0
                                                && target.bits()
                                                    & float_magnitude_mask(target.width())
                                                    == 0))
                                }
                                (Value::Float(_), _) => false,
                                _ => scope
                                    .with(|ctx| {
                                        let funded =
                                            encode::Funded::new(ctx, Some(identity_limits()));
                                        encode::values_equal_selected(
                                            &candidate,
                                            equal,
                                            Some(&funded),
                                        )
                                    })
                                    .map_err(narrowing_key_stop)?,
                            };
                            if accepted {
                                narrowing_room(scope, &mut positions, 1)?;
                                positions.push(index);
                            }
                        }
                    }
                }
                return Ok(Some(Self::Listed(positions)));
            }
            _ => return Ok(None),
        }
        let Some((lower, len)) = integers.filter(|_| !bounds.is_empty()) else {
            return Ok(Some(Self::All));
        };
        let mut least = narrowing_integer_copy(scope, lower)?;
        let top = narrowing_integer_add(scope, lower, &Integer::from(len))?;
        let mut most = narrowing_values(scope, |values| values.integer_sub(&top, &Integer::one()))?;
        for (operator, bound) in bounds {
            match operator {
                OrderingOperator::Less | OrderingOperator::LessOrEqual => {
                    let candidate = match operator {
                        OrderingOperator::Less => narrowing_values(scope, |values| {
                            values.integer_sub(bound, &Integer::one())
                        })?,
                        _ => narrowing_integer_copy(scope, bound)?,
                    };
                    narrowing_integer_order(scope, &most, &candidate)?;
                    most = most.min(candidate);
                }
                OrderingOperator::Greater | OrderingOperator::GreaterOrEqual => {
                    let candidate = match operator {
                        OrderingOperator::Greater => {
                            narrowing_integer_add(scope, bound, &Integer::one())?
                        }
                        _ => narrowing_integer_copy(scope, bound)?,
                    };
                    narrowing_integer_order(scope, &least, &candidate)?;
                    least = least.max(candidate);
                }
            }
        }
        if narrowing_integer_order(scope, &least, &most)?.is_gt() {
            return Ok(Some(Self::Listed(Vec::new())));
        }
        let start = narrowing_values(scope, |values| values.integer_sub(&least, lower))?;
        let Some(start) = narrowing_integer_u64(scope, &start)? else {
            return Ok(None);
        };
        let length = narrowing_values(scope, |values| values.integer_sub(&most, &least))?;
        let length = narrowing_integer_add(scope, &length, &Integer::one())?;
        let Some(len) = narrowing_integer_u64(scope, &length)? else {
            return Ok(None);
        };
        Ok(Some(Self::Range {
            start: u128::from(start),
            len: u128::from(len),
        }))
    }
}

/// Run one bounded integer step under the route's limits; the step's refusal
/// is the kernel stop it recorded, and a missing value without one is a broken
/// invariant.
fn narrowing_values<T>(
    scope: &NarrowScope<'_, '_, '_, '_>,
    step: impl FnOnce(&mut super::domain::values::Values<'_>) -> Option<T>,
) -> Result<T, ExpansionFailure> {
    scope.with(|ctx| {
        let mut values = super::domain::values::Values::new(ctx);
        let result = step(&mut values);
        values.required(result).map_err(narrowing_expansion_stop)
    })
}

fn narrowing_expansion_stop(error: super::ModelKeyExpansionError) -> ExpansionFailure {
    super::clock_domain::construction_stop(error)
}

/// The expansion stop of an admission that did not complete: a kernel stop
/// keeps its cause; a refusal of an admitted model's own object is a broken
/// invariant.
pub(super) fn admission_stop(
    failure: fsl_semantics::model::observation::AdmissionFailure,
) -> ExpansionFailure {
    match failure {
        fsl_semantics::model::observation::AdmissionFailure::Stopped(stopped) => {
            ExpansionFailure::from_stop(stopped)
        }
        fsl_semantics::model::observation::AdmissionFailure::Recorded(record) => {
            ExpansionFailure::Stopped(record)
        }
        _ => stop(BROKEN),
    }
}

/// The stop a failed package evaluation carries: its cancellation, the
/// kernel stop of its storage, or its refused allocation. `None` for a
/// refusal or fault, which the caller decides itself.
fn call_failure_stop(failure: filament_eval::CallFailure) -> Option<ExpansionFailure> {
    match failure {
        filament_eval::CallFailure::Cancelled(cause) => Some(ExpansionFailure::from_stop(
            filament_exact::Stop::Cancelled { cause },
        )),
        filament_eval::CallFailure::Storage { stop, .. } => Some(ExpansionFailure::from_stop(stop)),
        filament_eval::CallFailure::Body(body) => match *body {
            filament_eval::BodyFailure::Allocation { requested_bytes } => {
                Some(ExpansionFailure::allocation(requested_bytes))
            }
            _ => None,
        },
        _ => None,
    }
}

/// The expansion stop of an observation preparation that did not complete:
/// a kernel stop keeps its cause, a refused allocation its measured size, and
/// any refusal of the admitted model is a broken invariant.
pub(super) fn preparation_stop(
    error: fsl_semantics::model::observation::ObservationPreparationError,
) -> ExpansionFailure {
    use fsl_semantics::model::clock_reference::identity::IdentityError;
    use fsl_semantics::model::object_environment::ReferenceOriginProjectionError;
    use fsl_semantics::model::observation::{AdmissionFailure, ObservationPreparationError};
    match error {
        ObservationPreparationError::Stopped(stopped) => ExpansionFailure::from_stop(stopped),
        ObservationPreparationError::Native(AdmissionFailure::Stopped(stopped)) => {
            ExpansionFailure::from_stop(stopped)
        }
        ObservationPreparationError::Native(AdmissionFailure::Recorded(record)) => {
            ExpansionFailure::Stopped(record)
        }
        ObservationPreparationError::ClockIdentity(IdentityError::Stopped(stopped)) => {
            ExpansionFailure::from_stop(stopped)
        }
        ObservationPreparationError::Origins(origins) => match origins {
            ReferenceOriginProjectionError::Stopped(stopped) => {
                ExpansionFailure::from_stop(stopped)
            }
            ReferenceOriginProjectionError::Allocation { requested } => {
                ExpansionFailure::allocation(requested)
            }
            _ => stop(BROKEN),
        },
        _ => stop(BROKEN),
    }
}

fn narrowing_key_stop(error: super::ModelKeyError) -> ExpansionFailure {
    match error {
        super::ModelKeyError::Stopped(stopped) => ExpansionFailure::Stopped(stopped),
        super::ModelKeyError::KernelFailure(failure) => ExpansionFailure::from_stop(failure.0),
        _ => stop(BROKEN),
    }
}

fn narrowing_integer_copy(
    scope: &NarrowScope<'_, '_, '_, '_>,
    value: &Integer,
) -> Result<Integer, ExpansionFailure> {
    narrowing_values(scope, |values| values.integer_copy(value))
}

fn narrowing_integer_add(
    scope: &NarrowScope<'_, '_, '_, '_>,
    left: &Integer,
    right: &Integer,
) -> Result<Integer, ExpansionFailure> {
    narrowing_values(scope, |values| values.integer_add(left, right))
}

/// The order of two integers; an ordering allocates nothing, so only
/// cancellation can interrupt it.
fn narrowing_integer_order(
    scope: &NarrowScope<'_, '_, '_, '_>,
    left: &Integer,
    right: &Integer,
) -> Result<std::cmp::Ordering, ExpansionFailure> {
    scope
        .with(|ctx| ctx.bounds().poll())
        .map_err(ExpansionFailure::from_stop)?;
    Ok(left.cmp(right))
}

fn narrowing_integer_u64(
    scope: &NarrowScope<'_, '_, '_, '_>,
    value: &Integer,
) -> Result<Option<u64>, ExpansionFailure> {
    narrowing_values(scope, |values| values.integer_u64(value))
}

/// Grow `values` by `additional` entries, reserving the bytes from the
/// builder budget first.
fn narrowing_room<T>(
    scope: &NarrowScope<'_, '_, '_, '_>,
    values: &mut Vec<T>,
    additional: usize,
) -> Result<(), ExpansionFailure> {
    scope.with(|ctx| {
        let mut admission = super::domain::values::Values::new(ctx);
        let room = admission.room(values, additional);
        admission.required(room).map_err(narrowing_expansion_stop)
    })
}

/// Where narrowing takes its limits from: the walk's own context, borrowed
/// only for the duration of one step so that the walk's domain operations may
/// borrow it between steps.
pub(super) enum NarrowScope<'a, 's, 'w, 'c> {
    Walk(&'a Walk<'s, 'w, 'c>),
    Rows(&'a EvalContext<'c>),
}

impl NarrowScope<'_, '_, '_, '_> {
    fn with<T>(&self, step: impl FnOnce(&EvalContext<'_>) -> T) -> T {
        match self {
            Self::Walk(walk) => step(&walk.ctx()),
            Self::Rows(ctx) => step(ctx),
        }
    }

    fn domain_len(&self, domain: &Domain) -> Result<u128, ExpansionFailure> {
        match self {
            Self::Walk(walk) if walk.diagnostic_value_constructor.is_some() => {
                walk.diagnostic_domain_len(domain)
            }
            _ => self.with(|ctx| domain.len(ctx)).map_err(construction_stop),
        }
    }

    fn value_at(&self, domain: &Domain, index: u128) -> Result<Option<Value>, ExpansionFailure> {
        match self {
            Self::Walk(walk) if walk.diagnostic_value_constructor.is_some() => {
                Ok(walk.chosen_origins(domain, index)?.map(|(value, _)| value))
            }
            _ => self
                .with(|ctx| domain.nth(index, ctx))
                .map_err(construction_stop),
        }
    }
}

/// Use the same solved values and ordered selection for either observation route.
#[implements("FR-120-AC-44")]
pub(super) fn narrow_write(
    domain: Option<Domain>,
    field: &StateField,
    targets: Option<&FieldTargets>,
    created: bool,
    scope: &NarrowScope<'_, '_, '_, '_>,
) -> Result<(Domain, Option<Allowed>), ExpansionFailure> {
    let domain = match domain {
        Some(domain) => domain,
        None => scope
            .with(|ctx| solved_domain(ctx, field, targets))?
            .ok_or_else(|| stop(BROKEN))?,
    };
    let allowed = match targets {
        Some(targets) if !created && !field.optional => {
            Allowed::of_selected(&domain, targets, scope)?
        }
        _ => Some(Allowed::All),
    };
    Ok((domain, allowed))
}

/// A decimal or float field can be solved even when it has no enumerator.
pub(super) fn can_solve_without_domain(field: &StateField) -> bool {
    matches!(
        &*field.value_type,
        ValueType::Decimal(_) | ValueType::Float(_)
    )
}

fn solved_domain(
    ctx: &EvalContext<'_>,
    field: &StateField,
    targets: Option<&FieldTargets>,
) -> Result<Option<Domain>, ExpansionFailure> {
    let Some(targets) = targets else {
        return Ok(None);
    };
    if targets.outside_domain && matches!(&*field.value_type, ValueType::Decimal(_)) {
        return Ok(Some(Domain::Listed(Vec::new())));
    }
    match (&*field.value_type, targets.equations.as_slice()) {
        (ValueType::Decimal(_), [Some(Value::Decimal(target))]) => {
            let (bounds, storage) = (ctx.bounds(), ctx.builder());
            let solved = Value::Decimal(
                target
                    .checked_copy(bounds, storage)
                    .map_err(ExpansionFailure::from_stop)?,
            );
            let mut values = Vec::new();
            if field
                .value_type
                .admits(&solved, bounds)
                .map_err(ExpansionFailure::from_stop)?
            {
                values
                    .try_reserve_exact(1)
                    .map_err(|_| room_stop::<Value>(1))?;
                values.push(solved);
            }
            Ok(Some(Domain::Listed(values)))
        }
        (ValueType::Float(float_type), [Some(Value::Float(target))]) => Ok((target.width()
            == float_type.width())
        .then(|| Domain::Listed(solved_float_values(*target)))),
        _ => Ok(None),
    }
}

/// An unused universe key an operation may create an object under.
struct Slot {
    population: DeclarationKey,
    key: String,
    types: Vec<DeclarationKey>,
}

/// One object of a candidate's object set.
struct FrameMember<'r> {
    population: &'r DeclarationKey,
    key: &'r str,
    type_key: &'r DeclarationKey,
    reference: Cow<'r, ObjectReference>,
    created: bool,
}

/// One field a candidate chooses a value for.
struct Dimension<'f> {
    population: &'f DeclarationKey,
    key: &'f str,
    field: &'f StateField,
    domain: Domain,
    allowed: Allowed,
}

impl Dimension<'_> {
    fn radix(&self, walk: &Walk<'_, '_, '_>) -> Result<u128, ExpansionFailure> {
        match &self.allowed {
            Allowed::All => Ok(self
                .domain
                .len(&walk.ctx())
                .map_err(construction_stop)?
                .saturating_add(u128::from(self.field.optional))),
            Allowed::Range { len, .. } => Ok(*len),
            Allowed::Listed(positions) => Ok(positions.len() as u128),
        }
    }

    fn diagnostic_radix(&self, walk: &Walk<'_, '_, '_>) -> Result<u128, ExpansionFailure> {
        match &self.allowed {
            Allowed::All => Ok(walk
                .diagnostic_domain_len(&self.domain)?
                .saturating_add(u128::from(self.field.optional))),
            Allowed::Range { len, .. } => Ok(*len),
            Allowed::Listed(positions) => Ok(positions.len() as u128),
        }
    }

    /// The value at `index`: `Some(None)` for an absent `?` field.
    #[implements("FR-120-AC-3", "FR-120-AC-11", "FR-226-AC-9")]
    fn domain_index(&self, index: u128) -> Option<Option<u128>> {
        self.allowed.domain_index(index, self.field.optional)
    }

    /// The value at `index` under the walk's bounds: `Some(None)` for an
    /// absent `?` field, `None` past the end.
    fn value(
        &self,
        index: u128,
        walk: &Walk<'_, '_, '_>,
    ) -> Result<Option<Option<Value>>, ExpansionFailure> {
        match self.domain_index(index) {
            None => Ok(None),
            Some(None) => Ok(Some(None)),
            Some(Some(index)) => Ok(self
                .domain
                .nth(index, &walk.ctx())
                .map_err(construction_stop)?
                .map(Some)),
        }
    }
}

struct ChosenFieldOrigins<'f> {
    population: &'f DeclarationKey,
    key: &'f str,
    field: &'f StateField,
    origins: ReferenceOrigins,
}

/// A refusal by the frame decision, with its catalog code.
#[derive(Clone)]
struct FrameRefused(CatalogCode);

/// A candidate's observation. Its state key is encoded only for a finding
/// that names it.
type Evidence = Observation;

/// The (population, object key, field) triples a frame lets an application
/// write.
type WritableFields = BTreeMap<DeclarationKey, BTreeMap<String, BTreeSet<DeclarationKey>>>;

/// What the frame decision found: the created and deleted objects, by
/// population and key.
struct Delta {
    created: Vec<(DeclarationKey, String)>,
    deleted: Vec<(DeclarationKey, String)>,
}

struct CompletionContext<'a> {
    candidate: (ModelState, Vec<WrittenSlots>),
    delta: &'a Delta,
    post_references: &'a [ObjectReference],
    post_populations: Option<&'a [NodeKey]>,
    field_origins: Option<Vec<ChosenFieldOrigins<'a>>>,
    budget: &'a mut CandidateCount,
    contract: &'a mut Vec<ContractFinding>,
    successors: &'a mut Vec<Applied>,
    result_independent: bool,
}

impl Run<'_, '_, '_, '_> {
    #[implements("FR-226-AC-9")]
    fn ordinary_origin_rows(
        &self,
        indices: &fsl_semantics::model::object_environment::ReferenceOriginIndices,
        fields: &[ChosenFieldOrigins<'_>],
    ) -> Result<
        Vec<(
            NodeKey,
            String,
            filament_semantic_value::declaration::FieldRef,
            ReferenceOrigins,
        )>,
        ExpansionFailure,
    > {
        let ctx = self.walk.ctx();
        self.walk
            .system
            .model
            .field_origin_rows_with_budget(
                indices,
                fields
                    .iter()
                    .map(|field| (field.population, field.key, field.field, &field.origins)),
                ctx.bounds(),
                ctx.builder(),
            )
            .map_err(preparation_stop)
    }

    fn effect(&self) -> &OperationEffect {
        self.application.declaration.effect()
    }

    /// The objects the frame lets this application delete: a type-wide
    /// `deletes` entry, `deletes self` for the receiver, and `deletes p` for
    /// the argument bound to `p`.
    #[implements("FR-120-AC-3")]
    fn deletable(&self) -> Result<Vec<&Row>, ExpansionFailure> {
        let system = self.walk.system;
        let effect = self.effect();
        let ctx = self.walk.ctx();
        let mut deletable = Vec::new();
        for candidate in &self.walk.rows {
            let mut by_type = false;
            for grant in &effect.deletes {
                let Some(target) = system.model.type_identity(grant) else {
                    continue;
                };
                if system
                    .types
                    .conforms(candidate.type_id(), &target, ctx.bounds(), ctx.builder())
                    .map_err(ExpansionFailure::from_stop)?
                {
                    by_type = true;
                    break;
                }
            }
            let is_receiver = candidate.reference == self.row.reference;
            let by_argument = self.args.iter().any(|(name, value)| {
                effect.deletes_arguments.contains(name)
                    && matches!(value, Value::Reference(bound) if *bound == candidate.reference)
            });
            if by_type || (effect.deletes_receiver && is_receiver) || by_argument {
                deletable.try_reserve(1).map_err(|_| room_stop::<&Row>(1))?;
                deletable.push(candidate);
            }
        }
        Ok(deletable)
    }

    /// The unused universe keys this application may create objects under,
    /// each with the non-abstract types a created object may have: a type
    /// that conforms to a `creates` entry and to a member type of the
    /// population (FR-120 "Post-states").
    #[implements("FR-120-AC-3")]
    fn slots(&self) -> Result<Vec<Slot>, ExpansionFailure> {
        let system = self.walk.system;
        let ctx = self.walk.ctx();
        let (bounds, storage) = (ctx.bounds(), ctx.builder());
        let creatable = system
            .creatable_types(self.effect(), bounds, storage)
            .map_err(ExpansionFailure::from_stop)?;
        let mut slots = Vec::new();
        for (population, keys) in &system.universes {
            let members: Vec<_> = system
                .populations
                .iter()
                .filter(|declared| declared.key == *population)
                .flat_map(|declared| declared.member_types.iter())
                .filter_map(|member| system.model.type_identity(member))
                .collect();
            let mut types: Vec<DeclarationKey> = Vec::new();
            for candidate in &creatable {
                let Some(identity) = system.model.type_identity(candidate) else {
                    continue;
                };
                let mut conforms = false;
                for member in &members {
                    if system
                        .types
                        .conforms(&identity, member, bounds, storage)
                        .map_err(ExpansionFailure::from_stop)?
                    {
                        conforms = true;
                        break;
                    }
                }
                if conforms {
                    types.push(candidate.clone());
                }
            }
            if types.is_empty() {
                continue;
            }
            let used = self.walk.state.state().populations.get(population);
            for key in keys {
                if used.is_some_and(|objects| objects.contains_key(key.as_str())) {
                    continue;
                }
                slots.push(Slot {
                    population: population.clone(),
                    key: key.clone(),
                    types: types.clone(),
                });
            }
        }
        Ok(slots)
    }

    /// FR-120 "Directly solved assignments" and FR-851 "Narrowing": what
    /// this application's postconditions say about its object fields,
    /// each conjunct's `e` evaluated once, or `None` when
    /// the application is enumerated. It is enumerated when its frame
    /// deletes or creates, a clause names `result`, two equations assign one
    /// field, or an `e` has no value (undefined, refused, stopped,
    /// or a non-integer bound), so that its findings and stops are the
    /// enumeration's.
    #[implements("FR-226-AC-13", "FR-120-AC-44")]
    fn narrowing(&self) -> Result<Option<Narrowing>, ExpansionFailure> {
        if self.postconditions.is_empty() || !can_narrow(self.effect()) {
            return Ok(None);
        }
        // `e` reads no `result` and no post-state: the clause is bound over
        // the pre-state as its post-state, with a result of the operation's
        // type standing in for the one it never reads.
        let result = match self.application.declaration.result() {
            None => None,
            Some(result_type) => {
                let domain = self
                    .walk
                    .value_domain(result_type, &self.walk.references())?;
                let first = match domain {
                    Some(domain) => domain.nth(0, &self.walk.ctx()).map_err(construction_stop)?,
                    None => None,
                };
                match first {
                    Some(value) => Some(value),
                    None => return Ok(None),
                }
            }
        };
        let mut narrowing = Narrowing::default();
        for info in self.postconditions {
            let observations = AdmittedObservations {
                usage: AdmissionUsage::default(),
                clause: info.identity.clone(),
                current: None,
                pre: Some(self.walk.observation.as_ref().clone()),
                post: Some(self.walk.observation.as_ref().clone()),
                self_object: self.row.reference.clone(),
                self_population: self
                    .walk
                    .observation
                    .environment
                    .population_node(&PopulationKey::from_declaration(&self.row.population))
                    .cloned(),
                invocation: None,
                self_kind: SelfKind::Object,
                receiver_pre: None,
                receiver_post: None,
                parameters: copied_arguments(self.walk, self.args)?,
                value_origins: Default::default(),
                result: result
                    .as_ref()
                    .map(|value| copied(self.walk, value))
                    .transpose()?,
                created: Vec::new(),
                deleted: Vec::new(),
            };
            let found = self.walk.system.evaluator().evaluate_post_targets(
                &info.qualified,
                &observations,
                &|field| self.target_slot(field).is_some(),
                None,
                &mut self.walk.ctx(),
            );
            if !narrowing.add_clause(
                found,
                |field| self.target_slot(field),
                |field, value| self.record_narrowed_equation(field, value),
                || {
                    self.walk
                        .ctx()
                        .bounds()
                        .poll()
                        .map_err(ExpansionFailure::from_stop)
                },
            )? {
                return Ok(None);
            }
        }
        Ok(Some(narrowing))
    }

    /// Resolve the checked access in the object's effective type, so an
    /// inherited or redefined read and aliases use the actual frame slot.
    #[implements("FR-120-AC-44")]
    fn target_slot(&self, target: &PostField) -> Option<(&ObjectReference, &StateField)> {
        let system = self.walk.system;
        let row = match &target.argument {
            Some(object) => self.walk.rows.iter().find(|row| row.reference == *object)?,
            None => self.row,
        };
        Some((
            &row.reference,
            resolve_target_field(system, &row.reference, target)?,
        ))
    }

    fn record_narrowed_equation(
        &self,
        field: &StateField,
        value: Option<&Value>,
    ) -> Result<(), ExpansionFailure> {
        let system = self.walk.system;
        if system
            .max_value_bits
            .load(std::sync::atomic::Ordering::Relaxed)
            == 0
            || !matches!(&*field.value_type, ValueType::Integer)
        {
            return Ok(());
        }
        let domain = self
            .walk
            .value_domain(&field.value_type, &self.walk.references())?;
        if let (Some(domain), Some(value @ Value::Integer(_))) = (domain, value) {
            let ctx = self.walk.ctx();
            if domain
                .index_of(value, &ctx)
                .map_err(construction_stop)?
                .is_none()
            {
                let (state_key, _) = system
                    .state_key(self.walk.state, system.identity_limits(), &ctx)
                    .map_err(super::state_key_stop)?;
                system.record_value_bound_cut(
                    &self.application.text,
                    &String::from_utf8_lossy(&state_key),
                    self.transition,
                );
            }
        }
        Ok(())
    }

    /// Generate every candidate post-state of this application, one at a
    /// time, in canonical order, counting each against the bound.
    fn candidates(
        &self,
        budget: &mut CandidateCount,
        contract: &mut Vec<ContractFinding>,
        successors: &mut Vec<Applied>,
    ) -> Result<(), ExpansionFailure> {
        self.generate_candidates(budget, contract, successors, false)
    }

    /// Find the first completed candidate post-state, if one exists. Access
    /// classification needs to know whether an application completes, but
    /// without an attempt constraint it does not need every post-state.
    fn first_candidate(
        &self,
        budget: &mut CandidateCount,
        contract: &mut Vec<ContractFinding>,
        successors: &mut Vec<Applied>,
    ) -> Result<bool, ExpansionFailure> {
        let initial = successors.len();
        self.generate_candidates(budget, contract, successors, true)?;
        Ok(successors.len() > initial)
    }

    #[implements("FR-120-AC-1", "FR-120-AC-3", "FR-120-AC-6", "FR-120-AC-13")]
    fn generate_candidates(
        &self,
        budget: &mut CandidateCount,
        contract: &mut Vec<ContractFinding>,
        successors: &mut Vec<Applied>,
        stop_after_first: bool,
    ) -> Result<(), ExpansionFailure> {
        let deletable = self.deletable()?;
        let slots = self.slots()?;
        let writable = self.writable()?;
        let narrowing = self.narrowing()?;
        let result_independent = narrowing.is_some() && self.operation_postconditions.is_empty();
        let plan = Plan {
            slots: &slots,
            writable: &writable,
            stop_after_first,
            result_independent,
            narrowing: narrowing.as_ref(),
        };
        let mut deletions = Odometer::new(vec![2; deletable.len()]);
        while let Some(deleted) = deletions.next_digits() {
            let deleted: BTreeSet<(&DeclarationKey, &str)> = deletable
                .iter()
                .zip(&deleted)
                .filter(|(_, chosen)| **chosen == 1)
                .map(|(row, _)| (&row.population, row.key.as_str()))
                .collect();
            let mut creations = Odometer::new(
                slots
                    .iter()
                    .map(|slot| 1 + slot.types.len() as u128)
                    .collect(),
            );
            while let Some(created) = creations.next_digits() {
                let found =
                    self.fields_of_choice(&deleted, &plan, &created, budget, contract, successors)?;
                if stop_after_first && found {
                    return Ok(());
                }
            }
        }
        Ok(())
    }

    /// The post-state object set for one deletion and creation choice, and
    /// every assignment of values to the fields the frame lets the operation
    /// write.
    #[implements("FR-120-AC-1", "FR-120-AC-3", "FR-120-AC-6", "FR-120-AC-13")]
    #[implements("FR-226-AC-9", "FR-226-AC-13", "FR-120-AC-44")]
    fn fields_of_choice(
        &self,
        deleted: &BTreeSet<(&DeclarationKey, &str)>,
        plan: &Plan<'_>,
        created: &[u128],
        budget: &mut CandidateCount,
        contract: &mut Vec<ContractFinding>,
        successors: &mut Vec<Applied>,
    ) -> Result<bool, ExpansionFailure> {
        let initial = successors.len();
        let system = self.walk.system;
        let mut leases = Vec::new();
        let mut members: Vec<FrameMember<'_>> = Vec::new();
        for row in &self.walk.rows {
            if deleted.contains(&(&row.population, row.key.as_str())) {
                continue;
            }
            members.push(FrameMember {
                population: &row.population,
                key: &row.key,
                type_key: &row.type_key,
                reference: Cow::Borrowed(&row.reference),
                created: false,
            });
        }
        for (slot, choice) in plan.slots.iter().zip(created) {
            let Some(position) = choice.checked_sub(1) else {
                continue;
            };
            let type_key = usize::try_from(position)
                .ok()
                .and_then(|position| slot.types.get(position))
                .ok_or_else(|| stop(BROKEN))?;
            let reference = {
                let ctx = self.walk.ctx();
                system
                    .model
                    .object_reference(type_key, &slot.key, ctx.bounds(), ctx.builder())
                    .map_err(admission_stop)?
            };
            members.push(FrameMember {
                population: &slot.population,
                key: &slot.key,
                type_key,
                reference: Cow::Owned(reference),
                created: true,
            });
        }
        members.sort_by(|left, right| {
            (&left.population, &left.key).cmp(&(&right.population, &right.key))
        });
        let post_populations = if self.walk.diagnostic_origin_constructor.is_some() {
            let bytes = members
                .len()
                .checked_mul(std::mem::size_of::<ObjectReference>())
                .ok_or_else(|| stop(EXHAUSTED))?;
            leases.push(reserve_builder(self.walk, bytes)?);
            Some(
                self.walk
                    .population_choices(members.iter().map(|member| member.population))?,
            )
        } else {
            None
        };
        let post_references: Vec<ObjectReference> = if post_populations.is_some() {
            let mut references = Vec::new();
            references
                .try_reserve_exact(members.len())
                .map_err(|_| stop(EXHAUSTED))?;
            for member in &members {
                references.push(self.walk.reference_choice(member.reference.as_ref())?);
            }
            references
        } else {
            members
                .iter()
                .map(|member| member.reference.as_ref().clone())
                .collect()
        };

        let mut dimensions = Vec::new();
        let mut enumerated = false;
        for member in &members {
            let Some(fields) = system.fields.get(member.type_key) else {
                return Err(stop(BROKEN));
            };
            for field in fields.iter() {
                if !member.created
                    && !plan
                        .writable
                        .get(member.population)
                        .and_then(|objects| objects.get(member.key))
                        .is_some_and(|fields| fields.contains(&field.key))
                {
                    continue;
                }
                let targets = plan
                    .narrowing
                    .and_then(|narrowing| narrowing.targets(member.reference.as_ref(), field));
                let domain = match &post_populations {
                    Some(populations) => self.walk.attributed_field_domain(
                        member.type_key,
                        field,
                        &post_references,
                        populations,
                    )?,
                    None => self
                        .walk
                        .field_domain(member.type_key, field, &post_references)?,
                };
                let (domain, allowed) = narrow_write(
                    domain,
                    field,
                    targets,
                    member.created,
                    &NarrowScope::Walk(self.walk),
                )?;
                enumerated |= allowed.is_none();
                dimensions.push(Dimension {
                    population: member.population,
                    key: member.key,
                    field,
                    domain,
                    allowed: allowed.unwrap_or(Allowed::All),
                });
            }
        }
        if enumerated {
            for dimension in &mut dimensions {
                dimension.allowed = Allowed::All;
            }
        }

        // The populations a candidate of this choice may differ from the
        // state in; `build` changes no other.
        let touched: BTreeSet<&DeclarationKey> = deleted
            .iter()
            .map(|(population, _)| *population)
            .chain(
                plan.slots
                    .iter()
                    .zip(created)
                    .filter(|(_, choice)| **choice != 0)
                    .map(|(slot, _)| &slot.population),
            )
            .chain(dimensions.iter().map(|dimension| dimension.population))
            .collect();
        let mut values = if self.walk.diagnostic_value_constructor.is_some() {
            self.walk
                .diagnostic_odometer_by(dimensions.len(), |index| {
                    dimensions[index].diagnostic_radix(self.walk)
                })?
        } else {
            let mut radices = Vec::new();
            radices
                .try_reserve_exact(dimensions.len())
                .map_err(|_| room_stop::<u128>(dimensions.len()))?;
            for dimension in &dimensions {
                radices.push(dimension.radix(self.walk)?);
            }
            Odometer::new(radices)
        };
        loop {
            let digits = if self.walk.diagnostic_value_constructor.is_some() {
                self.walk.diagnostic_next_digits(&mut values)?
            } else {
                values.next_digits()
            };
            let Some(digits) = digits else {
                break;
            };
            budget.charge(&mut self.walk.ctx())?;
            let (candidate, mut field_origins) =
                self.build(deleted, &members, plan.slots, created, &dimensions, &digits)?;
            if !is_closed(&candidate, &post_references, system, &self.walk.ctx())? {
                continue;
            }
            let Ok(delta) = self.decide_touched(&candidate, Some(&touched))? else {
                // Candidates are built inside the frame, so a refusal here is
                // a broken internal invariant.
                return Err(stop(BROKEN));
            };
            self.complete(CompletionContext {
                candidate: self.collection_writes(candidate, &delta, &mut field_origins)?,
                delta: &delta,
                post_references: &post_references,
                post_populations: post_populations.as_deref(),
                field_origins,
                budget,
                contract,
                successors,
                result_independent: plan.result_independent,
            })?;
            if plan.stop_after_first && successors.len() > initial {
                return Ok(true);
            }
        }
        Ok(successors.len() > initial)
    }

    /// The candidate state one choice describes.
    #[implements("FR-120-AC-3", "FR-120-AC-11")]
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn build<'f>(
        &self,
        deleted: &BTreeSet<(&DeclarationKey, &str)>,
        members: &[FrameMember<'_>],
        slots: &[Slot],
        created: &[u128],
        dimensions: &[Dimension<'f>],
        digits: &[u128],
    ) -> Result<(ModelState, Option<Vec<ChosenFieldOrigins<'f>>>), ExpansionFailure> {
        let state = self.walk.state.state();
        let mut leases = Vec::new();
        let mut field_origins = if self.walk.diagnostic_origin_constructor.is_some() {
            let bytes = dimensions
                .len()
                .checked_mul(std::mem::size_of::<ChosenFieldOrigins<'_>>())
                .ok_or_else(|| stop(EXHAUSTED))?;
            leases.push(reserve_builder(self.walk, bytes)?);
            let mut origins = Vec::new();
            origins
                .try_reserve_exact(dimensions.len())
                .map_err(|_| stop(EXHAUSTED))?;
            Some(origins)
        } else {
            Some(Vec::with_capacity(dimensions.len()))
        };
        let mut populations = state.populations.clone();
        for (population, key) in deleted {
            if let Some(objects) = populations.get_mut(*population) {
                Arc::make_mut(objects).remove(*key);
            }
        }
        for (slot, choice) in slots.iter().zip(created) {
            if *choice == 0 {
                continue;
            }
            let member = members
                .iter()
                .find(|member| {
                    member.created
                        && member.population == &slot.population
                        && member.key == slot.key
                })
                .ok_or_else(|| stop(BROKEN))?;
            Arc::make_mut(populations.entry(slot.population.clone()).or_default()).insert(
                Arc::<str>::from(slot.key.as_str()),
                Arc::new(StateObject {
                    type_identity: member.type_key.clone(),
                    fields: BTreeMap::new(),
                }),
            );
        }
        for (dimension, digit) in dimensions.iter().zip(digits) {
            let value = match &mut field_origins {
                None => return Err(stop(BROKEN)),
                Some(fields) if self.walk.diagnostic_origin_constructor.is_none() => {
                    let value = dimension
                        .value(*digit, self.walk)?
                        .ok_or_else(|| stop(BROKEN))?;
                    fields.push(ChosenFieldOrigins {
                        population: dimension.population,
                        key: dimension.key,
                        field: dimension.field,
                        origins: ReferenceOrigins::default(),
                    });
                    value
                }
                Some(fields) => {
                    let (value, origins) =
                        match dimension.domain_index(*digit).ok_or_else(|| stop(BROKEN))? {
                            None => (None, ReferenceOrigins::default()),
                            Some(index) => {
                                let (value, origins) = self
                                    .walk
                                    .chosen_origins(&dimension.domain, index)?
                                    .ok_or_else(|| stop(BROKEN))?;
                                (Some(value), origins)
                            }
                        };
                    fields.push(ChosenFieldOrigins {
                        population: dimension.population,
                        key: dimension.key,
                        field: dimension.field,
                        origins,
                    });
                    value
                }
            };
            let object = populations
                .get_mut(dimension.population)
                .and_then(|objects| Arc::make_mut(objects).get_mut(dimension.key))
                .map(Arc::make_mut)
                .ok_or_else(|| stop(BROKEN))?;
            match value {
                Some(value) => {
                    let value = boxed(self.walk, value)?;
                    object.fields.insert(dimension.field.key.clone(), value);
                }
                None => {
                    object.fields.remove(&dimension.field.key);
                }
            }
        }
        let mut extents = state.extents.clone();
        let removed: Vec<&ObjectReference> = self
            .walk
            .rows
            .iter()
            .filter(|row| deleted.contains(&(&row.population, row.key.as_str())))
            .map(|row| &row.reference)
            .collect();
        for extent in &mut extents {
            extent.instances.retain(|instance| {
                !removed.contains(&&instance.source) && !removed.contains(&&instance.target)
            });
        }
        Ok((
            ModelState {
                populations,
                extents,
            },
            field_origins,
        ))
    }

    /// The frame decision for `candidate` against the state, per population
    /// in ascending order (FR-120 "Frame and observation seam").
    fn decide(
        &self,
        candidate: &ModelState,
    ) -> Result<Result<Delta, FrameRefused>, ExpansionFailure> {
        self.decide_touched(candidate, None)
    }

    /// [`Self::decide`], where every population outside `touched`, when
    /// given, is the state's own: its decision is the state's against
    /// itself, made once per reference-valued arguments, and `candidate`
    /// need not hold it.
    fn decide_touched(
        &self,
        candidate: &ModelState,
        touched: Option<&BTreeSet<&DeclarationKey>>,
    ) -> Result<Result<Delta, FrameRefused>, ExpansionFailure> {
        let pre = self.walk.state.state();
        let empty = BTreeMap::new();
        let populations: BTreeSet<&DeclarationKey> = pre
            .populations
            .keys()
            .chain(candidate.populations.keys())
            .collect();
        let mut delta = Delta {
            created: Vec::new(),
            deleted: Vec::new(),
        };
        for population in populations {
            let before = pre
                .populations
                .get(population)
                .map(Arc::as_ref)
                .unwrap_or(&empty);
            let decided = if touched.is_some_and(|touched| !touched.contains(population)) {
                self.unchanged(population, before)?
            } else {
                let after = candidate
                    .populations
                    .get(population)
                    .map(Arc::as_ref)
                    .unwrap_or(&empty);
                self.decide_population(population, before, after)?
            };
            match decided {
                Err(refused) => return Ok(Err(refused)),
                Ok((created, deleted)) => {
                    delta
                        .created
                        .extend(created.into_iter().map(|key| (population.clone(), key)));
                    delta
                        .deleted
                        .extend(deleted.into_iter().map(|key| (population.clone(), key)));
                }
            }
        }
        Ok(Ok(delta))
    }

    /// The decision for `population` left as the state holds it (`before`),
    /// once per reference-valued arguments.
    fn unchanged(
        &self,
        population: &DeclarationKey,
        before: &StateObjects,
    ) -> Result<PopulationDecided, ExpansionFailure> {
        let key = (self.references.clone(), population.clone());
        if let Some(decided) = self.frames.unchanged.borrow().get(&key) {
            return Ok(decided.clone());
        }
        let decided = self.decide_population(population, before, before)?;
        self.frames
            .unchanged
            .borrow_mut()
            .insert(key, decided.clone());
        Ok(decided)
    }

    /// The frame decision for `population` from `before` to `after`.
    #[implements("FR-120-AC-3")]
    fn decide_population(
        &self,
        population: &DeclarationKey,
        before: &StateObjects,
        after: &StateObjects,
    ) -> Result<PopulationDecided, ExpansionFailure> {
        let system = self.walk.system;
        let created: Vec<String> = after
            .keys()
            .filter(|key| !before.contains_key(*key))
            .map(|key| key.to_string())
            .collect();
        let deleted: Vec<String> = before
            .keys()
            .filter(|key| !after.contains_key(*key))
            .map(|key| key.to_string())
            .collect();
        let arguments: Vec<(String, String)> = self
            .args
            .iter()
            .filter_map(|(name, value)| match value {
                Value::Reference(bound)
                    if before.get(bound.object().as_str()).is_some_and(|object| {
                        system.model.type_identity(&object.type_identity).as_ref()
                            == Some(bound.object_type())
                    }) =>
                {
                    Some((name.clone(), bound.object().as_str().to_owned()))
                }
                _ => None,
            })
            .collect();
        let index = system
            .model
            .population_index(population)
            .ok_or_else(|| stop(BROKEN))?;
        let frame = FrameDecision {
            index,
            ancestor_steps: system.model.ancestor_steps(),
            effect: self.effect(),
            declared_created: &created,
            declared_deleted: &deleted,
            receiver: (self.row.population == *population).then_some(self.row.key.as_str()),
            arguments: &arguments,
        };
        let snapshot_shapes = !system.clock_size_record_orders.is_empty();
        let outcome = decide_frame(
            &frame,
            &frame_objects(before, snapshot_shapes),
            &frame_objects(after, snapshot_shapes),
            |_, left, right| {
                Ok(match (left, right) {
                    (None, None) => true,
                    (Some(left), Some(right)) => values_equal(left, right),
                    (Some(_), None) | (None, Some(_)) => false,
                })
            },
            &mut |_| Ok::<(), Infallible>(()),
        );
        match outcome {
            Err(FrameStop::Refused(refusal)) => Ok(Err(FrameRefused(refusal.catalog_code()))),
            Err(FrameStop::Denied(never)) => match never {},
            Ok(found) => Ok(Ok((
                found.created.into_iter().collect(),
                found.deleted.into_iter().collect(),
            ))),
        }
    }

    /// [`Self::writable_fields`], decided once per application for the
    /// argument vectors that agree on their reference-valued arguments.
    fn writable(&self) -> Result<Rc<WritableFields>, ExpansionFailure> {
        if let Some(writable) = self.frames.writable.borrow().get(&self.references) {
            return Ok(Rc::clone(writable));
        }
        let writable = Rc::new(self.writable_fields()?);
        self.frames
            .writable
            .borrow_mut()
            .insert(self.references.clone(), Rc::clone(&writable));
        Ok(writable)
    }

    /// Every (population, object, field) the frame lets this application
    /// write, decided by [`decide_frame`] alone: a probe state changes that
    /// one field, and the frame decision accepts or refuses it.
    #[implements("FR-120-AC-1", "FR-120-AC-3")]
    fn writable_fields(&self) -> Result<WritableFields, ExpansionFailure> {
        let system = self.walk.system;
        let pre = self.walk.state.state();
        let references = self.walk.references();
        let mut writable: WritableFields = BTreeMap::new();
        for row in &self.walk.rows {
            let type_key = &row.type_key;
            let fields = system.fields.get(type_key).ok_or_else(|| stop(BROKEN))?;
            for field in fields.iter() {
                let current = pre
                    .populations
                    .get(&row.population)
                    .and_then(|objects| objects.get(row.key.as_str()))
                    .and_then(|object| object.fields.get(&field.key));
                // A field with no finite domain is writable only when the
                // frame accepts a direct float probe; solved candidates still
                // come from the postcondition, not from this probe.
                let domain = self.walk.value_domain(&field.value_type, &references)?;
                let mut different: Option<Option<Value>> = None;
                if field.optional && current.is_some() {
                    different = Some(None);
                } else if let Some(domain) = domain {
                    let probes = domain
                        .len(&self.walk.ctx())
                        .map_err(construction_stop)?
                        .min(8);
                    for index in 0..probes {
                        let value = domain
                            .nth(index, &self.walk.ctx())
                            .map_err(construction_stop)?
                            .ok_or_else(|| stop(BROKEN))?;
                        if current.is_none_or(|held| !values_equal(held, &value)) {
                            different = Some(Some(value));
                            break;
                        }
                    }
                } else {
                    let held = current.map(|held| &**held);
                    for value in float_probe_values(self.walk, &field.value_type, held)? {
                        if current.is_none_or(|held| !values_equal(held, &value)) {
                            different = Some(Some(value));
                            break;
                        }
                    }
                }
                // A declared write can still choose the held value when its
                // finite domain has no distinct member. Keep that dimension
                // so the normal candidate path records the writer's empty
                // origin shadow for an equal-valued reference assignment.
                let Some(different) = different else {
                    let effect = self.effect();
                    let declared_write = effect.modifies.contains(&field.key)
                        || (row.reference == self.row.reference
                            && effect.receiver_modifies.contains(&field.key));
                    if !declared_write {
                        continue;
                    }
                    writable
                        .entry(row.population.clone())
                        .or_default()
                        .entry(row.key.clone())
                        .or_default()
                        .insert(field.key.clone());
                    continue;
                };
                // The probe holds only the row's population, the one it
                // changes; every other is decided as the state's own.
                let mut objects = pre
                    .populations
                    .get(&row.population)
                    .cloned()
                    .ok_or_else(|| stop(BROKEN))?;
                let object = Arc::make_mut(&mut objects)
                    .get_mut(row.key.as_str())
                    .map(Arc::make_mut)
                    .ok_or_else(|| stop(BROKEN))?;
                match different {
                    Some(value) => {
                        let value = boxed(self.walk, value)?;
                        object.fields.insert(field.key.clone(), value);
                    }
                    None => {
                        object.fields.remove(&field.key);
                    }
                }
                let probe = ModelState {
                    populations: BTreeMap::from([(row.population.clone(), objects)]),
                    extents: Vec::new(),
                };
                let touched = BTreeSet::from([&row.population]);
                if self.decide_touched(&probe, Some(&touched))?.is_ok() {
                    writable
                        .entry(row.population.clone())
                        .or_default()
                        .entry(row.key.clone())
                        .or_default()
                        .insert(field.key.clone());
                }
            }
        }
        Ok(writable)
    }

    /// Build the effect of this already evaluated candidate.
    fn effect_of(
        &self,
        candidate: &ModelState,
        delta: &Delta,
    ) -> Result<StepEffect, ExpansionFailure> {
        self.walk.system.native_effect_for_candidate(
            self.walk.state.state(),
            candidate,
            &delta.created,
            &delta.deleted,
            &self.walk.ctx(),
        )
    }

    /// The complete result set over the post-state, in typed value order;
    /// `None` for an operation with no result. Values are retained only after
    /// the finite set has been generated, coalesced and ordered.
    ///
    /// A result domain with more than [`RESULT_ORDER_LIMIT`] values cannot be
    /// ordered and stops the expansion.
    #[implements("FSpec-FR-804-AC-7", "FSpec-FR-804-AC-8")]
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn result_order(
        &self,
        post_references: &[ObjectReference],
        post_populations: Option<&[NodeKey]>,
    ) -> Result<Option<OrderedResults>, ExpansionFailure> {
        let Some(result_type) = self.application.declaration.result() else {
            return Ok(None);
        };
        let domain = match post_populations {
            Some(populations) => {
                self.walk
                    .attributed_value_domain(result_type, post_references, populations)?
            }
            None => self.walk.value_domain(result_type, post_references)?,
        };
        let Some(domain) = domain else {
            if self.walk.diagnostic_value_constructor.is_some() {
                return Err(stop(BROKEN));
            }
            let system = self.walk.system;
            let declaring = &self.application.declaring;
            let name = &self.application.name;
            let values = match system.source_package() {
                Some(package) => system.finite_native_result_values(
                    package,
                    declaring,
                    name,
                    result_type,
                    &self.walk.ctx(),
                )?,
                None if self.walk.candidate_visitor.is_some() => system
                    .finite_package_result_values(
                        declaring,
                        name,
                        result_type,
                        &mut self.walk.ctx(),
                    )
                    .map_err(|original| {
                        self.walk
                            .plan_candidate_failure
                            .borrow_mut()
                            .get_or_insert(super::NativeCandidateError::Preparation(original));
                        stop(BROKEN)
                    })?,
                None => None,
            }
            .ok_or_else(|| stop(BROKEN))?;
            let CandidateValues {
                inline,
                values,
                _lease,
                ..
            } = values;
            let values = order_result_candidates(
                inline.into_iter().flatten().chain(values),
                self.walk.system.typing(),
                &self.walk.ctx(),
            )?;
            drop(_lease);
            return Ok(Some(OrderedResults::Ordinary(values)));
        };

        if self.walk.diagnostic_value_constructor.is_some() {
            let count = self.walk.diagnostic_domain_len(&domain)?;
            if count > RESULT_ORDER_LIMIT {
                return Err(stop(EXHAUSTED));
            }
            let count = usize::try_from(count).map_err(|_| stop(EXHAUSTED))?;
            let order = self.walk.diagnostic_result_order(&domain, count)?;
            return Ok(Some(OrderedResults::Diagnostic(Box::new(domain), order)));
        }
        let count = domain.len(&self.walk.ctx()).map_err(construction_stop)?;
        if count > RESULT_ORDER_LIMIT {
            return Err(stop(EXHAUSTED));
        }
        let storage = self.walk.ctx().builder().clone();
        let mut candidates = CandidateBuffer::new();
        for index in 0..count {
            let candidate = domain
                .nth(index, &self.walk.ctx())
                .map_err(construction_stop)?
                .ok_or_else(|| stop(BROKEN))?;
            candidates
                .push(&storage, candidate)
                .map_err(ExpansionFailure::from_stop)?;
        }
        let CandidateValues {
            inline,
            values: rest,
            _lease,
            ..
        } = candidates.finish();
        let values = order_result_candidates(
            inline.into_iter().flatten().chain(rest),
            self.walk.system.typing(),
            &self.walk.ctx(),
        )?;
        drop(_lease);
        Ok(Some(OrderedResults::Ordinary(values)))
    }

    /// The conjunction of this application's postconditions over `candidate`
    /// with `result`, reading the candidate's key and observation from
    /// `evidence`, which it fills on first use.
    #[implements("FR-226-AC-7", "FR-226-AC-9", "FR-226-AC-13")]
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn post_conjunction(
        &self,
        evidence: &mut Option<Evidence>,
        candidate: &ModelState,
        effect: &StepEffect,
        result: Option<&Value>,
        result_origins: Option<&ReferenceOrigins>,
        field_origins: Option<&[ChosenFieldOrigins<'_>]>,
    ) -> Result<Conjunction, ExpansionFailure> {
        if self.postconditions.is_empty() && self.operation_postconditions.is_empty() {
            return Ok(Conjunction::True);
        }
        let system = self.walk.system;
        if evidence.is_none() {
            *evidence = Some(self.post_observation(candidate, effect, field_origins)?);
        }
        let post = evidence.as_ref().ok_or_else(|| stop(BROKEN))?;
        let check = self
            .walk
            .enforcement
            .zip(self.footprint)
            .map(|(enforcement, footprint)| {
                ReadCheck::new(&system.model, enforcement, footprint, self.transition)
            });
        let value_origins =
            diagnostic_value_origins(self.walk, self.args, self.argument_origins, result_origins)?;
        let verdict = if self.walk.diagnostic_value_constructor.is_some() && check.is_none() {
            super::diagnostic_frames::clause_set::conjunction(
                self.walk,
                self.postconditions,
                |info| {
                    super::diagnostic_frames::post_observations(
                        self.walk,
                        info,
                        self.row,
                        self.args,
                        self.self_population.as_ref(),
                        super::diagnostic_frames::copied_origins(self.walk, &value_origins)?,
                        (post, result, effect),
                    )
                },
            )?
        } else {
            conjunction(self.walk, self.postconditions, |info| {
                let observations = AdmittedObservations {
                    usage: AdmissionUsage::default(),
                    clause: info.identity.clone(),
                    current: None,
                    pre: Some(self.walk.observation.as_ref().clone()),
                    post: Some(post.clone()),
                    self_object: self.row.reference.clone(),
                    self_population: self.self_population.clone().or_else(|| {
                        self.walk
                            .observation
                            .environment
                            .population_node(&PopulationKey::from_declaration(&self.row.population))
                            .cloned()
                    }),
                    invocation: None,
                    self_kind: SelfKind::Object,
                    receiver_pre: None,
                    receiver_post: None,
                    parameters: copied_arguments(self.walk, self.args)?,
                    value_origins: clone_value_origins(self.walk, &value_origins)?,
                    result: result.map(|value| copied(self.walk, value)).transpose()?,
                    created: effect.created.clone(),
                    deleted: effect.deleted.clone(),
                };
                Ok(match &check {
                    Some(check) => check.attach(observations),
                    None => observations,
                })
            })?
        };
        if let Some(check) = &check {
            check.verify()?;
        }
        if self.operation_postconditions.is_empty() {
            return Ok(verdict);
        }
        if self.walk.diagnostic_value_constructor.is_some() {
            let observations = super::diagnostic_frames::operation_observations(
                self.walk,
                (self.walk.observation.as_ref(), post),
                &self.row.reference,
                self.args,
                result,
                self.self_population.as_ref(),
                value_origins,
            )?;
            return operation_conjunction(
                self.walk,
                self.operation_postconditions,
                &observations,
                verdict,
            );
        }
        operation_conjunction(
            self.walk,
            self.operation_postconditions,
            &fsl_semantics::model::observation::OperationContractObservations {
                pre: self.walk.observation.as_ref(),
                post,
                self_reference: self.row.reference.clone(),
                self_population: self.self_population.clone().or_else(|| {
                    self.walk
                        .observation
                        .environment
                        .population_node(&PopulationKey::from_declaration(&self.row.population))
                        .cloned()
                }),
                parameters: copied_arguments(self.walk, self.args)?,
                value_origins,
                result: result.map(|value| copied(self.walk, value)).transpose()?,
            },
            verdict,
        )
    }

    /// `candidate` with every clock collection the application's
    /// postconditions write whole (FR-230 "Collection-valued writes") set to
    /// the value its write computes, and the provenance of each written
    /// slot. A record collection has no value domain to enumerate (FR-120),
    /// so the write is computed rather than chosen; a frame that does not
    /// grant the field leaves it to the postcondition to decide.
    ///
    /// # Errors
    ///
    /// A [`COLLECTION_WRITE`] stop when a write cannot be computed from the
    /// pre-state: it reads the collection it carries from in the post-state
    /// (STD-493 item 28), an evaluation it needs has no value, or its value
    /// changes with the written field. Such a step is never dropped silently.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn collection_writes<'f>(
        &'f self,
        mut candidate: ModelState,
        delta: &Delta,
        field_origins: &mut Option<Vec<ChosenFieldOrigins<'f>>>,
    ) -> Result<(ModelState, Vec<WrittenSlots>), ExpansionFailure> {
        let system = self.walk.system;
        let mut leases = Vec::new();
        let mut written: Vec<WrittenSlots> = Vec::new();
        for info in self.postconditions {
            let writes = system
                .input()
                .timed_models
                .iter()
                .flat_map(|model| model.resets())
                .filter(|resets| resets.clause() == info.name)
                .flat_map(|resets| resets.writes());
            for write in writes {
                if written.iter().any(|done| done.field == write.field()) {
                    continue;
                }
                let field = system
                    .fields
                    .get(&self.row.type_key)
                    .and_then(|fields| fields.iter().find(|field| field.name == write.field()))
                    .ok_or_else(|| stop(BROKEN))?;
                let (value, origins, first_occurrences) =
                    self.computed(&candidate, delta, info, write, field_origins.as_deref())?;
                let mut next = candidate.clone();
                let next_object = next
                    .object_mut(&self.row.population, &self.row.key)
                    .ok_or_else(|| stop(BROKEN))?;
                let held = boxed(self.walk, copied(self.walk, &value)?)?;
                next_object.fields.insert(field.key.clone(), held);
                if self.decide(&next)?.is_err() {
                    continue;
                }
                let shape_origins = if system.writes_clock_size_shape(field) {
                    // These cells are the selected collection's state evidence.
                    // Require the actual member's grant even for equal data rows
                    // whose carried clock shapes might differ.
                    if !self
                        .writable()?
                        .get(&self.row.population)
                        .and_then(|objects| objects.get(self.row.key.as_str()))
                        .is_some_and(|fields| fields.contains(&field.key))
                    {
                        continue;
                    }
                    let provenance =
                        slot_provenance(&value, first_occurrences).ok_or_else(|| stop(BROKEN))?;
                    let before = self
                        .walk
                        .state
                        .state()
                        .populations
                        .get(&self.row.population)
                        .and_then(|objects| objects.get(self.row.key.as_str()))
                        .ok_or_else(|| stop(BROKEN))?;
                    let next_object = next
                        .object_mut(&self.row.population, &self.row.key)
                        .ok_or_else(|| stop(BROKEN))?;
                    system.carry_clock_size_shapes(
                        field,
                        before,
                        next_object,
                        &provenance,
                        self.walk.key_policy,
                        &self.walk.ctx(),
                    )?;
                    Some(provenance)
                } else {
                    None
                };
                // Computed again over the state it writes: a write that is a
                // function of the pre-state computes the same value.
                let (again, _, occurrences) =
                    self.computed(&next, delta, info, write, field_origins.as_deref())?;
                if !values_equal(&again, &value) {
                    return Err(stop(COLLECTION_WRITE));
                }
                let provenance =
                    slot_provenance(&value, occurrences).ok_or_else(|| stop(BROKEN))?;
                if shape_origins
                    .as_ref()
                    .is_some_and(|first| first != &provenance)
                {
                    return Err(stop(COLLECTION_WRITE));
                }
                let provenance = {
                    let ctx = self.walk.ctx();
                    filament_exact::StorageBox::admitted(provenance, ctx.bounds(), ctx.builder())?
                };
                written.push(WrittenSlots {
                    field: write.field().to_owned(),
                    provenance,
                });
                if let Some(fields) = field_origins {
                    if self.walk.diagnostic_origin_constructor.is_some() {
                        leases.push(reserve_builder(
                            self.walk,
                            std::mem::size_of::<ChosenFieldOrigins<'_>>(),
                        )?);
                        fields.try_reserve_exact(1).map_err(|_| stop(EXHAUSTED))?;
                    }
                    fields.push(ChosenFieldOrigins {
                        population: &self.row.population,
                        key: &self.row.key,
                        field,
                        origins,
                    });
                }
                candidate = next;
            }
        }
        Ok((candidate, written))
    }

    /// The observation of `candidate` as a post-state, with
    /// the presence of each guarded clock place it holds, which a
    /// postcondition's `present(self.v)` reads (FSpec FR-322 `CW-05`).
    #[implements("FR-120-AC-29", "FR-204-AC-45")]
    #[implements("FR-120-AC-29")]
    #[implements("FR-226-AC-13")]
    #[implements("FR-226-AC-9")]
    fn post_observation(
        &self,
        candidate: &ModelState,
        effect: &StepEffect,
        field_origins: Option<&[ChosenFieldOrigins<'_>]>,
    ) -> Result<Observation, ExpansionFailure> {
        if self.walk.diagnostic_origin_constructor.is_some() {
            let fields = field_origins.ok_or_else(|| stop(BROKEN))?;
            let observation = {
                let ctx = self.walk.ctx();
                let (bounds, storage) = (ctx.bounds(), ctx.builder());
                let prepared = (|| {
                    let identity = super::state_document();
                    let mut observation = self
                        .walk
                        .system
                        .model
                        .observation_with_budget(candidate, identity, bounds, storage)?;
                    let indices = self.walk.observation.environment.reference_origin_indices();
                    let rows = self.walk.system.model.field_origin_rows_with_budget(
                        &indices,
                        fields.iter().map(|field| {
                            (field.population, field.key, field.field, &field.origins)
                        }),
                        bounds,
                        storage,
                    )?;
                    let delta = indices.with_delta_with_budget(rows, bounds, storage)?;
                    observation.environment = delta.install(observation.environment);
                    Ok::<_, fsl_semantics::model::observation::ObservationPreparationError>(
                        observation,
                    )
                })();
                prepared.map_err(preparation_stop)?
            };
            let mut observation = observation;
            if let Some(presence) = self.walk.post_presence {
                observation
                    .environment
                    .set_place_presence(presence(candidate)?);
            }
            return Ok(observation);
        }
        let mut observation = if effect.created.is_empty() && effect.deleted.is_empty() {
            let mut overrides = Vec::with_capacity(effect.changed.len());
            let mut derivable = true;
            for change in &effect.changed {
                let Some(row) = self
                    .walk
                    .rows
                    .iter()
                    .find(|row| row.reference == change.object)
                else {
                    derivable = false;
                    break;
                };
                let Some(field) = self
                    .walk
                    .system
                    .fields
                    .get(&row.type_key)
                    .and_then(|fields| fields.iter().find(|field| field.name == change.field))
                else {
                    derivable = false;
                    break;
                };
                if !is_scalar_observation_field(&field.value_type) {
                    derivable = false;
                    break;
                }
                let slot = candidate
                    .populations
                    .get(&row.population)
                    .and_then(|objects| objects.get(row.key.as_str()))
                    .and_then(|object| object.fields.get(&field.key))
                    .map(|held| copied(self.walk, held).map(FieldValue::Present))
                    .transpose()?
                    .unwrap_or(FieldValue::Absent);
                overrides.push((change.object.clone(), change.field.clone(), slot));
            }
            if derivable {
                let mut observation = self.walk.observation.as_ref().clone();
                if !overrides.is_empty() {
                    observation.environment = observation
                        .environment
                        .clone()
                        .with_field_overrides(overrides);
                }
                observation
            } else {
                self.candidate_observation(candidate)?
            }
        } else {
            self.candidate_observation(candidate)?
        };
        if let Some(fields) = field_origins {
            if self.walk.diagnostic_origin_constructor.is_none() {
                let indices = self.walk.observation.environment.reference_origin_indices();
                let rows = self.ordinary_origin_rows(&indices, fields)?;
                let delta = {
                    let ctx = self.walk.ctx();
                    indices
                        .with_delta_with_budget(rows, ctx.bounds(), ctx.builder())
                        .map_err(preparation_stop)?
                };
                observation.environment = delta.install(observation.environment);
            }
        }
        if let Some(presence) = self.walk.post_presence {
            let presence = presence(candidate)?;
            observation.environment.set_place_presence(presence);
        }
        Ok(observation)
    }

    /// The observation of `candidate` under the walk's bounds.
    fn candidate_observation(
        &self,
        candidate: &ModelState,
    ) -> Result<Observation, ExpansionFailure> {
        let ctx = self.walk.ctx();
        self.walk
            .system
            .model
            .observation(candidate, state_document(), ctx.bounds(), ctx.builder())
            .map_err(admission_stop)
    }

    /// The observations of the postcondition `info` with `candidate` as
    /// the post-state.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    #[implements("FR-226-AC-13")]
    fn post_observations(
        &self,
        candidate: &ModelState,
        delta: &Delta,
        info: &ClauseInfo,
        field_origins: Option<&[ChosenFieldOrigins<'_>]>,
    ) -> Result<AdmittedObservations, ExpansionFailure> {
        let effect = self.effect_of(candidate, delta)?;
        let post = self.post_observation(candidate, &effect, field_origins)?;
        let value_origins =
            diagnostic_value_origins(self.walk, self.args, self.argument_origins, None)?;
        Ok(AdmittedObservations {
            usage: AdmissionUsage::default(),
            clause: info.identity.clone(),
            current: None,
            pre: Some(self.walk.observation.as_ref().clone()),
            post: Some(post),
            self_object: self.row.reference.clone(),
            self_population: self.self_population.clone().or_else(|| {
                self.walk
                    .observation
                    .environment
                    .population_node(&PopulationKey::from_declaration(&self.row.population))
                    .cloned()
            }),
            invocation: None,
            self_kind: SelfKind::Object,
            receiver_pre: None,
            receiver_post: None,
            parameters: copied_arguments(self.walk, self.args)?,
            value_origins,
            result: None,
            created: effect.created,
            deleted: effect.deleted,
        })
    }

    /// The value `write` of the postcondition `info` computes with
    /// `candidate` as the post-state, and its occurrences.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn computed(
        &self,
        candidate: &ModelState,
        delta: &Delta,
        info: &ClauseInfo,
        write: &CheckedClockCollectionWrite,
        field_origins: Option<&[ChosenFieldOrigins<'_>]>,
    ) -> Result<ComputedCollection, ExpansionFailure> {
        let system = self.walk.system;
        let observations = self.post_observations(candidate, delta, info, field_origins)?;
        // The context borrow ends with this statement: the refusal arm below
        // polls the same context.
        let written = system.evaluator().evaluate_collection_write(
            &info.qualified,
            &observations,
            write.field(),
            write.written(),
            &mut self.walk.ctx(),
        );
        match written {
            Ok(Some(WrittenCollection::Computed {
                value,
                origins,
                occurrences,
            })) => Ok((*value, origins, occurrences)),
            Ok(None) => Err(stop(BROKEN)),
            Err(failure) => {
                if let Some(stopped) = call_failure_stop(failure) {
                    return Err(stopped);
                }
                self.walk
                    .ctx()
                    .bounds()
                    .poll()
                    .map_err(ExpansionFailure::from_stop)?;
                Err(stop(COLLECTION_WRITE))
            }
            Ok(Some(WrittenCollection::ReadsPostState | WrittenCollection::Undecided(_))) => {
                // A cancellation is the route's stop, never a refused write.
                self.walk
                    .ctx()
                    .bounds()
                    .poll()
                    .map_err(ExpansionFailure::from_stop)?;
                Err(stop(COLLECTION_WRITE))
            }
        }
    }

    /// Pair `candidate` with each result and keep it as a successor when some
    /// pair's effective postcondition is true, its effect naming the
    /// collections `written`.
    #[implements("FSpec-FR-804-AC-7", "FSpec-FR-804-AC-8")]
    #[implements("FR-262-AC-14")]
    #[implements("FR-226-AC-7", "FR-226-AC-13", "FR-226-AC-16")]
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    #[implements("FR-226-AC-16")]
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn complete(&self, context: CompletionContext<'_>) -> Result<(), ExpansionFailure> {
        let CompletionContext {
            candidate: (candidate, written),
            delta,
            post_references,
            post_populations,
            field_origins,
            budget,
            contract,
            successors,
            result_independent,
        } = context;
        let mut effect = self.effect_of(&candidate, delta)?;
        effect.written = written;
        let plain = if self.walk.candidate_visitor.is_some() {
            self.application
                .declaration
                .result()
                .map(|result_type| self.walk.value_domain(result_type, post_references))
                .transpose()?
                .flatten()
        } else {
            None
        };
        let ordered = if plain.is_none() {
            self.result_order(post_references, post_populations)?
        } else {
            None
        };
        let count = match (&plain, &ordered) {
            (Some(domain), _) => domain.len(&self.walk.ctx()).map_err(construction_stop)?,
            (None, Some(OrderedResults::Ordinary(values))) => values.len() as u128,
            (None, Some(OrderedResults::Diagnostic(_, order))) => order.len() as u128,
            (None, None) => 1,
        };
        let (ordinary_fields, field_origins) = if self.walk.diagnostic_origin_constructor.is_some()
        {
            (None, field_origins)
        } else {
            (field_origins, None)
        };
        let mut evidence: Option<Evidence> = match field_origins {
            None => None,
            Some(fields) => Some(self.post_observation(&candidate, &effect, Some(&fields))?),
        };
        let mut independent_verdict: Option<Conjunction> = None;
        for pick in 0..count {
            let mut result_origins = None;
            let result = match (&plain, &ordered) {
                (Some(domain), None) => Some(
                    domain
                        .nth(pick, &self.walk.ctx())
                        .map_err(construction_stop)?
                        .ok_or_else(|| stop(BROKEN))?,
                ),
                (None, Some(OrderedResults::Ordinary(values))) => {
                    let held = values
                        .get(usize::try_from(pick).map_err(|_| stop(BROKEN))?)
                        .ok_or_else(|| stop(BROKEN))?;
                    Some(copied(self.walk, held)?)
                }
                (None, Some(OrderedResults::Diagnostic(domain, order))) => {
                    let index = *order
                        .get(usize::try_from(pick).map_err(|_| stop(BROKEN))?)
                        .ok_or_else(|| stop(BROKEN))?;
                    if self.walk.diagnostic_origin_constructor.is_some() {
                        let (value, origins) = self
                            .walk
                            .chosen_origins(domain, index)?
                            .ok_or_else(|| stop(BROKEN))?;
                        result_origins = Some(origins);
                        Some(value)
                    } else {
                        Some(
                            domain
                                .nth(index, &self.walk.ctx())
                                .map_err(construction_stop)?
                                .ok_or_else(|| stop(BROKEN))?,
                        )
                    }
                }
                (None, None) => None,
                (Some(_), Some(_)) => return Err(stop(BROKEN)),
            };
            if self.application.declaration.result().is_some() {
                budget.charge(&mut self.walk.ctx())?;
            }
            let cached = independent_verdict
                .as_ref()
                .and_then(Conjunction::copy_ordinary);
            let verdict = match (cached, result_independent) {
                (Some(verdict), true) => verdict,
                _ => {
                    let verdict = self.post_conjunction(
                        &mut evidence,
                        &candidate,
                        &effect,
                        result.as_ref(),
                        result_origins.as_ref(),
                        ordinary_fields.as_deref(),
                    )?;
                    if result_independent {
                        independent_verdict = verdict.copy_ordinary();
                    }
                    verdict
                }
            };
            match verdict {
                Conjunction::True => {
                    if let Some(visitor) = self.walk.diagnostic_outcome_visitor {
                        visitor(super::walk::DiagnosticOutcome {
                            receiver: &self.row.reference,
                            arguments: self.args,
                            state: &candidate,
                            result: result.as_ref(),
                            result_origins: result_origins.as_ref(),
                            transition: self.transition,
                        })?;
                        continue;
                    }
                    effect.result = result
                        .as_ref()
                        .map(|value| text_of(value, self.walk.system.typing()))
                        .transpose()?;
                    let applied = Applied {
                        transition: self.transition.clone(),
                        state: if let Some(fields) = ordinary_fields.as_deref() {
                            let indices =
                                self.walk.observation.environment.reference_origin_indices();
                            let rows = self.ordinary_origin_rows(&indices, fields)?;
                            let delta = {
                                let ctx = self.walk.ctx();
                                indices
                                    .with_delta_with_budget(rows, ctx.bounds(), ctx.builder())
                                    .map_err(preparation_stop)?
                            };
                            self.walk.state.reached_with_origins(
                                &self.walk.system.observation_owner,
                                candidate.clone(),
                                handler_anchor(&self.application.text),
                                effect.clone(),
                                delta,
                            )
                        } else {
                            self.walk.state.reached(
                                &self.walk.system.observation_owner,
                                candidate.clone(),
                                handler_anchor(&self.application.text),
                                effect.clone(),
                            )
                        },
                        receiver: self.row.reference.clone(),
                        arguments: argument_values(self.walk, self.args)?,
                        result,
                    };
                    if self.walk.candidate_visitor.is_some() {
                        retain_outcome(self.walk, &applied)?;
                        successors.try_reserve(1).map_err(|_| stop(EXHAUSTED))?;
                        successors.push(applied);
                        continue;
                    }
                    match self.walk.result_policy {
                        super::walk::ResultPolicy::FirstResult => {
                            successors.push(applied);
                            return Ok(());
                        }
                        super::walk::ResultPolicy::AllResults => successors.push(applied),
                    }
                }
                Conjunction::DiagnosticUndecided(original) => {
                    return Err(self.walk.stop_diagnostic_clause(original))
                }
                Conjunction::False(_) => {}
                Conjunction::Undecided(undecided) => {
                    // Only retained findings are sorted by transition bytes.
                    let transition_bytes = if self.walk.candidate_visitor.is_some() {
                        &[][..]
                    } else {
                        self.transition_bytes
                            .get_or_init(|| key_findings::bytes(self.walk, self.transition))
                            .as_deref()
                            .map_err(Clone::clone)?
                    };
                    let state_key = if self.walk.diagnostic_value_constructor.is_some() {
                        key_findings::candidate_key(self.walk, &candidate)?
                    } else {
                        match self.walk.key_policy {
                            Some(policy) => policy.key(self.walk.system, &candidate),
                            None => key::canonical_state_key(
                                &encode::model_key(
                                    &self.walk.system.model,
                                    &candidate,
                                    self.walk.system.typing(),
                                ),
                                identity_limits(),
                            )
                            .map_err(|_| stop(BROKEN)),
                        }?
                    };
                    for (index, (clause, _outcome)) in undecided.iter().enumerate() {
                        let evaluation =
                            super::SharedClauseOutcome::from_owner(Arc::clone(&undecided), index);
                        if self.walk.candidate_visitor.is_some() {
                            self.walk.visit(super::NativeCandidateEvent::Undetermined {
                                transition: self.transition,
                                clause,
                                outcome: evaluation,
                            })?;
                            continue;
                        }
                        if self.walk.diagnostic_value_constructor.is_some() {
                            key_findings::push(
                                self.walk,
                                contract,
                                self.transition,
                                transition_bytes,
                                Some(&state_key),
                                clause.clone(),
                                evaluation,
                            )?;
                            continue;
                        }
                        super::key_budget::reserve(self.walk.key_policy, contract, 1)?;
                        contract.push(ContractFinding {
                            transition: transition_bytes.to_vec(),
                            candidate: Some(super::key_budget::copy_bytes(
                                self.walk.key_policy,
                                state_key.as_bytes(),
                            )?),
                            clause: clause.clone(),
                            finding: ModelFinding::ContractUndetermined {
                                transition: self.transition.clone(),
                                candidate: Some(crate::simulation::StateKey::from_canonical_bytes(
                                    super::key_budget::copy_bytes(
                                        self.walk.key_policy,
                                        state_key.as_bytes(),
                                    )?,
                                )),
                                clause: clause.clone(),
                                evaluation,
                            },
                            case: Some(Box::new(FindingCase {
                                receiver: self.row.reference.clone(),
                                arguments: argument_values(self.walk, self.args)?,
                                post: Some((
                                    candidate.clone(),
                                    result
                                        .as_ref()
                                        .map(|value| copied(self.walk, value))
                                        .transpose()?,
                                )),
                            })),
                        });
                    }
                }
            }
        }
        Ok(())
    }
}

/// Finite, directly solved values for a float assignment. Numeric equality
/// admits both signed zero encodings, while nonzero values retain their exact
/// IEEE representation.
fn solved_float_values(value: filament_exact::IeeeValue) -> Vec<Value> {
    if value.bits() & float_magnitude_mask(value.width()) != 0 {
        return vec![Value::Float(value)];
    }
    match value.width() {
        IeeeWidth::Binary32 => vec![
            Value::Float(IeeeValue::binary32(0)),
            Value::Float(IeeeValue::binary32(1 << 31)),
        ],
        IeeeWidth::Binary64 => vec![
            Value::Float(IeeeValue::binary64(0)),
            Value::Float(IeeeValue::binary64(1 << 63)),
        ],
    }
}

fn float_magnitude_mask(width: IeeeWidth) -> u64 {
    match width {
        IeeeWidth::Binary32 => 0x7fff_ffff,
        IeeeWidth::Binary64 => 0x7fff_ffff_ffff_ffff,
    }
}

/// Probe values used only to ask the frame decision whether a float or decimal field can
/// change. Candidate values still come from the postcondition's solved value.
fn float_probe_values(
    walk: &Walk<'_, '_, '_>,
    value_type: &ValueType,
    current: Option<&Value>,
) -> Result<Vec<Value>, ExpansionFailure> {
    if let ValueType::Decimal(decimal_type) = value_type {
        // A decimal type has no enumerable domain; its two coefficient
        // bounds at the least scale are members that differ from each other.
        let mut probes = Vec::new();
        probes
            .try_reserve_exact(2)
            .map_err(|_| room_stop::<Value>(2))?;
        for coefficient in [decimal_type.lower(), decimal_type.upper()] {
            let coefficient = narrowing_integer_copy(&NarrowScope::Walk(walk), coefficient)?;
            let ctx = walk.ctx();
            let value = Value::Decimal(
                filament_exact::Decimal::from_coefficient(
                    coefficient,
                    decimal_type.min_scale(),
                    ctx.bounds(),
                )
                .map_err(ExpansionFailure::from_stop)?,
            );
            if current.is_none_or(|held| !values_equal(held, &value)) {
                probes.push(value);
            }
        }
        return Ok(probes);
    }
    let ValueType::Float(float_type) = value_type else {
        return Ok(Vec::new());
    };
    let zero = match float_type.width() {
        IeeeWidth::Binary32 => IeeeValue::binary32(0),
        IeeeWidth::Binary64 => IeeeValue::binary64(0),
    };
    let one = match float_type.width() {
        IeeeWidth::Binary32 => IeeeValue::binary32(0x3f80_0000),
        IeeeWidth::Binary64 => IeeeValue::binary64(0x3ff0_0000_0000_0000),
    };
    let values = [Value::Float(zero), Value::Float(one)];
    Ok(values
        .into_iter()
        .filter(|value| current.is_none_or(|held| !values_equal(held, value)))
        .collect())
}

/// Bound the retained outcome collection before allocating another entry.
/// This is one implicit sequence per invocation: its highwater size includes
/// the sequence root, each state/population/object container, every field value
/// occurrence and each result. ValueOccurrences bounds that one collection, and
/// the occurrences retained so far accumulate over the invocation. Duplicate raw
/// outcomes count until deduplication, so sorting cannot hide retained memory.
fn retain_outcome(walk: &Walk<'_, '_, '_>, next: &Applied) -> Result<(), ExpansionFailure> {
    let scope = NarrowScope::Walk(walk);
    let add = |left: &Integer, right: &Integer| narrowing_integer_add(&scope, left, right);
    let occurrences_of = |value: &Value| -> Result<Integer, ExpansionFailure> {
        let ctx = walk.ctx();
        value.occ(ctx.bounds()).map_err(ExpansionFailure::from_stop)
    };
    let one = Integer::one();
    let mut next_size = Integer::from(2_i64);
    for argument in &next.arguments {
        next_size = add(&next_size, &occurrences_of(argument)?)?;
    }
    for objects in next.state.state().populations.values() {
        next_size = add(&next_size, &one)?;
        for object in objects.values() {
            next_size = add(&next_size, &one)?;
            for value in object.fields.values() {
                next_size = add(&next_size, &occurrences_of(value)?)?;
            }
        }
    }
    if let Some(result) = &next.result {
        next_size = add(&next_size, &occurrences_of(result)?)?;
    }
    let size = add(&walk.retained_occurrences.borrow(), &next_size)?;
    let ctx = walk.ctx();
    let bound = ctx.bounds().limits().value_occurrences;
    if size.to_u64().is_none_or(|size| size > bound) {
        return Err(ExpansionFailure::from_stop(
            filament_exact::Stop::ValueLimit {
                limit: filament_exact::LimitKind::ValueOccurrences,
                bound,
                needed: size.to_u64().map_or(
                    filament_exact::Needed::Unrepresentable,
                    filament_exact::Needed::Exact,
                ),
            },
        ));
    }
    drop(ctx);
    walk.retained_occurrences.replace(size);
    Ok(())
}

/// `objects` as the frame decision reads them. The carrier changes only
/// through the granted collection writes in `collection_writes`.
fn frame_objects(objects: &StateObjects, snapshot_shapes: bool) -> Vec<FrameObject<'_, &Value>> {
    objects
        .iter()
        .map(|(key, object)| FrameObject {
            object: key.as_ref(),
            type_identity: object.type_identity.clone(),
            fields: if snapshot_shapes {
                object
                    .fields
                    .iter()
                    .filter(|(field, _)| field.package != super::clock_size::SHAPE_CELL_PACKAGE)
                    .map(|(field, value)| (field.clone(), &**value))
                    .collect()
            } else {
                object
                    .fields
                    .iter()
                    .map(|(field, value)| (field.clone(), &**value))
                    .collect()
            },
        })
        .collect()
}

/// Whether candidate references name present objects or declared clock places
/// owned by those objects. The frame decision still checks each field's type.
#[implements("FR-120-AC-3")]
fn is_closed(
    candidate: &ModelState,
    references: &[ObjectReference],
    system: &ModelSystem<'_>,
    ctx: &EvalContext<'_>,
) -> Result<bool, ExpansionFailure> {
    let mut named = Vec::new();
    for object in candidate
        .populations
        .values()
        .flat_map(|objects| objects.values())
    {
        for value in object.fields.values() {
            collect_references(value, &mut named, ctx.bounds(), ctx.builder())?;
        }
    }
    // Most candidates name no object: the set of present references is built
    // only when one does.
    if named.is_empty() {
        return Ok(true);
    }
    let present: BTreeSet<&ObjectReference> = references.iter().collect();
    let clocks = match system.input.clock_declarations {
        Some(table) => {
            fsl_semantics::model::clock_reference::DeclaredClockPlaces::with_declaration_table(
                table,
            )
        }
        None => fsl_semantics::model::clock_reference::DeclaredClockPlaces::new(),
    };
    for reference in named {
        if present.contains(reference) {
            continue;
        }
        let mut owned = false;
        for owner in references {
            if clocks
                .contains(reference, owner, system.types, ctx.bounds(), ctx.builder())
                .map_err(ExpansionFailure::from_stop)?
            {
                owned = true;
                break;
            }
        }
        if !owned {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Every object reference `value` holds, in pre-order.
///
/// The values are visited from an explicit heap stack, so a value of any
/// nesting depth uses a fixed native stack.
pub(super) fn collect_references<'v>(
    value: &'v Value,
    out: &mut Vec<&'v ObjectReference>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), ExpansionFailure> {
    let mut pending = vec![value];
    while let Some(value) = pending.pop() {
        // Children are pushed in reverse, so the first child is visited next.
        let first_child = pending.len();
        match value {
            Value::Reference(reference) => out.push(reference),
            Value::Option(option) => pending.extend(option.payload()),
            Value::Collection(collection) => pending.extend(collection.elements()),
            Value::Map(map) => {
                let Some(entries) = crate::value::ordered_map_entries(map, bounds, storage)
                    .map_err(ExpansionFailure::from_stop)?
                else {
                    return Err(stop(BROKEN));
                };
                pending.extend(entries.into_iter().map(|(_, value)| value));
            }
            Value::Boolean(_)
            | Value::Integer(_)
            | Value::Rational(_)
            | Value::Decimal(_)
            | Value::Float(_)
            | Value::Quantity(_)
            | Value::Text(_)
            | Value::String(_)
            | Value::Bytes(_)
            | Value::JsonObject(_)
            | Value::Uuid(_)
            | Value::Timestamp(_)
            | Value::Enum(_)
            | Value::ClockReference(_)
            | Value::Population(_)
            | Value::UnavailableSequenceOccurrence
            | Value::Composite(_)
            | Value::Union(_) => {}
        }
        pending[first_child..].reverse();
    }
    Ok(())
}

/// A collection write that cannot be computed from the pre-state (FR-230
/// "Collection-valued writes"): the step is refused, never dropped.
pub(crate) const COLLECTION_WRITE: CatalogCode =
    CatalogCode::new("unsupported_construct", "collection-write-not-computed");

/// The provenance of each slot of `value`: the `k`-th slot equal to a value
/// is the `k`-th occurrence equal to it, so a `Set` or `OrderedSet` keeps
/// the first of equal occurrences and a `Bag` or `Sequence` keeps them all,
/// by value and never by spelling. `None` when a slot is no occurrence.
fn slot_provenance(
    value: &Value,
    mut occurrences: Vec<(Value, Provenance)>,
) -> Option<Vec<Provenance>> {
    let Value::Collection(collection) = value else {
        return None;
    };
    collection
        .elements()
        .iter()
        .map(|element| {
            let position = occurrences
                .iter()
                .position(|(occurrence, _)| values_equal(occurrence, element))?;
            Some(occurrences.remove(position).1)
        })
        .collect()
}

#[cfg(test)]
mod clock_reference_tests {
    use super::collect_references;
    use crate::test_clock_reference::clock_reference;
    use ix_trace_rs::trace;

    /// FR-230-AC-71: a clock-place reference is not an `ObjectReference`, so
    /// the collector gathers nothing from it.
    #[trace("FR-230-AC-71", "TC-3084")]
    #[test]
    fn a_clock_reference_collects_no_object_reference() {
        let value = clock_reference();
        let bounds = super::test_context::bounds();
        let ctx = super::test_context::root(&bounds);
        let mut out = Vec::new();
        collect_references(&value, &mut out, ctx.bounds(), ctx.builder()).expect("a leaf value");
        assert!(out.is_empty());
    }
}

/// Nested values for the tests that compare the model's value walks with
/// the recursive bodies they replaced, and for their deep cases.
#[cfg(test)]
pub(super) mod shapes {
    use filament_exact::{
        CollectionKind, CollectionType, FieldValue, Integer, MapType, ObjectId, ObjectReference,
        Value, ValueType,
    };

    /// A deterministic xorshift generator.
    pub(in crate::simulation::model) struct Rng(pub(in crate::simulation::model) u64);

    impl Rng {
        /// A number below `bound`.
        pub(in crate::simulation::model) fn below(&mut self, bound: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            usize::try_from(self.0 % u64::try_from(bound).expect("bound fits"))
                .expect("below a usize bound")
        }
    }

    /// A reference to the object `key` in the fixture universe `universe`.
    pub(in crate::simulation::model) fn reference(universe: &[u8], key: &str) -> ObjectReference {
        let (bounds, storage) = crate::test_support::context();
        ObjectReference::construct(
            crate::test_ids::universe_id(universe),
            crate::test_ids::effective_id(b"Thing"),
            crate::test_support::built(ObjectId::construct(key.to_owned(), &bounds, &storage)),
        )
    }

    /// The type a fixture value conforms to: leaves by kind, containers by
    /// the type they were formed with.
    pub(in crate::simulation::model) fn type_of(value: &Value) -> ValueType {
        let (bounds, storage) = crate::test_support::context();
        match value {
            Value::Boolean(_) => ValueType::Boolean,
            Value::Integer(_) => ValueType::Integer,
            Value::ClockReference(_) => ValueType::ClockReference,
            Value::Reference(reference) => ValueType::Reference(reference.object_type().clone()),
            Value::Composite(composite) => ValueType::Composite(composite.declaration().clone()),
            Value::Option(option) => crate::test_support::built(ValueType::option(
                crate::test_support::copy_type(option.payload_type()),
                &bounds,
                &storage,
            )),
            Value::Collection(collection) => crate::test_support::built(ValueType::collection(
                crate::test_support::built(
                    collection.collection_type().checked_copy(&bounds, &storage),
                ),
                &bounds,
                &storage,
            )),
            Value::Map(map) => crate::test_support::built(ValueType::map(
                crate::test_support::built(map.map_type().checked_copy(&bounds, &storage)),
                &bounds,
                &storage,
            )),
            other => panic!("no fixture type for {other:?}"),
        }
    }

    /// `elements` that share the first element's type, with that type
    /// (Boolean when there is none): a collection admits one element type.
    fn uniform(elements: Vec<Value>) -> (ValueType, Vec<Value>) {
        let Some(first) = elements.first() else {
            return (ValueType::Boolean, elements);
        };
        let element = type_of(first);
        let kept = elements
            .into_iter()
            .filter(|value| type_of(value) == element)
            .collect();
        (element, kept)
    }

    /// A random value at most `depth` containers deep: options, sequences,
    /// sets, bags, maps and records, with leaves drawn by `leaf`.
    pub(in crate::simulation::model) fn value(
        rng: &mut Rng,
        depth: usize,
        leaf: &mut dyn FnMut(&mut Rng) -> Value,
    ) -> Value {
        let choice = if depth == 0 { 0 } else { rng.below(6) };
        match choice {
            1 => {
                let payload = if rng.below(4) == 0 {
                    None
                } else {
                    Some(value(rng, depth - 1, leaf))
                };
                let payload_type = payload.as_ref().map_or(ValueType::Boolean, type_of);
                crate::test_support::option(payload_type, payload)
            }
            2 => {
                let kind = [
                    CollectionKind::Sequence,
                    CollectionKind::Set,
                    CollectionKind::Bag,
                ][rng.below(3)];
                let count = rng.below(4);
                let (element, elements) =
                    uniform((0..count).map(|_| value(rng, depth - 1, leaf)).collect());
                // A set or bag orders its elements by canonical key, which only
                // a scalar element has here.
                let kind = if matches!(element, ValueType::Boolean | ValueType::Integer) {
                    kind
                } else {
                    CollectionKind::Sequence
                };
                crate::test_support::collection(CollectionType::new(kind, element, None), elements)
            }
            3 => {
                let count = rng.below(4);
                // Keys in descending order, so a walk that sorts them visits
                // the values in another order than one that does not.
                let (values_type, values) =
                    uniform((0..count).map(|_| value(rng, depth - 1, leaf)).collect());
                let entries = (0..values.len())
                    .rev()
                    .zip(values)
                    .map(|(key, value)| {
                        (
                            Value::Integer(Integer::from(i64::try_from(key).expect("small"))),
                            value,
                        )
                    })
                    .collect();
                crate::test_support::map(
                    MapType::new(ValueType::Integer, values_type, None)
                        .expect("an integer key is a leaf"),
                    entries,
                )
                .expect("distinct integer keys")
            }
            4 => {
                let count = rng.below(4);
                let slots: Vec<FieldValue> = (0..count)
                    .map(|_| match rng.below(4) {
                        0 => FieldValue::Absent,
                        1 => FieldValue::Null,
                        _ => FieldValue::Present(value(rng, depth - 1, leaf)),
                    })
                    .collect();
                crate::test_support::composite(crate::test_ids::node_key(b"record"), slots.into())
            }
            _ => leaf(rng),
        }
    }

    /// `leaf` under `depth` options.
    pub(in crate::simulation::model) fn option_chain(depth: usize, leaf: Value) -> Value {
        let mut value = leaf;
        for _ in 0..depth {
            value = crate::test_support::option(ValueType::Boolean, Some(value));
        }
        value
    }

    /// `leaf` under `depth` one-element sequences.
    ///
    /// Each layer's element type is the type the layer below was formed with,
    /// moved rather than copied, so building the chain costs one type node a
    /// layer.
    pub(in crate::simulation::model) fn sequence_chain(depth: usize, leaf: Value) -> Value {
        let bounds = filament_exact::Bounds::new(
            filament_exact::ValueLimits {
                value_occurrences: 10_000_000,
                ..crate::test_support::value_limits()
            },
            filament_exact::Cancel::new(),
        );
        let mut element = type_of(&leaf);
        let mut value = leaf;
        for _ in 0..depth {
            let storage =
                filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1 << 32);
            let sequence = CollectionType::new(CollectionKind::Sequence, element, None);
            value = crate::test_support::completed(filament_exact::form_collection(
                &sequence,
                vec![value],
                &bounds,
                &storage,
            ));
            element =
                crate::test_support::built(ValueType::collection(sequence, &bounds, &storage));
        }
        value
    }

    /// Runs `run` on a thread with a 512 KiB stack and returns its value.
    pub(in crate::simulation::model) fn on_small_stack<T: Send + 'static>(
        run: impl FnOnce() -> T + Send + 'static,
    ) -> T {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(run)
            .expect("the thread starts")
            .join()
            .expect("no stack overflow on a 512 KiB stack")
    }
}

#[cfg(test)]
mod collect_references_tests {
    use super::shapes::{self, on_small_stack, Rng};
    use super::{collect_references, stop, ExpansionFailure, BROKEN};
    use filament_exact::{ObjectReference, Value};
    use ix_trace_rs::trace;

    /// The recursive body [`collect_references`] replaced.
    fn recursive<'v>(
        value: &'v Value,
        out: &mut Vec<&'v ObjectReference>,
    ) -> Result<(), ExpansionFailure> {
        match value {
            Value::Reference(reference) => out.push(reference),
            Value::Option(option) => {
                if let Some(payload) = option.payload() {
                    recursive(payload, out)?;
                }
            }
            Value::Collection(collection) => {
                for element in collection.elements() {
                    recursive(element, out)?;
                }
            }
            Value::Map(map) => {
                let bounds = super::test_context::bounds();
                let ctx = super::test_context::root(&bounds);
                let entries = crate::value::ordered_map_entries(map, ctx.bounds(), ctx.builder())
                    .map_err(ExpansionFailure::from_stop)?;
                let Some(entries) = entries else {
                    return Err(stop(BROKEN));
                };
                for (_, value) in entries {
                    recursive(value, out)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn leaf(rng: &mut Rng) -> Value {
        match rng.below(3) {
            0 => Value::Boolean(true),
            _ => Value::Reference(shapes::reference(b"u", &format!("k{}", rng.below(50)))),
        }
    }

    /// The references gathered, in order, equal the recursive body's on
    /// random nested values (options, collections, maps sorted by key, and
    /// records, which are not followed).
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn collect_references_matches_the_recursive_body() {
        let mut rng = Rng(0x2545_F491_4F6C_DD1D);
        let bounds = super::test_context::bounds();
        let ctx = super::test_context::root(&bounds);
        let mut found = 0;
        for _ in 0..4000 {
            let depth = 1 + rng.below(8);
            let value = shapes::value(&mut rng, depth, &mut leaf);
            let (mut expected, mut actual) = (Vec::new(), Vec::new());
            let expected_result = recursive(&value, &mut expected);
            assert_eq!(
                collect_references(&value, &mut actual, ctx.bounds(), ctx.builder()),
                expected_result
            );
            assert_eq!(actual, expected);
            found += actual.len();
        }
        assert!(found > 1000, "the generator produces references: {found}");
    }

    /// A reference under 100,000 options and one under 100,000 sequences are
    /// found on a 512 KiB stack.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn collect_references_takes_a_100000_deep_value_on_a_small_stack() {
        on_small_stack(|| {
            let bounds = super::test_context::bounds();
            let ctx = super::test_context::root(&bounds);
            let target = shapes::reference(b"u", "deep");
            for value in [
                shapes::option_chain(100_000, Value::Reference(target.clone())),
                shapes::sequence_chain(100_000, Value::Reference(target.clone())),
            ] {
                let mut out = Vec::new();
                collect_references(&value, &mut out, ctx.bounds(), ctx.builder())
                    .expect("no map to order");
                assert_eq!(out, [&target]);
            }
        });
    }
}

impl ModelSystem<'_> {
    /// Rebuild the FR-120 step effect from a completed candidate state. This
    /// preserves the same reference and field ordering in both expansion paths.
    #[implements("FR-120-AC-11")]
    pub(super) fn native_effect_for_candidate(
        &self,
        pre: &ModelState,
        candidate: &ModelState,
        created: &[(DeclarationKey, String)],
        deleted: &[(DeclarationKey, String)],
        ctx: &EvalContext<'_>,
    ) -> Result<StepEffect, ExpansionFailure> {
        let reference = |state: &ModelState,
                         population: &DeclarationKey,
                         key: &str,
                         ctx: &EvalContext<'_>| {
            state
                .populations
                .get(population)
                .and_then(|objects| objects.get(key))
                .ok_or_else(|| stop(BROKEN))
                .and_then(|object| {
                    self.model
                        .object_reference(&object.type_identity, key, ctx.bounds(), ctx.builder())
                        .map_err(admission_stop)
                })
        };
        let mut created_refs = created
            .iter()
            .map(|(population, key)| reference(candidate, population, key, ctx))
            .collect::<Result<Vec<_>, _>>()?;
        let mut deleted_refs = deleted
            .iter()
            .map(|(population, key)| reference(pre, population, key, ctx))
            .collect::<Result<Vec<_>, _>>()?;
        created_refs.sort();
        deleted_refs.sort();

        let mut changed = Vec::new();
        for (population, objects) in &pre.populations {
            for (key, before) in objects.iter() {
                let Some(after) = candidate
                    .populations
                    .get(population)
                    .and_then(|survivors| survivors.get(key))
                else {
                    continue;
                };
                let fields = self
                    .fields
                    .get(&before.type_identity)
                    .ok_or_else(|| stop(BROKEN))?;
                for field in fields.iter() {
                    let (left, right) =
                        (before.fields.get(&field.key), after.fields.get(&field.key));
                    let same = match (left, right) {
                        (None, None) => true,
                        (Some(left), Some(right)) => values_equal(left, right),
                        (Some(_), None) | (None, Some(_)) => false,
                    };
                    if same {
                        continue;
                    }
                    changed.push(FieldChange {
                        object: reference(pre, population, key, ctx)?,
                        field: field.name.clone(),
                        pre: left
                            .map(|value| text_of(value, self.typing()))
                            .transpose()?,
                        post: right
                            .map(|value| text_of(value, self.typing()))
                            .transpose()?,
                    });
                }
            }
        }
        changed.sort_by(|left, right| left.object.cmp(&right.object));
        Ok(StepEffect {
            created: created_refs,
            deleted: deleted_refs,
            changed,
            result: None,
            written: Vec::new(),
        })
    }
}
