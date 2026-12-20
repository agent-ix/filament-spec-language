// SPDX-License-Identifier: AGPL-3.0-or-later
//! Strong equality of the original retained native evidence, without cloning
//! payloads, rendering identities or changing the retention ledger.
//!
//! Every comparison step polls the owner's cancellation; the comparison's own
//! pending stack is reserved from the owner's workspace while it runs.

use filament_exact::{
    EffectiveId, FieldValue, Integer, NodeKey, StorageLease, TextProvenance, Value, ValueArc,
    ValueType,
};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
use fsl_foundation::diagnostic::DiagnosticFrameError;
use ix_trace_rs::implements;

use super::super::admission::ProjectionStop;
use crate::simulation::model::ModelKeyError;
use fsl_foundation::diagnostic::EncodingRefusal;

pub(super) struct Comparison<'owner> {
    owner: &'owner DiagnosticBudget,
    held: Option<StorageLease>,
}

impl<'owner> Comparison<'owner> {
    pub(super) fn new(owner: &'owner DiagnosticBudget) -> Self {
        Self { owner, held: None }
    }

    /// Observe the owner's cancellation and deadline before the next step.
    fn poll(&mut self) -> Result<(), ProjectionStop> {
        self.owner
            .bounds()
            .poll()
            .map_err(|stop| ProjectionStop::Owned(BudgetStop::from(stop)))
    }

    /// Reserve room for `additional` more entries of `values` from the
    /// owner's workspace, held until the comparison ends.
    #[implements("FR-226-AC-13")]
    fn room<T>(&mut self, values: &mut Vec<T>, additional: usize) -> Result<(), ProjectionStop> {
        self.poll()?;
        let required = values.len().checked_add(additional).ok_or_else(overflow)?;
        if required <= values.capacity() {
            return Ok(());
        }
        let requested = required
            .checked_mul(std::mem::size_of::<T>())
            .ok_or_else(overflow)?;
        let grown = (required - values.capacity())
            .checked_mul(std::mem::size_of::<T>())
            .and_then(|bytes| u64::try_from(bytes).ok())
            .ok_or_else(overflow)?;
        let lease = self
            .owner
            .workspace()
            .reserve(grown)
            .map_err(|stop| ProjectionStop::Owned(BudgetStop::from(stop)))?;
        match self.held.as_mut() {
            Some(held) => held.merge(lease).map_err(|_| overflow())?,
            None => self.held = Some(lease),
        }
        if values.try_reserve_exact(additional).is_err() {
            return Err(ProjectionStop::Native(ModelKeyError::Encoding(
                EncodingRefusal::Allocation { requested },
            )));
        }
        Ok(())
    }

    #[implements("FR-226-AC-13")]
    fn push<'a>(
        &mut self,
        pending: &mut Vec<(&'a Value, &'a Value)>,
        left: &'a Value,
        right: &'a Value,
    ) -> Result<(), ProjectionStop> {
        self.room(pending, 1)?;
        pending.push((left, right));
        Ok(())
    }

    pub(super) fn text(&mut self, left: &str, right: &str) -> Result<bool, ProjectionStop> {
        self.poll()?;
        Ok(left == right)
    }

    pub(super) fn node(&mut self, left: &NodeKey, right: &NodeKey) -> Result<bool, ProjectionStop> {
        crate::value::native_frame_keys_equal(left, right, self.owner).map_err(frame_stop)
    }

    pub(super) fn effective(
        &mut self,
        left: &EffectiveId,
        right: &EffectiveId,
    ) -> Result<bool, ProjectionStop> {
        self.poll()?;
        Ok(left == right)
    }

    fn integer(&mut self, left: &Integer, right: &Integer) -> Result<bool, ProjectionStop> {
        self.poll()?;
        Ok(left == right)
    }

    pub(super) fn types(
        &mut self,
        left: &ValueType,
        right: &ValueType,
    ) -> Result<bool, ProjectionStop> {
        self.poll()?;
        // The native equality is its original allocation-free chain walk.
        Ok(left == right)
    }

    fn children<'a>(
        &mut self,
        pending: &mut Vec<(&'a Value, &'a Value)>,
        left: &'a [Value],
        right: &'a [Value],
    ) -> Result<bool, ProjectionStop> {
        self.poll()?;
        if left.len() != right.len() {
            return Ok(false);
        }
        let mut pairs = left.iter().zip(right).rev();
        loop {
            self.poll()?;
            let Some((left, right)) = pairs.next() else {
                break;
            };
            self.push(pending, left, right)?;
        }
        Ok(true)
    }

    pub(super) fn values(&mut self, left: &Value, right: &Value) -> Result<bool, ProjectionStop> {
        let mut pending = Vec::new();
        self.push(&mut pending, left, right)?;
        loop {
            self.poll()?;
            let Some((left, right)) = pending.pop() else {
                return Ok(true);
            };
            self.poll()?;
            let equal = match (left, right) {
                (Value::UnavailableSequenceOccurrence, Value::UnavailableSequenceOccurrence) => {
                    true
                }
                (Value::Boolean(left), Value::Boolean(right)) => left == right,
                (Value::Integer(left), Value::Integer(right)) => self.integer(left, right)?,
                (Value::Rational(left), Value::Rational(right)) => {
                    self.poll()?;
                    left == right
                }
                (Value::Decimal(left), Value::Decimal(right)) => {
                    self.poll()?;
                    left.representation().scale() == right.representation().scale()
                        && left.normalized().scale() == right.normalized().scale()
                        && self.integer(
                            left.representation().coefficient(),
                            right.representation().coefficient(),
                        )?
                        && self.integer(
                            left.normalized().coefficient(),
                            right.normalized().coefficient(),
                        )?
                }
                (Value::Float(left), Value::Float(right)) => left == right,
                (Value::Quantity(left), Value::Quantity(right)) => {
                    self.poll()?;
                    left == right
                }
                (Value::Text(left), Value::Text(right)) => {
                    self.poll()?;
                    if left.text_type() != right.text_type()
                        || !self.text(left.payload().as_str(), right.payload().as_str())?
                        || !self.text(left.retained(), right.retained())?
                    {
                        return Ok(false);
                    }
                    match (left.payload().provenance(), right.payload().provenance()) {
                        (TextProvenance::Runtime, TextProvenance::Runtime) => true,
                        (
                            TextProvenance::SourceLiteral(left),
                            TextProvenance::SourceLiteral(right),
                        ) => self.text(left, right)?,
                        (TextProvenance::Runtime | TextProvenance::SourceLiteral(_), _) => false,
                    }
                }
                (Value::String(left), Value::String(right)) => self.text(left, right)?,
                (Value::Bytes(left), Value::Bytes(right)) => {
                    self.poll()?;
                    if left.len() != right.len() {
                        false
                    } else {
                        self.poll()?;
                        left.as_slice() == right.as_slice()
                    }
                }
                (Value::JsonObject(left), Value::JsonObject(right)) => {
                    self.text(left.canonical_text(), right.canonical_text())?
                }
                (Value::ClockReference(left), Value::ClockReference(right)) => {
                    self.node(left.universe().root_type(), right.universe().root_type())?
                        && self.text(left.text(), right.text())?
                }
                (Value::Uuid(left), Value::Uuid(right)) => left == right,
                (Value::Timestamp(left), Value::Timestamp(right)) => left == right,
                (Value::Enum(left), Value::Enum(right)) => {
                    self.poll()?;
                    left == right
                }
                (Value::Population(left), Value::Population(right)) => {
                    self.node(left.node(), right.node())?
                }
                (Value::Option(left), Value::Option(right)) => {
                    self.poll()?;
                    if ValueArc::ptr_eq(left, right) {
                        continue;
                    }
                    if !self.types(left.payload_type(), right.payload_type())? {
                        return Ok(false);
                    }
                    match (left.payload(), right.payload()) {
                        (Some(left), Some(right)) => {
                            self.push(&mut pending, left, right)?;
                            true
                        }
                        (None, None) => true,
                        (Some(_) | None, _) => false,
                    }
                }
                (Value::Composite(left), Value::Composite(right)) => {
                    self.poll()?;
                    if ValueArc::ptr_eq(left, right) {
                        continue;
                    }
                    if !self.node(left.declaration(), right.declaration())?
                        || left.slots().len() != right.slots().len()
                    {
                        return Ok(false);
                    }
                    let mut pairs = left.slots().iter().zip(right.slots()).rev();
                    loop {
                        self.poll()?;
                        let Some((left, right)) = pairs.next() else {
                            break;
                        };
                        match (left, right) {
                            (FieldValue::Present(left), FieldValue::Present(right)) => {
                                self.push(&mut pending, left, right)?
                            }
                            (FieldValue::Absent, FieldValue::Absent)
                            | (FieldValue::Null, FieldValue::Null) => {}
                            (FieldValue::Present(_) | FieldValue::Absent | FieldValue::Null, _) => {
                                return Ok(false)
                            }
                        }
                    }
                    true
                }
                (Value::Union(left), Value::Union(right)) => {
                    self.poll()?;
                    if ValueArc::ptr_eq(left, right) {
                        continue;
                    }
                    self.node(left.declaration(), right.declaration())?
                        && self.node(left.variant().owner(), right.variant().owner())?
                        && self.text(left.variant().case(), right.variant().case())?
                        && self.text(left.member().identifier(), right.member().identifier())?
                        && self.children(&mut pending, left.payload(), right.payload())?
                }
                (Value::Collection(left), Value::Collection(right)) => {
                    self.poll()?;
                    if ValueArc::ptr_eq(left, right) {
                        continue;
                    }
                    self.poll()?;
                    left.collection_type() == right.collection_type()
                        && self.children(&mut pending, left.elements(), right.elements())?
                }
                (Value::Map(left), Value::Map(right)) => {
                    self.poll()?;
                    if ValueArc::ptr_eq(left, right) {
                        continue;
                    }
                    self.poll()?;
                    if left.map_type().bound() != right.map_type().bound()
                        || !self.types(left.map_type().key(), right.map_type().key())?
                        || !self.types(left.map_type().values(), right.map_type().values())?
                        || left.entries().len() != right.entries().len()
                    {
                        return Ok(false);
                    }
                    let mut pairs = left.entries().iter().zip(right.entries()).rev();
                    loop {
                        self.poll()?;
                        let Some(((lk, lv), (rk, rv))) = pairs.next() else {
                            break;
                        };
                        self.push(&mut pending, lv, rv)?;
                        self.push(&mut pending, lk, rk)?;
                    }
                    true
                }
                (Value::Reference(left), Value::Reference(right)) => {
                    self.node(left.universe().root_type(), right.universe().root_type())?
                        && self.effective(left.object_type(), right.object_type())?
                        && self.text(left.object().as_str(), right.object().as_str())?
                }
                (
                    Value::UnavailableSequenceOccurrence
                    | Value::Boolean(_)
                    | Value::Integer(_)
                    | Value::Rational(_)
                    | Value::Decimal(_)
                    | Value::Float(_)
                    | Value::Quantity(_)
                    | Value::Text(_)
                    | Value::String(_)
                    | Value::Bytes(_)
                    | Value::JsonObject(_)
                    | Value::ClockReference(_)
                    | Value::Uuid(_)
                    | Value::Timestamp(_)
                    | Value::Enum(_)
                    | Value::Population(_)
                    | Value::Option(_)
                    | Value::Composite(_)
                    | Value::Union(_)
                    | Value::Collection(_)
                    | Value::Map(_)
                    | Value::Reference(_),
                    _,
                ) => false,
            };
            if !equal {
                return Ok(false);
            }
        }
    }
}

fn frame_stop(original: DiagnosticFrameError) -> ProjectionStop {
    match original {
        DiagnosticFrameError::Budget(original) => ProjectionStop::Owned(original),
        DiagnosticFrameError::Allocation { requested } => {
            ProjectionStop::Native(ModelKeyError::Encoding(EncodingRefusal::Allocation {
                requested,
            }))
        }
        DiagnosticFrameError::SizeOverflow => overflow(),
        DiagnosticFrameError::Fault(original) => ProjectionStop::Fault(original),
    }
}
fn overflow() -> ProjectionStop {
    ProjectionStop::Native(ModelKeyError::SizeOverflow)
}
pub(super) fn broken() -> ProjectionStop {
    ProjectionStop::Fault(filament_semantic_value::catalog::InternalFault::new(
        "diagnostic-history-proof",
        "a-proof-value-root-is-retained",
    ))
}

impl fsl_semantics::model::object_environment::ReferenceOriginComparison for Comparison<'_> {
    type Error = ProjectionStop;
    fn visit(&mut self) -> Result<(), Self::Error> {
        self.poll()
    }
    fn text_equal(&mut self, left: &str, right: &str) -> Result<bool, Self::Error> {
        self.text(left, right)
    }
    fn node_equal(&mut self, left: &NodeKey, right: &NodeKey) -> Result<bool, Self::Error> {
        self.node(left, right)
    }
    fn effective_equal(
        &mut self,
        left: &EffectiveId,
        right: &EffectiveId,
    ) -> Result<bool, Self::Error> {
        self.effective(left, right)
    }
}
