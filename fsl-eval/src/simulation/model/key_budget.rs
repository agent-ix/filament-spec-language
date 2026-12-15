// SPDX-License-Identifier: AGPL-3.0-or-later
//! Caller admission for model identity construction, separate from transport.

use ix_trace_rs::implements;

use filament_exact::{CancelCause, Integer, IntegerDecimalBudget, ReservationDenied};

use fsl_foundation::diagnostic::EncodingRefusal;

mod copy;
pub(super) use copy::{
    admit_object_mut, admit_rational_clone, admit_reference_clone,
    admit_reference_components_clone, admit_state_clone, admit_transition_clone, admit_value_clone,
    declaration as admit_declaration_clone, text as admit_text_clone,
};

/// Cumulative caller admission shared by raw model-state keys in an operation.
///
/// By default storage uses [`IntegerDecimalBudget`]'s full requested capacities.
/// Diagnostic owners override the two key-storage hooks to distinguish actual
/// initialized logical lengths from physical allocation permission. Work is
/// admitted at the stages below. Denial causes stay with the caller. No reservation is
/// refunded. Integer admission is representation policy, not probability range
/// or the certificate's rational-value bit bound.
///
/// Key work counts source/task visits, compared or scanned UTF-8 bytes,
/// output-copy bytes and ordering movements. Bounded atomic byte comparisons
/// may admit their maximum compared prefix first. Decimal conversion uses
/// the kernel's documented work schedule. This scope does not budget model
/// interpretation or the separate transition-identity encoder.
pub trait ModelKeyBudget: IntegerDecimalBudget {
    /// Permit the original native allocation request. The default retains the
    /// caller's existing capacity policy and cancellation/denial behavior.
    /// A diagnostic owner supplies physical permission without billing capacity
    /// as initialized retained data.
    ///
    /// # Errors
    /// The existing caller denial; its original cause remains with that owner.
    #[implements("FR-226-AC-13")]
    fn permit_key_allocation(&mut self, requested: usize) -> Result<(), ReservationDenied> {
        self.reserve(requested)
    }

    /// Admit actual newly owned key bytes/slots before initialization. Existing
    /// capacity-policy callers need no additional debit or cancellation poll.
    /// Diagnostic owners charge these actual logical lengths to their SAME
    /// original retained-byte grant, including use of existing spare capacity.
    ///
    /// # Errors
    /// The original diagnostic owner retains its first exact denial cause.
    #[implements("FR-226-AC-13")]
    fn initialize_key_storage(
        &mut self,
        _initialized_bytes: usize,
    ) -> Result<(), ReservationDenied> {
        Ok(())
    }

    /// Preserve a detected native key failure before a later cancellation is
    /// observed. Ordinary callers retain their original error/poll order.
    /// Diagnostic owners move the first original into their existing stop slot
    /// and return only the existing generic unwind marker.
    #[implements("FR-226-AC-13")]
    fn preserve_key_failure(&mut self, original: ModelKeyError) -> ModelKeyError {
        original
    }

    /// Admit the borrowed integer representation before inspecting/rendering it.
    fn integer(&mut self, value: &Integer) -> Result<(), ReservationDenied>;

    /// Admit shallow logical retained ownership, distinct from physical bytes.
    /// Key-only callers have no native transfer capability by default.
    fn owned_storage(&mut self, _units: u128) -> Result<(), ModelKeyError> {
        Err(ModelKeyError::Unsupported("native owned-storage admission"))
    }
}

/// The original caller's declared admission for final emitted key bytes.
///
/// Physical reservation and work keep their existing `ModelKeyBudget` meaning.
/// This additional callback is invoked only for actual ready chunks written to
/// the final emitted key, before its growth or spare-capacity append. The caller
/// retains its existing result unit, charge point and first denial cause.
pub trait ModelKeyResultBudget: ModelKeyBudget {
    /// Admit one actual ready final-output chunk in the caller's declared units.
    ///
    /// # Errors
    /// The marker for the original failure retained by this same caller.
    fn emitted_key_bytes(&mut self, bytes: usize) -> Result<(), ReservationDenied>;
}

/// The caller-selected use of one native key operation's output.
///
/// Both variants retain the actual budget's full physical-capacity policy.
/// Temporary output does not invoke result admission. Emitted output requires
/// that callback on the SAME borrowed budget; there is no default eligibility.
pub enum ModelKeyPurpose<'a> {
    /// Scratch output, including sorting and restoration's comparison key.
    Temporary(&'a mut dyn ModelKeyBudget),
    /// A declared emitted key, admitted at its actual final sink.
    Emitted(&'a mut dyn ModelKeyResultBudget),
}

/// A model identity construction stopped before the denied operation.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ModelKeyError {
    /// Caller storage, work or representation admission refused; its cause
    /// remains with the caller's budget.
    #[error("model key admission denied")]
    Denied,
    /// The original caller cancellation token stopped construction.
    #[error("model key cancelled: {0:?}")]
    Cancelled(CancelCause),
    /// The identity byte ceiling or actual allocator refused construction.
    #[error(transparent)]
    Encoding(#[from] EncodingRefusal),
    /// The value has no model identity encoding.
    #[error("no model key encoding: {0}")]
    Unsupported(&'static str),
    /// A package evaluation failed outside a limit or cancellation stop.
    #[error("{0}")]
    Fault(#[from] fsl_foundation::diagnostic::FaultEnvelope),
    /// Original native origin-copy conditions, preserving their typed data.
    #[error(transparent)]
    Origins(#[from] fsl_semantics::model::object_environment::ReferenceOriginProjectionError),
    /// Original native transition validation, including the exact text site.
    #[error(transparent)]
    Transition(#[from] filament_semantic_value::model_transition::InvalidModelTransition),
    /// Original transition identity encoding refusal, without relabelling it.
    #[error(transparent)]
    TransitionIdentity(#[from] filament_semantic_value::semantic_node::IdentityRefusal),
    /// A construction size cannot be represented by this platform.
    #[error("model key size overflow")]
    SizeOverflow,
}

/// A qualified expansion either failed its raw state-key admission or stopped for
/// one of the existing semantic expansion reasons.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ModelKeyExpansionError {
    /// Identity construction or ordering was refused.
    #[error(transparent)]
    Key(#[from] ModelKeyError),
    /// The model's ordinary expansion stopped.
    #[error("model expansion stopped: {0:?}")]
    Expansion(crate::simulation::ExpansionStop),
}

impl From<crate::simulation::ExpansionStop> for ModelKeyExpansionError {
    fn from(stop: crate::simulation::ExpansionStop) -> Self {
        Self::Expansion(stop)
    }
}
impl From<EncodingRefusal> for ModelKeyExpansionError {
    fn from(error: EncodingRefusal) -> Self {
        Self::Key(ModelKeyError::Encoding(error))
    }
}
impl From<crate::simulation::protocol::ProtocolRefusal> for ModelKeyExpansionError {
    fn from(error: crate::simulation::protocol::ProtocolRefusal) -> Self {
        match error {
            crate::simulation::protocol::ProtocolRefusal::Encoding(error) => error.into(),
            other => Self::Expansion(other.into()),
        }
    }
}

pub(super) trait KeyPolicy {
    fn row_key(
        &self,
        system: &super::ModelSystem<'_>,
        value: &filament_exact::Value,
    ) -> Result<Vec<u8>, crate::simulation::ExpansionStop>;
    fn integer(&self, value: &Integer) -> Result<(), crate::simulation::ExpansionStop>;
    fn admit(&self, bytes: usize) -> Result<(), crate::simulation::ExpansionStop>;
    fn work(&self, units: u64) -> Result<(), crate::simulation::ExpansionStop>;
    fn fail(&self, error: ModelKeyError) -> crate::simulation::ExpansionStop;
    fn compare(
        &self,
        left: &[u8],
        right: &[u8],
    ) -> Result<std::cmp::Ordering, crate::simulation::ExpansionStop> {
        let (mut left, mut right) = (left.iter(), right.iter());
        loop {
            self.work(1)?;
            match (left.next(), right.next()) {
                (Some(left), Some(right)) => {
                    let order = left.cmp(right);
                    if !order.is_eq() {
                        return Ok(order);
                    }
                }
                (None, None) => return Ok(std::cmp::Ordering::Equal),
                (None, Some(_)) => return Ok(std::cmp::Ordering::Less),
                (Some(_), None) => return Ok(std::cmp::Ordering::Greater),
            }
        }
    }
    fn key(
        &self,
        system: &super::ModelSystem<'_>,
        state: &fsl_semantics::model::state::ModelState,
    ) -> Result<crate::simulation::StateKey, crate::simulation::ExpansionStop>;
}

pub(super) struct KeyScope<'a> {
    pub identity: filament_semantic_value::identity_limits::IdentityLimits,
    pub budget: std::cell::RefCell<&'a mut dyn ModelKeyBudget>,
    pub cancel: &'a filament_exact::Cancel,
    pub refused: std::cell::RefCell<Option<ModelKeyError>>,
}
impl KeyScope<'_> {
    /// Mechanical numeric events on this existing model-key owner. Typed
    /// input preparation keeps its separate adapter and firststop custody.
    #[implements("FR-1012-AC-19")]
    fn value_funding(
        &self,
        request: filament_exact::ValueFundingRequest,
    ) -> Result<(), crate::simulation::ExpansionStop> {
        if self.refused.borrow().is_some() {
            return Err(self.fail(ModelKeyError::Denied));
        }
        self.cancel.poll();
        if let Some(cause) = self.cancel.tripped() {
            return Err(self.fail(ModelKeyError::Cancelled(cause)));
        }
        fsl_foundation::budget::admit_value_funding_request_using(
            request,
            &mut |units| {
                self.budget
                    .borrow_mut()
                    .work(units)
                    .map_err(|_| self.fail(ModelKeyError::Denied))
            },
            &mut |bytes| {
                self.budget
                    .borrow_mut()
                    .initialize_key_storage(bytes)
                    .map_err(|_| self.fail(ModelKeyError::Denied))
            },
            &mut |bytes| {
                self.budget
                    .borrow_mut()
                    .permit_key_allocation(bytes)
                    .map_err(|_| self.fail(ModelKeyError::Denied))
            },
            &mut || self.fail(ModelKeyError::SizeOverflow),
        )
    }

    /// Reuse the numeric owner's exact comparison with original caller funding.
    #[implements("FR-1012-AC-19")]
    pub(super) fn compare_rationals(
        &self,
        left: &filament_exact::Rational,
        right: &filament_exact::Rational,
    ) -> Result<
        std::cmp::Ordering,
        filament_exact::ValueFundingError<crate::simulation::ExpansionStop>,
    > {
        left.compare_with_funding(right, &mut |request| self.value_funding(request))
    }

    /// Resolve admission-only operations using this same caller's retained cause.
    #[implements("FR-204-AC-45")]
    pub(super) fn finish_key<T>(
        &self,
        result: Result<T, crate::simulation::ExpansionStop>,
    ) -> Result<T, ModelKeyError> {
        if let Some(error) = self.refused.borrow_mut().take() {
            return Err(error);
        }
        self.cancel.poll();
        if let Some(cause) = self.cancel.tripped() {
            return Err(ModelKeyError::Cancelled(cause));
        }
        result.map_err(|_| ModelKeyError::Unsupported("model copy admission"))
    }

    pub(super) fn finish<T>(
        &self,
        result: Result<T, crate::simulation::ExpansionStop>,
    ) -> Result<T, ModelKeyExpansionError> {
        if let Some(error) = self.refused.borrow_mut().take() {
            return Err(error.into());
        }
        self.cancel.poll();
        if let Some(cause) = self.cancel.tripped() {
            return Err(ModelKeyError::Cancelled(cause).into());
        }
        result.map_err(ModelKeyExpansionError::Expansion)
    }
}
impl KeyPolicy for KeyScope<'_> {
    #[implements("FR-230-AC-78")]
    fn row_key(
        &self,
        system: &super::ModelSystem<'_>,
        value: &filament_exact::Value,
    ) -> Result<Vec<u8>, crate::simulation::ExpansionStop> {
        super::encode::bounded::value_bytes(
            value,
            system.typing(),
            self.identity,
            &mut super::encode::SingleOwnerRunBudget::new(&mut **self.budget.borrow_mut()),
            self.cancel,
        )
        .map_err(|error| self.fail(error))
    }

    #[implements("FR-204-AC-45")]
    fn integer(&self, value: &Integer) -> Result<(), crate::simulation::ExpansionStop> {
        self.cancel.poll();
        if let Some(cause) = self.cancel.tripped() {
            return Err(self.fail(ModelKeyError::Cancelled(cause)));
        }
        self.budget
            .borrow_mut()
            .integer(value)
            .map_err(|_| self.fail(ModelKeyError::Denied))?;
        self.cancel.poll();
        if let Some(cause) = self.cancel.tripped() {
            return Err(self.fail(ModelKeyError::Cancelled(cause)));
        }
        Ok(())
    }

    fn admit(&self, bytes: usize) -> Result<(), crate::simulation::ExpansionStop> {
        self.cancel.poll();
        if let Some(cause) = self.cancel.tripped() {
            return Err(self.fail(ModelKeyError::Cancelled(cause)));
        }
        self.budget
            .borrow_mut()
            .reserve(bytes)
            .map_err(|_| self.fail(ModelKeyError::Denied))?;
        self.cancel.poll();
        if let Some(cause) = self.cancel.tripped() {
            return Err(self.fail(ModelKeyError::Cancelled(cause)));
        }
        Ok(())
    }
    fn work(&self, units: u64) -> Result<(), crate::simulation::ExpansionStop> {
        self.cancel.poll();
        if let Some(cause) = self.cancel.tripped() {
            return Err(self.fail(ModelKeyError::Cancelled(cause)));
        }
        self.budget
            .borrow_mut()
            .work(units)
            .map_err(|_| self.fail(ModelKeyError::Denied))?;
        self.cancel.poll();
        if let Some(cause) = self.cancel.tripped() {
            return Err(self.fail(ModelKeyError::Cancelled(cause)));
        }
        Ok(())
    }
    fn fail(&self, error: ModelKeyError) -> crate::simulation::ExpansionStop {
        self.refused.borrow_mut().get_or_insert(error);
        super::walk::exhausted(crate::simulation::ExpansionLimit::EvaluationMeter(
            filament_exact::LimitKind::WorkUnits,
        ))
    }
    fn key(
        &self,
        system: &super::ModelSystem<'_>,
        state: &fsl_semantics::model::state::ModelState,
    ) -> Result<crate::simulation::StateKey, crate::simulation::ExpansionStop> {
        match super::encode::bounded::model_bytes(
            &system.model,
            state,
            system.typing(),
            self.identity,
            &mut **self.budget.borrow_mut(),
            self.cancel,
        ) {
            Ok(bytes) => Ok(crate::simulation::StateKey::from_canonical_bytes(bytes)),
            Err(error) => Err(self.fail(error)),
        }
    }
}

pub(super) fn reserve<T>(
    policy: Option<&dyn KeyPolicy>,
    values: &mut Vec<T>,
    extra: usize,
) -> Result<(), crate::simulation::ExpansionStop> {
    if let Some(policy) = policy {
        let needed = values
            .len()
            .checked_add(extra)
            .ok_or_else(|| policy.fail(ModelKeyError::SizeOverflow))?;
        if needed > values.capacity() {
            let bytes = needed
                .checked_mul(size_of::<T>())
                .ok_or_else(|| policy.fail(ModelKeyError::SizeOverflow))?;
            policy.admit(bytes)?;
            values
                .try_reserve_exact(needed - values.len())
                .map_err(|_| {
                    policy.fail(EncodingRefusal::Allocation { requested: bytes }.into())
                })?;
        }
    } else {
        values.reserve(extra);
    }
    Ok(())
}

pub(super) fn copy_bytes(
    policy: Option<&dyn KeyPolicy>,
    bytes: &[u8],
) -> Result<Vec<u8>, crate::simulation::ExpansionStop> {
    let mut copy = Vec::new();
    if let Some(policy) = policy {
        policy.work(bytes.len() as u64)?;
    }
    reserve(policy, &mut copy, bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy)
}

pub(super) fn sort<T>(
    policy: &dyn KeyPolicy,
    values: &mut [T],
    mut compare: impl FnMut(&T, &T) -> Result<std::cmp::Ordering, crate::simulation::ExpansionStop>,
) -> Result<(), crate::simulation::ExpansionStop> {
    for at in 1..values.len() {
        let mut next = at;
        while next > 0 {
            if !compare(&values[next - 1], &values[next])?.is_gt() {
                break;
            }
            policy.work(1)?;
            values.swap(next - 1, next);
            next -= 1;
        }
    }
    Ok(())
}

/// Borrowed admission of the current original owner's logical transfer.
/// Physical scratch reservations retain ModelKeyBudget's existing policy.
pub(crate) struct OwnershipScope<'a> {
    budget: std::cell::RefCell<&'a mut dyn ModelKeyBudget>,
    cancel: &'a filament_exact::Cancel,
}
impl<'a> OwnershipScope<'a> {
    pub(crate) fn new(
        budget: &'a mut dyn ModelKeyBudget,
        cancel: &'a filament_exact::Cancel,
    ) -> Self {
        Self {
            budget: std::cell::RefCell::new(budget),
            cancel,
        }
    }
    pub(crate) fn poll(&self) -> Result<(), ModelKeyError> {
        self.budget
            .borrow_mut()
            .work(0)
            .map_err(|_| ModelKeyError::Denied)?;
        self.cancel.poll();
        self.cancel
            .tripped()
            .map_or(Ok(()), |cause| Err(ModelKeyError::Cancelled(cause)))
    }
    #[implements("FR-895-AC-57")]
    pub(crate) fn visit(&self) -> Result<(), ModelKeyError> {
        self.poll()?;
        self.budget
            .borrow_mut()
            .work(1)
            .map_err(|_| ModelKeyError::Denied)?;
        self.poll()
    }
    #[implements("FR-895-AC-54", "FR-895-AC-57")]
    pub(crate) fn owned(&self, units: u128) -> Result<(), ModelKeyError> {
        self.poll()?;
        self.budget.borrow_mut().owned_storage(units)?;
        self.poll()
    }
    // A buffer is one owned container plus its initialized byte length.
    // The closure is invoked only after its metadata inspection is admitted.
    #[implements("FR-895-AC-55")]
    pub(crate) fn text<'v>(&self, get: impl FnOnce() -> &'v str) -> Result<(), ModelKeyError> {
        self.visit()?;
        let text = get();
        self.owned(
            1u128
                .checked_add(text.len() as u128)
                .ok_or(ModelKeyError::SizeOverflow)?,
        )
    }
    #[implements("FR-895-AC-55")]
    pub(crate) fn optional_text<'v>(
        &self,
        get: impl FnOnce() -> Option<&'v str>,
    ) -> Result<(), ModelKeyError> {
        self.visit()?;
        match get() {
            Some(text) => self.owned(
                1u128
                    .checked_add(text.len() as u128)
                    .ok_or(ModelKeyError::SizeOverflow)?,
            ),
            None => Ok(()),
        }
    }
    #[implements("FR-895-AC-55")]
    pub(crate) fn bytes(&self, value: &[u8]) -> Result<(), ModelKeyError> {
        self.visit()?;
        self.owned(
            1u128
                .checked_add(value.len() as u128)
                .ok_or(ModelKeyError::SizeOverflow)?,
        )
    }
    #[implements("FR-895-AC-55")]
    pub(crate) fn shared(&self) -> Result<(), ModelKeyError> {
        self.visit()?;
        self.owned(1)
    }
    #[implements("FR-895-AC-54")]
    pub(crate) fn boxed(&self) -> Result<(), ModelKeyError> {
        self.visit()?;
        self.owned(1)
    }
    #[implements("FR-895-AC-55")]
    pub(crate) fn integer(&self, value: &filament_exact::Integer) -> Result<(), ModelKeyError> {
        self.visit()?;
        self.budget
            .borrow_mut()
            .integer(value)
            .map_err(|_| ModelKeyError::Denied)?;
        self.poll()?;
        let bits = u128::from(value.magnitude_bits());
        let bytes = bits.checked_add(7).ok_or(ModelKeyError::SizeOverflow)? / 8;
        self.owned(
            1u128
                .checked_add(bytes)
                .ok_or(ModelKeyError::SizeOverflow)?,
        )
    }
    #[implements("FR-895-AC-54", "FR-895-AC-57")]
    pub(crate) fn vector<T>(
        &self,
        value: &[T],
        mut entry: impl FnMut(&T) -> Result<(), ModelKeyError>,
    ) -> Result<(), ModelKeyError> {
        self.visit()?;
        self.owned(1)?;
        let mut values = value.iter();
        loop {
            self.visit()?;
            let Some(value) = values.next() else {
                break;
            };
            self.owned(1)?;
            entry(value)?;
        }
        Ok(())
    }
    #[implements("FR-895-AC-54", "FR-895-AC-57")]
    pub(crate) fn map<K, V>(
        &self,
        value: &std::collections::BTreeMap<K, V>,
        mut entry: impl FnMut(&K, &V) -> Result<(), ModelKeyError>,
    ) -> Result<(), ModelKeyError> {
        self.visit()?;
        self.owned(1)?;
        let mut values = value.iter();
        loop {
            self.visit()?;
            let Some((key, value)) = values.next() else {
                break;
            };
            self.owned(1)?;
            entry(key, value)?;
        }
        Ok(())
    }
    #[implements("FR-895-AC-54", "FR-895-AC-57")]
    pub(crate) fn set<T>(
        &self,
        value: &std::collections::BTreeSet<T>,
        mut entry: impl FnMut(&T) -> Result<(), ModelKeyError>,
    ) -> Result<(), ModelKeyError> {
        self.visit()?;
        self.owned(1)?;
        let mut values = value.iter();
        loop {
            self.visit()?;
            let Some(value) = values.next() else {
                break;
            };
            self.owned(1)?;
            entry(value)?;
        }
        Ok(())
    }
    // Scratch slots use the existing full-capacity physical reservation.
    // Do not count the same newly materialized slot again as a moved row.
    #[implements("FR-895-AC-58")]
    pub(crate) fn scratch<T>(&self) -> Result<Vec<T>, ModelKeyError> {
        self.visit()?;
        Ok(Vec::new())
    }
    #[implements("FR-895-AC-58")]
    pub(crate) fn push<T>(&self, list: &mut Vec<T>, value: T) -> Result<(), ModelKeyError> {
        self.visit()?;
        let needed = list
            .len()
            .checked_add(1)
            .ok_or(ModelKeyError::SizeOverflow)?;
        if needed > list.capacity() {
            let capacity = list
                .capacity()
                .checked_mul(2)
                .ok_or(ModelKeyError::SizeOverflow)?
                .max(needed);
            let bytes = capacity
                .checked_mul(size_of::<T>())
                .ok_or(ModelKeyError::SizeOverflow)?;
            self.poll()?;
            self.budget
                .borrow_mut()
                .reserve(bytes)
                .map_err(|_| ModelKeyError::Denied)?;
            list.try_reserve_exact(capacity - list.len()).map_err(|_| {
                ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                    requested: bytes,
                })
            })?;
        }
        list.push(value);
        self.poll()
    }
}

pub(crate) use copy::{
    own_clause_outcome, own_declaration, own_effect, own_effective, own_model_state, own_reference,
    own_semantic_incomplete, own_transition, own_value,
};
