// SPDX-License-Identifier: AGPL-3.0-or-later
//! Caller admission for model identity construction, separate from transport.
//!
//! Every construction here runs under the route's [`EvalContext`]: its bounds
//! poll cancellation before a loop and its builder budget is reserved before
//! a buffer grows. A refusal carries the kernel's own stop, so a cancellation
//! or deadline is never read as a verdict.

use std::cell::RefCell;

use ix_trace_rs::implements;

use filament_exact::{
    Bounds, Cancel, Stop, StorageBudget, StorageClass, StorageLease, ValueLimits,
};
use fsl_foundation::stop_record::StopRecord;

use fsl_foundation::diagnostic::EncodingRefusal;

use crate::context::EvalContext;
use crate::simulation::runtime_contract::RowLayoutError;

mod copy;
pub(super) use copy::{
    admit_object_mut, admit_state_clone, admit_transition_clone,
    declaration as admit_declaration_clone, rational as copy_rational,
    reference as admit_reference_copy, text as admit_text_clone, value as copy_value,
};

/// A model identity construction stopped before the refused operation.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ModelKeyError {
    /// The kernel stopped the construction under the route's bounds: a value
    /// limit, the builder storage bound, a cancellation or deadline, or a
    /// physical failure. The stop is carried as it arose.
    #[error("model key construction stopped: {0:?}")]
    Stopped(StopRecord),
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
    /// A physical or semantic kernel failure occurred while building a key.
    #[error("model key operation failed outside a stop: {0:?}")]
    KernelFailure(filament_exact::NotAStop),
}

impl From<Stop> for ModelKeyError {
    fn from(stop: Stop) -> Self {
        match crate::simulation::ExpansionFailure::from_stop(stop) {
            crate::simulation::ExpansionFailure::Stopped(stop) => Self::Stopped(stop),
            crate::simulation::ExpansionFailure::Allocation { requested_bytes } => {
                Self::Encoding(EncodingRefusal::Allocation {
                    requested: requested_bytes,
                })
            }
            crate::simulation::ExpansionFailure::Fault(_) => Self::Unsupported("kernel fault"),
        }
    }
}

impl From<std::num::TryFromIntError> for ModelKeyError {
    fn from(_: std::num::TryFromIntError) -> Self {
        Self::SizeOverflow
    }
}

/// A qualified expansion either failed its raw state-key admission or stopped for
/// one of the existing semantic expansion reasons.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum KeyExpansionError<E> {
    /// Identity construction or ordering was refused.
    #[error(transparent)]
    Key(#[from] ModelKeyError),
    /// The model's ordinary expansion stopped.
    #[error("model expansion stopped: {0:?}")]
    Expansion(E),
}

impl From<crate::simulation::ExpansionFailure>
    for KeyExpansionError<crate::simulation::ExpansionFailure>
{
    fn from(stop: crate::simulation::ExpansionFailure) -> Self {
        Self::Expansion(stop)
    }
}
impl From<Stop> for KeyExpansionError<crate::simulation::ExpansionFailure> {
    fn from(stop: Stop) -> Self {
        Self::Key(ModelKeyError::from(stop))
    }
}
impl From<EncodingRefusal> for KeyExpansionError<crate::simulation::ExpansionFailure> {
    fn from(error: EncodingRefusal) -> Self {
        Self::Key(ModelKeyError::Encoding(error))
    }
}
impl From<crate::simulation::protocol::ProtocolRefusal>
    for KeyExpansionError<crate::simulation::ExpansionFailure>
{
    fn from(error: crate::simulation::protocol::ProtocolRefusal) -> Self {
        match error {
            crate::simulation::protocol::ProtocolRefusal::Encoding(error) => error.into(),
            other => Self::Expansion(other.into()),
        }
    }
}

/// A row expansion preserves ordinary expansion failures and layout failures.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum RowExpansionFailure {
    /// An ordinary expansion failure from the prepared action.
    #[error("expansion failure: {0:?}")]
    Expansion(crate::simulation::ExpansionFailure),
    /// A checked C1 row read or write failure.
    #[error(transparent)]
    Layout(RowLayoutError),
}

impl From<crate::simulation::ExpansionFailure> for RowExpansionFailure {
    fn from(error: crate::simulation::ExpansionFailure) -> Self {
        Self::Expansion(error)
    }
}

impl From<RowLayoutError> for RowExpansionFailure {
    fn from(error: RowLayoutError) -> Self {
        Self::Layout(error)
    }
}

/// Expansion result that preserves typed row-layout failures for row writers.
pub type RowKeyExpansionError = KeyExpansionError<RowExpansionFailure>;

/// Expansion result used by existing model identity consumers.
pub type ModelKeyExpansionError = KeyExpansionError<crate::simulation::ExpansionFailure>;

impl From<ModelKeyExpansionError> for RowKeyExpansionError {
    fn from(error: ModelKeyExpansionError) -> Self {
        match error {
            ModelKeyExpansionError::Key(error) => Self::Key(error),
            ModelKeyExpansionError::Expansion(error) => {
                Self::Expansion(RowExpansionFailure::Expansion(error))
            }
        }
    }
}

impl From<crate::simulation::ExpansionFailure> for RowKeyExpansionError {
    fn from(error: crate::simulation::ExpansionFailure) -> Self {
        Self::Expansion(RowExpansionFailure::Expansion(error))
    }
}

impl From<RowLayoutError> for RowKeyExpansionError {
    fn from(error: RowLayoutError) -> Self {
        Self::Expansion(RowExpansionFailure::Layout(error))
    }
}

/// The kernel bounds a construction runs under: the route's value limits and
/// cancellation, and a handle on its builder budget. Neither borrows the
/// route's [`EvalContext`], so a scope that holds one leaves the context free
/// for the evaluation that runs beside it.
#[derive(Clone)]
pub(crate) struct KeyBounds<'a> {
    bounds: &'a Bounds,
    storage: StorageBudget,
}

impl<'a> KeyBounds<'a> {
    /// The caller's bounds and a handle on its builder storage.
    pub(crate) fn new(bounds: &'a Bounds, storage: &StorageBudget) -> Self {
        Self {
            bounds,
            storage: storage.clone(),
        }
    }
}

/// What a model identity construction runs under: a route's context, or the
/// bounds already taken from one.
pub(crate) trait KeyRoute<'a> {
    /// The kernel bounds of this route.
    fn key_bounds(&self) -> KeyBounds<'a>;
}

impl<'a> KeyRoute<'a> for EvalContext<'a> {
    fn key_bounds(&self) -> KeyBounds<'a> {
        KeyBounds {
            bounds: self.bounds(),
            storage: self.builder().clone(),
        }
    }
}

impl<'a> KeyRoute<'a> for KeyBounds<'a> {
    fn key_bounds(&self) -> KeyBounds<'a> {
        self.clone()
    }
}

/// Kernel bounds for an ordinary operation that runs outside any route.
/// The integers and values it spells or copies already exist, so what it builds
/// is bounded by their own size, and the limits say so.
pub(super) struct OrdinaryBounds {
    bounds: Bounds,
    storage: StorageBudget,
}

impl OrdinaryBounds {
    pub(super) fn new() -> Self {
        Self {
            bounds: Bounds::new(
                ValueLimits {
                    integer_bits: u64::MAX,
                    decimal_digits: u64::MAX,
                    scale_expansion: u64::MAX,
                    text_input_bytes: u64::MAX,
                    text_scalars: u64::MAX,
                    normalized_scalars: u64::MAX,
                    unit_edges: u64::MAX,
                    value_occurrences: u64::MAX,
                },
                Cancel::new(),
            ),
            storage: StorageBudget::new(StorageClass::Builder, u64::MAX),
        }
    }

    pub(super) const fn bounds(&self) -> &Bounds {
        &self.bounds
    }

    pub(super) const fn storage(&self) -> &StorageBudget {
        &self.storage
    }
}

/// The builder bytes one model identity construction holds while it is live.
///
/// Each growth reserves its bytes from the route's builder budget before the
/// buffer grows, after polling cancellation. The reservations are released
/// together when the admission drops, so the budget bounds what a construction
/// holds at once.
pub(super) struct KeyAdmission<'a> {
    kernel: KeyBounds<'a>,
    held: RefCell<Option<StorageLease>>,
}

impl<'a> KeyAdmission<'a> {
    pub(super) fn new(route: &impl KeyRoute<'a>) -> Self {
        Self {
            kernel: route.key_bounds(),
            held: RefCell::new(None),
        }
    }

    /// The bounds this admission reserves under.
    pub(super) fn kernel(&self) -> KeyBounds<'a> {
        self.kernel.clone()
    }

    pub(super) const fn bounds(&self) -> &'a Bounds {
        self.kernel.bounds
    }

    pub(super) const fn storage(&self) -> &StorageBudget {
        &self.kernel.storage
    }

    /// Observe cancellation and the deadline.
    ///
    /// # Errors
    /// The cancellation stop, unchanged.
    pub(super) fn poll(&self) -> Result<(), ModelKeyError> {
        self.kernel.bounds.poll().map_err(ModelKeyError::from)
    }

    /// Reserve actual allocation growth until this admission drops.
    ///
    /// # Errors
    /// The builder storage stop that names how much was needed.
    #[implements("FR-226-AC-13")]
    pub(super) fn reserve_growth(&self, bytes: usize) -> Result<(), ModelKeyError> {
        let bytes = u64::try_from(bytes).map_err(|_| ModelKeyError::SizeOverflow)?;
        let lease = self.kernel.storage.reserve(bytes)?;
        self.retain(lease)
    }

    fn retain(&self, lease: filament_exact::StorageLease) -> Result<(), ModelKeyError> {
        let mut held = self.held.borrow_mut();
        match held.as_mut() {
            Some(held) => held.merge(lease).map_err(|_| ModelKeyError::SizeOverflow),
            None => {
                *held = Some(lease);
                Ok(())
            }
        }
    }

    /// The text `value` displays as, built in a buffer whose growth is
    /// reserved first.
    ///
    /// # Errors
    /// The reservation's stop, a size overflow, or the allocator's refusal.
    pub(super) fn display(&self, value: impl std::fmt::Display) -> Result<String, ModelKeyError> {
        use std::fmt::Write;
        struct Text<'s, 'a> {
            admission: &'s KeyAdmission<'a>,
            bytes: Vec<u8>,
            error: Option<ModelKeyError>,
        }
        impl std::fmt::Write for Text<'_, '_> {
            fn write_str(&mut self, text: &str) -> std::fmt::Result {
                match self.admission.grow(&mut self.bytes, text.len()) {
                    Ok(()) => {
                        self.bytes.extend_from_slice(text.as_bytes());
                        Ok(())
                    }
                    Err(error) => {
                        self.error = Some(error);
                        Err(std::fmt::Error)
                    }
                }
            }
        }
        let mut text = Text {
            admission: self,
            bytes: Vec::new(),
            error: None,
        };
        if write!(text, "{value}").is_err() {
            return Err(text
                .error
                .unwrap_or(ModelKeyError::Unsupported("scalar formatting")));
        }
        String::from_utf8(text.bytes).map_err(|_| ModelKeyError::Unsupported("scalar UTF-8"))
    }

    /// Make room for `extra` more entries in `values`, reserving the new
    /// capacity before the physical growth.
    ///
    /// # Errors
    /// The reservation's stop, a size overflow, or the allocator's refusal.
    #[implements("FR-226-AC-13")]
    pub(super) fn grow<T>(&self, values: &mut Vec<T>, extra: usize) -> Result<(), ModelKeyError> {
        let needed = values
            .len()
            .checked_add(extra)
            .ok_or(ModelKeyError::SizeOverflow)?;
        if needed <= values.capacity() {
            return Ok(());
        }
        let old_capacity = values.capacity();
        let target = old_capacity
            .checked_mul(2)
            .map_or(needed, |doubled| needed.max(doubled));
        let target_bytes = target
            .checked_mul(size_of::<T>())
            .ok_or(ModelKeyError::SizeOverflow)?;
        let old_bytes = values
            .capacity()
            .checked_mul(size_of::<T>())
            .ok_or(ModelKeyError::SizeOverflow)?;
        // The old and replacement allocations coexist during Vec growth. The
        // admission held by this key already covers `old_bytes`; this scoped
        // lease admits the replacement before allocation.
        let mut replacement = self
            .kernel
            .storage
            .reserve(u64::try_from(target_bytes).map_err(|_| ModelKeyError::SizeOverflow)?)?;
        values
            .try_reserve_exact(target - values.len())
            .map_err(|_| {
                ModelKeyError::from(EncodingRefusal::Allocation {
                    requested: target_bytes,
                })
            })?;
        let actual_bytes = values
            .capacity()
            .checked_mul(size_of::<T>())
            .ok_or(ModelKeyError::SizeOverflow)?;
        let actual_bytes = u64::try_from(actual_bytes).map_err(|_| ModelKeyError::SizeOverflow)?;
        let actual_growth = actual_bytes
            .checked_sub(u64::try_from(old_bytes).map_err(|_| ModelKeyError::SizeOverflow)?)
            .ok_or(ModelKeyError::SizeOverflow)?;
        replacement.resize(actual_bytes)?;
        replacement.resize(actual_growth)?;
        self.retain(replacement)
    }
}

/// How a model key function reports a refusal to an expansion: the original
/// error is kept by the scope and the walk unwinds on a marker stop.
pub(super) trait KeyPolicy {
    fn row_key(
        &self,
        system: &super::ModelSystem<'_>,
        value: &filament_exact::Value,
    ) -> Result<Vec<u8>, crate::simulation::ExpansionFailure>;
    /// Accept logical metadata sizes without charging per operation.
    fn admit(&self, _bytes: usize) -> Result<(), crate::simulation::ExpansionFailure> {
        Ok(())
    }
    /// Reserve actual physical buffer growth.
    fn reserve_growth(&self, bytes: usize) -> Result<(), crate::simulation::ExpansionFailure> {
        self.admit(bytes)
    }
    /// Observe cancellation at a key-construction loop boundary.
    fn poll(&self) -> Result<(), crate::simulation::ExpansionFailure>;
    fn fail(&self, error: ModelKeyError) -> crate::simulation::ExpansionFailure;
    /// The route's value limits and cancellation.
    fn bounds(&self) -> &Bounds;
    /// The builder budget a copy reserves from.
    fn storage(&self) -> &StorageBudget;
    /// A bounded copy of `value` under this policy's route; its stop is
    /// kept as the policy's refusal.
    fn copy_value(
        &self,
        value: &filament_exact::Value,
    ) -> Result<filament_exact::Value, crate::simulation::ExpansionFailure> {
        value
            .checked_copy(self.bounds(), self.storage())
            .map_err(|stop| self.fail(ModelKeyError::from(stop)))
    }
    fn compare(
        &self,
        left: &[u8],
        right: &[u8],
    ) -> Result<std::cmp::Ordering, crate::simulation::ExpansionFailure> {
        Ok(left.cmp(right))
    }
    fn key(
        &self,
        system: &super::ModelSystem<'_>,
        state: &fsl_semantics::model::state::ModelState,
    ) -> Result<crate::simulation::StateKey, crate::simulation::ExpansionFailure>;
}

/// The refusal policy of one raw-key construction. It holds the route's bounds
/// and a handle on its builder budget, not the [`EvalContext`], so the context
/// stays free for the evaluation that runs while the scope is alive.
pub(super) struct KeyScope<'a> {
    pub identity: filament_semantic_value::identity_limits::IdentityLimits,
    admission: KeyAdmission<'a>,
    refused: RefCell<Option<ModelKeyError>>,
}
impl<'a> KeyScope<'a> {
    pub(super) fn new(
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        route: &impl KeyRoute<'a>,
    ) -> Self {
        Self {
            identity,
            admission: KeyAdmission::new(route),
            refused: RefCell::new(None),
        }
    }

    /// Take the refusal this scope retained, else observe cancellation.
    ///
    /// # Errors
    /// The first retained refusal, or the cancellation stop.
    pub(super) fn settle(&self) -> Result<(), ModelKeyError> {
        if let Some(error) = self.refused.borrow_mut().take() {
            return Err(error);
        }
        self.admission.poll()
    }

    /// Resolve admission-only operations using this same caller's retained cause.
    #[implements("FR-204-AC-45")]
    pub(super) fn finish_key<T>(
        &self,
        result: Result<T, crate::simulation::ExpansionFailure>,
    ) -> Result<T, ModelKeyError> {
        if let Some(error) = self.refused.borrow_mut().take() {
            return Err(error);
        }
        self.admission.poll()?;
        result.map_err(|failure| match failure {
            crate::simulation::ExpansionFailure::Stopped(stop) => ModelKeyError::Stopped(stop),
            crate::simulation::ExpansionFailure::Allocation { requested_bytes } => {
                ModelKeyError::Encoding(EncodingRefusal::Allocation {
                    requested: requested_bytes,
                })
            }
            crate::simulation::ExpansionFailure::Fault(_) => {
                ModelKeyError::Unsupported("model copy admission")
            }
        })
    }

    pub(super) fn finish<T>(
        &self,
        result: Result<T, crate::simulation::ExpansionFailure>,
    ) -> Result<T, ModelKeyExpansionError> {
        if let Some(error) = self.refused.borrow_mut().take() {
            return Err(error.into());
        }
        self.admission.poll()?;
        result.map_err(ModelKeyExpansionError::Expansion)
    }
}
impl KeyPolicy for KeyScope<'_> {
    fn bounds(&self) -> &Bounds {
        self.admission.bounds()
    }
    fn storage(&self) -> &StorageBudget {
        self.admission.storage()
    }
    #[implements("FR-230-AC-78")]
    fn row_key(
        &self,
        system: &super::ModelSystem<'_>,
        value: &filament_exact::Value,
    ) -> Result<Vec<u8>, crate::simulation::ExpansionFailure> {
        super::encode::bounded::value_bytes(
            value,
            system.typing(),
            self.identity,
            &self.admission.kernel(),
        )
        .map_err(|error| self.fail(error))
    }

    fn reserve_growth(&self, bytes: usize) -> Result<(), crate::simulation::ExpansionFailure> {
        self.admission
            .reserve_growth(bytes)
            .map_err(|error| self.fail(error))
    }
    fn poll(&self) -> Result<(), crate::simulation::ExpansionFailure> {
        self.admission.poll().map_err(|error| self.fail(error))
    }
    fn fail(&self, error: ModelKeyError) -> crate::simulation::ExpansionFailure {
        let marker = match &error {
            ModelKeyError::Stopped(stop) => {
                crate::simulation::ExpansionFailure::Stopped(stop.clone())
            }
            ModelKeyError::Encoding(EncodingRefusal::Allocation { requested }) => {
                crate::simulation::ExpansionFailure::Allocation {
                    requested_bytes: *requested,
                }
            }
            ModelKeyError::KernelFailure(failure) => {
                crate::simulation::ExpansionFailure::from_stop(failure.0.clone())
            }
            _ => super::walk::stop(super::BROKEN),
        };
        self.refused.borrow_mut().get_or_insert(error);
        marker
    }
    fn key(
        &self,
        system: &super::ModelSystem<'_>,
        state: &fsl_semantics::model::state::ModelState,
    ) -> Result<crate::simulation::StateKey, crate::simulation::ExpansionFailure> {
        match super::encode::bounded::model_bytes(
            &system.model,
            state,
            system.typing(),
            self.identity,
            &self.admission.kernel(),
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
) -> Result<(), crate::simulation::ExpansionFailure> {
    if let Some(policy) = policy {
        let needed = values
            .len()
            .checked_add(extra)
            .ok_or_else(|| policy.fail(ModelKeyError::SizeOverflow))?;
        if needed > values.capacity() {
            let added = (needed - values.capacity())
                .checked_mul(size_of::<T>())
                .ok_or_else(|| policy.fail(ModelKeyError::SizeOverflow))?;
            policy.reserve_growth(added)?;
            values
                .try_reserve_exact(needed - values.len())
                .map_err(|_| {
                    policy.fail(EncodingRefusal::Allocation { requested: added }.into())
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
) -> Result<Vec<u8>, crate::simulation::ExpansionFailure> {
    let mut copy = Vec::new();
    reserve(policy, &mut copy, bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy)
}

pub(super) fn sort<T>(
    policy: &dyn KeyPolicy,
    values: &mut [T],
    mut compare: impl FnMut(&T, &T) -> Result<std::cmp::Ordering, crate::simulation::ExpansionFailure>,
) -> Result<(), crate::simulation::ExpansionFailure> {
    for at in 1..values.len() {
        policy.poll()?;
        let mut next = at;
        while next > 0 {
            if !compare(&values[next - 1], &values[next])?.is_gt() {
                break;
            }
            values.swap(next - 1, next);
            next -= 1;
        }
    }
    Ok(())
}

/// Borrowed admission of the current original owner's logical transfer.
/// Each owned unit is builder storage reserved for the scope's lifetime.
pub(crate) struct OwnershipScope<'a> {
    admission: KeyAdmission<'a>,
}
impl<'a> OwnershipScope<'a> {
    pub(crate) fn new(route: &impl KeyRoute<'a>) -> Self {
        Self {
            admission: KeyAdmission::new(route),
        }
    }
    pub(crate) fn poll(&self) -> Result<(), ModelKeyError> {
        self.admission.poll()
    }
    #[implements("FR-895-AC-57")]
    pub(crate) fn visit(&self) -> Result<(), ModelKeyError> {
        self.poll()
    }
    #[implements("FR-895-AC-54", "FR-895-AC-57")]
    pub(crate) fn owned(&self, units: u128) -> Result<(), ModelKeyError> {
        let bytes = usize::try_from(units).map_err(|_| ModelKeyError::SizeOverflow)?;
        self.admission.reserve_growth(bytes)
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
    // Scratch slots are reserved when they grow; a fresh list holds nothing.
    #[implements("FR-895-AC-58")]
    pub(crate) fn scratch<T>(&self) -> Result<Vec<T>, ModelKeyError> {
        self.visit()?;
        Ok(Vec::new())
    }
    #[implements("FR-895-AC-58")]
    pub(crate) fn push<T>(&self, list: &mut Vec<T>, value: T) -> Result<(), ModelKeyError> {
        self.visit()?;
        self.admission.grow(list, 1)?;
        list.push(value);
        self.poll()
    }
}

pub(crate) use copy::{
    own_clause_outcome, own_declaration, own_effect, own_effective, own_model_state, own_reference,
    own_semantic_incomplete, own_transition, own_value,
};

/// Routes for tests: roomy value limits and a chosen builder bound.
#[cfg(test)]
pub(super) mod test_route {
    use filament_eval::StorageLimits;
    use filament_exact::{Bounds, Cancel, ValueLimits};

    use crate::context::{EvalContext, StorageSettings};

    pub(in crate::simulation::model) const SETTINGS: StorageSettings = StorageSettings {
        builder: "storage.builder_bytes",
        pending: "storage.session_bytes",
    };

    pub(in crate::simulation::model) fn bounds(cancel: Cancel) -> Bounds {
        Bounds::new(
            ValueLimits {
                integer_bits: 1 << 16,
                decimal_digits: 1 << 16,
                scale_expansion: 1 << 16,
                text_input_bytes: 1 << 20,
                text_scalars: 1 << 20,
                normalized_scalars: 1 << 20,
                unit_edges: 64,
                value_occurrences: 1 << 20,
            },
            cancel,
        )
    }

    pub(in crate::simulation::model) fn context(
        bounds: &Bounds,
        builder_bytes: u64,
    ) -> EvalContext<'_> {
        EvalContext::route_root(
            bounds,
            StorageLimits {
                pending_bytes: 1 << 30,
                builder_bytes,
            },
            SETTINGS,
        )
    }
}
