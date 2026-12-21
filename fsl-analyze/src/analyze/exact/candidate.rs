// SPDX-License-Identifier: AGPL-3.0-or-later
//! Cumulative candidate identity admission shared by quantitative proof profiles.

use super::*;
use crate::exact_probabilistic::{action_steps, policy_action, ProbStateId};
use filament_canonical::{Error as CanonicalError, Sink, Writer};
use filament_exact::{Integer, Stop};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::TransitionCause;
use filament_semantic_value::semantic_node::IdentityRefusal;
use fsl_engine_probabilistic::exact_probabilistic::route::FundingDenied;
use fsl_eval::context::EvalContext;
use fsl_eval::probabilistic::ProbabilisticKeyBudget;
use fsl_eval::simulation::model::{ModelKeyError, ModelKeyExpansionError};
use fsl_foundation::diagnostic::{EncodingRefusal, LimitExceeded};
use fsl_replay::{NativeGeneralLongRunControl, NativeRegionKey};
use fsl_replay_base::product_action::key_scope::ModelKeyScope;
use fsl_semantics::model::object_environment::ReferenceOriginProjectionError;
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[cfg(test)]
mod funded_key_tests;

#[cfg(test)]
mod canonical_vectors_tests;

#[cfg(test)]
mod native_reservation_observer;

#[cfg(all(test, feature = "test-support"))]
mod private_probability_scenarios;

/// Supplies native operations on the route context the producer already uses.
#[derive(Clone, Copy)]
pub(super) struct NativeProbabilityOperations;

impl crate::exact_probabilistic::route::ProbabilityOperations for NativeProbabilityOperations {
    type Admission<'borrow, 'ctx> = NativeProbabilityAdmission<'borrow, 'borrow, 'ctx>
    where
        'ctx: 'borrow;

    #[implements("FR-204-AC-45")]
    fn admission<'borrow, 'ctx>(
        &self,
        item: &'borrow mut ItemExec<'ctx>,
    ) -> Self::Admission<'borrow, 'ctx>
    where
        'ctx: 'borrow,
    {
        NativeProbabilityAdmission::new(item)
    }
}

/// The producer's admission of model identity work and probability working
/// storage: the route's context (its bounds, cancellation and builder
/// storage) and the item's cumulative storage count against the document's
/// `storage_bytes` bound. Recreating the view never resets the count or
/// changes the context. A denial keeps the refusal behind it, so a stop is
/// never read as a verdict.
enum CandidateAccount<'budget> {
    Owned(CandidateBudget),
    Borrowed(&'budget mut CandidateBudget),
}

impl CandidateAccount<'_> {
    fn get_mut(&mut self) -> &mut CandidateBudget {
        match self {
            Self::Owned(budget) => budget,
            Self::Borrowed(budget) => budget,
        }
    }
}

pub(super) struct NativeProbabilityAdmission<'budget, 'item, 'exec> {
    budget: CandidateAccount<'budget>,
    item: &'item mut ItemExec<'exec>,
}

impl<'budget, 'item, 'exec> NativeProbabilityAdmission<'budget, 'item, 'exec> {
    /// Borrow the original item execution context.
    #[implements("FR-204-AC-45")]
    pub(super) fn new(item: &'item mut ItemExec<'exec>) -> Self {
        Self {
            budget: CandidateAccount::Owned(CandidateBudget::unbounded()),
            item,
        }
    }

    fn with_budget(
        budget: &'budget mut CandidateBudget,
        item: &'item mut ItemExec<'exec>,
    ) -> Self {
        Self {
            budget: CandidateAccount::Borrowed(budget),
            item,
        }
    }

    /// The refusal an admission denial recorded, if one was, taken once.
    pub(super) fn take_stop(&mut self) -> Option<ProbabilityDocumentError> {
        self.budget.get_mut().stopped.take()
    }

    /// The refusal an admission denial recorded, or `KeyDenied` when none was.
    pub(super) fn denied(&mut self) -> ProbabilityDocumentError {
        self.take_stop().unwrap_or(ProbabilityDocumentError::KeyDenied)
    }

    /// A kernel stop as the error that carries its record.
    pub(super) fn stop_error(&self, stop: filament_exact::Stop) -> ProbabilityDocumentError {
        stop_error(&self.item.ctx(), stop)
    }

    /// Reserve `bytes` of working storage in this admission's prefix.
    #[implements("FR-204-AC-45")]
    pub(super) fn reserve(&mut self, bytes: usize) -> Result<(), FundingDenied> {
        let result = self.budget.get_mut().reserve(self.item, bytes);
        result.map_err(|error| self.budget.get_mut().deny(error))
    }

    /// Apply the route's integer bound before inspecting a constructed scalar.
    #[implements("FR-204-AC-45")]
    pub(super) fn integer(&mut self, value: &filament_exact::Integer) -> Result<(), FundingDenied> {
        self.poll()?;
        let item = &*self.item;
        item.bounds().check(
                filament_exact::LimitKind::IntegerBits,
                value.magnitude_bits(),
            )
            .map_err(|stop| {
                let error = stop_error(&item.ctx(), stop);
                self.deny(error)
            })
    }

    fn deny(&mut self, error: ProbabilityDocumentError) -> FundingDenied {
        self.budget.get_mut().deny(error)
    }

    fn poll(&mut self) -> Result<(), FundingDenied> {
        self.budget.get_mut().poll(self.item)
    }
}

/// A kernel stop as the document error that carries its portable record; a
/// semantic or physical refusal keeps its own kernel cause.
pub(super) fn stop_error(
    exec: &EvalContext<'_>,
    stop: filament_exact::Stop,
) -> ProbabilityDocumentError {
    match exec.route().stop_record(stop) {
        Ok(record) => ProbabilityDocumentError::Stopped(record),
        Err(fsl_foundation::stop_record::NotAStop(stop)) => {
            ProbabilityDocumentError::Kernel(Box::new(stop))
        }
    }
}

/// A model key refusal as the document error: a kernel stop keeps its stop
/// record, every other refusal its own cause.
#[implements("FR-196-AC-28", "FR-204-AC-45")]
pub(super) fn key_refusal(
    exec: &EvalContext<'_>,
    error: ModelKeyError,
) -> ProbabilityDocumentError {
    use ReferenceOriginProjectionError as OriginError;

    let allocation = |requested| {
        ProbabilityDocumentError::KeyEncoding(EncodingRefusal::Allocation { requested })
    };
    let input_bytes = |bound, required| {
        ProbabilityDocumentError::KeyEncoding(EncodingRefusal::Limit(LimitExceeded::new(
            fsl_foundation::Setting::IdentityInputBytes,
            bound,
            u128::from(required),
        )))
    };
    match error {
        ModelKeyError::Stopped(stop) | ModelKeyError::Origins(OriginError::Stopped(stop)) => {
            stop_error(exec, stop)
        }
        ModelKeyError::Encoding(error) => ProbabilityDocumentError::KeyEncoding(error),
        ModelKeyError::Unsupported(_) => ProbabilityDocumentError::Unsupported,
        ModelKeyError::Fault(_) => {
            ProbabilityDocumentError::Build(Box::new(ExactProbBuildIssue::BrokenInvariant))
        }
        ModelKeyError::SizeOverflow | ModelKeyError::Origins(OriginError::SizeOverflow) => {
            ProbabilityDocumentError::KeySizeOverflow
        }
        ModelKeyError::Origins(OriginError::Allocation { requested }) => allocation(requested),
        ModelKeyError::Origins(OriginError::Unavailable { .. }) => {
            ProbabilityDocumentError::Graph(ExactProbabilityGraphError::ExpansionRefused)
        }
        ModelKeyError::Origins(OriginError::InvalidPrefix { .. }) => {
            ProbabilityDocumentError::Build(Box::new(ExactProbBuildIssue::BrokenInvariant))
        }
        ModelKeyError::Transition(error) => match *error.cause() {
            TransitionCause::NotCanonicalJson | TransitionCause::NullReceiver => {
                ProbabilityDocumentError::Malformed
            }
            TransitionCause::InputBytes { bound, required } => input_bytes(bound, required),
            TransitionCause::Allocation { requested } => allocation(requested),
        },
        ModelKeyError::TransitionIdentity(error) => match error {
            IdentityRefusal::NonCanonical => ProbabilityDocumentError::Malformed,
            IdentityRefusal::InputBytes { bound, required } => input_bytes(bound, required),
            IdentityRefusal::Allocation { requested } => allocation(requested),
        },
    }
}

/// A keyed expansion's refusal as the document error: a key refusal as
/// [`key_refusal`] maps it, a kernel stop with its stop record, and any other
/// expansion stop as the build issue it is.
#[implements("FR-204-AC-45")]
pub(super) fn expansion_refusal(
    exec: &EvalContext<'_>,
    error: ModelKeyExpansionError,
) -> ProbabilityDocumentError {
    match error {
        ModelKeyExpansionError::Key(error) => key_refusal(exec, error),
        ModelKeyExpansionError::Expansion(stop) => match stop.kernel {
            Some(kernel) => stop_error(exec, *kernel),
            None => ProbabilityDocumentError::Build(Box::new(ExactProbBuildIssue::Expansion(stop))),
        },
    }
}

impl filament_canonical::Reservation for NativeProbabilityAdmission<'_, '_, '_> {
    #[implements("FR-204-AC-45")]
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        NativeProbabilityAdmission::reserve(self, bytes)
            .map_err(|_| filament_canonical::ReservationDenied)
    }
}

impl ProbabilisticKeyBudget for NativeProbabilityAdmission<'_, '_, '_> {
    fn integer_text(&mut self, value: &Integer, max_bytes: u64) -> Result<String, CanonicalError> {
        fsl_foundation::scalar_wire::integer_text(
            value,
            max_bytes,
            self.item.ctx().bounds(),
            self.item.ctx().builder(),
        )
        .map_err(|stop| {
            self.budget.get_mut().key_stop.get_or_insert(stop);
            CanonicalError::ReservationDenied { requested: 0 }
        })
    }

    fn encode_reference<S: Sink + ?Sized>(
        &mut self,
        reference: &filament_exact::ObjectReference,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), CanonicalError> {
        fsl_eval::simulation::model::encode_reference(reference, writer)
    }

    fn take_stop(&mut self) -> Option<Stop> {
        self.budget.get_mut().key_stop.take()
    }
}

impl<'budget, 'borrow, 'ctx> crate::exact_probabilistic::route::ProbabilityFunding<'ctx>
    for NativeProbabilityAdmission<'budget, 'borrow, 'ctx>
{
    fn item(&self) -> &ItemExec<'ctx> {
        &*self.item
    }

    fn item_mut(&mut self) -> &mut ItemExec<'ctx> {
        &mut *self.item
    }

    #[implements("FR-204-AC-45")]
    fn cancel(&self) -> &'ctx Cancel {
        self.item.cancel()
    }

    /// Check a pending allocation against the cumulative storage count. A
    /// successful check reserves nothing.
    #[implements("FR-204-AC-45")]
    fn visit(&mut self) -> Result<(), FundingDenied> {
        self.item
            .visit()
            .map_err(|record| self.deny(ProbabilityDocumentError::Stopped(record)))
    }

    fn poll(&mut self) -> Result<(), FundingDenied> {
        NativeProbabilityAdmission::poll(self)
    }

    fn check_storage(&mut self, bytes: u64) -> Result<(), FundingDenied> {
        self.poll()?;
        match self.item.storage().reserve(bytes) {
            Ok(_lease) => Ok(()),
            Err(stop) => Err(self.deny(stop_error(&self.item.ctx(), stop))),
        }
    }

    #[implements("FR-204-AC-45")]
    fn reserve_storage(&mut self, bytes: u64) -> Result<(), FundingDenied> {
        #[cfg(test)]
        native_reservation_observer::record(bytes);
        let result = self.budget.get_mut().reserve_storage(self.item, bytes);
        result.map_err(|error| self.budget.get_mut().deny(error))
    }

    #[implements("FR-204-AC-45")]
    fn reserve(&mut self, bytes: usize) -> Result<(), FundingDenied> {
        NativeProbabilityAdmission::reserve(self, bytes)
    }

    #[implements("FR-204-AC-45")]
    fn integer(&mut self, value: &filament_exact::Integer) -> Result<(), FundingDenied> {
        NativeProbabilityAdmission::integer(self, value)
    }

    #[implements("FR-196-AC-28", "FR-204-AC-45")]
    fn read_identity(
        &mut self,
        bytes: &[u8],
        identity: IdentityLimits,
    ) -> Result<filament_canonical::Document, ModelKeyError> {
        ModelKeyScope::new(identity, self.item.bounds(), self.item.storage()).read(bytes)
    }

    #[implements("FR-196-AC-6", "FR-204-AC-45")]
    fn ordinary_region_key(
        &mut self,
        key: &fsl_replay::RegionKey,
        model: &[u8],
        clocks: &[Vec<u8>],
        binding: Option<&ObjectReference>,
        unit: &filament_exact::NodeKey,
        identity: IdentityLimits,
        _cancel: &Cancel,
    ) -> Result<ProbabilityProductKey, ModelKeyError> {
        key.encode_from_canonical_with_budget(
            model,
            clocks,
            binding,
            unit,
            identity,
            &self.item.ctx(),
        )
    }

    #[implements("FR-196-AC-25", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
    fn pending_product_key(
        &mut self,
        key: &ProbabilityProductKey,
        pending: &[u8],
        identity: IdentityLimits,
        _cancel: &Cancel,
    ) -> Result<ProbabilityProductKey, ModelKeyError> {
        fsl_replay::pending_product_key_with_budget(key, pending, identity, &self.item.ctx())
    }

    #[implements("FR-196-AC-28", "FSpec-FR-725-AC-14")]
    fn activated_product_key(
        &mut self,
        key: &ProbabilityProductKey,
        instance: &ObjectReference,
        phase: fsl_replay::ActivationPhase,
        identity: IdentityLimits,
        _cancel: &Cancel,
    ) -> Result<ProbabilityProductKey, ModelKeyError> {
        fsl_replay::activated_product_key_with_budget(
            key,
            instance,
            phase,
            identity,
            &self.item.ctx(),
        )
    }

    /// The refusal an admission denial recorded takes precedence: the
    /// encoder's own error after a denied reservation only reports that it
    /// stopped.
    #[implements("FR-196-AC-28", "FR-204-AC-45")]
    fn denied(&mut self) -> ProbabilityDocumentError {
        NativeProbabilityAdmission::denied(self)
    }

    fn refusal(&mut self, error: ModelKeyError) -> ProbabilityDocumentError {
        if let Some(stopped) = self.take_stop() {
            return stopped;
        }
        key_refusal(&self.item.ctx(), error)
    }

    #[implements("FR-204-AC-45")]
    fn expansion_refusal(&mut self, error: ModelKeyExpansionError) -> ProbabilityDocumentError {
        if let Some(stopped) = self.take_stop() {
            return stopped;
        }
        expansion_refusal(&self.item.ctx(), error)
    }
}

impl<'budget, 'borrow, 'ctx> crate::exact_probabilistic::route::FundedProbability<'ctx>
    for NativeProbabilityAdmission<'budget, 'borrow, 'ctx>
{
    #[implements("FR-196-AC-28", "FR-204-AC-45")]
    fn encode_identity(
        &mut self,
        value: &impl filament_canonical::Encode,
        identity: IdentityLimits,
    ) -> Result<Vec<u8>, ModelKeyError> {
        ModelKeyScope::new(identity, self.item.bounds(), self.item.storage()).encode(value)
    }

    #[implements("FR-920-AC-15")]
    fn digital_key_with_delay(
        &mut self,
        input: fsl_replay::DigitalProductKeyInput,
        unit: &filament_exact::NodeKey,
        true_sum: &crate::exact_probabilistic::Q,
        total_sum: &crate::exact_probabilistic::Q,
        identity: IdentityLimits,
    ) -> Result<ProbabilityProductKey, ModelKeyError> {
        fsl_replay::digital_probability_product_key_with_delay(
            input,
            unit,
            &*true_sum,
            &*total_sum,
            identity,
            &self.item.ctx(),
        )
    }

    #[implements("FR-196-AC-28", "FR-920-AC-11", "FSpec-FR-725-AC-14")]
    fn general_region_key(
        &mut self,
        key: &fsl_replay::RegionKey,
        control: &fsl_replay::GeneralLongRunControl,
        pending: Option<&[u8]>,
        model: &[u8],
        clocks: &[Vec<u8>],
        binding: Option<&ObjectReference>,
        unit: &filament_exact::NodeKey,
        identity: IdentityLimits,
    ) -> Result<ProbabilityProductKey, ModelKeyError> {
        key.encode_general_from_canonical_with_budget(
            control,
            pending,
            model,
            clocks,
            binding,
            unit,
            identity,
            &self.item.ctx(),
        )
    }

    #[implements("FR-204-AC-45")]
    fn clone_general_control(
        &mut self,
        control: &fsl_replay::GeneralLongRunControl,
        identity: IdentityLimits,
    ) -> Result<fsl_replay::GeneralLongRunControl, ModelKeyError> {
        control.clone_with_budget(identity, &self.item.ctx())
    }
}

pub(super) fn rational_bytes(value: &Rational) -> usize {
    usize::try_from(
        value
            .numerator()
            .magnitude_bits()
            .saturating_add(value.denominator().magnitude_bits())
            .div_ceil(8),
    )
    .unwrap_or(usize::MAX)
}

/// The retained-storage account of one candidate document. It holds no
/// context: every charge runs under the route context retained by its item,
/// so the route can keep evaluating while the account is open.
pub(super) struct CandidateBudget {
    pub(super) retained: u64,
    storage_bound: u64,
    pub(super) identity: IdentityLimits,
    leases: Vec<filament_exact::StorageLease>,
    stopped: Option<ProbabilityDocumentError>,
    key_stop: Option<Stop>,
}
impl CandidateBudget {
    fn unbounded() -> Self {
        Self {
            retained: 0,
            storage_bound: u64::MAX,
            identity: IdentityLimits::default(),
            leases: Vec::new(),
            stopped: None,
            key_stop: None,
        }
    }

    #[implements("FR-203-AC-29")]
    pub(super) fn new(limits: ProbabilityDocumentLimits) -> Self {
        Self {
            retained: 0,
            storage_bound: limits.storage_bytes,
            identity: IdentityLimits::default(),
            leases: Vec::new(),
            stopped: None,
            key_stop: None,
        }
    }
    pub(super) fn admission<'budget, 'item, 'exec>(
        &'budget mut self,
        item: &'item mut ItemExec<'exec>,
    ) -> NativeProbabilityAdmission<'budget, 'item, 'exec> {
        NativeProbabilityAdmission::with_budget(self, item)
    }
    fn deny(&mut self, error: ProbabilityDocumentError) -> FundingDenied {
        self.stopped.get_or_insert(error);
        FundingDenied
    }
    pub(super) fn denied(&mut self) -> ProbabilityDocumentError {
        self.stopped.take().unwrap_or(ProbabilityDocumentError::KeyDenied)
    }
    pub(super) fn reserve(
        &mut self,
        item: &mut ItemExec<'_>,
        bytes: usize,
    ) -> Result<(), ProbabilityDocumentError> {
        self.poll(item).map_err(|_| self.denied())?;
        let bytes = u64::try_from(bytes).map_err(|_| ProbabilityDocumentError::KeySizeOverflow)?;
        let actual = self
            .retained
            .checked_add(bytes)
            .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
        if actual > self.storage_bound {
            return Err(ProbabilityDocumentError::Limit {
                limit: fsl_replay::ProbabilityDocumentLimit::StorageBytes,
                bound: self.storage_bound,
                actual,
            });
        }
        let lease = item
            .storage()
            .reserve(bytes)
            .map_err(|stop| self.deny(stop_error(&item.ctx(), stop)))
            .map_err(|_| self.denied())?;
        self.leases.push(lease);
        self.retained = actual;
        Ok(())
    }
    fn reserve_storage(
        &mut self,
        item: &mut ItemExec<'_>,
        bytes: u64,
    ) -> Result<(), ProbabilityDocumentError> {
        self.poll(item).map_err(|_| self.denied())?;
        let lease = item
            .storage()
            .reserve(bytes)
            .map_err(|stop| stop_error(&item.ctx(), stop))?;
        self.leases.push(lease);
        Ok(())
    }
    pub(super) fn key(
        &mut self,
        item: &mut ItemExec<'_>,
        binding: Option<&ObjectReference>,
        raw: &[u8],
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
        let key = {
            let context = item.ctx();
            keys::model_state_key_with_budget(binding, raw, self.identity, &context)
                .map_err(|error| key_refusal(&context, error))?
        };
        // The key is retained in the certificate rows: it counts against the
        // document's working storage like every other retained row byte.
        self.reserve(item, key.as_bytes().len())?;
        Ok(key)
    }
    pub(super) fn retain_row(
        &mut self,
        item: &mut ItemExec<'_>,
        row: &ExactProbabilityValue,
    ) -> Result<(), ProbabilityDocumentError> {
        self.reserve(
            item,
            std::mem::size_of::<ExactProbabilityValue>()
                .saturating_add(row.state.as_bytes().len())
                .saturating_add(rational_bytes(&row.value)),
        )
    }
    /// Poll the route's cancellation and deadline between discrete steps.
    pub(super) fn poll(&mut self, item: &mut ItemExec<'_>) -> Result<(), FundingDenied> {
        item.poll()
            .map_err(|record| self.deny(ProbabilityDocumentError::Stopped(record)))
    }
}

#[implements("FR-203-AC-29", "FR-201-AC-44", "FSpec-FR-412-AC-45")]
pub(super) fn values(
    product: &ProbProduct,
    bindings: &[fsl_replay::ClaimBinding],
    values: &[ExtRational],
    budget: &mut CandidateBudget,
    item: &mut ItemExec<'_>,
) -> Result<ExactProbabilityCertificate, ProbabilityDocumentError> {
    if product.states.len() != values.len() {
        return Err(ProbabilityDocumentError::Malformed);
    }
    budget.reserve(
        item,
        values
            .len()
            .saturating_mul(std::mem::size_of::<ExactProbabilityValue>()),
    )?;
    let mut rows = Vec::with_capacity(values.len().saturating_mul(bindings.len().max(1)));
    if bindings.is_empty() {
        for (state, value) in product.states.iter().zip(values) {
            budget.poll(item)?;
            let ExtRational::Finite(value) = value else {
                continue;
            };
            budget.reserve(item, rational_bytes(value))?;
            rows.push(ExactProbabilityValue {
                state: budget.key(item, None, &state.model)?,
                value: super::arithmetic::owned_copy(item, value).map_err(arithmetic_error)?,
            });
        }
    } else {
        let mut root_positions = BTreeMap::<u32, usize>::new();
        let mut roots_by_binding = vec![Vec::new(); bindings.len()];
        for (ordinal, _, initial) in &product.initial {
            budget.poll(item)?;
            // `explore` emits roots in initial-state then binding order. The
            // ordinal is retained in `product.initial` independently of the
            // ModelInstance representation used by the evaluator/checker.
            let position = root_positions.entry(*ordinal).or_default();
            let binding_index = *position;
            *position += 1;
            if binding_index < roots_by_binding.len() {
                roots_by_binding[binding_index].push(*initial);
            }
        }
        for (binding_index, binding) in bindings.iter().enumerate() {
            budget.poll(item)?;
            let mut reached = BTreeSet::new();
            let mut pending = VecDeque::new();
            for initial in &roots_by_binding[binding_index] {
                budget.poll(item)?;
                if reached.insert(initial.index()) {
                    pending.push_back(*initial);
                }
            }
            while let Some(state) = pending.pop_front() {
                budget.poll(item)?;
                for edge in product.outgoing(state) {
                    budget.poll(item)?;
                    if reached.insert(edge.to.index()) {
                        pending.push_back(edge.to);
                    }
                }
            }
            for (index, (state, value)) in product.states.iter().zip(values).enumerate() {
                budget.poll(item)?;
                if !reached.contains(&index) {
                    continue;
                }
                let ExtRational::Finite(value) = value else {
                    continue;
                };
                budget.reserve(item, rational_bytes(value))?;
                rows.push(ExactProbabilityValue {
                    state: budget.key(item, Some(&binding.reference), &state.model)?,
                    value: super::arithmetic::owned_copy(item, value).map_err(arithmetic_error)?,
                });
            }
        }
    }
    sort(&mut rows, |row| &row.state, item)?;
    let mut unique = Vec::with_capacity(rows.len());
    for row in rows {
        budget.poll(item)?;
        if let Some(previous) = unique.last() {
            let previous: &ExactProbabilityValue = previous;
            if previous.state == row.state {
                if previous.value != row.value {
                    return Err(ProbabilityDocumentError::Malformed);
                }
                continue;
            }
        }
        unique.push(row);
    }
    Ok(ExactProbabilityCertificate { values: unique })
}

/// Build the complete keys for all product states whose exact value is
/// positive infinity, preserving each admitted binding's reachable graph.
pub(super) fn positive_infinity_values(
    product: &ProbProduct,
    bindings: &[fsl_replay::ClaimBinding],
    values: &[ExtRational],
    budget: &mut CandidateBudget,
    item: &mut ItemExec<'_>,
) -> Result<Vec<fsl_replay::ProbabilityProductKey>, ProbabilityDocumentError> {
    if product.states.len() != values.len() {
        return Err(ProbabilityDocumentError::Malformed);
    }
    let mut keys = Vec::new();
    if bindings.is_empty() {
        for (state, value) in product.states.iter().zip(values) {
            budget.poll(item)?;
            if matches!(value, ExtRational::PlusInfinity) {
                keys.push(budget.key(item, None, &state.model)?);
            }
        }
    } else {
        let mut root_positions = BTreeMap::<u32, usize>::new();
        let mut roots_by_binding = vec![Vec::new(); bindings.len()];
        for (ordinal, _, initial) in &product.initial {
            budget.poll(item)?;
            let position = root_positions.entry(*ordinal).or_default();
            let binding_index = *position;
            *position += 1;
            if binding_index < roots_by_binding.len() {
                roots_by_binding[binding_index].push(*initial);
            }
        }
        for (binding_index, binding) in bindings.iter().enumerate() {
            budget.poll(item)?;
            let mut reached = BTreeSet::new();
            let mut pending = VecDeque::new();
            for initial in &roots_by_binding[binding_index] {
                budget.poll(item)?;
                if reached.insert(initial.index()) {
                    pending.push_back(*initial);
                }
            }
            while let Some(state) = pending.pop_front() {
                budget.poll(item)?;
                for edge in product.outgoing(state) {
                    budget.poll(item)?;
                    if reached.insert(edge.to.index()) {
                        pending.push_back(edge.to);
                    }
                }
            }
            for (index, (state, value)) in product.states.iter().zip(values).enumerate() {
                budget.poll(item)?;
                if reached.contains(&index) && matches!(value, ExtRational::PlusInfinity) {
                    keys.push(budget.key(item, Some(&binding.reference), &state.model)?);
                }
            }
        }
    }
    sort(&mut keys, |key| key, item)?;
    let mut unique = Vec::with_capacity(keys.len());
    for key in keys {
        budget.poll(item)?;
        if unique.last() != Some(&key) {
            unique.push(key);
        }
    }
    Ok(unique)
}

pub(super) fn values_for_reference(
    product: &ProbProduct,
    binding: Option<&ObjectReference>,
    solved: &[ExtRational],
    budget: &mut CandidateBudget,
    item: &mut ItemExec<'_>,
) -> Result<ExactProbabilityCertificate, ProbabilityDocumentError> {
    let bindings = match binding {
        None => Vec::new(),
        Some(reference) => {
            let instance = product
                .initial
                .iter()
                .find_map(|(_, instance, _)| instance.clone())
                .ok_or(ProbabilityDocumentError::Malformed)?;
            vec![fsl_replay::ClaimBinding {
                instance,
                reference: reference.clone(),
            }]
        }
    };
    values(product, &bindings, solved, budget, item)
}

// Heapsort keeps comparison work logarithmic per item without temporary rows.
#[implements("FR-203-AC-29")]
pub(super) fn sort<T>(
    rows: &mut [T],
    key: impl Fn(&T) -> &ProbabilityProductKey,
    item: &ItemExec<'_>,
) -> Result<(), ProbabilityDocumentError> {
    let len = rows.len();
    for root in (0..len / 2).rev() {
        item.poll().map_err(ProbabilityDocumentError::Stopped)?;
        sift_down(rows, root, len, &key, item)?;
    }
    for end in (1..len).rev() {
        item.poll().map_err(ProbabilityDocumentError::Stopped)?;
        rows.swap(0, end);
        sift_down(rows, 0, end, &key, item)?;
    }
    Ok(())
}

#[implements("FR-203-AC-29")]
fn sift_down<T>(
    rows: &mut [T],
    mut root: usize,
    end: usize,
    key: &impl Fn(&T) -> &ProbabilityProductKey,
    item: &ItemExec<'_>,
) -> Result<(), ProbabilityDocumentError> {
    loop {
        item.poll().map_err(ProbabilityDocumentError::Stopped)?;
        let left = root.saturating_mul(2).saturating_add(1);
        if left >= end {
            return Ok(());
        }
        let right = left.saturating_add(1);
        let child = if right < end
            && compare_rows(rows, left, right, key, item)? == std::cmp::Ordering::Less
        {
            right
        } else {
            left
        };
        if compare_rows(rows, root, child, key, item)? != std::cmp::Ordering::Less {
            return Ok(());
        }
        rows.swap(root, child);
        root = child;
    }
}

#[implements("FR-203-AC-29")]
fn compare_rows<T>(
    rows: &[T],
    left: usize,
    right: usize,
    key: &impl Fn(&T) -> &ProbabilityProductKey,
    item: &ItemExec<'_>,
) -> Result<std::cmp::Ordering, ProbabilityDocumentError> {
    item.poll().map_err(ProbabilityDocumentError::Stopped)?;
    Ok(key(&rows[left])
        .as_bytes()
        .cmp(key(&rows[right]).as_bytes()))
}

#[implements("FR-920-AC-8", "FR-920-AC-11")]
pub(super) fn ranks(
    product: &ProbProduct,
    policy: &[Option<usize>],
    committed: &[bool],
    candidate: &mut CandidateBudget,
    item: &mut ItemExec<'_>,
) -> Result<Vec<Option<u64>>, ProbabilityDocumentError> {
    ranks_where(product, policy, committed, |_| true, candidate, item)
}

/// Positive-support ranks within a caller-established state domain. Excluded
/// zero-probability event states supply no shortcut to positive event progress.
#[implements("FR-196-AC-15", "FR-920-AC-8", "FR-920-AC-11")]
pub(super) fn ranks_where(
    product: &ProbProduct,
    policy: &[Option<usize>],
    committed: &[bool],
    included: impl Fn(ProbStateId) -> bool,
    candidate: &mut CandidateBudget,
    item: &mut ItemExec<'_>,
) -> Result<Vec<Option<u64>>, ProbabilityDocumentError> {
    let count = product.states.len();
    if committed.len() != count {
        return Err(ProbabilityDocumentError::Malformed);
    }
    candidate.reserve(
        item,
        count.saturating_mul(
            std::mem::size_of::<Vec<usize>>()
                + std::mem::size_of::<Option<u64>>()
                + std::mem::size_of::<usize>(),
        ),
    )?;
    let mut reverse = vec![Vec::new(); count];
    let mut rank: Vec<Option<u64>> = vec![None; count];
    let mut queue = VecDeque::new();
    queue.try_reserve_exact(count).map_err(|_| {
        ProbabilityDocumentError::KeyEncoding(
            fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                requested: count.saturating_mul(std::mem::size_of::<usize>()),
            },
        )
    })?;
    for state in product.ids() {
        candidate.poll(item)?;
        if !included(state) {
            continue;
        }
        let mut decided = committed[state.index()];
        if !decided {
            for (terminal, _) in &product.decided {
                candidate.poll(item)?;
                if *terminal == state {
                    decided = true;
                    break;
                }
            }
        }
        if decided {
            rank[state.index()] = Some(0);
            queue.push_back(state.index());
            continue;
        }
        let choice = policy_action(product, state, policy, item)
            .map_err(witness_error)?
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let steps = action_steps(product, state, &choice, item)
            .map_err(witness_error)?
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let zero = super::arithmetic::from_integer(item, &filament_exact::Integer::from(0_u64))
            .map_err(arithmetic_error)?;
        for step in steps {
            candidate.poll(item)?;
            if super::arithmetic::compare(item, &step.probability, &zero)
                .map_err(arithmetic_error)?
                == std::cmp::Ordering::Greater
                && included(step.to)
            {
                let targets = &mut reverse[step.to.index()];
                if targets.len() == targets.capacity() {
                    let capacity = targets.capacity().saturating_mul(2).max(1);
                    let requested = capacity
                        .checked_mul(std::mem::size_of::<usize>())
                        .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
                    candidate.reserve(item, requested)?;
                    targets
                        .try_reserve_exact(capacity - targets.len())
                        .map_err(|_| {
                            ProbabilityDocumentError::KeyEncoding(
                                fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                                    requested,
                                },
                            )
                        })?;
                }
                reverse[step.to.index()].push(state.index());
            }
        }
    }
    while let Some(next) = queue.pop_front() {
        candidate.poll(item)?;
        let following = rank[next]
            .ok_or(ProbabilityDocumentError::Malformed)?
            .checked_add(1)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        for previous in &reverse[next] {
            candidate.poll(item)?;
            if rank[*previous].is_none() {
                rank[*previous] = Some(following);
                queue.push_back(*previous);
            }
        }
    }
    for state in product.ids() {
        candidate.poll(item)?;
        if included(state) && rank[state.index()].is_none() {
            return Err(ProbabilityDocumentError::Malformed);
        }
    }
    Ok(rank)
}

fn witness_error(error: crate::exact_probabilistic::WitnessError) -> ProbabilityDocumentError {
    match error {
        crate::exact_probabilistic::WitnessError::Stopped(stop) => {
            ProbabilityDocumentError::Stopped(stop.0)
        }
        _ => ProbabilityDocumentError::Malformed,
    }
}

pub(super) fn arithmetic_error(
    error: crate::exact_probabilistic::Fail,
) -> ProbabilityDocumentError {
    match error {
        crate::exact_probabilistic::Fail::Stopped(stop) => ProbabilityDocumentError::Stopped(stop),
        crate::exact_probabilistic::Fail::Kernel(stop) => ProbabilityDocumentError::Kernel(stop),
    }
}

#[implements("FR-203-AC-29", "FR-204-AC-45")]
pub(super) fn build_product(
    cx: &mut ProductCx<'_, '_>,
    mut request: ProductRequest<'_>,
    accounting: &mut accounting::Capture,
) -> Step<(ProbBuild, Option<PropertyMonitor>)> {
    use crate::exact_probabilistic::{
        build_retaining_monitor_in_scope, build_retaining_monitor_with_admission,
        BudgetedProductError,
    };
    let claim = cx.claim;
    let limits = cx.limits;
    let cancel = cx.cancel;
    let simulation = cx.simulation.clone();
    let subject_meter = cx.item().ctx().bounds().limits().clone();
    let subject = cx.subject(&subject_meter);
    let built = if let Some((budget, item)) = cx.candidate_and_item_mut() {
        let identity = budget.identity;
        let proof_bounds = std::mem::take(&mut request.subject.proof_bounds);
        let result = {
            let mut admission = budget.admission(item);
            build_retaining_monitor_with_admission(
                accounting::product(accounting, request),
                identity,
                &mut admission,
                candidate::NativeProbabilityOperations,
            )
        };
        match result {
            Ok(built) => built,
            Err(BudgetedProductError::Product(error)) => {
                return stop(build_refusal(error, subject, item))
            }
            Err(BudgetedProductError::Key(error)) => {
                return stop(document_failure_at_claim(
                    key_refusal(&item.ctx(), error),
                    subject,
                    claim,
                    item,
                ));
            }
            Err(BudgetedProductError::Undefined(_)) => {
                    // The proof-only budgeted builder does not retain a failing path.
                    // Re-explore only that case under the same finite state, edge,
                    // expansion and evaluation limits; keys are bounded by the
                    // model identity owner, then admitted again by native replay.
                    let undefined_request = ProductRequest {
                        subject: fsl_eval::model_subject::ModelSubject {
                            simulation: simulation.clone(),
                            proof_bounds,
                        },
                        claim,
                        limits,
                    };
                    let result = build_retaining_monitor_in_scope(
                        accounting::product(accounting, undefined_request),
                        item,
                        cancel,
                        candidate::NativeProbabilityOperations,
                    );
                    match result {
                        Ok(built) => built,
                        Err(error) => return stop(build_refusal(error, subject, item)),
                    }
            }
        }
    } else {
        match build_retaining_monitor_in_scope(
            accounting::product(accounting, request),
            cx.item_mut(),
            cancel,
            candidate::NativeProbabilityOperations,
        ) {
            Ok(built) => built,
            Err(error) => return stop(build_refusal(error, subject, cx.item())),
        }
    };
    Ok(built)
}
