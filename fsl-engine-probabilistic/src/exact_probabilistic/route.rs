// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-038 RL-7 "Declared data": EN-5's own reading of the conditions the
//! route admission table tests. The table is
//! [`fsl_eval::simulation::model::en5_admission`]; the certificate checker
//! establishes the same conditions with its own code. The route choice and
//! its time-lock search are in the analyze adapter.

use filament_checked::model::temporal::FormulaNode;
use filament_checked::model::temporal::UnaryTemporal;
use std::collections::BTreeSet;

use filament_checked::model::probabilistic::Bound;
use filament_checked::model::probabilistic::BoundedMeasure;
use filament_checked::model::probabilistic::CheckedPredicate;
use filament_checked::model::probabilistic::CheckedTemporalFormula;
use filament_checked::model::probabilistic::DelayDistribution;
use filament_checked::model::probabilistic::Event;
use filament_checked::model::probabilistic::FractionMeasure;
use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::ProbScheduler;
use filament_checked::model::probabilistic::ReachTarget;
use filament_checked::model::probabilistic::Weighting;
use filament_checked::model::temporal::BinaryTemporal;
use filament_checked::model::temporal::CheckedInterval;
use filament_exact::{Cancel, ValueType};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{ModelKeyError, ModelKeyExpansionError};
use fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError;
use fsl_eval::simulation::model::{
    workload_mean_time, ClaimForm, DelayClass, ModelSystem, PredicateReading, ReadFrom,
    RouteConditions, TimedSystem,
};
use ix_trace_rs::implements;

use super::digital;

/// The caller's native operations on each existing probability accounting view.
///
/// A view borrows the item's execution context. Its storage is leased from the
/// item's own storage budget, reserved before it grows and released when the
/// view drops. The caller never substitutes a new visit count.
pub trait ProbabilityOperations: Copy {
    /// A native view borrowing one original item scope.
    type Admission<'borrow, 'ctx>: FundedProbability<'ctx>
    where
        'ctx: 'borrow;

    /// Borrow the original item for one or more native operations.
    fn admission<'borrow, 'ctx>(
        &self,
        item: &'borrow mut super::item::ItemExec<'ctx>,
    ) -> Self::Admission<'borrow, 'ctx>
    where
        'ctx: 'borrow;
}

/// A native funding operation was denied. The view retains the first cause;
/// [`ProbabilityFunding::refusal`] recovers it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FundingDenied;

/// The failure of a key operation run on a funded view: the view denied it and
/// recorded the cause, or the operation failed on its own terms.
#[derive(Debug)]
pub enum KeyFailure {
    /// A funding operation was denied; [`ProbabilityFunding::denied`] has the
    /// recorded cause.
    Denied,
    /// The operation's own refusal or stop.
    Key(ModelKeyError),
}

impl From<ModelKeyError> for KeyFailure {
    fn from(error: ModelKeyError) -> Self {
        Self::Key(error)
    }
}

impl From<FundingDenied> for KeyFailure {
    fn from(_: FundingDenied) -> Self {
        Self::Denied
    }
}

/// The refusal a key `failure` is on `view`: the recorded cause of a denial,
/// or the view's reading of the operation's own error.
pub fn key_refusal<'a>(
    view: &mut (impl ProbabilityFunding<'a> + ?Sized),
    failure: KeyFailure,
) -> fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError {
    match failure {
        KeyFailure::Denied => view.denied(),
        KeyFailure::Key(error) => view.refusal(error),
    }
}

/// Native identity operations funded by the caller's original item scope.
///
/// Implementations retain the original item, storage leases and first
/// refusal. The producer supplies geometry and physical sums; the caller
/// supplies their native encoding and copying operations.
pub trait ProbabilityFunding<'a> {
    /// The item this view borrows, for the duration of this borrow.
    fn item(&self) -> &super::item::ItemExec<'a>;

    /// The item when an evaluator entry needs its context exclusively.
    fn item_mut(&mut self) -> &mut super::item::ItemExec<'a>;

    /// The original cancellation handle.
    fn cancel(&self) -> &'a Cancel {
        self.item().cancel()
    }

    /// Admit one state or edge visit against the item-wide count.
    fn visit(&mut self) -> Result<(), FundingDenied>;

    /// Poll cancellation and the deadline; no count is taken.
    fn poll(&mut self) -> Result<(), FundingDenied>;

    /// Check storage against the item storage budget without reserving it.
    fn check_storage(&mut self, bytes: u64) -> Result<(), FundingDenied>;

    /// Reserve storage from the item storage budget, held until the view drops.
    fn reserve_storage(&mut self, bytes: u64) -> Result<(), FundingDenied>;

    /// Reserve `bytes` of retained or working storage from the item storage
    /// budget, as the exact operations' buffers grow.
    fn reserve(&mut self, bytes: usize) -> Result<(), FundingDenied>;

    /// Admit the borrowed integer under the item's integer-bit limit before
    /// it is inspected or rendered.
    fn integer(&mut self, value: &filament_exact::Integer) -> Result<(), FundingDenied>;

    /// Read canonical identity bytes under the same caller admission.
    fn read_identity(
        &mut self,
        bytes: &[u8],
        identity: IdentityLimits,
    ) -> Result<filament_canonical::Document, ModelKeyError>;

    /// Encode ordinary producer geometry with the original native metadata.
    #[allow(
        clippy::too_many_arguments,
        reason = "Borrow the native encoder's existing inputs."
    )]
    fn ordinary_region_key(
        &mut self,
        key: &fsl_replay_base::probability_certificate::region_key::types::RegionKey,
        model: &[u8],
        clocks: &[Vec<u8>],
        binding: Option<&filament_exact::ObjectReference>,
        unit: &filament_exact::NodeKey,
        identity: IdentityLimits,
        cancel: &Cancel,
    ) -> Result<fsl_replay_base::product_action::ProbabilityProductKey, ModelKeyError>;

    /// Attach the original pending draw using this same native admission.
    fn pending_product_key(
        &mut self,
        key: &fsl_replay_base::product_action::ProbabilityProductKey,
        pending: &[u8],
        identity: IdentityLimits,
        cancel: &Cancel,
    ) -> Result<fsl_replay_base::product_action::ProbabilityProductKey, ModelKeyError>;

    /// Attach the original instance and phase using this same native admission.
    fn activated_product_key(
        &mut self,
        key: &fsl_replay_base::product_action::ProbabilityProductKey,
        instance: &filament_exact::ObjectReference,
        phase: fsl_replay_base::probability_certificate::vocabulary::ActivationPhase,
        identity: IdentityLimits,
        cancel: &Cancel,
    ) -> Result<fsl_replay_base::product_action::ProbabilityProductKey, ModelKeyError>;

    /// The refusal the first denied funding operation recorded: a stop keeps
    /// its record, so a cancellation or deadline is never read as a verdict.
    fn denied(
        &mut self,
    ) -> fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError;

    /// Recover the original refusal, including the first admission denial.
    fn refusal(
        &mut self,
        error: ModelKeyError,
    ) -> fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError;

    /// Recover the original expansion or key refusal.
    fn expansion_refusal(
        &mut self,
        error: fsl_eval::simulation::model::ModelKeyExpansionError,
    ) -> fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError;
}

/// Object-safe caller operations needed by bounded model reconstruction.
/// Rich identity encoders stay on [`ProbabilityFunding`]; this view exposes
/// the same underlying owner for scoped context and refusal handling.
pub trait ProbabilityFundingCore<'a> {
    /// The original item context.
    fn item(&self) -> &super::item::ItemExec<'a>;
    /// The original item context for an evaluator entry.
    fn item_mut(&mut self) -> &mut super::item::ItemExec<'a>;
    /// The original cancellation handle.
    fn cancel(&self) -> &'a Cancel;
    /// Take one item-wide visit.
    fn visit(&mut self) -> Result<(), FundingDenied>;
    /// Poll the original cancellation/deadline owner.
    fn poll(&mut self) -> Result<(), FundingDenied>;
    /// Recover the first funding refusal.
    fn denied(&mut self) -> ProbabilityDocumentError;
    /// Preserve a key refusal under this owner.
    fn refusal(&mut self, error: ModelKeyError) -> ProbabilityDocumentError;
    /// Preserve an expansion refusal under this owner.
    fn expansion_refusal(&mut self, error: ModelKeyExpansionError) -> ProbabilityDocumentError;
}

impl<'a, T: ProbabilityFunding<'a> + ?Sized> ProbabilityFundingCore<'a> for T {
    fn item(&self) -> &super::item::ItemExec<'a> {
        ProbabilityFunding::item(self)
    }
    fn item_mut(&mut self) -> &mut super::item::ItemExec<'a> {
        ProbabilityFunding::item_mut(self)
    }
    fn cancel(&self) -> &'a Cancel {
        ProbabilityFunding::cancel(self)
    }
    fn visit(&mut self) -> Result<(), FundingDenied> {
        ProbabilityFunding::visit(self)
    }
    fn poll(&mut self) -> Result<(), FundingDenied> {
        ProbabilityFunding::poll(self)
    }
    fn denied(&mut self) -> ProbabilityDocumentError {
        ProbabilityFunding::denied(self)
    }
    fn refusal(&mut self, error: ModelKeyError) -> ProbabilityDocumentError {
        ProbabilityFunding::refusal(self, error)
    }
    fn expansion_refusal(&mut self, error: ModelKeyExpansionError) -> ProbabilityDocumentError {
        ProbabilityFunding::expansion_refusal(self, error)
    }
}

/// Native codecs and copies on the same funded view as the producer's model work.
pub trait FundedProbability<'a>: ProbabilityFunding<'a> {
    /// Encode identity events under the same caller admission.
    fn encode_identity(
        &mut self,
        value: &impl filament_canonical::Encode,
        identity: IdentityLimits,
    ) -> Result<Vec<u8>, ModelKeyError>;

    /// Encode a delay accumulator from the producer's physical sums.
    fn digital_key_with_delay(
        &mut self,
        input: fsl_replay_base::probability_certificate::vocabulary::DigitalProductKeyInput,
        unit: &filament_exact::NodeKey,
        true_sum: &super::item::Q,
        total_sum: &super::item::Q,
        identity: IdentityLimits,
    ) -> Result<fsl_replay_base::product_action::ProbabilityProductKey, ModelKeyError>;

    /// Encode the producer's general geometry with original native metadata.
    #[allow(
        clippy::too_many_arguments,
        reason = "Borrow the native encoder's existing inputs."
    )]
    fn general_region_key(
        &mut self,
        key: &fsl_replay_base::probability_certificate::region_key::types::RegionKey,
        control: &fsl_replay_base::probability_certificate::document::vocabulary::GeneralLongRunControl,
        pending: Option<&[u8]>,
        model: &[u8],
        clocks: &[Vec<u8>],
        binding: Option<&filament_exact::ObjectReference>,
        unit: &filament_exact::NodeKey,
        identity: IdentityLimits,
    ) -> Result<fsl_replay_base::product_action::ProbabilityProductKey, ModelKeyError>;

    /// Copy an original native control under this same admission.
    fn clone_general_control(
        &mut self,
        control: &fsl_replay_base::probability_certificate::document::vocabulary::GeneralLongRunControl,
        identity: IdentityLimits,
    ) -> Result<
        fsl_replay_base::probability_certificate::document::vocabulary::GeneralLongRunControl,
        ModelKeyError,
    >;
}

impl<'borrow, 'ctx, T: FundedProbability<'ctx> + ?Sized> FundedProbability<'ctx>
    for &'borrow mut T
{
    fn encode_identity(
        &mut self,
        value: &impl filament_canonical::Encode,
        identity: IdentityLimits,
    ) -> Result<Vec<u8>, ModelKeyError> {
        (**self).encode_identity(value, identity)
    }
    fn digital_key_with_delay(
        &mut self,
        input: fsl_replay_base::probability_certificate::vocabulary::DigitalProductKeyInput,
        unit: &filament_exact::NodeKey,
        true_sum: &super::item::Q,
        total_sum: &super::item::Q,
        identity: IdentityLimits,
    ) -> Result<fsl_replay_base::product_action::ProbabilityProductKey, ModelKeyError> {
        (**self).digital_key_with_delay(input, unit, true_sum, total_sum, identity)
    }
    fn general_region_key(
        &mut self,
        key: &fsl_replay_base::probability_certificate::region_key::types::RegionKey,
        control: &fsl_replay_base::probability_certificate::document::vocabulary::GeneralLongRunControl,
        pending: Option<&[u8]>, model: &[u8], clocks: &[Vec<u8>],
        binding: Option<&filament_exact::ObjectReference>, unit: &filament_exact::NodeKey,
        identity: IdentityLimits,
    ) -> Result<fsl_replay_base::product_action::ProbabilityProductKey, ModelKeyError> {
        (**self).general_region_key(key, control, pending, model, clocks, binding, unit, identity)
    }
    fn clone_general_control(
        &mut self,
        control: &fsl_replay_base::probability_certificate::document::vocabulary::GeneralLongRunControl,
        identity: IdentityLimits,
    ) -> Result<fsl_replay_base::probability_certificate::document::vocabulary::GeneralLongRunControl, ModelKeyError> {
        (**self).clone_general_control(control, identity)
    }
}

impl<'borrow, 'ctx, T: ProbabilityFunding<'ctx> + ?Sized> ProbabilityFunding<'ctx>
    for &'borrow mut T
{
    fn item(&self) -> &super::item::ItemExec<'ctx> { (**self).item() }
    fn item_mut(&mut self) -> &mut super::item::ItemExec<'ctx> { (**self).item_mut() }
    fn cancel(&self) -> &'ctx Cancel { (**self).cancel() }
    fn visit(&mut self) -> Result<(), FundingDenied> { (**self).visit() }
    fn poll(&mut self) -> Result<(), FundingDenied> { (**self).poll() }
    fn check_storage(&mut self, bytes: u64) -> Result<(), FundingDenied> { (**self).check_storage(bytes) }
    fn reserve_storage(&mut self, bytes: u64) -> Result<(), FundingDenied> { (**self).reserve_storage(bytes) }
    fn reserve(&mut self, bytes: usize) -> Result<(), FundingDenied> { (**self).reserve(bytes) }
    fn integer(&mut self, value: &filament_exact::Integer) -> Result<(), FundingDenied> { (**self).integer(value) }
    fn read_identity(&mut self, bytes: &[u8], identity: IdentityLimits) -> Result<filament_canonical::Document, ModelKeyError> {
        (**self).read_identity(bytes, identity)
    }
    fn ordinary_region_key(
        &mut self,
        key: &fsl_replay_base::probability_certificate::region_key::types::RegionKey,
        model: &[u8], clocks: &[Vec<u8>], binding: Option<&filament_exact::ObjectReference>,
        unit: &filament_exact::NodeKey, identity: IdentityLimits, cancel: &Cancel,
    ) -> Result<fsl_replay_base::product_action::ProbabilityProductKey, ModelKeyError> {
        (**self).ordinary_region_key(key, model, clocks, binding, unit, identity, cancel)
    }
    fn pending_product_key(
        &mut self,
        key: &fsl_replay_base::product_action::ProbabilityProductKey,
        pending: &[u8], identity: IdentityLimits, cancel: &Cancel,
    ) -> Result<fsl_replay_base::product_action::ProbabilityProductKey, ModelKeyError> {
        (**self).pending_product_key(key, pending, identity, cancel)
    }
    fn activated_product_key(
        &mut self,
        key: &fsl_replay_base::product_action::ProbabilityProductKey,
        instance: &filament_exact::ObjectReference,
        phase: fsl_replay_base::probability_certificate::vocabulary::ActivationPhase,
        identity: IdentityLimits, cancel: &Cancel,
    ) -> Result<fsl_replay_base::product_action::ProbabilityProductKey, ModelKeyError> {
        (**self).activated_product_key(key, instance, phase, identity, cancel)
    }
    fn denied(&mut self) -> fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError {
        (**self).denied()
    }
    fn refusal(&mut self, error: ModelKeyError) -> fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError {
        (**self).refusal(error)
    }
    fn expansion_refusal(&mut self, error: fsl_eval::simulation::model::ModelKeyExpansionError) -> fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError {
        (**self).expansion_refusal(error)
    }
}

/// Each condition a row of the table tests, as EN-5 reads it.
#[implements("FR-877-AC-7", "FR-877-AC-10", "FR-877-AC-15")]
pub fn conditions(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: fsl_semantics::source::ClaimRef<'_>,
    item: &mut super::item::ItemExec<'_>,
) -> Result<Option<RouteConditions>, fsl_eval::simulation::ExpansionStop> {
    let Some(delays) = delay_class(system, claim) else {
        return Ok(None);
    };
    let (form, takes_event_maximum) = claim_form(claim);
    let read_from = match claim.activation().is_each() {
        false => match elapsed_from(claim) {
            Some(from) if !holds_at_every_initial(system, timed, claim, from, item)? => {
                ReadFrom::Later
            }
            _ => ReadFrom::Origin,
        },
        true => ReadFrom::Later,
    };
    let Some(evaluator_claim) = system
        .input()
        .probabilistic
        .claims()
        .iter()
        .find(|candidate| candidate.name() == claim.name())
    else {
        return Ok(None);
    };
    Ok(Some(RouteConditions {
        // FR-204 "Strict constraints" and FR-877 (`M < c`): strictness only,
        // as the certificate checker reads it. A closed formula the region
        // process alone reads is named by `form`.
        closed: !digital::strict_reading(timed, claim),
        delays,
        fairness: !claim.fairness().is_empty(),
        form,
        read_from,
        takes_event_maximum,
        workload_mean_time: workload_mean_time(evaluator_claim),
        workload: matches!(claim.scheduler(), ProbScheduler::Workload(_)),
        elapsed_quantile: matches!(
            claim.form(),
            ProbForm::Quantile {
                measure: BoundedMeasure::Elapsed { .. },
                ..
            }
        ),
    }))
}

/// Whether every operation of `claim`'s subject has a `discrete` delay, so
/// that no delay is the scheduler's (FR-204 "Admission").
pub fn every_delay_given(
    system: &ModelSystem<'_>,
    claim: fsl_semantics::source::ClaimRef<'_>,
) -> bool {
    matches!(delay_class(system, claim), Some(DelayClass::Given))
}

/// Whether no operation of the subject has a delay line (every delay is free).
pub fn every_delay_free(
    system: &ModelSystem<'_>,
    claim: fsl_semantics::source::ClaimRef<'_>,
) -> bool {
    matches!(delay_class(system, claim), Some(DelayClass::Free))
}

/// `given` when every operation of the subject has a `discrete` delay,
/// `free` when none has a delay, `mixed` otherwise; `None` for a continuous
/// delay.
#[implements("FR-877-AC-20", "FR-877-AC-21")]
pub(super) fn delay_class(
    system: &ModelSystem<'_>,
    claim: fsl_semantics::source::ClaimRef<'_>,
) -> Option<DelayClass> {
    delay_class_in(system, claim, None).expect("the unbudgeted classifier has no admission refusal")
}

/// The existing route classification on the original constructor prefix.
/// No new delay law, operation set or source eligibility is inferred here.
#[implements("FR-204-AC-45")]
pub(super) fn delay_class_with_admission(
    system: &ModelSystem<'_>,
    claim: fsl_semantics::source::ClaimRef<'_>,
    admission: &mut dyn ProbabilityFunding<'_>,
) -> Result<Option<DelayClass>, super::ProductRefusal> {
    delay_class_in(system, claim, Some(admission))
}

#[implements("FR-204-AC-45")]
fn delay_class_in(
    system: &ModelSystem<'_>,
    claim: fsl_semantics::source::ClaimRef<'_>,
    mut admission: Option<&mut dyn ProbabilityFunding<'_>>,
) -> Result<Option<DelayClass>, super::ProductRefusal> {
    if let Some(admission) = admission.as_deref_mut() {
        admission
            .poll()
            .map_err(|_| super::digital::source_admission_refusal(admission.denied()))?;
    }
    let mut given = BTreeSet::new();
    for delay in system.input().probabilistic.delays() {
        if let Some(admission) = admission.as_deref_mut() {
            admission
                .poll()
                .map_err(|_| super::digital::source_admission_refusal(admission.denied()))?;
        }
        let operation = delay.operation();
        if !claim
            .subject()
            .owns_operation(operation.model(), operation.key())
        {
            continue;
        }
        if !matches!(delay.distribution(), DelayDistribution::Discrete(_)) {
            return Ok(None);
        }
        let text = match admission.as_deref_mut() {
            Some(admission) => {
                // The context borrow ends before a refusal is recovered, which
                // may borrow it again.
                let read = system.operation_text_with_budget(
                    operation.declaring(),
                    operation.name(),
                    IdentityLimits::default(),
                    &ProbabilityFundingCore::item(admission).ctx(),
                );
                read.map_err(|error| {
                    super::digital::source_admission_refusal(admission.refusal(error))
                })?
            }
            None => system.operation_text(operation.declaring().clone(), operation.name()),
        };
        if let Some(text) = text {
            if let Some(admission) = admission.as_deref_mut() {
                admission
                    .poll()
                    .map_err(|_| super::digital::source_admission_refusal(admission.denied()))?;
                if given.contains(text) {
                    continue;
                }
                // This set only grows. One complete branching node per new
                // name bounds every allocation prefix, including splits.
                let node = std::mem::size_of::<&str>()
                    .saturating_mul(16)
                    .saturating_add(256);
                admission
                    .reserve_storage(u64::try_from(node).unwrap_or(u64::MAX))
                    .map_err(|_| super::digital::source_admission_refusal(admission.denied()))?;
            }
            given.insert(text);
        }
    }
    if given.is_empty() {
        return Ok(Some(DelayClass::Free));
    }
    let operations = match admission.as_deref_mut() {
        Some(admission) => {
            let read =
                system.operations_with_budget(
                    IdentityLimits::default(),
                    &ProbabilityFundingCore::item(admission).ctx(),
                );
            read.map_err(|error| {
                super::digital::source_admission_refusal(admission.refusal(error))
            })?
        }
        None => system.operations(),
    };
    for (_, _, text) in operations {
        if let Some(admission) = admission.as_deref_mut() {
            admission
                .poll()
                .map_err(|_| super::digital::source_admission_refusal(admission.denied()))?;
        }
        if !given.contains(text) {
            return Ok(Some(DelayClass::Mixed));
        }
    }
    Ok(Some(DelayClass::Given))
}

/// The form of `claim` and whether its value is the maximum of a reach,
/// until or deadline event (the minimum of the matching `always`).
fn claim_form(claim: fsl_semantics::source::ClaimRef<'_>) -> (ClaimForm, bool) {
    let at_most = |bound: &Bound| matches!(bound, Bound::AtMost(_));
    match &claim.form() {
        ProbForm::Reach { bound, target } => {
            let always = matches!(target, ReachTarget::Always(_));
            (ClaimForm::Reachability, at_most(bound) != always)
        }
        ProbForm::ExpectedReward { .. } => (ClaimForm::ExpectedAccumulate, false),
        ProbForm::MeanTime { .. } => (ClaimForm::ExpectedElapsed, false),
        ProbForm::LongRunFraction { weight, .. } => (
            match weight {
                Some(Weighting::Delay) => ClaimForm::DelayWeightedFraction,
                Some(Weighting::Reward(_)) | None => ClaimForm::DiscreteStepMeasure,
            },
            false,
        ),
        ProbForm::MeanOfFraction { fraction, .. } => (fraction_form(fraction), false),
        ProbForm::Quantile {
            measure, threshold, ..
        } => (measure_form(measure, threshold), false),
        ProbForm::Probability { bound, event } => match event {
            Event::Compare {
                measure,
                bound: compared,
            } => (measure_form(measure, compared), false),
            Event::Formula { formula, .. } => match event_shape(formula) {
                Some((form, always)) => (form, at_most(bound) != always),
                None if nested_window(formula) || window_combination(formula) => {
                    (ClaimForm::NestedWindow, false)
                }
                None => (untimed_or_other(formula), false),
            },
        },
    }
}

fn measure_form(measure: &BoundedMeasure, compared: &Bound) -> ClaimForm {
    let horizon = |timed: bool| {
        if timed {
            ClaimForm::TimeHorizonMeasure
        } else {
            ClaimForm::DiscreteStepMeasure
        }
    };
    match measure {
        BoundedMeasure::Elapsed { .. } => match compared {
            Bound::AtMost(_) => ClaimForm::ElapsedAtMost,
            Bound::AtLeast(_) => ClaimForm::OtherElapsed,
        },
        BoundedMeasure::Accumulate { timed_within, .. }
        | BoundedMeasure::Steps { timed_within, .. } => horizon(timed_within.is_some()),
        BoundedMeasure::Fraction(fraction) => fraction_form(fraction),
    }
}

fn fraction_form(fraction: &FractionMeasure) -> ClaimForm {
    match (&fraction.weight(), fraction.timed_window().is_some()) {
        (Some(Weighting::Delay), _) => ClaimForm::DelayWeightedFraction,
        (Some(Weighting::Reward(_)), true) => ClaimForm::TimeHorizonMeasure,
        (None, true) => ClaimForm::UnweightedTimeFraction,
        (_, false) => ClaimForm::DiscreteStepMeasure,
    }
}

/// A reachability or until event over state predicates, or a bounded
/// deadline event, and whether it is an `always`; `None` for any other formula.
#[implements("FR-921-AC-5")]
pub(super) fn event_shape(formula: &CheckedTemporalFormula) -> Option<(ClaimForm, bool)> {
    let formula = formula.formula();
    let nodes = formula.nodes();
    let holds = |id: filament_checked::model::temporal::FormulaNodeId| {
        matches!(nodes.get(id.index()), Some(FormulaNode::Holds))
    };
    let shape = |interval: &Option<CheckedInterval>| match interval {
        None => Some(ClaimForm::Reachability),
        Some(CheckedInterval::Timed(interval)) if interval.upper().is_some() => {
            // A window opening later has no plain-deadline tail (FR-196): the
            // table reads it as one window the region process builds.
            Some(if interval.lower().is_zero() {
                ClaimForm::DeadlineEvent
            } else {
                ClaimForm::SingleWindow
            })
        }
        Some(_) => None,
    };
    match nodes.get(formula.root().index())? {
        FormulaNode::Unary {
            operator,
            interval,
            operand,
        } if holds(*operand) => match operator {
            UnaryTemporal::Eventually => Some((shape(interval)?, false)),
            UnaryTemporal::Always => Some((shape(interval)?, true)),
            UnaryTemporal::Once | UnaryTemporal::Historically => None,
        },
        FormulaNode::Binary {
            operator: BinaryTemporal::Until,
            interval,
            left,
            right,
        } if holds(*left) && holds(*right) => Some((shape(interval)?, false)),
        _ => None,
    }
}

/// Whether a timed formula is not one of EN-5's origin deadline-event forms.
/// FR-204 sends every other bounded-window formula through the region route.
#[implements("FR-921-AC-5")]
pub(super) fn requires_region(formula: &CheckedTemporalFormula) -> bool {
    let has_timed_interval = formula.formula().nodes().iter().any(|node| {
        matches!(
            node,
            FormulaNode::Unary {
                interval: Some(CheckedInterval::Timed(_)),
                ..
            } | FormulaNode::Binary {
                interval: Some(CheckedInterval::Timed(_)),
                ..
            }
        )
    });
    has_timed_interval && event_shape(formula).is_none()
}

/// Whether the root is a timed `eventually` or `always` whose operand is a
/// timed `eventually` or `always`, nested to any depth over one `holds` atom
/// (FR-922: a nested timed window, read by FR-196's window monitor), such as
/// `always[0, 0] eventually[2, 2] P` or `always[0, 4] always[2, 2] P`.
#[implements("FR-921-AC-5", "FR-204-AC-21")]
fn nested_window(formula: &CheckedTemporalFormula) -> bool {
    let formula = formula.formula();
    let nodes = formula.nodes();
    let timed = |index: usize| match nodes.get(index) {
        Some(FormulaNode::Unary {
            operator: UnaryTemporal::Eventually | UnaryTemporal::Always,
            interval: Some(CheckedInterval::Timed(interval)),
            operand,
        }) if interval.upper().is_some() => Some(operand.index()),
        _ => None,
    };
    let Some(mut at) = timed(formula.root().index()) else {
        return false;
    };
    let mut depth = 1_usize;
    while let Some(operand) = timed(at) {
        at = operand;
        depth += 1;
    }
    depth >= 2 && matches!(nodes.get(at), Some(FormulaNode::Holds))
}

/// Whether the formula is a Boolean combination of bounded timed windows:
/// every node under the root is a state predicate, a constant, `not`, `and`,
/// `or`, `implies`, or a timed `eventually`, `always` or `until` with an
/// upper end, and at least one node is such a window. That covers `and` and
/// `or` of windows, `not` and `implies` over windows, and a window over a
/// combination, all read by the same FR-196 window monitor as a nested window
/// (FR-204-AC-21, FR-204-AC-58). A step-bounded, past, unbounded or `release`
/// operand is no window, so the formula is not a combination. The walk keeps
/// its stack on the heap, so a formula of any depth is read.
#[implements("FR-204-AC-58")]
fn window_combination(formula: &CheckedTemporalFormula) -> bool {
    let formula = formula.formula();
    let nodes = formula.nodes();
    let bounded = |interval: &Option<CheckedInterval>| matches!(interval, Some(CheckedInterval::Timed(interval)) if interval.upper().is_some());
    let mut pending = vec![formula.root().index()];
    let mut windows = 0_usize;
    while let Some(at) = pending.pop() {
        match nodes.get(at) {
            Some(FormulaNode::Holds | FormulaNode::Constant(_)) => {}
            Some(FormulaNode::Not(inner)) => pending.push(inner.index()),
            Some(
                FormulaNode::And(left, right)
                | FormulaNode::Or(left, right)
                | FormulaNode::Implies(left, right),
            ) => pending.extend([left.index(), right.index()]),
            Some(FormulaNode::Unary {
                operator: UnaryTemporal::Eventually | UnaryTemporal::Always,
                interval,
                operand,
            }) if bounded(interval) => {
                windows += 1;
                pending.push(operand.index());
            }
            Some(FormulaNode::Binary {
                operator: BinaryTemporal::Until,
                interval,
                left,
                right,
            }) if bounded(interval) => {
                windows += 1;
                pending.extend([left.index(), right.index()]);
            }
            _ => return false,
        }
    }
    windows > 0
}

/// A formula that is no single event: a step-bounded one reads only the
/// discrete steps; any other, a timed window included, does not.
fn untimed_or_other(formula: &CheckedTemporalFormula) -> ClaimForm {
    let nodes = formula.formula().nodes();
    fn interval(node: &FormulaNode) -> Option<&CheckedInterval> {
        match node {
            FormulaNode::Unary { interval, .. } | FormulaNode::Binary { interval, .. } => {
                interval.as_ref()
            }
            _ => None,
        }
    }
    let step_bounded = nodes
        .iter()
        .filter_map(interval)
        .all(|interval| matches!(interval, CheckedInterval::Steps(_)))
        && nodes.iter().filter_map(interval).next().is_some();
    if step_bounded {
        ClaimForm::DiscreteStepMeasure
    } else {
        ClaimForm::OtherFormula
    }
}

/// `A` of an elapsed measure, whose first position the measure starts at.
fn elapsed_from<'c>(claim: fsl_semantics::source::ClaimRef<'c>) -> Option<&'c CheckedPredicate> {
    match claim.claim().form() {
        ProbForm::Quantile {
            measure: BoundedMeasure::Elapsed { from, .. },
            ..
        }
        | ProbForm::Probability {
            event:
                Event::Compare {
                    measure: BoundedMeasure::Elapsed { from, .. },
                    ..
                },
            ..
        } => Some(from),
        _ => None,
    }
}

/// Whether `from` is not false at any initial state, for any `over` binding,
/// so the measure starts at position 0 on every run. An initial state where
/// it has no value ends the run there, which the product reports; any
/// failure to read it counts as a later start.
fn holds_at_every_initial(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: fsl_semantics::source::ClaimRef<'_>,
    from: &CheckedPredicate,
    item: &mut super::item::ItemExec<'_>,
) -> Result<bool, fsl_eval::simulation::ExpansionStop> {
    let bindings = match &claim.over() {
        None => vec![None],
        Some(over) => {
            let ValueType::Reference(object) = over.1 else {
                return Ok(false);
            };
            let Ok(instances) = system.instances(over.1, item.bounds(), item.storage()) else {
                return Ok(false);
            };
            let mut bindings = Vec::with_capacity(instances.len());
            for instance in instances {
                let reference = system.written_reference(
                    object.clone(),
                    &instance,
                    item.bounds(),
                    item.storage(),
                )?;
                let Ok(reference) = reference else {
                    return Ok(false);
                };
                bindings.push(Some(reference));
            }
            bindings
        }
    };
    let initials = timed.initial(&item.ctx())?;
    for initial in initials {
        for binding in &bindings {
            let reading = system.state_predicates(
                initial.discrete(),
                &[(from, binding.as_ref())],
                item.ctx_mut(),
            );
            match reading {
                Ok(readings)
                    if !readings
                        .iter()
                        .any(|reading| matches!(reading, PredicateReading::False)) => {}
                Err(stop) if stop.allocation_requested.is_some() || stop.kernel.is_some() => {
                    return Err(stop)
                }
                _ => return Ok(false),
            }
        }
    }
    Ok(true)
}

#[cfg(feature = "test-support")]
mod paid_delay_class_tests;

#[cfg(feature = "test-support")]
pub(super) fn run_private_scenario<'model, S: super::private_scenarios::Scenario<'model>>(
    name: &str,
    scenario: &mut S,
) -> bool {
    paid_delay_class_tests::run_scenario(name, scenario)
}
