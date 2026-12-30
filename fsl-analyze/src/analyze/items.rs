// SPDX-License-Identifier: AGPL-3.0-or-later
//! The item adapters of the engines `analyze` runs: each builds the
//! [`AnalyzeItem`] whose work calls the engine and hands its result to the
//! engine's layer-6 settlement map, or classifies its refusal by FR-281's
//! "Engine refusals" table.

use filament_checked::model::capability::{Capability, DeclarationFamily};
use filament_checked::model::hyper::HyperForm;
use filament_checked::model::temporal::CheckedTemporalClause;
use filament_checked::model::terminal::{TerminalKeys, TerminalMismatch};
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded, InternalFault};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::model_subject::{ModelInstance, ModelSubject};
use fsl_eval::simulation::model::{ClauseOutcome, ModelSystem, DEFAULT_MAX_CLOCKS};
use fsl_eval::simulation::protocol::{CapacityRefusal, ProtocolRefusal, ProtocolTransition};
use fsl_foundation::budget::OutputAdmission;
use fsl_foundation::RequestIndex;
use fsl_package::CheckedPackage;
use fsl_replay::settle::{settle_statistical, settle_statistical_refusal};
use fsl_replay::statistical::{StatisticalOutcome, SubjectLimits};
use fsl_replay::{
    settle_hyper_form, CertificateCheckLimits, CertificateRequest, DeclineCode, ProofRefusalCause,
    ReplayRefusal, SubjectRefusal, TerminalValue, UnavailabilityCause, ZoneCertificateRequest,
};
use fsl_replay::{
    ClauseRootRefusal, ItemRefusal, ModelCheckItem, ModelCheckLimits, ModelCheckOutcome, ProtocolCertificateRequest,
    SubjectIdentity, SubjectPackage,
};
use fsl_replay_base::model_check::outcome::{BoundRuntimeOutcome, IndependentWork, RuntimeOutcome};
use fsl_route::deadlock::{ItemObligation, ObligationKind};
use fsl_route::request::{DerivedLimit, DerivedLimits, ItemKind, RequestItem, RequirementItem};
use fsl_route::Mode;
use fsl_semantics::family::UnsupportedItem;
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;
use serde_json::Value;

use filament_exact::{Cancel, ObjectReference, Stop, ValueType};
use fsl_eval::context::EvalContext;
use fsl_replay::settle::zone_check::{
    settle_timed_refinement, settle_zone_check, settle_zone_check_unchecked, ZoneItem,
    ZoneSettlementRequest,
};

use super::settlement::zone_settle_refusal;
use super::{AnalyzeItem, AnalyzeRefusal, EngineBounds, EngineReport, Refusal};
use crate::claim_family::{claim_family, kind_family};
use crate::model_check::refusal::{HyperRefusal, LivenessRefusal, ModelCheckRefusal};
use crate::model_check::{
    check_model_retaining_system_with_accounting, check_model_with_stutter_closure_with_accounting,
    manifest as en1, ModelCheckRequest,
    ProtocolCheckRequest, ProtocolFinalizer,
};
use crate::statistical::{
    check_statistical_with_references, manifest as en4, StatisticalOutputRefusal,
    StatisticalRequest,
};
use crate::zone_check::{
    check_timed_refinement_retaining_systems, manifest as en6,
    TimedLivenessHalf, TimedRefinementRefusal, TimedRefinementRequest, TimedSafetyOutcome,
    ZoneCheckItem, ZoneCheckLimits, ZoneCheckRefusal, ZoneCheckRequest,
};

/// The FR-396/FR-399 negotiation seam for a routed hyper item. HP-4 calls
/// [`settle_hyper_form`] before an engine adapter is built, then becomes the
/// existing unsupported-requested-capability disposition. The route writer
/// supplies the matching typed cause and an empty candidate set; admitted
/// forms and mismatched request items return `None` for their ordinary path.
pub fn hyper_form_item(
    package: &CheckedPackage,
    item: &RequirementItem,
    form: &HyperForm,
) -> Option<AnalyzeItem<'static>> {
    if item.kind() != Capability::TemporalSatisfaction {
        return None;
    }
    let UnsupportedItem::HyperForm { reason } = item.unsupported()? else {
        return None;
    };
    let Some(TerminalValue::Unsupported(UnavailabilityCause::UnsupportedHyperForm {
        reason: settled_reason,
    })) = settle_hyper_form(form)
    else {
        return None;
    };
    (*reason == settled_reason).then(|| {
        AnalyzeItem::unadapted(
            item.index(),
            item.kind(),
            claim_family(package, ItemKind::Formula, item.occurrence()),
        )
    })
}

/// The family of an authored clause item (`ModelCheckItem::Clause`,
/// `ZoneCheckItem::Clause`): the item runs a checked `temporal`/
/// `temporal_clause` node, whose row of FSpec FR-290's table is
/// `temporal-trace`, whatever the subject it runs over. A caller that holds
/// the claim's occurrence replaces it with [`AnalyzeItem::at_claim`].
pub(super) const CLAUSE_FAMILY: Option<DeclarationFamily> = Some(DeclarationFamily::TemporalTrace);

/// `runtime_invariant`/`established-invariant-broken`: the diagnostic of a
/// refusal whose own type names no code.
pub(super) const BROKEN: CatalogCode =
    CatalogCode::new("runtime_invariant", "established-invariant-broken");
pub(super) const NOT_YET: CatalogCode =
    CatalogCode::new("unsupported_construct", "not-yet-implemented");
const EXPRESSION_FORM: CatalogCode = CatalogCode::new("unsupported_construct", "expression-form");
pub(super) const INVALID_VALUE: CatalogCode =
    CatalogCode::new("invalid_runtime_input", "invalid-value");

/// An EN-1 item (FR-281 Inputs): the run, the certificate request that
/// re-admits its subject for the closure checker, and the replay of a
/// counterexample (FR-128), which in production is `replay_model_trace` over
/// the same source.
pub struct ModelItem<'a> {
    /// Original item-scoped clock authority used by native and replay checks.
    #[cfg(feature = "test-support")]
    pub clocks: fsl_replay::SettlementClockSelection,
    #[cfg(not(feature = "test-support"))]
    pub(crate) clocks: fsl_replay::SettlementClockSelection,
    /// The EN-1 run.
    pub request: ModelCheckRequest<'a>,
    /// Whether this temporal liveness item is checked over the abstract
    /// subject's stutter closure (FR-380).
    pub stutter_closure: bool,
    /// The request's evidence policy for this native EN-1 execution.
    pub evidence_mode: fsl_foundation::evidence::EvidenceMode,
    /// The closure checker's request over the same subject and item.
    pub certificate: Option<CertificateRequest<'a>>,
    /// Replays the run's counterexample.
    pub replay: Option<Result<fsl_replay::TraceReplayData<'a>, ReplayRefusal>>,
    /// The caller's engine settings: the run stores its states within their
    /// `analysis.retained_bytes` (FR-255).
    pub engines: EngineBounds,
    /// The value limits the run's execution context is built under.
    pub value: filament_exact::ValueLimits,
}

/// The EN-1 result and the exact model subject and claim that produced it.
struct BoundModelOutcome<'a> {
    subject: ModelSubject<'a>,
    claim: Option<fsl_replay::CheckItem<'a>>,
    outcome: RuntimeOutcome,
}

enum ModelSettlementInput<'a> {
    Bound(fsl_engine_explicit::model_check::ModelBoundOutcome<'a>),
    Legacy(ModelCheckOutcome, Option<ModelSystem<'a>>),
}

impl<'a> BoundRuntimeOutcome for BoundModelOutcome<'a> {
    type Subject = ModelSubject<'a>;
    type Claim = Option<fsl_replay::CheckItem<'a>>;

    fn subject(&self) -> &Self::Subject {
        &self.subject
    }

    fn claim(&self) -> &Self::Claim {
        &self.claim
    }

    fn outcome(&self) -> &RuntimeOutcome {
        &self.outcome
    }
}

struct ModelRuntimeSettlement<'a, 'run, 'ctx> {
    clocks: fsl_replay::SettlementClockSelection,
    stutter_closure: bool,
    certificate: Option<CertificateRequest<'a>>,
    replay: Option<Result<fsl_replay::TraceReplayData<'a>, ReplayRefusal>>,
    limits: ModelCheckLimits,
    owner: &'run mut OutputAdmission,
    exec: &'run mut EvalContext<'ctx>,
    phases: Option<super::AnalyzePhaseObserver<'run>>,
}

fn ordinary_settlement_selected(
    mode: fsl_foundation::evidence::EvidenceMode,
    work: IndependentWork,
) -> bool {
    !mode.is_checked()
        || matches!(
            work,
            IndependentWork::Disabled | IndependentWork::Inapplicable | IndependentWork::Unavailable
        )
}

impl<'a, 'run, 'ctx> ModelRuntimeSettlement<'a, 'run, 'ctx> {
    fn settle_outcome(
        &mut self,
        subject: Option<ModelSubject<'a>>,
        claim: Option<fsl_replay::CheckItem<'a>>,
        mut outcome: RuntimeOutcome,
        mode: fsl_foundation::evidence::EvidenceMode,
        history: Option<&fsl_engine_explicit::model_check::ModelDiscoveryHistory<'a>>,
    ) -> Result<fsl_replay::ModelCheckRecord, fsl_replay::ModelCheckSettlementError> {
        if matches!(
            &outcome,
            RuntimeOutcome::Exploration(
                ModelCheckOutcome::Violated { .. }
                    | ModelCheckOutcome::ViolatedUnchecked { .. }
            )
        ) && history.is_none()
        {
            return Err(bound_outcome_fault(
                "decisive-refutation-missing-owner-bound-history",
            ));
        }
        if let (Some(history), RuntimeOutcome::Exploration(found)) = (history, &mut outcome) {
            let witness = match found {
                ModelCheckOutcome::Violated { .. } | ModelCheckOutcome::ViolatedUnchecked { .. } => {
                    Some(
                        history
                            .selected_end()
                            .and_then(|end| end.reconstruct())
                            .map_err(history_witness_refusal)?,
                    )
                }
                _ => None,
            };
            if let Some(witness) = witness {
                match found {
                    ModelCheckOutcome::Violated { counterexample, .. }
                    | ModelCheckOutcome::ViolatedUnchecked { counterexample, .. } => {
                        *counterexample = Box::new(witness);
                    }
                    _ => {}
                }
            }
        }
        let work = outcome.independent_work(mode);
        let outcome = match outcome {
            RuntimeOutcome::Exploration(outcome) => outcome,
            RuntimeOutcome::Exhaustive { stats } => ModelCheckOutcome::HoldsUnchecked { stats },
            RuntimeOutcome::FiniteInduction { depth } => {
                return Ok(fsl_replay::settle_model_check_induction(depth, &self.limits));
            }
        };

        let outcome = match (mode.is_checked(), outcome) {
            (
                false,
                ModelCheckOutcome::ViolatedUnchecked {
                    counterexample,
                    stats,
                },
            ) => ModelCheckOutcome::Violated {
                counterexample,
                stats,
            },
            (_, outcome) => outcome,
        };
        if ordinary_settlement_selected(mode, work) {
            if !mode.is_checked() && matches!(&outcome, ModelCheckOutcome::Violated { .. }) {
                return fsl_replay::settle_model_check_ordinary(
                    outcome,
                    &self.limits,
                    self.owner,
                    self.exec,
                );
            }
            return fsl_replay::settle_model_check_unchecked(
                outcome,
                &self.limits,
                self.owner,
                self.exec,
            );
        }

        let Some(mut certificate) = self.certificate.take() else {
            return Err(bound_outcome_fault(
                "checked-result-missing-certificate-request",
            ));
        };
        if claim != Some(certificate.item) {
            return Err(bound_outcome_fault("checked-result-claim-mismatch"));
        }
        let Some(replay) = self.replay.take() else {
            return Err(bound_outcome_fault("checked-result-missing-replay-request"));
        };
        let Some(subject) = subject else {
            return Err(bound_outcome_fault("checked-result-missing-bound-subject"));
        };
        let universe_selectors = std::mem::take(&mut certificate.subject.binding.universe_selectors);
        let Some(mut subject) = fsl_replay::checked_subject(&subject.simulation, subject.proof_bounds)
        else {
            return Err(bound_outcome_fault("checked-result-subject-binding-failed"));
        };
        subject.binding.universe_selectors = universe_selectors;
        certificate.subject = subject;

        let settlement = fsl_replay::ModelSettlementRequest {
            clocks: self.clocks.clone(),
            reading: None,
            certificate: &certificate,
            limits: &self.limits,
            replay,
        };
        if self.stutter_closure {
            fsl_replay::settle_model_check_over_stutter_closure(
                outcome, settlement, self.owner, self.exec,
            )
        } else {
            let observe = |elapsed| {
                if let Some(phases) = self.phases {
                    phases(super::AnalyzePhaseObservation {
                        phase: super::AnalyzePhase::IndependentChecking,
                        elapsed,
                    });
                }
            };
            fsl_replay::settle_model_check_observing(
                outcome,
                settlement,
                self.owner,
                self.exec,
                self.phases
                    .map(|_| &observe as &dyn Fn(std::time::Duration)),
            )
        }
    }
}

impl<'a, 'run, 'ctx> fsl_replay::RuntimeSettlement for ModelRuntimeSettlement<'a, 'run, 'ctx> {
    type BoundOutcome = BoundModelOutcome<'a>;
    type Record = fsl_replay::ModelCheckRecord;
    type Error = fsl_replay::ModelCheckSettlementError;

    #[implements("FR-127-AC-22")]
    fn settle(
        &mut self,
        bound: Self::BoundOutcome,
        mode: fsl_foundation::evidence::EvidenceMode,
    ) -> Result<Self::Record, Self::Error> {
        let BoundModelOutcome {
            subject,
            claim,
            outcome,
        } = bound;
        self.settle_outcome(Some(subject), claim, outcome, mode, None)
    }
}

#[cfg(test)]
mod runtime_settlement_tests {
    use super::*;
    use fsl_foundation::evidence::EvidenceMode;
    use ix_trace_rs::trace;

    fn settle_outcome(
        outcome: RuntimeOutcome,
        mode: EvidenceMode,
    ) -> fsl_replay::ModelCheckRecord {
        let cancel = Cancel::new();
        let root = super::super::RouteRoot::new(filament_exact::ValueLimits::default(), &cancel);
        let mut exec = root.exec();
        let mut owner = OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: u64::MAX,
        });
        let mut settlement = ModelRuntimeSettlement {
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            stutter_closure: false,
            certificate: None,
            replay: None,
            limits: ModelCheckLimits::default(),
            owner: &mut owner,
            exec: &mut exec,
            phases: None,
        };
        settlement
            .settle_outcome(None, None, outcome, mode, None)
            .expect("the C6 result settles")
    }

    #[test]
    #[trace("FR-127-AC-22")]
    fn check_and_write_unavailable_keeps_exact_closure_and_uncertified_status() {
        let record = settle_outcome(
            RuntimeOutcome::Exhaustive {
                stats: fsl_replay::RunStats::default(),
            },
            EvidenceMode::Checked,
        );
        assert!(matches!(
            record.value(),
            fsl_replay::TerminalValue::Proved {
                basis: fsl_replay::ProofBasis::Exhaustive,
                certification: fsl_replay::Certification::Uncertified,
            }
        ));
        assert_eq!(record.basis(), fsl_replay::SettlementBasis::ClosedScope);
        assert_eq!(record.exploration(), Some(fsl_replay::RunStats::default()));
        assert!(!record.evidence_checked());
    }

    #[test]
    #[trace("FR-127-AC-21", "FR-127-AC-22")]
    fn finite_induction_settles_without_search_counts() {
        let record = settle_outcome(
            RuntimeOutcome::FiniteInduction {
                depth: std::num::NonZeroU64::MIN,
            },
            EvidenceMode::Off,
        );
        assert!(matches!(
            record.value(),
            fsl_replay::TerminalValue::Proved {
                basis: fsl_replay::ProofBasis::Inductive { depth: 1 },
                certification: fsl_replay::Certification::Uncertified,
            }
        ));
        assert_eq!(record.exploration(), None);
        assert!(!record.evidence_checked());
    }
}

fn bound_outcome_fault(cause: &'static str) -> fsl_replay::ModelCheckSettlementError {
    fsl_replay::ModelCheckSettlementError::ReplayMaterialization(Box::new(ReplayRefusal::Fault(
        InternalFault::new("model-check-settlement", cause),
    )))
}

fn history_witness_refusal(
    error: fsl_engine_explicit::model_check::ModelWitnessError,
) -> fsl_replay::ModelCheckSettlementError {
    let refusal = match error {
        fsl_engine_explicit::model_check::ModelWitnessError::Reconstruction(
            ModelCheckRefusal::StateUnobservable(failure),
        ) => ReplayRefusal::NativeExpansion(failure),
        fsl_engine_explicit::model_check::ModelWitnessError::ForeignSelection
        | fsl_engine_explicit::model_check::ModelWitnessError::Store(_)
        | fsl_engine_explicit::model_check::ModelWitnessError::Reconstruction(_) => {
            ReplayRefusal::Fault(InternalFault::new(
                "model-check-settlement",
                "owner-bound-witness-history-refused",
            ))
        }
    };
    fsl_replay::ModelCheckSettlementError::ReplayMaterialization(Box::new(refusal))
}

/// The `temporal-satisfaction` item that runs `item` on EN-1 and settles it
/// by `settle_model_check` (FR-127). It is `Supported(EN-1)` until the
/// caller's negotiation says otherwise ([`AnalyzeItem::disposed`]).
///
/// # Errors
///
/// [`DerivedItemMismatch::DerivedRun`] when `item` runs a derived item
/// (deadlock or race freedom): a derived item settles only through
/// [`derived_model_item`] or [`derived_protocol_item`], which join its
/// verdict to the request item it answers (FR-411, FSpec FR-368).
pub fn model_item<'a>(
    index: RequestIndex,
    item: ModelItem<'a>,
) -> Result<AnalyzeItem<'a>, DerivedItemMismatch> {
    match item.request.item {
        ModelCheckItem::Clause { .. } => Ok(run_model_item(index, CLAUSE_FAMILY, item)),
        // FR-625, FR-951: an invariant runs on EN-1 as its `state-model`
        // family's `operation-contract` item.
        ModelCheckItem::Invariant { .. } => Ok(run_model_item(
            index,
            Some(DeclarationFamily::StateModel),
            item,
        )),
        ModelCheckItem::DeadlockFreedom | ModelCheckItem::RaceFreedom => {
            Err(DerivedItemMismatch::DerivedRun { index })
        }
        ModelCheckItem::LoopInvariant { .. } | ModelCheckItem::LoopTermination { .. } => {
            Err(DerivedItemMismatch::DerivedRun { index })
        }
    }
}

/// [`model_item`] with no check of what `item` runs: the derived adapters'
/// path once they have joined the run to its request item.
pub(super) fn run_model_item(
    index: RequestIndex,
    family: Option<DeclarationFamily>,
    mut item: ModelItem<'_>,
) -> AnalyzeItem<'_> {
    // FR-315, FR-338: the certificate request records the encoding limits of
    // the run. Its subject and item stay the caller's, which the core
    // checker judges (FR-281-AC-4).
    if let Some(certificate) = &mut item.certificate {
        certificate.smt_encoding = item.request.smt_encoding;
    }
    let kind = match item.request.item {
        ModelCheckItem::Invariant { .. } => Capability::OperationContract,
        ModelCheckItem::Clause { .. }
        | ModelCheckItem::DeadlockFreedom
        | ModelCheckItem::RaceFreedom
        | ModelCheckItem::LoopInvariant { .. }
        | ModelCheckItem::LoopTermination { .. } => Capability::TemporalSatisfaction,
    };
    AnalyzeItem::new_with_observed_work(
        index,
        kind,
        family,
        Mode::Bounded,
        en1::BACKEND_ID,
        move |cancel, engine, claim, _diagnostic, owner, phases| {
            settle_model_item_inner(index, item, engine, owner, cancel, Some(claim), phases)
        },
    )
}

/// The written binding of `clause`'s `over` parameter to `instance`
/// (FSpec FR-364's `over_binding`), over `system`, written under `exec`.
/// `Ok(None)` when the clause binds no reference or the instance has no
/// written reference.
///
/// # Errors
///
/// The kernel stop that ended writing the reference.
#[implements("FR-125-AC-9")]
fn bound_over(
    system: &ModelSystem<'_>,
    clause: &CheckedTemporalClause,
    instance: &ModelInstance,
    exec: &EvalContext<'_>,
) -> Result<Option<ObjectReference>, fsl_eval::simulation::ExpansionFailure> {
    let ValueType::Reference(object_type) = &clause.over().1 else {
        return Ok(None);
    };
    Ok(system
        .written_reference(object_type.clone(), instance, exec.bounds(), exec.builder())?
        .ok())
}

/// The refusal of a kernel `stop` that ended an item before it settled: a
/// bound or an interruption is `incomplete` with its cause; a physical
/// allocation failure keeps its request; any other semantic or physical
/// refusal is the item's broken invariant. None is a verdict.
trait KernelStopRefusal {
    fn into_refusal(self) -> Refusal;
}

impl KernelStopRefusal for Stop {
    fn into_refusal(self) -> Refusal {
        use filament_exact::PhysicalStop;
        match self {
            Stop::Physical(PhysicalStop::Allocation { requested_bytes }) => Refusal::Allocation {
                requested: requested_bytes,
                location: None,
            },
            stop => Refusal::Incomplete(crate::analyze::kernel_incomplete(stop)),
        }
    }
}

impl KernelStopRefusal for fsl_foundation::stop_record::StopRecord {
    fn into_refusal(self) -> Refusal {
        Refusal::Incomplete(crate::analyze::stop_cause(&self))
    }
}

impl KernelStopRefusal for &fsl_foundation::stop_record::StopRecord {
    fn into_refusal(self) -> Refusal {
        Refusal::Incomplete(crate::analyze::stop_cause(self))
    }
}

impl KernelStopRefusal for fsl_eval::simulation::ExpansionFailure {
    fn into_refusal(self) -> Refusal {
        match self {
            fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                Refusal::Incomplete(crate::analyze::stop_cause(&record))
            }
            fsl_eval::simulation::ExpansionFailure::Allocation { requested_bytes } => {
                Refusal::Allocation {
                    requested: requested_bytes,
                    location: None,
                }
            }
            fsl_eval::simulation::ExpansionFailure::Fault(code) => Refusal::Failed(code),
        }
    }
}

pub(crate) fn kernel_stop_refusal(stop: impl KernelStopRefusal) -> Refusal {
    stop.into_refusal()
}

impl super::Engine {
    pub(super) fn bind_model_request(&self, request: &mut ModelCheckRequest<'_>) {
        if let Some(compiler) = &self.native_compiler {
            let input = &mut request.subject.simulation.input;
            if input.native_kernel_compiler().is_none() {
                *input = input.clone().with_native_kernel_compiler(compiler.clone());
            }
        }
    }
}

/// The EN-1 run of `item` and its layer-6 settlement (FR-127).
#[implements("FR-621-AC-37")]
pub(super) fn settle_model_item(
    index: RequestIndex,
    item: ModelItem<'_>,
    engine: &super::Engine,
    owner: &mut OutputAdmission,
    cancel: &Cancel,
    claim_context: Option<Option<&OccurrenceKey>>,
    phases: Option<super::AnalyzePhaseObserver<'_>>,
) -> Result<EngineReport, AnalyzeRefusal> {
    settle_model_item_inner(index, item, engine, owner, cancel, claim_context, phases)
}

#[implements("FR-940-AC-61")]
#[implements("FR-621-AC-37")]
#[implements("FR-259-AC-6", "FR-259-AC-7")]
#[implements("FR-621-AC-40")]
#[implements("FSpec-FR-331-AC-87")]
fn settle_model_item_inner(
    index: RequestIndex,
    item: ModelItem<'_>,
    engine: &super::Engine,
    owner: &mut OutputAdmission,
    cancel: &Cancel,
    claim_context: Option<Option<&OccurrenceKey>>,
    phases: Option<super::AnalyzePhaseObserver<'_>>,
) -> Result<EngineReport, AnalyzeRefusal> {
    let ModelItem {
        clocks,
        mut request,
        stutter_closure,
        evidence_mode,
        certificate,
        replay,
        engines,
        value,
    } = item;
    // Only the producer receives executable code. Replay and certificate
    // requests were bound independently before selecting this engine.
    engine.bind_model_request(&mut request);
    let retained = engines.item_budget(cancel);
    let root = super::RouteRoot::new(value, cancel);
    let mut exec = root.exec();
    let limits = request.limits;
    let constraint = request
        .reductions
        .constraint
        .as_deref()
        .and_then(|name| request.subject.simulation.input.constraint_node(name));
    let mut accounting = fsl_replay::outcome::accounting::ItemAccounting::new(
        index,
        fsl_replay::outcome::accounting::AccountingSettlement::Result,
    );
    let method = request.reductions.constraint.as_ref().map_or_else(
        || fsl_replay::EXPLICIT_STATE.to_owned(),
        |constraint| format!("{} (constraint: {constraint})", fsl_replay::EXPLICIT_STATE),
    );
    let bound_subject = match request
        .subject
        .proof_bounds
        .iter()
        .map(|bound| bound.checked_copy(exec.bounds(), exec.builder()))
        .collect::<Result<Vec<_>, _>>()
    {
        Ok(proof_bounds) => ModelSubject {
            simulation: request.subject.simulation.clone(),
            proof_bounds,
        },
        Err(stop) => {
            return Ok(EngineReport::Refused(Refusal::Incomplete(
                crate::analyze::kernel_incomplete(stop),
            )));
        }
    };
    let bound_claim = ModelCheckRequest::check_item(&request.item, claim_context.flatten());
    let clause = match &request.item {
        ModelCheckItem::Clause { clause, .. } => Some(*clause),
        _ => None,
    };
    let checked = if claim_context.is_some() {
        check_model_retaining_system_with_accounting(
            request,
            stutter_closure,
            evidence_mode,
            &retained,
            engines.packing_workspace_bytes(),
            &mut accounting,
            &mut exec,
        )
        .map(|run| match run.into_bound_outcome() {
            Ok(bound) => ModelSettlementInput::Bound(bound),
            Err(run) => {
                let (outcome, system) = run.into_legacy_parts();
                ModelSettlementInput::Legacy(outcome, system)
            }
        })
    } else {
        check_model_with_stutter_closure_with_accounting(
            request,
            stutter_closure,
            evidence_mode,
            &retained,
            engines.packing_workspace_bytes(),
            &mut accounting,
            &mut exec,
        )
        .map(|outcome| ModelSettlementInput::Legacy(outcome, None))
    };
    let explored = checked.as_ref().ok().and_then(|run| match run {
        ModelSettlementInput::Bound(bound) => bound.outcome().exploration_stats(),
        ModelSettlementInput::Legacy(outcome, _) => Some(outcome.stats()),
    });
    let report = (|| -> Result<EngineReport, AnalyzeRefusal> {
        Ok(match checked {
            Ok(run) => {
                let mut settle = |subject,
                                  claim,
                                  outcome: RuntimeOutcome,
                                  history: Option<&fsl_engine_explicit::model_check::ModelDiscoveryHistory<'_>>,
                                  system: Option<&ModelSystem<'_>>| {
                    let outcome = match (evidence_mode.is_checked(), outcome) {
                        (
                            false,
                            RuntimeOutcome::Exploration(
                                ModelCheckOutcome::ViolatedUnchecked {
                                    counterexample,
                                    stats,
                                },
                            ),
                        ) => RuntimeOutcome::Exploration(ModelCheckOutcome::Violated {
                            counterexample,
                            stats,
                        }),
                        (_, outcome) => outcome,
                    };
                    let mut settlement = ModelRuntimeSettlement {
                        clocks,
                        stutter_closure,
                        certificate,
                        replay,
                        limits,
                        owner,
                        exec: &mut exec,
                        phases,
                    };
                    let record = settlement.settle_outcome(
                        subject,
                        claim,
                        outcome,
                        evidence_mode,
                        history,
                    );
                    let record = match record {
                        Ok(record) => record,
                        Err(stop) => {
                            return Ok(EngineReport::Refused(model_settlement_refusal(stop)?));
                        }
                    };
                    let mut record = match record.into_canonical() {
                        Ok(record) => record,
                        Err(error) => {
                            return Ok(EngineReport::Refused(Refusal::Identity(error)));
                        }
                    };
                    record.method = method;
                    super::accounting::update(&mut accounting, |core| {
                        super::settlement::accounting::model_parameters(
                            core, &record, owner, &exec,
                        )?;
                        if let Some(constraint) = &constraint {
                            core.set_constraint(fsl_package_base::wire_id::structural_id(
                                constraint,
                            ))?;
                        }
                        Ok(())
                    });
                    if let Some(claim) = claim_context {
                        Ok(clause_report(record, system, clause, claim, &exec))
                    } else {
                        Ok(EngineReport::Model(Box::new(record)))
                    }
                };
                match run {
                    ModelSettlementInput::Bound(bound) => bound.with_parts(
                        |subject, claim, system, outcome, history| {
                            settle(Some(subject), claim, outcome, history, Some(&system))
                        },
                    )?,
                    ModelSettlementInput::Legacy(outcome, system) => {
                        let requires_binding = claim_context.is_some()
                            && matches!(
                                &outcome,
                                ModelCheckOutcome::Holds { .. }
                                    | ModelCheckOutcome::HoldsUnchecked { .. }
                                    | ModelCheckOutcome::HoldsReduced { .. }
                                    | ModelCheckOutcome::Violated { .. }
                                    | ModelCheckOutcome::ViolatedUnchecked { .. }
                            );
                        if requires_binding {
                            EngineReport::Refused(model_settlement_refusal(bound_outcome_fault(
                                "decisive-outcome-missing-producer-bound-binding",
                            ))?)
                        } else {
                            settle(
                                Some(bound_subject),
                                bound_claim,
                                RuntimeOutcome::Exploration(outcome),
                                None,
                                system.as_ref(),
                            )?
                        }
                    }
                }
            }
            Err(refusal) => EngineReport::Refused(model_refusal(refusal, &exec)),
        })
    })()?;
    Ok(report
        .with_accounting(accounting)
        .with_exploration(explored))
}

/// Write a reproduced clause counterexample with the selected model subject.
pub(super) fn clause_report(
    record: fsl_replay::ModelCheckRecord,
    system: Option<&ModelSystem<'_>>,
    clause: Option<&CheckedTemporalClause>,
    claim: Option<&OccurrenceKey>,
    exec: &EvalContext<'_>,
) -> EngineReport {
    let bound = system.zip(
        record
            .counterexample()
            .or_else(|| record.finding())
            .and_then(|found| found.over_binding.as_ref())
            .zip(clause),
    );
    let over = match bound {
        Some((system, (instance, clause))) => match bound_over(system, clause, instance, exec) {
            Ok(over) => over,
            Err(stop) => return EngineReport::Refused(kernel_stop_refusal(stop)),
        },
        None => None,
    };
    let output = match (system, record.counterexample().or_else(|| record.finding())) {
        (Some(system), Some(found)) if system.input().reference_budget().is_some() => {
            let wire = match fsl_replay::temporal_wire(found, over.as_ref(), claim) {
                Ok(wire) => wire,
                Err(error) => return EngineReport::Refused(counterexample_wire_refusal(error)),
            };
            match super::reference_output::with_system(
                system,
                exec.bounds(),
                exec.builder(),
                |scope| scope.retain_output(&wire, fsl_replay::ReferenceOutputKind::Temporal),
            ) {
                Ok(output) => output,
                Err(cause) => {
                    return EngineReport::Refused(Refusal::ReferenceOutput(Box::new(cause)))
                }
            }
        }
        _ => None,
    };
    EngineReport::Clause(Box::new(record), over, None, output)
}

/// An EN-1 item over a protocol subject (FR-215): the run, the certificate
/// request that re-admits its subject for the protocol closure checker, and the replay of a counterexample
/// (FR-217), which in production is `replay_protocol_trace_with_temporal_selections` over the same
/// source.
pub struct ProtocolItem<'a> {
    /// Original item-scoped clock authority, separate from emission rows.
    #[cfg(feature = "test-support")]
    pub clocks: fsl_replay::SettlementClockSelection,
    #[cfg(not(feature = "test-support"))]
    pub(crate) clocks: fsl_replay::SettlementClockSelection,
    /// The EN-1 run over the protocol subject.
    pub request: ProtocolCheckRequest<'a>,
    /// The request's evidence policy for this native EN-1 execution.
    pub evidence_mode: fsl_foundation::evidence::EvidenceMode,
    /// The protocol closure checker's request over the same subject and
    /// item.
    pub certificate: Option<ProtocolCertificateRequest<'a>>,
    /// Replays the run's counterexample.
    pub replay: Option<Result<fsl_replay::TraceReplayData<'a>, ReplayRefusal>>,
    /// The caller's engine settings, as [`ModelItem::engines`].
    pub engines: EngineBounds,
    /// The value limits the run's execution context is built under.
    pub value: filament_exact::ValueLimits,
}

/// The `temporal-satisfaction` item that runs `item` on EN-1 over its
/// protocol subject and settles it by `settle_protocol_check` (FR-215,
/// FR-217). It is `Supported(EN-1)` until the caller's negotiation says
/// otherwise ([`AnalyzeItem::disposed`]).
///
/// # Errors
///
/// [`DerivedItemMismatch::DerivedRun`] when `item` runs a derived item, as
/// [`model_item`] refuses it.
pub fn protocol_item<'a>(
    index: RequestIndex,
    item: ProtocolItem<'a>,
) -> Result<AnalyzeItem<'a>, DerivedItemMismatch> {
    match item.request.item {
        ModelCheckItem::Clause { .. } => Ok(run_protocol_item(index, CLAUSE_FAMILY, item)),
        ModelCheckItem::DeadlockFreedom
        | ModelCheckItem::RaceFreedom
        | ModelCheckItem::Invariant { .. }
        | ModelCheckItem::LoopInvariant { .. }
        | ModelCheckItem::LoopTermination { .. } => Err(DerivedItemMismatch::DerivedRun { index }),
    }
}

/// [`protocol_item`] with no check of what `item` runs.
#[implements("FSpec-FR-520-AC-11")]
pub(super) fn run_protocol_item(
    index: RequestIndex,
    family: Option<DeclarationFamily>,
    item: ProtocolItem<'_>,
) -> AnalyzeItem<'_> {
    let diagnostics = super::diagnostics::uses_ra(&item.request.subject.memory);
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::TemporalSatisfaction,
        family,
        Mode::Bounded,
        en1::BACKEND_ID,
        move |cancel, engine, claim, diagnostic, owner| {
            settle_protocol_item_with_diagnostics(
                ProtocolSettlementTarget {
                    index,
                    kind: Capability::TemporalSatisfaction,
                    engine,
                    claim,
                },
                item,
                ProtocolSettlementInputs {
                    constraint: None,
                    reductions: &fsl_route::reductions::Reductions::default(),
                    owner,
                    cancel,
                },
                diagnostic,
                std::convert::identity,
            )
        },
    )
    .with_diagnostic_grant_requirement(diagnostics)
}

/// Run `item` on EN-1 over its protocol subject and settle it (FR-215,
/// FR-217).
#[implements("FR-159-AC-2", "FR-159-AC-3")]
#[implements("FR-1048-AC-5")]
#[implements("FR-621-AC-37")]
#[implements("FR-259-AC-7")]
#[implements("FR-226-AC-9")]
pub(super) fn settle_protocol_item(
    index: RequestIndex,
    item: ProtocolItem<'_>,
    constraint: Option<&str>,
    reductions: &fsl_route::reductions::Reductions,
    owner: &mut OutputAdmission,
    cancel: &Cancel,
) -> Result<EngineReport, AnalyzeRefusal> {
    let evidence_mode = item.evidence_mode;
    let spill = item.request.spill_memory_ceiling_bytes;
    let constraint_node = constraint.or(item.request.constraint).and_then(|name| {
        item.request
            .subject
            .model
            .simulation
            .input
            .constraint_node(name)
    });
    let mut accounting = fsl_replay::outcome::accounting::ItemAccounting::new(
        index,
        fsl_replay::outcome::accounting::AccountingSettlement::Result,
    );
    super::accounting::update(&mut accounting, |core| {
        if let Some(constraint) = &constraint_node {
            core.set_constraint(fsl_package_base::wire_id::structural_id(constraint))?;
        }
        if let Some(bytes) = spill {
            core.set_spill_memory_ceiling(bytes)?;
        }
        Ok(())
    });
    let root = super::RouteRoot::new(item.value, cancel);
    let mut exec = root.exec();
    let (request, retained, finish) = protocol_settlement_parts(item, cancel, true);
    let mut finalizer = ProtocolSettlement {
        finish: Some(finish),
        owner,
    };
    let report = fsl_engine_explicit::model_check::check_protocol_finalizing_with_evidence(
        request,
        evidence_mode,
        constraint,
        reductions,
        &retained,
        &mut finalizer,
        Some(&mut accounting),
        &mut exec,
    )?;
    if let EngineReport::Protocol(record, _) = &report {
        super::accounting::update(&mut accounting, |core| {
            super::settlement::accounting::model_parameters(core, record, owner, &exec)?;
            Ok(())
        });
    }
    Ok(report.with_accounting(accounting))
}

/// Identity and claim borrowed by one protocol settlement.
pub(super) struct ProtocolSettlementTarget<'engine, 'claim> {
    pub(super) index: RequestIndex,
    pub(super) kind: Capability,
    pub(super) engine: &'engine super::Engine,
    pub(super) claim: Option<&'claim OccurrenceKey>,
}

test_support_public!(pub(crate),
/// Borrowed selection and original controls for one protocol settlement.
struct ProtocolSettlementInputs<'constraint, 'reductions, 'owner, 'cancel> {
    /// Optional caller-selected constraint.
    pub constraint: Option<&'constraint str>,
    /// The original requested reductions.
    pub reductions: &'reductions fsl_route::reductions::Reductions,
    /// The original output admission owner.
    pub owner: &'owner mut OutputAdmission,
    /// The caller's cancellation handle.
    pub cancel: &'cancel Cancel,
});

/// Settle a protocol item through the request-wide native producer when its
/// admitted route requires diagnostics; otherwise keep the legacy result path.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn settle_protocol_item_with_diagnostics<T>(
    target: ProtocolSettlementTarget<'_, '_>,
    item: ProtocolItem<'_>,
    inputs: ProtocolSettlementInputs<'_, '_, '_, '_>,
    diagnostic: Option<super::DiagnosticExecution<'_>>,
    transform: T,
) -> Result<EngineReport, AnalyzeRefusal>
where
    T: FnOnce(EngineReport) -> EngineReport,
{
    let ProtocolSettlementTarget {
        index,
        kind,
        engine,
        claim,
    } = target;
    let ProtocolSettlementInputs {
        constraint,
        reductions,
        owner,
        cancel,
    } = inputs;
    let Some(diagnostic) = diagnostic else {
        return settle_protocol_item(index, item, constraint, reductions, owner, cancel)
            .map(transform);
    };
    let original = settle_protocol_item_retaining_native_with(
        item,
        ProtocolSettlementInputs {
            constraint,
            reductions,
            owner,
            cancel,
        },
        (index, kind, engine, claim.cloned()),
        diagnostic.load_buffering,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        diagnostic.checkpoint,
        Some(transform),
    )?;
    let record = super::diagnostics::finish_native_protocol_record(original)?;
    Ok(EngineReport::Settled(Box::new(record)))
}

/// A protocol item's refusal as the analyzer settles it: a requires-bound
/// refusal keeps the checker's typed value (FR-215-AC-6), any other refusal
/// settles as for a model item.
#[implements("FR-215-AC-6")]
pub(crate) fn protocol_refusal(refusal: ModelCheckRefusal, exec: &EvalContext<'_>) -> Refusal {
    match refusal {
        ModelCheckRefusal::RequiresBound(bound) => Refusal::ProtocolRequiresBound(Box::new(bound)),
        other => model_refusal(other, exec),
    }
}

/// One original protocol main-record recipe, with the old collector enabled
/// only for its unchanged legacy wrapper. The native owner uses the existing
/// pre-diagnostic sibling before any independently owned H work.
#[allow(
    clippy::type_complexity,
    reason = "Return the original request, budget and one-shot main settlement without an extra owning envelope"
)]
#[implements("FR-159-AC-2", "FR-159-AC-3", "FR-226-AC-9", "FR-226-AC-13")]
#[implements("FSpec-FR-331-AC-87")]
fn protocol_settlement_parts<'a, 'scope>(
    item: ProtocolItem<'a>,
    cancel: &'scope Cancel,
    legacy_diagnostics: bool,
) -> (
    ProtocolCheckRequest<'a>,
    fsl_foundation::budget::Budget,
    impl FnOnce(
            Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
            Option<ObjectReference>,
            &mut OutputAdmission,
            &mut EvalContext<'_>,
        ) -> Result<EngineReport, AnalyzeRefusal>
        + 'scope
        + use<'a, 'scope>,
)
where
    'a: 'scope,
{
    let ProtocolItem {
        clocks,
        request,
        certificate,
        replay,
        engines,
        value: _,
        evidence_mode,
    } = item;
    let retained = engines.item_budget(cancel);
    let limits = request.limits;
    let protocol = request.subject.protocol.clone();
    let input = &request.subject.model.simulation.input;
    let on_each = input
        .protocol_definition(&protocol)
        .is_some_and(|definition| input.protocol_activates_on_each(&definition));
    let max_live_instances =
        fsl_eval::simulation::protocol::live_instance_bound(request.max_live_instances);
    let memory_bound = fsl_replay::native_protocol_memory_bound(
        &request.subject,
        request.max_store_buffer,
        request.max_messages,
    );
    let roles: Vec<_> = request
        .subject
        .roles
        .iter()
        .map(|binding| (binding.role.clone(), binding.model.clone()))
        .collect();
    let capacities: Vec<_> = request
        .subject
        .capacities
        .iter()
        .map(|binding| (binding.name.clone(), binding.value))
        .collect();
    let finish = move |result: Result<
        fsl_replay::ModelCheckOutcome<ProtocolTransition>,
        ModelCheckRefusal,
    >,
                       native_over: Option<ObjectReference>,
                       owner: &mut OutputAdmission,
                       ctx: &mut EvalContext<'_>| {
        Ok(match result {
            Ok(outcome) => {
                let record = if !evidence_mode.is_checked() {
                    fsl_replay::settle_protocol_check_unchecked(
                        outcome,
                        &limits,
                        memory_bound,
                        on_each.then_some(max_live_instances),
                        owner,
                        ctx,
                    )
                } else {
                    let (Some(certificate), Some(replay)) = (certificate.as_ref(), replay) else {
                        return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)));
                    };
                    let settlement = fsl_replay::ProtocolSettlementRequest {
                        clocks,
                        certificate,
                        limits: &limits,
                        replay,
                    };
                    if legacy_diagnostics {
                        fsl_replay::settle_protocol_check(outcome, settlement, owner, ctx)
                    } else {
                        fsl_replay::settle_protocol_verdict_before_diagnostics(
                            outcome, settlement, owner, ctx,
                        )
                    }
                };
                let record = match record {
                    Ok(record) => record,
                    Err(stop) => return Ok(EngineReport::Refused(model_settlement_refusal(stop)?)),
                };
                let record = match record.into_canonical() {
                    Ok(record) => record,
                    Err(error) => return Ok(EngineReport::Refused(Refusal::Identity(error))),
                };
                let subject = record
                    .counterexample()
                    .or_else(|| record.finding())
                    .and(native_over)
                    .map(|over| {
                        Box::new(fsl_replay::outcome::ProtocolWire {
                            protocol,
                            over,
                            roles,
                            capacities,
                            max_live_instances: on_each.then_some(max_live_instances),
                        })
                    });
                EngineReport::Protocol(Box::new(record), subject)
            }
            Err(refusal) => EngineReport::Refused(protocol_refusal(refusal, ctx)),
        })
    };
    (request, retained, finish)
}

/// Move settlement inside the native system's lifetime. The callback consumes
/// the semantic result once; the system remains owned until settlement ends.
struct ProtocolSettlement<'output, F> {
    finish: Option<F>,
    owner: &'output mut OutputAdmission,
}

impl<F> ProtocolFinalizer for ProtocolSettlement<'_, F>
where
    F: FnOnce(
        Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
        Option<ObjectReference>,
        &mut OutputAdmission,
        &mut EvalContext<'_>,
    ) -> Result<EngineReport, AnalyzeRefusal>,
{
    type Output = Result<EngineReport, AnalyzeRefusal>;

    #[implements("FR-226-AC-13")]
    fn unprepared(
        &mut self,
        result: Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
        _accounting: Option<
            &mut Result<
                fsl_replay::outcome::accounting::ItemAccounting,
                fsl_replay::outcome::accounting::AccountingError,
            >,
        >,
        ctx: &mut EvalContext<'_>,
    ) -> Self::Output {
        // Before successful construction, the native result is a refusal,
        // memory finding or typed stop, each of which carries no trace subject.
        self.finish.take().expect("protocol settlement runs once")(result, None, self.owner, ctx)
    }

    #[implements("FR-226-AC-13")]
    fn model_prepared(
        &mut self,
        result: Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
        model: ModelSystem<'_>,
        accounting: Option<
            &mut Result<
                fsl_replay::outcome::accounting::ItemAccounting,
                fsl_replay::outcome::accounting::AccountingError,
            >,
        >,
        ctx: &mut EvalContext<'_>,
    ) -> Self::Output {
        let output = self.unprepared(result, accounting, ctx);
        drop(model);
        output
    }

    #[implements("FR-226-AC-13")]
    fn prepared<M: fsl_eval::simulation::protocol::MemoryModel>(
        &mut self,
        result: Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
        system: fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
        ctx: &mut EvalContext<'_>,
    ) -> Self::Output {
        let over = system.selected_over_reference();
        let output = self.finish.take().expect("protocol settlement runs once")(
            result, over, self.owner, ctx,
        );
        drop(system);
        output
    }
}

/// Run the original protocol checker/settler while retaining its independent
/// native diagnostic in the SAME generic terminal holder. The projected batch
/// API stays unchanged; this consuming boundary exposes no raw Serialize/Clone.
#[cfg(any(test, feature = "test-support"))]
#[must_use = "retain the actual native diagnostic, original main record and consuming output token"]
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub fn settle_protocol_item_retaining_native(
    item: ProtocolItem<'_>,
    inputs: ProtocolSettlementInputs<'_, '_, '_, '_>,
    context: (
        RequestIndex,
        Capability,
        &super::Engine,
        Option<OccurrenceKey>,
    ),
    diagnostics: &fsl_eval::simulation::protocol::LoadBufferingDiagnostics<'_>,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
) -> Result<super::diagnostics::NativeProtocolRecord, AnalyzeRefusal> {
    settle_protocol_item_retaining_native_with(
        item,
        inputs,
        context,
        diagnostics,
        identity,
        &|_| None,
        Some(std::convert::identity),
    )
}

/// Production protocol settlement that applies existing post-settlement
/// adapters before the verdict is recorded and native diagnostics run.
#[must_use = "retain the actual native diagnostic, original main record and consuming output token"]
#[implements("FR-226-AC-13", "FR-226-AC-16", "FR-621-AC-37")]
pub(crate) fn settle_protocol_item_retaining_native_with<T>(
    item: ProtocolItem<'_>,
    inputs: ProtocolSettlementInputs<'_, '_, '_, '_>,
    context: (
        RequestIndex,
        Capability,
        &super::Engine,
        Option<OccurrenceKey>,
    ),
    diagnostics: &fsl_eval::simulation::protocol::LoadBufferingDiagnostics<'_>,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    checkpoint: super::ItemCheckpoint<'_>,
    transform: Option<T>,
) -> Result<super::diagnostics::NativeProtocolRecord, AnalyzeRefusal>
where
    T: FnOnce(EngineReport) -> EngineReport,
{
    let evidence_mode = item.evidence_mode;
    let ProtocolSettlementInputs {
        constraint,
        reductions,
        owner,
        cancel,
    } = inputs;
    let applicable = super::diagnostics::uses_ra(&item.request.subject.memory);
    let spill = item.request.spill_memory_ceiling_bytes;
    let constraint_node = constraint.or(item.request.constraint).and_then(|name| {
        item.request
            .subject
            .model
            .simulation
            .input
            .constraint_node(name)
    });
    let session = fsl_eval::simulation::model::native_protocol_session_policy();
    let root = super::RouteRoot::new(item.value, cancel);
    let mut exec = root.exec();
    let (request, retained, finish) = protocol_settlement_parts(item, cancel, false);
    let (index, kind, engine, claim) = context;
    let mut accounting = fsl_replay::outcome::accounting::ItemAccounting::new(
        index,
        fsl_replay::outcome::accounting::AccountingSettlement::Result,
    );
    super::accounting::update(&mut accounting, |core| {
        if let Some(constraint) = &constraint_node {
            core.set_constraint(fsl_package_base::wire_id::structural_id(constraint))?;
        }
        if let Some(bytes) = spill {
            core.set_spill_memory_ceiling(bytes)?;
        }
        Ok(())
    });
    let mut finalizer = NativeProtocolSettlement {
        finish: Some(finish),
        owner,
        backend: Some(engine.id().clone()),
        index,
        kind,
        engine,
        claim,
        cancel,
        diagnostics,
        checkpoint,
        identity,
        session,
        applicable,
        accounting_handed_off: false,
        transform,
    };
    let mut record = fsl_engine_explicit::model_check::check_protocol_finalizing_with_evidence(
        request,
        evidence_mode,
        constraint,
        reductions,
        &retained,
        &mut finalizer,
        Some(&mut accounting),
        &mut exec,
    )?;

    let settled = &mut record.0;
    restore_native_protocol_accounting(settled, accounting, finalizer.accounting_handed_off);
    Ok(record)
}

#[implements("FR-621-AC-37")]
fn restore_native_protocol_accounting<Record>(
    record: &mut super::AnalyzeRecord<Record>,
    accounting: Result<
        fsl_replay::outcome::accounting::ItemAccounting,
        fsl_replay::outcome::accounting::AccountingError,
    >,
    handed_off: bool,
) {
    if handed_off {
        *record.accounting = accounting;
    }
}

struct NativeProtocolSettlement<'run, 'owner, 'output, F, T> {
    finish: Option<F>,
    transform: Option<T>,
    owner: &'output mut OutputAdmission,
    backend: Option<fsl_foundation::BackendId>,
    index: RequestIndex,
    kind: Capability,
    engine: &'run super::Engine,
    claim: Option<OccurrenceKey>,
    cancel: &'run Cancel,
    diagnostics: &'run fsl_eval::simulation::protocol::LoadBufferingDiagnostics<'owner>,
    checkpoint: super::ItemCheckpoint<'run>,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    session: filament_eval::SessionLimits,
    applicable: bool,
    accounting_handed_off: bool,
}

impl<F, T> NativeProtocolSettlement<'_, '_, '_, F, T>
where
    F: FnOnce(
        Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
        Option<ObjectReference>,
        &mut OutputAdmission,
        &mut EvalContext<'_>,
    ) -> Result<EngineReport, AnalyzeRefusal>,
    T: FnOnce(EngineReport) -> EngineReport,
{
    #[implements("FR-226-AC-13", "FR-226-AC-16", "FR-621-AC-37")]
    fn main_record(
        &mut self,
        result: Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
        over: Option<ObjectReference>,
        mut accounting: Option<
            &mut Result<
                fsl_replay::outcome::accounting::ItemAccounting,
                fsl_replay::outcome::accounting::AccountingError,
            >,
        >,
        ctx: &mut EvalContext<'_>,
    ) -> Result<super::AnalyzeRecord, AnalyzeRefusal> {
        self.accounting_handed_off = accounting.is_some();
        let report = self
            .finish
            .take()
            .expect("native protocol main settlement runs once")(
            result, over, self.owner, ctx
        )?;
        if let Some(accounting) = accounting.as_deref_mut() {
            if let EngineReport::Protocol(model, _) = &report {
                super::accounting::update(accounting, |core| {
                    super::settlement::accounting::model_parameters(core, model, self.owner, ctx)?;
                    Ok(())
                });
            }
        }
        let report = self
            .transform
            .take()
            .expect("native protocol report transform runs once")(report);
        let mut record = super::settle_finished_report(
            self.index,
            self.kind,
            self.engine,
            report,
            self.cancel,
            ctx,
            self.claim.take(),
            self.applicable,
            self.backend
                .take()
                .expect("native main backend moves once before H"),
            self.owner,
            accounting.is_some(),
            (self.checkpoint)(self.index),
        )?;
        if let Some(accounting) = accounting {
            *record.accounting = std::mem::replace(
                accounting,
                Err(fsl_replay::outcome::accounting::AccountingError::Identity),
            );
            super::settlement::accounting::finish(&mut record, self.engine, self.owner, ctx);
            *accounting = std::mem::replace(
                &mut *record.accounting,
                Err(fsl_replay::outcome::accounting::AccountingError::Identity),
            );
        }
        Ok(record)
    }
}

impl<F, T> ProtocolFinalizer for NativeProtocolSettlement<'_, '_, '_, F, T>
where
    F: FnOnce(
        Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
        Option<ObjectReference>,
        &mut OutputAdmission,
        &mut EvalContext<'_>,
    ) -> Result<EngineReport, AnalyzeRefusal>,
    T: FnOnce(EngineReport) -> EngineReport,
{
    type Output = Result<super::diagnostics::NativeProtocolRecord, AnalyzeRefusal>;

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn retains_diagnostic_preparation(&self) -> bool {
        true
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn unprepared(
        &mut self,
        result: Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
        accounting: Option<
            &mut Result<
                fsl_replay::outcome::accounting::ItemAccounting,
                fsl_replay::outcome::accounting::AccountingError,
            >,
        >,
        ctx: &mut EvalContext<'_>,
    ) -> Self::Output {
        let record = self.main_record(result, None, accounting, ctx)?;
        Ok(super::diagnostics::consume_unprepared_protocol(
            record,
            self.session,
            self.identity,
            self.diagnostics,
            self.applicable,
            ctx,
            self.owner,
        ))
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn model_prepared(
        &mut self,
        result: Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
        model: ModelSystem<'_>,
        accounting: Option<
            &mut Result<
                fsl_replay::outcome::accounting::ItemAccounting,
                fsl_replay::outcome::accounting::AccountingError,
            >,
        >,
        ctx: &mut EvalContext<'_>,
    ) -> Self::Output {
        let record = self.main_record(result, None, accounting, ctx)?;
        Ok(super::diagnostics::consume_model_prepared_protocol(
            record,
            model,
            self.identity,
            self.diagnostics,
            self.applicable,
            ctx,
            self.owner,
        ))
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn construction_prepared(
        &mut self,
        result: Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
        preparation: fsl_eval::simulation::protocol::ProtocolPreparation<'_>,
        max_live_instances: u64,
        accounting: Option<
            &mut Result<
                fsl_replay::outcome::accounting::ItemAccounting,
                fsl_replay::outcome::accounting::AccountingError,
            >,
        >,
        ctx: &mut EvalContext<'_>,
    ) -> Self::Output {
        let record = self.main_record(result, None, accounting, ctx)?;
        Ok(super::diagnostics::consume_protocol_preparation(
            record,
            preparation,
            max_live_instances,
            self.identity,
            self.diagnostics,
            self.applicable,
            ctx,
            self.owner,
        ))
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn prepared<M: fsl_eval::simulation::protocol::MemoryModel>(
        &mut self,
        result: Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
        system: fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
        ctx: &mut EvalContext<'_>,
    ) -> Self::Output {
        let over = system.selected_over_reference();
        let record = self.main_record(result, over, None, ctx)?;
        Ok(super::diagnostics::consume_protocol_system(
            record,
            system,
            self.identity,
            self.diagnostics,
            self.applicable,
            ctx,
            self.owner,
        ))
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16", "FR-621-AC-37")]
    fn prepared_with_accounting<M: fsl_eval::simulation::protocol::MemoryModel>(
        &mut self,
        result: Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
        system: fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
        accounting: Option<
            &mut Result<
                fsl_replay::outcome::accounting::ItemAccounting,
                fsl_replay::outcome::accounting::AccountingError,
            >,
        >,
        ctx: &mut EvalContext<'_>,
    ) -> Self::Output {
        let over = system.selected_over_reference();
        let record = self.main_record(result, over, accounting, ctx)?;
        Ok(super::diagnostics::consume_protocol_system(
            record,
            system,
            self.identity,
            self.diagnostics,
            self.applicable,
            ctx,
            self.owner,
        ))
    }
}

/// The `probabilistic-satisfaction` item that runs `request` on EN-4 and
/// settles it by `check_statistical` and FR-192's map, the two calls the
/// FR-280 provider entry makes. The run and its settlement hold to
/// `value_limits`, the request's.
#[implements("FR-621-AC-40")]
pub fn statistical_item<'a>(
    index: RequestIndex,
    request: StatisticalRequest<'a>,
    value_limits: filament_exact::ValueLimits,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new(
        index,
        Capability::ProbabilisticSatisfaction,
        Some(DeclarationFamily::Probabilistic),
        Mode::Unbounded,
        en4::BACKEND_ID,
        move |cancel| {
            let simulation = &request.subject.simulation;
            let expansion = simulation.limits.expansion;
            let sampling_limits = request.limits;
            let sampling_method = request.method;
            let root = super::RouteRoot::new(value_limits, cancel);
            let mut route_exec = root.exec();
            match check_statistical_with_references(request, &mut route_exec) {
                Ok((outcome, transition)) => {
                    let (seed, max_sample_steps) = match &outcome {
                        StatisticalOutcome::Completed(verdict) => {
                            (verdict.provenance.seed, verdict.provenance.max_sample_steps)
                        }
                        StatisticalOutcome::Stopped { provenance, .. }
                        | StatisticalOutcome::Unsupported { provenance, .. } => {
                            (provenance.seed, provenance.max_sample_steps)
                        }
                    };
                    let settled = settle_statistical(
                        outcome,
                        SubjectLimits {
                            expansion,
                            meter: &value_limits,
                        },
                        route_exec.route(),
                    );
                    let settlement = if settled.is_ok() {
                        fsl_replay::outcome::accounting::AccountingSettlement::Result
                    } else {
                        fsl_replay::outcome::accounting::AccountingSettlement::Disposition
                    };
                    let accounting = (|| {
                        use fsl_replay::outcome::accounting::ItemAccounting;
                        use fsl_replay::statistical::StatisticalMethod;
                        let mut accounting = ItemAccounting::new(index, settlement)?;
                        if settlement
                            == fsl_replay::outcome::accounting::AccountingSettlement::Result
                        {
                            accounting.set_sampling(seed, None)?;
                            accounting.set_limit("max_samples", sampling_limits.max_samples)?;
                            accounting.set_limit("max_draws", sampling_limits.max_draws)?;
                            if matches!(sampling_method, StatisticalMethod::Regenerative { .. }) {
                                accounting.set_limit(
                                    "max_cycle_steps",
                                    sampling_limits.max_cycle_steps,
                                )?;
                            }
                            if let Some(steps) = max_sample_steps {
                                accounting.set_limit("max_sample_steps", steps)?;
                            }
                        }
                        if let Ok(record) = &settled {
                            if let Some(fsl_replay::IncompleteCause::Stopped { stop }) =
                                record.value().incomplete_cause()
                            {
                                super::accounting::reached(
                                    &mut accounting,
                                    Some((**stop).clone()),
                                )?;
                            }
                        }
                        Ok(accounting)
                    })();
                    match settled {
                        Ok(record) => EngineReport::Statistical(Box::new(record), transition)
                            .with_accounting(accounting),
                        Err(original) => {
                            EngineReport::Refused(unsettled_statistical_refusal(original))
                                .with_accounting(accounting)
                        }
                    }
                }
                Err(StatisticalOutputRefusal::Statistical(
                    fsl_replay::statistical::StatisticalRefusal::OnEach(read),
                )) => {
                    let exec = crate::exact_probabilistic::ItemExec::new(
                        route_exec,
                        fsl_replay_base::limits::model_check_limits::
                            DEFAULT_EXACT_PROB_MAX_STATE_EDGE_VISITS,
                    );
                    super::exact::statistical_on_each(
                        *read,
                        SubjectLimits {
                            expansion,
                            meter: &value_limits,
                        },
                        &exec,
                    )
                }
                Err(StatisticalOutputRefusal::Statistical(refusal)) => {
                    statistical_refusal(refusal, route_exec.route())
                }
                Err(StatisticalOutputRefusal::Reference(refusal)) => {
                    EngineReport::Refused(Refusal::ReferenceOutput(Box::new(refusal)))
                }
                Err(StatisticalOutputRefusal::Wire(error)) => {
                    EngineReport::Refused(counterexample_wire_refusal(error))
                }
            }
        },
    )
}

/// Preserve the native counterexample writer's exact refused member or model set.
#[implements("FR-621-AC-40")]
fn counterexample_wire_refusal(error: fsl_replay::CounterexampleWireError) -> Refusal {
    let detail = match error {
        fsl_replay::CounterexampleWireError::Stopped(stop) => return kernel_stop_refusal(stop),
        fsl_replay::CounterexampleWireError::KernelFailure(stop) => {
            return kernel_stop_refusal(fsl_eval::simulation::ExpansionFailure::from_stop(stop.0))
        }
        fsl_replay::CounterexampleWireError::Unspelled(member) => {
            serde_json::Map::from_iter([("member".to_owned(), member.into())])
        }
        fsl_replay::CounterexampleWireError::CrossModelState { models } => {
            serde_json::Map::from_iter([("models".to_owned(), models.into())])
        }
    };
    Refusal::failed_with_detail(BROKEN, detail)
}

/// An EN-6 item over a timed subject (FR-243): the zone search, the
/// checker's request that re-admits the subject for FR-245's certificate
/// check, and the replay of a
/// counterexample (FR-237), which in production is
/// `replay_timed_counterexample` over the same source.
pub struct TimedItem<'a, S> {
    /// Original configured finite replay exploration ceiling.
    #[cfg(feature = "test-support")]
    pub exploration: fsl_eval::simulation::ExplorationLimits,
    #[cfg(not(feature = "test-support"))]
    pub(crate) exploration: fsl_eval::simulation::ExplorationLimits,
    /// The EN-6 run.
    pub request: ZoneCheckRequest<'a, 'a, 'a, S>,
    /// The independent checker and replay inputs, prepared only on request.
    pub evidence: Option<TimedEvidence<'a>>,
    /// The value limits the item's execution context is built under.
    pub value: filament_exact::ValueLimits,
}

/// The original inputs for a checked timed result.
pub struct TimedEvidence<'a> {
    /// The checker's request over the same subject and item.
    pub certificate: ZoneCertificateRequest<'a>,
    /// The checker's budgets.
    pub certificate_limits: CertificateCheckLimits,
    /// Original replay transport data; settlement executes the checker.
    pub replay: Result<fsl_replay::TraceReplayData<'a>, ReplayRefusal>,
}

/// The `temporal-satisfaction` item that runs `item` on EN-6 and settles it
/// by `settle_zone_check` (FR-235), its certificate checked by FR-245's
/// `check_zone_certificate`. It is `Supported(EN-6)` until the caller's
/// negotiation says otherwise ([`AnalyzeItem::disposed`]).
///
/// # Errors
///
/// [`DerivedItemMismatch::DerivedRun`] when `item` runs a derived item
/// (deadlock or time-lock freedom): it settles only through
/// [`derived_zone_item`] (FR-411, FSpec FR-368).
pub fn zone_item<'a>(
    index: RequestIndex,
    item: TimedItem<'a, Value>,
) -> Result<AnalyzeItem<'a>, DerivedItemMismatch> {
    match item.request.item {
        ZoneCheckItem::Clause { .. } => Ok(run_zone_item(index, CLAUSE_FAMILY, item)),
        ZoneCheckItem::DeadlockFreedom | ZoneCheckItem::TimeLockFreedom => {
            Err(DerivedItemMismatch::DerivedRun { index })
        }
    }
}

/// [`zone_item`] with no check of what `item` runs.
fn run_zone_item<'a>(
    index: RequestIndex,
    family: Option<DeclarationFamily>,
    item: TimedItem<'a, Value>,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::TemporalSatisfaction,
        family,
        Mode::Bounded,
        en6::BACKEND_ID,
        move |cancel, _engine, claim, _diagnostic, owner| {
            settle_zone_item_with_claim(index, item, owner, cancel, claim)
        },
    )
}

/// Attach the producer's byte provision before the independent zone
/// certificate checker runs. Package-route subjects already own admitted
/// bytes and need no source emission.
#[implements("FR-1051-AC-4")]
pub(super) fn zone_certificate_with_provision<'a>(
    subject: &fsl_replay::CheckedSubject<'a>,
    cancel: &Cancel,
) -> Result<Option<fsl_package_base::PackageProvision>, fsl_package::ImportViewRefusal> {
    if let SubjectPackage::Source { package, .. } = subject.package {
        return crate::provider::package_provision_for_analysis(
            package,
            &super::clause_item::model_selections(package),
            cancel,
            subject.limits.emit,
        )
        .map(Some);
    }
    Ok(None)
}

/// The EN-6 run of `item` and its settlement (FR-235): the zone search,
/// FR-245's certificate check and the replay of a counterexample.
#[implements("FR-940-AC-61")]
#[implements("FR-621-AC-37")]
#[implements("FR-621-AC-40")]
#[implements("FR-632-AC-1")]
#[implements("FR-235-AC-2")]
pub(super) fn settle_zone_item_with_claim(
    index: RequestIndex,
    item: TimedItem<'_, Value>,
    owner: &mut OutputAdmission,
    cancel: &Cancel,
    claim: Option<&OccurrenceKey>,
) -> Result<EngineReport, AnalyzeRefusal> {
    let TimedItem {
        exploration,
        request,
        evidence,
        value,
    } = item;
    let root = super::RouteRoot::new(value, cancel);
    let mut exec = root.exec();
    let certificate_limits = evidence.as_ref().map(|evidence| evidence.certificate_limits);
    let settlement = evidence.map(|evidence| ZoneSettlementRequest {
        clocks: fsl_replay::SettlementClockSelection::RetainedNative,
        exploration,
        certificate: evidence.certificate,
        obligation: request.obligation.clone(),
        limits: evidence.certificate_limits,
        replay: evidence.replay,
    });
    let evidence_mode = if settlement.is_some() {
        fsl_foundation::evidence::EvidenceMode::Checked
    } else {
        fsl_foundation::evidence::EvidenceMode::Off
    };
    let mut accounting = fsl_replay::outcome::accounting::ItemAccounting::new(
        index,
        fsl_replay::outcome::accounting::AccountingSettlement::Result,
    );
    super::accounting::update(&mut accounting, |record| {
        crate::analyze::settlement::accounting::zone_limits(record, request.limits)
    });
    let checked = std::cell::Cell::new(false);
    let subject = request.subject;
    let clause = match &request.item {
        ZoneCheckItem::Clause { clause, .. } => Some(*clause),
        _ => None,
    };
    let report = (|| -> Result<EngineReport, AnalyzeRefusal> {
        Ok(match fsl_engine_zone::zone_check::check_timed_model_with_evidence(
            request,
            evidence_mode,
            &mut exec,
        ) {
            Ok(outcome) => {
                let item = ZoneItem::Outcome(&outcome);
                let settled = match settlement {
                    Some(settlement) => settle_zone_check(item, settlement, owner, &mut exec),
                    None => settle_zone_check_unchecked(item, &mut exec),
                };
                let record = match settled {
                    Ok(record) => record,
                    Err(refusal) => {
                        return Ok(EngineReport::Refused(zone_settle_refusal(refusal)?))
                    }
                };
                checked.set(record.certificate_checked());
                let bound = record
                    .counterexample()
                    .and_then(|found| found.over_binding.as_ref())
                    .zip(clause);
                let over = match bound {
                    Some((instance, clause)) => {
                        match bound_over(subject.system(), clause, instance, &exec) {
                            Ok(over) => over,
                            Err(stop) => {
                                return Ok(EngineReport::Refused(kernel_stop_refusal(stop)))
                            }
                        }
                    }
                    None => None,
                };
                let output = match record.counterexample() {
                    Some(found) if subject.system().input().reference_budget().is_some() => {
                        // An initial terminal state has no preceding model
                        // step from which the counterexample writer can
                        // recover the stutter's post-state. Supply the exact
                        // initial model key retained by this subject so the
                        // terminal loop is serialized as a complete witness.
                        let initial_terminal = found.prefix.is_empty()
                            && found
                                .lasso
                                .as_ref()
                                .is_some_and(|lasso| lasso.terminal_stutter);
                        let initial_key = if initial_terminal {
                            let states = match subject.system().initial_states(&exec) {
                                Ok(states) => states,
                                Err(stop) => {
                                    return Ok(EngineReport::Refused(native_construction(stop)))
                                }
                            };
                            let Some(initial) = states.get(found.initial_state) else {
                                return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)));
                            };
                            let (_, key) = match subject
                                .system()
                                .state_key_of(initial.state(), &exec)
                            {
                                Ok(key) => key,
                                Err(fsl_eval::simulation::StateKeyError::Stopped(stop)) => {
                                    return Ok(EngineReport::Refused(kernel_stop_refusal(stop)))
                                }
                                Err(fsl_eval::simulation::StateKeyError::NotAStop(stop)) => {
                                    return Ok(EngineReport::Refused(kernel_stop_refusal(
                                        fsl_eval::simulation::ExpansionFailure::from_stop(stop.0),
                                    )))
                                }
                                Err(fsl_eval::simulation::StateKeyError::Encoding(_)) => {
                                    return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)))
                                }
                            };
                            Some(key)
                        } else {
                            None
                        };
                        let serialized = match initial_key.as_ref() {
                            Some(initial) => fsl_replay::temporal_wire_from_initial(
                                found,
                                over.as_ref(),
                                claim,
                                initial,
                            ),
                            None => fsl_replay::temporal_wire(found, over.as_ref(), claim),
                        };
                        let wire = match serialized {
                            Ok(wire) => wire,
                            Err(error) => {
                                return Ok(EngineReport::Refused(counterexample_wire_refusal(
                                    error,
                                )))
                            }
                        };
                        match super::reference_output::with_system(
                            subject.system(),
                            exec.bounds(),
                            exec.builder(),
                            |scope| {
                                scope
                                    .retain_output(&wire, fsl_replay::ReferenceOutputKind::Temporal)
                            },
                        ) {
                            Ok(output) => output,
                            Err(cause) => {
                                return Ok(EngineReport::Refused(Refusal::ReferenceOutput(
                                    Box::new(cause),
                                )))
                            }
                        }
                    }
                    _ => None,
                };
                EngineReport::Zone(Box::new(record), over, output)
            }
            Err(refusal) => EngineReport::Refused(zone_refusal(refusal)?),
        })
    })()?;
    if let Some(certificate_limits) = certificate_limits.filter(|_| checked.get()) {
        super::accounting::update(&mut accounting, |record| {
            super::accounting::zone_checker(record, certificate_limits)
        });
    }
    Ok(report.with_accounting(accounting))
}

/// Why a derived item adapter built no item: the engine run is not the
/// derived request item's (FSpec FR-368).
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum DerivedItemMismatch {
    /// The request item is not a derived item of a kind the engine decides.
    #[error("request item {index:?} is no derived item this engine decides")]
    NotDerived {
        /// The request item's index.
        index: RequestIndex,
    },
    /// The engine run or its certificate check decides another item than
    /// the request item's kind, or is over another subject, a protocol
    /// subject's resolved models included (FSpec FR-425), than the request
    /// item's obligation.
    #[error("the run decides another item than request item {index:?}'s {kind:?}")]
    OtherItem {
        /// The request item's index.
        index: RequestIndex,
        /// The request item's kind.
        kind: ItemKind,
    },
    /// A bounded identity copy or subject reconstruction stopped.
    #[error("request item {index:?}'s bounded subject comparison stopped: {stop:?}")]
    Stopped {
        /// The request item's index.
        index: RequestIndex,
        /// The original bounded execution stop.
        stop: Box<fsl_foundation::stop_record::StopRecord>,
    },
    /// The timed subject, or its certificate check, bounds the live clocks
    /// by another value than the request item's `max_clocks`: the caller's
    /// setting, or EN-6's published default when it has none (FSpec FR-368
    /// "Negotiation", FR-415).
    #[error("request item {index:?} bounds the live clocks by {expected}, the run by {run}")]
    ClockBound {
        /// The request item's index.
        index: RequestIndex,
        /// The request item's `max_clocks`.
        expected: u64,
        /// The bound the run or its check holds.
        run: u64,
    },
    /// A derived item's run handed to [`model_item`], [`protocol_item`] or
    /// [`zone_item`], which settle it with no join to its request item: a
    /// derived item settles only through its derived adapter (FR-411).
    #[error(
        "request item {index:?}'s run is a derived item's; it settles only through its derived adapter"
    )]
    DerivedRun {
        /// The request item's index.
        index: RequestIndex,
    },
    /// A run or certificate check is over a package that holds no
    /// `model_root` anchor equal to the derived request item's claim, the
    /// node of its obligation identity (FSpec FR-368, ADR-013 O-09): the
    /// run answers another subject's item.
    #[error(
        "stale_dependency/content-mismatch: no model_root of the run's package anchors request item {index:?} at {occurrence_text}", occurrence_text = fsl_foundation::identity_text::occurrence_for_message(.occurrence))]
    OtherAnchor {
        /// The request item's index.
        index: RequestIndex,
        /// The request item's anchor occurrence.
        occurrence: OccurrenceKey,
    },
    /// A model subject's deadlock-freedom run or its certificate check is
    /// over a package whose terminal declaration differs from the one the
    /// request item was written under (FR-411 "Deadlock-freedom verdict
    /// join"); no verdict is settled.
    #[error("stale_dependency/content-mismatch: request item {index:?}'s {mismatch}")]
    TerminalDeclaration {
        /// The request item's index.
        index: RequestIndex,
        /// The first model alias whose declaration differs, and the two
        /// terminal node keys.
        mismatch: TerminalMismatch,
    },
}

/// What the FR-411 "Deadlock-freedom verdict join" reads of the package a
/// derived item's run or certificate check is over.
#[derive(Clone)]
enum JoinPackage<'p> {
    /// The source route: the package's `CheckedGraph` (FR-531).
    Source(&'p CheckedPackage),
    /// The package route (FR-940): the model selections the admitted package
    /// records, and the terminal node keys its declarations carry, by the
    /// selection identity of their model.
    Package(
        &'p [filament_checked::model::domain_package::DomainPackageRef],
        TerminalKeys,
    ),
}

impl JoinPackage<'_> {
    /// Whether the package holds a `model_root` node whose `generated`
    /// occurrence 0 is `claim`.
    fn anchors(&self, claim: &OccurrenceKey) -> bool {
        let generated =
            claim.origin().role().as_str() == "generated" && claim.origin().ordinal() == 0;
        generated
            && match self {
                Self::Source(package) => package
                    .checker_record()
                    .model_roots()
                    .any(|(_, root)| *claim.node() == root),
                Self::Package(selections, _) => selections
                    .iter()
                    .any(|selection| is_model_root(claim.node(), &selection.identity)),
            }
    }

    /// Each selected model's terminal node key.
    fn terminal_keys(&self) -> TerminalKeys {
        match self {
            Self::Source(package) => package.checked().terminal_keys(),
            Self::Package(_, keys) => keys.clone(),
        }
    }
}

/// Whether `node` is the `model_root` node of the model package `identity`
/// (FSpec FR-322: package `identity`, path `["model", "model_root"]`,
/// ordinal 0), compared in place without forming the key.
fn is_model_root(node: &filament_exact::NodeKey, identity: &str) -> bool {
    use filament_exact::PathSegmentView;
    let view = node.view();
    let mut path = view.path();
    view.package() == identity
        && view.ordinal() == 0
        && matches!(path.next(), Some(PathSegmentView::Text("model")))
        && matches!(path.next(), Some(PathSegmentView::Text("model_root")))
        && path.next().is_none()
}

/// The source package a derived item's run or check is over: a
/// package-route subject carries none to read `derived`'s anchor from.
fn source<'p>(
    package: Option<&'p CheckedPackage>,
    derived: &RequestItem,
) -> Result<&'p CheckedPackage, DerivedItemMismatch> {
    package.ok_or_else(|| DerivedItemMismatch::OtherAnchor {
        index: derived.index(),
        occurrence: derived.occurrence().clone(),
    })
}

/// The package a model subject's run or check reading `input` is over: the
/// source package on the source route, the admitted package's model
/// selections on the package route (FR-940).
fn joined<'p>(
    input: &fsl_eval::simulation::model::ModelCheckInput<'p>,
    derived: &RequestItem,
) -> Result<JoinPackage<'p>, DerivedItemMismatch> {
    match (input.source_package(), input.admitted_package()) {
        (Some(package), _) => Ok(JoinPackage::Source(package)),
        (None, Some(_)) => Ok(JoinPackage::Package(
            input.model_selections,
            input.terminal_keys(),
        )),
        (None, None) => Err(DerivedItemMismatch::OtherAnchor {
            index: derived.index(),
            occurrence: derived.occurrence().clone(),
        }),
    }
}

/// FSpec FR-368 "Claim and anchor": every package a run or a certificate
/// check of `derived` is over holds the `model_root` node `derived` is
/// anchored at, with its `generated` occurrence 0 (FR-411
/// "Deadlock-freedom verdict join": the node of the obligation identity).
fn join_anchor<'p>(
    derived: &RequestItem,
    packages: impl IntoIterator<Item = JoinPackage<'p>>,
) -> Result<(), DerivedItemMismatch> {
    let claim = derived.occurrence();
    for package in packages {
        if !package.anchors(claim) {
            return Err(DerivedItemMismatch::OtherAnchor {
                index: derived.index(),
                occurrence: claim.clone(),
            });
        }
    }
    Ok(())
}

/// FR-411 "Deadlock-freedom verdict join": the terminal node keys `derived`
/// was written under, compared with those of each package a run or a
/// certificate check of it is over.
fn join_terminals<'p>(
    derived: &RequestItem,
    packages: impl IntoIterator<Item = JoinPackage<'p>>,
) -> Result<TerminalKeys, DerivedItemMismatch> {
    let index = derived.index();
    let expected = derived
        .derived_terminals()
        .ok_or(DerivedItemMismatch::NotDerived { index })?;
    for package in packages {
        if let Some(mismatch) = expected.mismatch(&package.terminal_keys()) {
            return Err(DerivedItemMismatch::TerminalDeclaration { index, mismatch });
        }
    }
    Ok(expected.clone())
}

/// `replay`, refusing `stale_dependency`/`content-mismatch` when the
/// recompiled package it replayed over declares other terminal states than
/// `expected` (FR-411 "Deadlock-freedom verdict join"), so a refutation
/// found under one declaration never settles the item under another.
#[implements("FR-411-AC-8")]
pub(super) fn joined_replay<'a>(
    replay: Option<Result<fsl_replay::TraceReplayData<'a>, ReplayRefusal>>,
    expected: TerminalKeys,
) -> Option<Result<fsl_replay::TraceReplayData<'a>, ReplayRefusal>> {
    replay.map(|replay| replay.map(|mut data| {
        data.terminals = Some(expected);
        data
    }))
}

/// The run's limits under a derived item's caller settings (FSpec FR-368
/// "Negotiation of a derived or refinement item"): each limit the caller set
/// replaces `default`'s, the routed provider's published value, and every
/// other limit keeps it.
fn derived_limit(limits: &DerivedLimits, limit: DerivedLimit, default: u64) -> u64 {
    limits.get(limit).unwrap_or(default)
}

/// EN-1's explored-graph limits under a derived item's caller settings:
/// `max_states` and `max_transitions`, each over EN-1's default when unset.
fn derived_graph_limits(limits: &DerivedLimits) -> fsl_eval::simulation::ExplorationLimits {
    let defaults = ModelCheckLimits::default().limits;
    let widen = |value: usize| u64::try_from(value).unwrap_or(u64::MAX);
    let narrow = |value: u64| usize::try_from(value).unwrap_or(usize::MAX);
    let limit = |limit, default| narrow(derived_limit(limits, limit, widen(default)));
    fsl_eval::simulation::ExplorationLimits {
        max_states: limit(DerivedLimit::MaxStates, defaults.max_states),
        max_transitions: limit(DerivedLimit::MaxTransitions, defaults.max_transitions),
    }
}

/// The EN-1 item that runs the derived `deadlock-freedom` request item
/// `derived` (FR-124): [`model_item`] at the request item's index, with the
/// request item's caller-set `max_states` and `max_transitions` over EN-1's
/// defaults, and no `max_depth`, since a derived item is an exhaustive
/// search (FSpec FR-368-AC-20).
///
/// `obligation` is `derived`'s obligation identity, as the written request
/// gives it: the run and its certificate check must be over its subject.
///
/// # Errors
///
/// [`DerivedItemMismatch`] when `derived` is no `deadlock-freedom` item, or
/// `item` runs another item or is over another subject than `obligation`'s,
/// or its run or certificate check is over a package with another terminal
/// declaration than `derived` was written under (FR-411). A replay over
/// such a package refuses `stale_dependency`/`content-mismatch`, so the
/// item settles `inconclusive`, never `refuted`.
/// A run or check over a package that does not hold `derived`'s anchor
/// refuses [`DerivedItemMismatch::OtherAnchor`].
#[implements("FSpec-FR-368-AC-17", "FR-1051-AC-4")]
pub fn derived_model_item<'a>(
    derived: &RequestItem,
    obligation: &ItemObligation<SubjectIdentity>,
    mut item: ModelItem<'a>,
    exec: &EvalContext<'_>,
) -> Result<AnalyzeItem<'a>, DerivedItemMismatch> {
    let index = derived.index();
    let (Some(ItemKind::DeadlockFreedom), Some(limits)) =
        (derived.item_kind(), derived.derived_limits())
    else {
        return Err(DerivedItemMismatch::NotDerived { index });
    };
    // A subject other than the one the request was written over.
    let over = |subject: &fsl_eval::model_subject::ModelSubject<'_>| {
        SubjectIdentity::of(subject, exec.bounds(), exec.builder())
            .map(|identity| identity == obligation.subject)
            .map_err(|stop| match exec.portable_stop(stop, None) {
                Ok(stop) => DerivedItemMismatch::Stopped { index, stop },
                Err(_) => DerivedItemMismatch::OtherItem {
                    index,
                    kind: ItemKind::DeadlockFreedom,
                },
            })
    };
    let checked = match item.certificate.as_ref() {
        Some(certificate) => match crate::model_check::smt::certificate_model_subject(
            &certificate.subject,
            exec,
        ) {
            Ok(checked) => Some(checked),
            Err(fsl_eval::automaton::PolicyStateError::Stopped(stop)) => {
                return Err(DerivedItemMismatch::Stopped {
                    index,
                    stop: Box::new(stop),
                })
            }
            Err(_) => {
                return Err(DerivedItemMismatch::OtherItem {
                    index,
                    kind: ItemKind::DeadlockFreedom,
                })
            }
        },
        None if !item.evidence_mode.is_checked() => None,
        None => {
            return Err(DerivedItemMismatch::OtherItem {
                index,
                kind: ItemKind::DeadlockFreedom,
            })
        }
    };
    if !matches!(item.request.item, ModelCheckItem::DeadlockFreedom)
        || item.certificate.as_ref().is_some_and(|certificate| {
            !matches!(certificate.item, fsl_replay::CheckItem::DeadlockFreedom)
        })
        || obligation.kind != ObligationKind::DeadlockFreedom
        || !over(&item.request.subject)?
    {
        return Err(DerivedItemMismatch::OtherItem {
            index,
            kind: ItemKind::DeadlockFreedom,
        });
    }
    if let Some(checked) = checked.as_ref() {
        if !over(checked)? {
            return Err(DerivedItemMismatch::OtherItem {
                index,
                kind: ItemKind::DeadlockFreedom,
            });
        }
    }
    let mut packages = vec![joined(&item.request.subject.simulation.input, derived)?];
    if let Some(checked) = &checked {
        packages.push(joined(&checked.simulation.input, derived)?);
    }
    join_anchor(derived, packages.iter().cloned())?;
    let expected = join_terminals(derived, packages)?;
    item.replay = joined_replay(item.replay, expected);
    item.request.limits.limits = derived_graph_limits(limits);
    item.request.max_depth = None;
    let family = kind_family(ItemKind::DeadlockFreedom);
    Ok(run_model_item(index, family, item))
}

/// The EN-1 item that runs the derived `deadlock-freedom` (FSpec FR-429) or
/// `race-freedom` (FSpec FR-438) request item `derived` over a protocol
/// subject: [`protocol_item`] at the request item's index, with no
/// `max_depth`, since a derived item is an exhaustive search, and the
/// request item's caller-set limits over EN-1's defaults (FSpec FR-368
/// "Negotiation of a derived or refinement item"): `max_states` and
/// `max_transitions`, and `max_store_buffer`, `max_messages` and
/// `max_live_instances` for both the run and its certificate check, an
/// unset one keeping EN-1's default.
///
/// `obligation` is `derived`'s obligation identity, as the written request
/// gives it: its resolved models are part of the protocol subject (FSpec
/// FR-425), so the run and its certificate check must be over exactly
/// those models.
///
/// # Errors
///
/// [`DerivedItemMismatch`] when `derived` is no `deadlock-freedom` or
/// `race-freedom` item, or `item`'s run or its certificate check decides
/// another item or is over other resolved models than `obligation`'s.
#[implements("FSpec-FR-368-AC-17", "FR-1051-AC-4")]
pub fn derived_protocol_item<'a, S>(
    derived: &RequestItem,
    obligation: &ItemObligation<S>,
    mut item: ProtocolItem<'a>,
) -> Result<AnalyzeItem<'a>, DerivedItemMismatch> {
    let index = derived.index();
    let (Some(kind), Some(limits)) = (derived.item_kind(), derived.derived_limits()) else {
        return Err(DerivedItemMismatch::NotDerived { index });
    };
    let decides: fn(&ModelCheckItem<'_>) -> bool = match kind {
        ItemKind::DeadlockFreedom => |run| matches!(run, ModelCheckItem::DeadlockFreedom),
        ItemKind::RaceFreedom => |run| matches!(run, ModelCheckItem::RaceFreedom),
        ItemKind::LoopInvariant => |run| matches!(run, ModelCheckItem::LoopInvariant { .. }),
        ItemKind::LoopTermination => |run| matches!(run, ModelCheckItem::LoopTermination { .. }),
        ItemKind::Formula | ItemKind::TimeLockFreedom | ItemKind::Refinement => {
            return Err(DerivedItemMismatch::NotDerived { index });
        }
    };
    let models = match (&obligation.kind, kind) {
        (ObligationKind::ProtocolDeadlockFreedom { models, .. }, ItemKind::DeadlockFreedom)
        | (ObligationKind::RaceFreedom { models, .. }, ItemKind::RaceFreedom) => models,
        (ObligationKind::ProtocolLoopInvariant { models, repeat, .. }, ItemKind::LoopInvariant) => {
            if !matches!(item.request.item, ModelCheckItem::LoopInvariant { repeat: found } if found == *repeat) {
                return Err(DerivedItemMismatch::OtherItem { index, kind });
            }
            models
        }
        (
            ObligationKind::ProtocolLoopTermination { models, repeat, .. },
            ItemKind::LoopTermination,
        ) => {
            if !matches!(item.request.item, ModelCheckItem::LoopTermination { repeat: found } if found == *repeat) {
                return Err(DerivedItemMismatch::OtherItem { index, kind });
            }
            models
        }
        _ => return Err(DerivedItemMismatch::OtherItem { index, kind }),
    };
    let over = |memory: &fsl_eval::simulation::protocol::ResolvedMemory| {
        memory.parallels().len() == models.len()
            && memory
                .parallels()
                .iter()
                .zip(models)
                .all(|(resolved, (parallel, model))| {
                    resolved.parallel == *parallel && resolved.model == *model
                })
    };
    let certificate_decides = item.certificate.as_ref().is_some_and(|certificate| matches!(
        (&certificate.item, kind),
        (
            fsl_replay::CheckItemData::DeadlockFreedom,
            ItemKind::DeadlockFreedom
        ) | (
            fsl_replay::CheckItemData::RaceFreedom,
            ItemKind::RaceFreedom
        ) | (
            fsl_replay::CheckItemData::LoopInvariant { .. },
            ItemKind::LoopInvariant
        ) | (
            fsl_replay::CheckItemData::LoopTermination { .. },
            ItemKind::LoopTermination
        )
    ));
    let certificate_over = item
        .certificate
        .as_ref()
        .is_some_and(|certificate| over(&certificate.subject.memory));
    if !decides(&item.request.item)
        || (item.evidence_mode.is_checked() && !certificate_decides)
        || !over(&item.request.subject.memory)
        || (item.certificate.is_some() && !certificate_over)
    {
        return Err(DerivedItemMismatch::OtherItem { index, kind });
    }
    item.request.limits.limits = derived_graph_limits(limits);
    item.request.max_depth = None;
    let max_store_buffer = limits.get(DerivedLimit::MaxStoreBuffer);
    let max_messages = limits.get(DerivedLimit::MaxMessages);
    let max_live_instances = limits.get(DerivedLimit::MaxLiveInstances);
    item.request.max_store_buffer = max_store_buffer;
    item.request.max_messages = max_messages;
    item.request.max_live_instances = max_live_instances;
    if let Some(certificate) = &mut item.certificate {
        certificate.max_store_buffer = max_store_buffer;
        certificate.max_messages = max_messages;
        certificate.max_live_instances = max_live_instances;
    }
    let family = claim_family(
        source(
            item.request.subject.model.simulation.source_package(),
            derived,
        )?,
        kind,
        derived.occurrence(),
    );
    Ok(run_protocol_item(index, family, item))
}

/// The EN-6 item that runs the derived `deadlock-freedom` or
/// `time-lock-freedom` request item `derived` over a timed subject
/// (FR-232, FR-243): [`zone_item`] at the request item's index, its run's
/// obligation the item's kind, with the request item's caller-set
/// `max_states` and `max_transitions` bounding the symbolic states and
/// edges over EN-6's defaults.
///
/// # Errors
///
/// [`DerivedItemMismatch`] when `derived` is no such item, `item` runs
/// another item, or `item`'s timed subject or certificate check bounds the
/// live clocks by another value than the item's `max_clocks`, or, for a
/// `deadlock-freedom` item, its run or its certificate check is over a
/// package with another terminal declaration than `derived` was written
/// under (FR-411);
/// its replay then refuses as [`derived_model_item`]'s does. A run or check
/// over a package that does not hold `derived`'s anchor refuses
/// [`DerivedItemMismatch::OtherAnchor`].
#[implements("FSpec-FR-368-AC-17", "FR-1051-AC-4")]
pub fn derived_zone_item<'a>(
    derived: &RequestItem,
    mut item: TimedItem<'a, Value>,
) -> Result<AnalyzeItem<'a>, DerivedItemMismatch> {
    let index = derived.index();
    let (Some(kind), Some(limits)) = (derived.item_kind(), derived.derived_limits()) else {
        return Err(DerivedItemMismatch::NotDerived { index });
    };
    let runs = match kind {
        ItemKind::DeadlockFreedom => {
            matches!(item.request.item, ZoneCheckItem::DeadlockFreedom)
                && item.request.obligation.kind == ObligationKind::DeadlockFreedom
        }
        ItemKind::TimeLockFreedom => {
            matches!(item.request.item, ZoneCheckItem::TimeLockFreedom)
                && item.request.obligation.kind == ObligationKind::TimeLockFreedom
        }
        ItemKind::Formula
        | ItemKind::RaceFreedom
        | ItemKind::Refinement
        | ItemKind::LoopInvariant
        | ItemKind::LoopTermination => return Err(DerivedItemMismatch::NotDerived { index }),
    };
    if !runs {
        return Err(DerivedItemMismatch::OtherItem { index, kind });
    }
    // The run's own package as well as the check's: a symmetry-reduced
    // deadlock-freedom run settles `Proved{Reduced, Uncertified}` with no
    // certificate check (FR-160), so the run alone can decide the verdict.
    let mut packages = vec![JoinPackage::Source(source(
        item.request.subject.system().source_package(),
        derived,
    )?)];
    if let Some(evidence) = &item.evidence {
        packages.push(JoinPackage::Source(source(
            match evidence.certificate.subject.package {
                fsl_replay::SubjectPackage::Source { package, .. } => Some(package),
                fsl_replay::SubjectPackage::Package(_) => None,
            },
            derived,
        )?));
    }
    join_anchor(derived, packages.iter().cloned())?;
    if kind == ItemKind::DeadlockFreedom {
        let expected = join_terminals(derived, packages)?;
        if let Some(evidence) = &mut item.evidence {
            if let Ok(replay) = &mut evidence.replay {
                replay.terminals = Some(expected);
            }
        }
    }
    // The clock bound is fixed when the timed subject is built, so the
    // adapter checks it rather than setting it.
    let expected = derived_limit(limits, DerivedLimit::MaxClocks, DEFAULT_MAX_CLOCKS.get());
    for run in std::iter::once(item.request.subject.max_clocks().get()).chain(
        item.evidence.iter().map(|evidence| evidence.certificate.max_clocks.get()),
    ) {
        if run != expected {
            return Err(DerivedItemMismatch::ClockBound {
                index,
                expected,
                run,
            });
        }
    }
    let defaults = ZoneCheckLimits::default();
    item.request.limits.max_symbolic_states = derived_limit(
        limits,
        DerivedLimit::MaxStates,
        defaults.max_symbolic_states,
    );
    item.request.limits.max_symbolic_transitions = derived_limit(
        limits,
        DerivedLimit::MaxTransitions,
        defaults.max_symbolic_transitions,
    );
    let family = claim_family(
        source(item.request.subject.system().source_package(), derived)?,
        kind,
        derived.occurrence(),
    );
    Ok(run_zone_item(index, family, item))
}

/// An EN-6 timed refinement item (FSpec FR-430, FR-144): the safety half's
/// run, the checker's request that recompiles both subjects for FR-245's
/// check of the refinement form, and the replay of its counterexample
/// (FR-145 over FR-241's delays), which in production is
/// `replay_timed_refinement_trace` over the same subjects.
pub struct TimedRefinementItem<'a, S> {
    /// The EN-6 run.
    pub request: TimedRefinementRequest<'a, S>,
    /// Plain proof acquisition data beside the native refinement selection.
    pub certificate: fsl_replay::settle::zone_check::TimedRefinementProofData,
    /// The checker's budgets.
    pub certificate_limits: CertificateCheckLimits,
    /// The one native refinement selection and original replay resources.
    pub replay: fsl_replay::RefinementReplayRequest<'a, 'a>,
    /// The value limits the item's execution context is built under.
    pub value: filament_exact::ValueLimits,
}

/// The `temporal-satisfaction` refinement item over a `time dense`
/// concrete subject, run on EN-6 and settled by `settle_timed_refinement`.
/// A safety half that holds settles `proved` only when FR-245's
/// `check_zone_certificate` accepts its certificate (FR-144,
/// FR-430-AC-8); the item is then its liveness half's, when `F_A` is
/// non-empty.
#[implements("FR-940-AC-61")]
#[implements("FR-621-AC-37")]
#[implements("FR-430-AC-8")]
pub fn timed_refinement_item<'a>(
    index: RequestIndex,
    item: TimedRefinementItem<'a, Value>,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::TemporalSatisfaction,
        Some(DeclarationFamily::RelationClaim),
        Mode::Bounded,
        en6::BACKEND_ID,
        move |cancel, _engine, claim, _diagnostic, owner| {
            let TimedRefinementItem {
                request,
                certificate,
                certificate_limits,
                mut replay,
                value,
            } = item;
            // Replay checks the typed witness, not its reference encoding.
            // Keep the invocation runtime but use the internal identity
            // allowance; the original caller policy is applied below when
            // the reproduced counterexample is converted for output.
            if let Some((budget, _)) = replay.subject.concrete.reference_budget.take() {
                replay.subject.concrete.reference_budget = Some((
                    budget,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                ));
            }
            let root = super::RouteRoot::new(value, cancel);
            let mut exec = root.exec();
            let obligation = request.obligation.clone();
            let mut accounting = fsl_replay::outcome::accounting::ItemAccounting::new(
                index,
                fsl_replay::outcome::accounting::AccountingSettlement::Result,
            );
            super::accounting::update(&mut accounting, |record| {
                crate::analyze::settlement::accounting::zone_limits(record, request.limits)
            });
            let checked = std::cell::Cell::new(false);
            let report = (|| -> Result<EngineReport, AnalyzeRefusal> {
                let mut run = match check_timed_refinement_retaining_systems(request, &mut exec) {
                    Ok(run) => run,
                    Err(refusal) => {
                        return Ok(EngineReport::Refused(timed_refinement_refusal(refusal)?))
                    }
                };
                if matches!(&run.outcome.safety, TimedSafetyOutcome::Holds { .. }) {
                    match run.outcome.liveness.take() {
                        Some(TimedLivenessHalf::Refused(refusal)) => {
                            return Ok(EngineReport::Refused(zone_refusal(refusal)?));
                        }
                        original => run.outcome.liveness = original,
                    }
                }
                let record = settle_timed_refinement(
                    &run.outcome,
                    fsl_replay::settle::zone_check::TimedRefinementSettlementRequest {
                        replay: &replay,
                        proof: certificate,
                        obligation,
                        limits: certificate_limits,
                        clocks: fsl_replay::SettlementClockSelection::RetainedNative,
                    },
                    owner,
                    &mut exec,
                );
                let record = match record {
                    Ok(record) => record,
                    Err(refusal) => {
                        return Ok(EngineReport::Refused(zone_settle_refusal(refusal)?))
                    }
                };
                checked.set(record.certificate_checked());
                let output = match record.counterexample() {
                    Some(found) => match super::reference_output::refinement_for_systems(
                        &run.concrete,
                        &run.abstract_system,
                        found,
                        None,
                        claim,
                        &exec,
                    ) {
                        Ok(output) => output,
                        Err(refusal) => return Ok(EngineReport::Refused(*refusal)),
                    },
                    None => None,
                };
                Ok(EngineReport::Zone(Box::new(record), None, output))
            })()?;
            if checked.get() {
                super::accounting::update(&mut accounting, |record| {
                    super::accounting::zone_checker(record, certificate_limits)
                });
            }
            Ok(report.with_accounting(accounting))
        },
    )
}

/// The FR-281 "Engine refusals" row of an EN-6 refusal.
#[implements("FR-281-AC-11")]
pub(super) fn zone_refusal(refusal: ZoneCheckRefusal) -> Result<Refusal, AnalyzeRefusal> {
    Ok(match refusal {
        ZoneCheckRefusal::SourceKey { original, code } => {
            return Err(AnalyzeRefusal::ZoneSourceKey { original, code })
        }
        ZoneCheckRefusal::NativeConstruction(stop) => match stop {
            fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                Refusal::Incomplete(crate::analyze::stop_cause(&record))
            }
            fsl_eval::simulation::ExpansionFailure::Allocation { requested_bytes } => {
                Refusal::Allocation {
                    requested: requested_bytes,
                    location: None,
                }
            }
            fsl_eval::simulation::ExpansionFailure::Fault(code) => Refusal::Failed(code),
        },
        // A cancel keeps its own catalog code; it is not an engine defect.
        ZoneCheckRefusal::Stopped(crate::zone_check::ZoneStop::Cancelled) => Refusal::Failed(
            fsl_eval::simulation::ExpansionFailure::from(Stop::Cancelled {
                cause: filament_exact::CancelCause::Requested,
            })
            .catalog_code(),
        ),
        ZoneCheckRefusal::RequiresBound(_) => Refusal::RequiresBound,
        ZoneCheckRefusal::Symmetry(_) => symmetry(),
        // The forms EN-6 does not decide yet.
        ZoneCheckRefusal::UnsupportedForm
        | ZoneCheckRefusal::CarriedClocks
        | ZoneCheckRefusal::HiddenCandidateClockBlocks
        | ZoneCheckRefusal::TimedAbstractLivenessTickSource => Refusal::Unsupported(NOT_YET),
        // A request defect: an obligation that is not the item's.
        ZoneCheckRefusal::ObligationMismatch => Refusal::Failed(INVALID_VALUE),
        // Engine defects, and refusals whose types name no catalog code:
        // `failed` with the broken-invariant diagnostic.
        ZoneCheckRefusal::Extent(_)
        | ZoneCheckRefusal::Atom(_)
        | ZoneCheckRefusal::Automaton(_)
        | ZoneCheckRefusal::Stopped(_)
        | ZoneCheckRefusal::Fault(_) => Refusal::Failed(BROKEN),
    })
}

/// The FR-281 "Engine refusals" row of an EN-6 timed refinement refusal.
fn timed_refinement_refusal(refusal: TimedRefinementRefusal) -> Result<Refusal, AnalyzeRefusal> {
    Ok(match refusal {
        TimedRefinementRefusal::Zone(zone) => return zone_refusal(zone),
        TimedRefinementRefusal::Subject(SubjectRefusal::Admission(failure)) => admission(&failure),
        // The subjects EN-6 does not refine yet.
        TimedRefinementRefusal::Subject(
            SubjectRefusal::ProtocolSubject | SubjectRefusal::ProtocolAbstractSide,
        ) => Refusal::Unsupported(NOT_YET),
        // A request defect: a refinement with no model, a universe the
        // request does not give, or a concrete subject that is not timed.
        TimedRefinementRefusal::Subject(SubjectRefusal::NoModels | SubjectRefusal::NoUniverse)
        | TimedRefinementRefusal::Timed(_) => Refusal::Failed(INVALID_VALUE),
        // EN-6 opens its subjects from snapshots, which stop on no budget.
        TimedRefinementRefusal::Subject(
            SubjectRefusal::Stopped(_)
            | SubjectRefusal::InitialStateLimit(_)
            | SubjectRefusal::InitialEncoding
            | SubjectRefusal::InitialConstruction(_),
        ) => Refusal::Failed(BROKEN),
    })
}

/// The refusal of two records of one universe key with different types,
/// naming the key and both types (FR-125-AC-13, AC-23).
#[implements("FR-125-AC-13", "FR-125-AC-23")]
pub(crate) fn conflicting_identity(
    conflict: &fsl_eval::simulation::ConflictingIdentity,
) -> Refusal {
    admission(&conflict.admission_failure())
}

/// What a claim with no admitted instance does with its item (FR-125
/// "Instancing"): settle `inconclusive` with a cause, or refuse. The one
/// mapping of [`fsl_eval::simulation::model::NoClaimInstances`] to an item
/// outcome, in FR-125's order, for the routes that settle through this module;
/// the model-check, statistical, SMT and product-checker routes keep their own
/// matches over their own refusal types.
#[expect(
    clippy::large_enum_variant,
    reason = "FR-169-AC-8 and FR-331-AC-87 require the original state-graph instance to return without allocation on denial; the shared graph refusal remains inline."
)]
pub(crate) enum InstanceStop {
    /// The item settles `inconclusive` with this cause.
    Inconclusive(fsl_replay::InconclusiveCause),
    /// The item is refused.
    Refused(Refusal),
}

/// The outcome of a claim with no admitted instance.
#[implements("FR-125-AC-13", "FR-125-AC-23")]
pub(crate) fn instance_stop(
    failure: fsl_eval::simulation::model::NoClaimInstances,
) -> InstanceStop {
    use fsl_eval::simulation::model::NoClaimInstances;
    use fsl_eval::simulation::NotSimulated;
    match failure {
        NoClaimInstances::NoInitialState => {
            InstanceStop::Inconclusive(fsl_replay::InconclusiveCause::NoInitialState)
        }
        NoClaimInstances::NoInstance => {
            InstanceStop::Inconclusive(fsl_replay::InconclusiveCause::NoInstance)
        }
        NoClaimInstances::NotSimulated(
            NotSimulated::RequiresBound(_) | NotSimulated::UnboundCapacity(_),
        ) => InstanceStop::Refused(Refusal::RequiresBound),
        NoClaimInstances::NotSimulated(NotSimulated::ConflictingIdentity(conflict)) => {
            InstanceStop::Refused(conflicting_identity(&conflict))
        }
        NoClaimInstances::NotSimulated(NotSimulated::Stopped(stop)) => {
            InstanceStop::Refused(kernel_stop_refusal(stop))
        }
        NoClaimInstances::NotSimulated(_) => InstanceStop::Refused(Refusal::Failed(BROKEN)),
    }
}

pub(crate) fn admission(failure: &AdmissionFailure) -> Refusal {
    let declined = |cause, record: &fsl_semantics::model::observation::AdmissionRecord| {
        let decline = DeclineCode::Fsl(
            fsl_foundation::diagnostic::Code::from_code(record.catalog.code())
                .unwrap_or(fsl_foundation::diagnostic::Code::RuntimeInvariant),
        );
        if record.fields.is_empty() {
            Refusal::Declined(cause, decline, record.catalog)
        } else {
            let detail = record
                .fields
                .iter()
                .map(|(name, value)| ((*name).to_owned(), serde_json::json!(value)))
                .collect();
            Refusal::declined_with_detail(cause, decline, record.catalog, detail)
        }
    };
    match failure {
        AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record)
            if record.catalog == fsl_foundation::diagnostic::ALLOCATION_FAILED =>
        {
            super::document::effect_decision::allocation_refusal(record)
        }
        AdmissionFailure::Refused(record) => declined(ProofRefusalCause::InvalidInput, record),
        AdmissionFailure::Incomplete(record) => {
            declined(ProofRefusalCause::IncompleteInput, record)
        }
        AdmissionFailure::Stopped(stop) => kernel_stop_refusal(stop.clone()),
        AdmissionFailure::Recorded(record) => kernel_stop_refusal(record),
        AdmissionFailure::Fault(fault) => Refusal::Failed(fault.catalog_code()),
    }
}

/// Preserve the native snapshot refusal as an item-level diagnostic while
/// retaining the existing terminal refusal and its FR-272 detail.
#[implements("FSpec-FR-520-AC-15", "FSpec-FR-739-AC-3")]
#[cfg(test)]
pub(crate) fn selected_snapshot_admission(
    failure: &AdmissionFailure,
    document: &fsl_semantics::model::observation::DocumentRef,
    path: Option<&str>,
) -> Refusal {
    let fsl_semantics::model::observation::AdmissionFailure::Refused(record) = failure else {
        return admission(failure);
    };
    if record.fields.get("document") != Some(&document.identity) {
        return admission(failure);
    }
    let detail = record
        .fields
        .iter()
        .map(|(name, value)| ((*name).to_owned(), serde_json::json!(value)))
        .collect();
    let decline = DeclineCode::Fsl(
        fsl_foundation::diagnostic::Code::from_code(record.catalog.code())
            .unwrap_or(fsl_foundation::diagnostic::Code::RuntimeInvariant),
    );
    Refusal::DeclinedWithAdmissionDiagnostic(
        ProofRefusalCause::InvalidInput,
        decline,
        record.catalog,
        Box::new(detail),
        Box::new(fsl_replay::OutcomeDiagnostic::from_snapshot_admission(
            record,
            document,
            path,
            failure.to_string(),
        )),
    )
}

/// Preserve a package parameter's projection refusal and admitted locus.
pub(super) fn package_parameter_type_refusal(
    package: &str,
    node: &fsl_package::CheckedNodeId,
    failure: &fsl_package::BareSelectionFailure,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Refusal {
    package_projection_refusal(
        package,
        "parameter-type",
        serde_json::json!(node),
        failure,
        bounds,
        storage,
    )
}

/// Preserve a selected package form's existing typed projection refusal.
pub(super) fn package_projection_refusal(
    package: &str,
    fact: &str,
    node: serde_json::Value,
    failure: &fsl_package::BareSelectionFailure,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Refusal {
    let mut detail = serde_json::Map::new();
    detail.insert("fact".to_owned(), serde_json::json!(fact));
    detail.insert("node".to_owned(), node);
    match failure.clone().into_view(package) {
        Ok(view) => {
            let (code, cause) = view.catalog();
            detail.insert("package".to_owned(), serde_json::json!(view.package()));
            detail.insert("reason".to_owned(), serde_json::json!(view.reason().name()));
            let locus = match view.locus().key() {
                Some(key) => {
                    match fsl_foundation::node_wire::node_key_to_json(key, bounds, storage) {
                        Ok(value) => value,
                        Err(stop) => return kernel_stop_refusal(stop),
                    }
                }
                None => serde_json::json!({"type": "package"}),
            };
            detail.insert("locus".to_owned(), locus);
            Refusal::unsupported_with_detail(CatalogCode::new(code, cause), detail)
        }
        Err(failure) => {
            detail.insert(
                "selection".to_owned(),
                serde_json::json!(format!("{failure:?}")),
            );
            Refusal::failed_with_detail(BROKEN, detail)
        }
    }
}

fn symmetry() -> Refusal {
    Refusal::Declined(
        ProofRefusalCause::InvalidInput,
        DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
        INVALID_VALUE,
    )
}

/// The FR-281 "Engine refusals" row of an EN-1 refusal: `unsupported` only
/// for a refusal whose own FR-272 code is `unsupported_construct` or
/// `unsupported_projection`, `failed` for every other one.
#[implements("FR-259-AC-6", "FR-259-AC-7")]
#[implements("FR-286-AC-43")]
pub(crate) fn model_refusal(refusal: ModelCheckRefusal, exec: &EvalContext<'_>) -> Refusal {
    match refusal {
        ModelCheckRefusal::AtomRefused(outcome @ ClauseOutcome::Allocation { .. }) => {
            native_evaluation(outcome)
        }
        original => model_refusal_borrowed(original, exec.bounds(), exec.builder()),
    }
}

#[implements("FR-259-AC-6", "FR-259-AC-7")]
#[implements("FSpec-FR-785-AC-2")]
#[implements("FR-214-AC-6")]
fn model_refusal_borrowed(
    refusal: ModelCheckRefusal,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Refusal {
    use filament_semantic_value::model_transition::TransitionCause;
    use filament_semantic_value::semantic_node::IdentityRefusal;
    use fsl_eval::simulation::model::ModelKeyError;
    use fsl_replay::IncompleteCause;
    use fsl_semantics::model::object_environment::ReferenceOriginProjectionError as OriginError;

    let identity_limit = |bound, required| {
        Refusal::Identity(fsl_foundation::diagnostic::EncodingRefusal::Limit(
            fsl_foundation::diagnostic::LimitExceeded::new(
                fsl_foundation::Setting::IdentityInputBytes,
                bound,
                u128::from(required),
            ),
        ))
    };
    let allocation = |requested| Refusal::Allocation {
        requested,
        location: None,
    };
    match refusal {
        ModelCheckRefusal::GraphStopRetention { original, failure } => {
            Refusal::GraphStopRetention { original, failure }
        }
        ModelCheckRefusal::RefinementSubject(ref refusal) => refinement_owner_refusal(refusal),
        ModelCheckRefusal::Protocol(ProtocolRefusal::Stopped(record)) => {
            Refusal::Incomplete(crate::analyze::stop_cause(&record))
        }
        ModelCheckRefusal::StateUnobservable(
            fsl_eval::simulation::ExpansionFailure::Allocation { requested_bytes },
        ) => Refusal::Allocation {
            requested: requested_bytes,
            location: None,
        },
        ModelCheckRefusal::StateUnobservable(fsl_eval::simulation::ExpansionFailure::Stopped(
            record,
        )) => Refusal::Incomplete(crate::analyze::stop_cause(&record)),
        ModelCheckRefusal::StateUnobservable(fsl_eval::simulation::ExpansionFailure::Fault(
            code,
        )) => Refusal::Failed(code),
        ModelCheckRefusal::KeyConstruction(ModelKeyError::Encoding(ref error))
        | ModelCheckRefusal::Encoding(ref error)
        | ModelCheckRefusal::Key(fsl_eval::automaton::KeyRefusal::Canonical(ref error))
        | ModelCheckRefusal::Item(ItemRefusal::Translation(
            fsl_eval::automaton::TranslationRefusal::Key(
                fsl_eval::automaton::KeyRefusal::Canonical(ref error),
            ),
        )) => Refusal::Identity(error.clone()),
        ModelCheckRefusal::KeyConstruction(ModelKeyError::Stopped(ref stop)) => {
            kernel_stop_refusal(stop.clone())
        }
        ModelCheckRefusal::KeyConstruction(ModelKeyError::KernelFailure(failure)) => {
            native_construction(fsl_eval::simulation::ExpansionFailure::from_stop(failure.0))
        }
        ModelCheckRefusal::KeyConstruction(ModelKeyError::SizeOverflow) => {
            Refusal::Incomplete(fsl_replay::IncompleteCause::ResourceExhausted)
        }
        ModelCheckRefusal::KeyConstruction(ModelKeyError::Unsupported(_)) => {
            Refusal::Failed(INVALID_VALUE)
        }
        ModelCheckRefusal::KeyConstruction(ModelKeyError::Fault(ref fault)) => {
            Refusal::Failed(fault.catalog_code())
        }
        ModelCheckRefusal::KeyConstruction(ModelKeyError::Origins(ref error)) => match error {
            OriginError::Stopped(stop) => kernel_stop_refusal(stop.clone()),
            OriginError::SizeOverflow => Refusal::Incomplete(IncompleteCause::ResourceExhausted),
            OriginError::Allocation { requested } => allocation(*requested),
            OriginError::Unavailable { .. } => {
                Refusal::Incomplete(IncompleteCause::UnresolvedDynamics)
            }
            OriginError::InvalidPrefix { .. } => Refusal::Failed(BROKEN),
        },
        ModelCheckRefusal::KeyConstruction(ModelKeyError::Transition(ref error)) => match error
            .cause()
        {
            TransitionCause::NotCanonicalJson => Refusal::Failed(CatalogCode::new(
                "invalid_model_transition",
                "noncanonical-text",
            )),
            TransitionCause::NullReceiver => Refusal::Failed(CatalogCode::new(
                "invalid_model_transition",
                "null-receiver",
            )),
            TransitionCause::InputBytes { bound, required } => identity_limit(*bound, *required),
            TransitionCause::Allocation { requested } => allocation(*requested),
        },
        ModelCheckRefusal::KeyConstruction(ModelKeyError::TransitionIdentity(ref error)) => {
            match error {
                IdentityRefusal::NonCanonical => Refusal::Failed(CatalogCode::new(
                    "invalid_model_transition",
                    "noncanonical-identity",
                )),
                IdentityRefusal::InputBytes { bound, required } => {
                    identity_limit(*bound, *required)
                }
                IdentityRefusal::Allocation { requested } => allocation(*requested),
            }
        }
        ModelCheckRefusal::Admission(ref failure) => {
            if let AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record) =
                failure.as_ref()
            {
                if record.catalog == fsl_foundation::diagnostic::ALLOCATION_FAILED {
                    return super::document::effect_decision::allocation_refusal(record);
                }
            }
            admission(failure)
        }
        ModelCheckRefusal::RequiresBound(_) => Refusal::RequiresBound,
        ModelCheckRefusal::UnboundCapacity(capacities) => {
            Refusal::UnboundProtocolCapacities(capacities)
        }
        ModelCheckRefusal::Symmetry(_) => symmetry(),
        ModelCheckRefusal::UnknownConstraint { .. } => Refusal::Failed(INVALID_VALUE),
        ModelCheckRefusal::StepReadUnavailable { read } => {
            named_decline(INVALID_VALUE, "step_read", read)
        }
        ModelCheckRefusal::Fault(ref fault) => Refusal::Failed(fault.catalog_code()),
        ModelCheckRefusal::FamilyIncomplete(cause) => {
            Refusal::Incomplete(fsl_replay::IncompleteCause::FamilySemanticIncomplete(cause))
        }
        ModelCheckRefusal::SpillStorage(ref error) => {
            Refusal::SpillStorage(fsl_replay::SpillStorageFailure {
                store: error.store,
                operation: error.operation,
                category: error.category,
                segment: error.segment,
            })
        }
        // A refused `holds` evaluation settles as FR-203 and FR-192 settle
        // the same outcome: `failed` with the refusal's own code and cause,
        // and a broken invariant for a refusal that names none or an outcome
        // that is no refusal (QSL-1039).
        ModelCheckRefusal::AtomRefused(ClauseOutcome::KernelRefused(ref refusal)) => {
            match (refusal.code(), refusal.cause()) {
                (Some(code), Some(cause)) => Refusal::Failed(CatalogCode::new(code, cause)),
                _ => Refusal::Failed(BROKEN),
            }
        }
        ModelCheckRefusal::AtomRefused(ClauseOutcome::FamilyRefused(ref code)) => {
            Refusal::Failed(*code)
        }
        ModelCheckRefusal::AtomRefused(ClauseOutcome::KernelStopped(ref stop)) => {
            kernel_stop_refusal(stop.clone())
        }
        ModelCheckRefusal::AtomRefused(_) => Refusal::Failed(BROKEN),
        // An unobservable state settles by the stop's own cause, which is
        // the broken invariant for an internal failure.
        ModelCheckRefusal::StateUnobservable(ref stop) => native_construction(stop.clone()),
        ModelCheckRefusal::NativeProvider(stop) => match stop.failure {
            fsl_eval::simulation::NativeKernelProviderFailure::Allocation => {
                Refusal::Incomplete(IncompleteCause::ResourceExhausted)
            }
            fsl_eval::simulation::NativeKernelProviderFailure::ScratchBoundUnknown => {
                Refusal::Incomplete(IncompleteCause::ResourceExhausted)
            }
            fsl_eval::simulation::NativeKernelProviderFailure::Backend
            | fsl_eval::simulation::NativeKernelProviderFailure::MalformedOutput => {
                Refusal::Failed(BROKEN)
            }
        },
        ModelCheckRefusal::Protocol(ProtocolRefusal::Unsupported(construct)) => {
            Refusal::unsupported_with_detail(
                NOT_YET,
                [(
                    "construct".to_owned(),
                    serde_json::json!(construct.construct()),
                )]
                .into_iter()
                .collect(),
            )
        }
        ModelCheckRefusal::ConcreteProtocolMismatch => Refusal::Failed(INVALID_VALUE),
        ModelCheckRefusal::FormNotDecided { form: Some(_) }
        | ModelCheckRefusal::ProtocolAbstractSide
        | ModelCheckRefusal::Hyper(HyperRefusal::FormNotDecided {
            form: Some(filament_checked::model::hyper::HyperForm::Other { .. }),
        }) => Refusal::Unsupported(NOT_YET),
        // Characterization only: FR-337-AC-12 requires CaptureRead to produce
        // no engine verdict. These assertions document the current mapping of
        // that refusal, an undefined hyper constraint and missing form data;
        // they do not claim those settlements are required by FR-281.
        ModelCheckRefusal::CaptureRead { .. }
        | ModelCheckRefusal::FormNotDecided { form: None }
        | ModelCheckRefusal::Hyper(
            HyperRefusal::ConstraintUndefined { .. } | HyperRefusal::FormNotDecided { form: None },
        ) => Refusal::Unsupported(NOT_YET),
        // A routing fault: hyper_route sends an HP-5 clause to
        // `check_single_existential` alone (so `check_hyper` never sees it), and
        // every other form check_hyper decides is refused only by a router fault; a refusal
        // naming either (or the defensive no-alias branch) is a router that
        // disagrees with the engine, the engine's own fault. HP-4 `Other` also
        // reaches `check_hyper`, but it is a form the spec defines that no engine
        // builds, so it stays the unbuilt arm above.
        ModelCheckRefusal::Hyper(
            HyperRefusal::FormNotDecided { .. } | HyperRefusal::NotSingleExistential { .. },
        ) => Refusal::Failed(BROKEN),
        // Clauses and operations the engine cannot read: unsupported forms.
        ModelCheckRefusal::Translation(_) | ModelCheckRefusal::Footprint(_) => {
            Refusal::Unsupported(EXPRESSION_FORM)
        }
        // A request defect: an operation or subject count the request names
        // wrongly, or the race-freedom item over a model subject.
        ModelCheckRefusal::RaceOverModel
        | ModelCheckRefusal::Workers
        | ModelCheckRefusal::SpillMemoryCeiling
        | ModelCheckRefusal::SearchOptionsUnsupported
        | ModelCheckRefusal::LoopProofOverModel
        | ModelCheckRefusal::InvariantOverProtocol
        | ModelCheckRefusal::Liveness(LivenessRefusal::UnknownOperation { .. })
        | ModelCheckRefusal::Hyper(
            HyperRefusal::UnknownOperation { .. } | HyperRefusal::SubjectCount { .. },
        ) => Refusal::Failed(INVALID_VALUE),
        // FR-1033 and FR-205: a refused capacity binding is invalid input,
        // naming the capacity rather than reporting an engine failure.
        ModelCheckRefusal::Protocol(ProtocolRefusal::Capacity(ref refusal)) => {
            let name = match refusal {
                CapacityRefusal::UnknownName { name }
                | CapacityRefusal::InvalidValue { name, .. }
                | CapacityRefusal::Duplicate { name }
                | CapacityRefusal::Missing { name } => name,
            };
            named_decline(
                CatalogCode::new(refusal.code().as_str(), refusal.cause()),
                "capacity",
                name.clone(),
            )
        }
        // FSL FR-1033: a protocol binding FR-205's subject builder refuses is
        // the request's own `invalid_runtime_input`, so the item settles
        // `declined` `invalid-input` with that code.
        ModelCheckRefusal::Protocol(ProtocolRefusal::UnknownProtocol { ref protocol }) => {
            named_decline(INVALID_VALUE, "protocol", protocol.clone())
        }
        ModelCheckRefusal::Protocol(
            ProtocolRefusal::OverBinding { .. } | ProtocolRefusal::RolePopulation { .. },
        ) => Refusal::Declined(
            ProofRefusalCause::InvalidInput,
            DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
            INVALID_VALUE,
        ),
        ModelCheckRefusal::Protocol(ProtocolRefusal::RoleMapping { role }) => named_decline(
            CatalogCode::new("invalid_runtime_input", "wrong-role-mapping"),
            "role",
            role.clone(),
        ),
        ModelCheckRefusal::Protocol(ProtocolRefusal::PackageParameterType {
            package,
            node,
            ref failure,
        }) => package_parameter_type_refusal(&package, &node, failure, bounds, storage),
        ModelCheckRefusal::Protocol(ProtocolRefusal::PackageNodeFootprint {
            package,
            node,
            ref failure,
        }) => package_projection_refusal(
            &package,
            "protocol-node-footprint",
            serde_json::json!(node),
            failure,
            bounds,
            storage,
        ),
        // FR-255-AC-1: an emit limit reached by the clause-root emission
        // settles the item as every other emit limit does.
        ModelCheckRefusal::Item(ItemRefusal::ClauseRoot(ClauseRootRefusal::EmitLimit(refusal))) => {
            Refusal::UnavailableEmission(refusal)
        }
        // The clause-root read reached a caller limit (`i2.*`): the refusal
        // keeps the limit's own code and names its setting, bound and the
        // count reached (FR-255 Behavior 1), not the broken-invariant code.
        ModelCheckRefusal::Item(ItemRefusal::ClauseRoot(ClauseRootRefusal::Limit(limit))) => {
            let detail = limit
                .catalog_fields()
                .unwrap_or_default()
                .into_iter()
                .map(|(name, value)| (name.to_owned(), serde_json::json!(value)))
                .collect();
            Refusal::failed_with_detail(limit.catalog_code(), detail)
        }
        // Engine defects, and refusals whose types name no catalog code
        // (a spec point for STD-444's follow-up): `failed` with the
        // broken-invariant diagnostic.
        ModelCheckRefusal::Liveness(LivenessRefusal::Automaton(_))
        | ModelCheckRefusal::Hyper(HyperRefusal::Automaton(_) | HyperRefusal::NoPartnerPath)
        | ModelCheckRefusal::Extent(_)
        | ModelCheckRefusal::Protocol(_)
        | ModelCheckRefusal::Key(_)
        | ModelCheckRefusal::Item(_) => Refusal::Failed(BROKEN),
    }
}

/// Classify the original dependency-input refusal after its native owner has
/// attached the diagnostic from the same cumulative ledger that refused it.
#[implements("FR-630-AC-13", "FR-940-AC-76", "FR-531-AC-69")]
fn refinement_owner_refusal(refusal: &fsl_replay::ProtocolSystemsRefusal) -> Refusal {
    use fsl_eval::simulation::model::PendingPackageForm;
    use fsl_replay::ProtocolSystemsRefusal;
    let native_refusal = |failure: &fsl_package_base::NativeJoinFailure| match failure.limit() {
        Some(limit) => {
            let detail = limit
                .catalog_fields()
                .unwrap_or_default()
                .into_iter()
                .map(|(name, value)| (name.to_owned(), serde_json::json!(value)))
                .collect();
            Refusal::failed_with_detail(limit.catalog_code(), detail)
        }
        None => Refusal::Failed(BROKEN),
    };
    match refusal {
        ProtocolSystemsRefusal::Package(package) => match package.as_ref() {
            PendingPackageForm::InvalidBinding => Refusal::Failed(CatalogCode::new(
                "invalid_model_binding",
                "malformed-declaration",
            )),
            PendingPackageForm::ImportedUse(failure) => Refusal::Failed(failure.catalog_code()),
            PendingPackageForm::Preparation(failure) => preparation_refusal(failure),
            PendingPackageForm::Task(failure) => match failure.as_ref() {
                fsl_package::TaskInputRefusal::Preparation(stop) => preparation_stop_refusal(stop),
                fsl_package::TaskInputRefusal::Graph(
                    fsl_package_base::wire_id::NativeWireGraphError::Funding(stop),
                ) => preparation_stop_refusal(stop),
                fsl_package::TaskInputRefusal::Graph(_)
                | fsl_package::TaskInputRefusal::Codec(_) => Refusal::Failed(BROKEN),
                fsl_package::TaskInputRefusal::Native(failure) => native_refusal(failure),
                fsl_package::TaskInputRefusal::Cancelled(source) => {
                    Refusal::Incomplete(crate::analyze::interrupted_cause(*source))
                }
                fsl_package::TaskInputRefusal::Task(_)
                | fsl_package::TaskInputRefusal::Operation(_)
                | fsl_package::TaskInputRefusal::Missing(_)
                | fsl_package::TaskInputRefusal::ModelIdentity => Refusal::Failed(INVALID_VALUE),
            },
            PendingPackageForm::Model(failure) => {
                if let AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record) =
                    failure
                {
                    if record.catalog == fsl_foundation::diagnostic::ALLOCATION_FAILED {
                        return super::document::effect_decision::allocation_refusal(record);
                    }
                }
                admission(failure)
            }
            PendingPackageForm::World(failure) | PendingPackageForm::Reward(failure) => {
                if let fsl_package::BareSelectionFailure::NativeJoin(original) = failure.as_ref() {
                    return native_refusal(original);
                }
                match failure.as_ref().clone().into_view("") {
                    Ok(view) => {
                        let (code, cause) = view.catalog();
                        Refusal::Unsupported(CatalogCode::new(code, cause))
                    }
                    Err(fsl_package::SlotSelectionFailure::Fault(fault)) => {
                        Refusal::Failed(fault.catalog_code())
                    }
                    Err(_) => Refusal::Failed(INVALID_VALUE),
                }
            }
            PendingPackageForm::Operations(refusal) => Refusal::Failed(
                refusal
                    .errors()
                    .first()
                    .map(|error| error.cause.catalog_code())
                    .unwrap_or(BROKEN),
            ),
            PendingPackageForm::Stopped(record) => {
                Refusal::Incomplete(crate::analyze::stop_cause(record))
            }
            PendingPackageForm::Allocation { requested_bytes } => Refusal::Allocation {
                requested: *requested_bytes,
                location: None,
            },
            PendingPackageForm::Fault(code) => Refusal::Failed(*code),
            PendingPackageForm::Form { .. }
            | PendingPackageForm::MultipleTimedPreconditions { .. }
            | PendingPackageForm::MultipleTimedPostconditions { .. }
            | PendingPackageForm::Probabilistic(_) => Refusal::Unsupported(NOT_YET),
            PendingPackageForm::SourceModel(_)
            | PendingPackageForm::PlanProjection(_)
            | PendingPackageForm::TimedProjection(_)
            | PendingPackageForm::ProbabilisticNodes(_) => Refusal::Failed(BROKEN),
        },
        ProtocolSystemsRefusal::BudgetUnavailable => Refusal::Failed(BROKEN),
        // The checker forwards these through their existing ModelCheckRefusal
        // variants; wrapping them as an owner-construction failure is a fault.
        ProtocolSystemsRefusal::Subject(_)
        | ProtocolSystemsRefusal::Protocol(_)
        | ProtocolSystemsRefusal::Capacity(_)
        | ProtocolSystemsRefusal::UnboundCapacity(_) => Refusal::Failed(BROKEN),
    }
}

#[implements("FR-940-AC-67", "FR-940-AC-76")]
pub(super) fn preparation_refusal(
    failure: &fsl_package::input_preparation::InputPreparationFailure,
) -> Refusal {
    use fsl_package::input_preparation::InputPreparationStop as Stop;
    if let Some(Stop::Cancelled { cause }) = failure.stop() {
        return if *cause == filament_exact::CancelCause::Deadline {
            Refusal::Incomplete(crate::analyze::interrupted_cause(
                filament_exact::CancelCause::Deadline,
            ))
        } else {
            Refusal::Incomplete(crate::analyze::interrupted_cause(*cause))
        };
    }
    if let Some(limit) = failure.limit() {
        let detail = limit
            .catalog_fields()
            .unwrap_or_default()
            .into_iter()
            .map(|(name, value)| (name.to_owned(), serde_json::json!(value)))
            .collect();
        return Refusal::failed_with_detail(limit.catalog_code(), detail);
    }
    let (code, _) = failure.catalog();
    if code == fsl_foundation::Code::ResourceExhausted {
        Refusal::Failed(fsl_foundation::diagnostic::ALLOCATION_FAILED)
    } else {
        Refusal::Failed(BROKEN)
    }
}

fn preparation_stop_refusal(stop: &filament_exact::Stop) -> Refusal {
    use filament_exact::PhysicalStop;
    match stop {
        filament_exact::Stop::Physical(PhysicalStop::Allocation { requested_bytes }) => {
            Refusal::Allocation {
                requested: *requested_bytes,
                location: None,
            }
        }
        stop => Refusal::Incomplete(crate::analyze::kernel_incomplete(stop.clone())),
    }
}

/// An EN-4 refusal: FR-192's map settles most; the rest are the "Engine
/// refusals" rows.
pub(super) fn statistical_refusal(
    refusal: fsl_replay::statistical::StatisticalRefusal,
    exec: &fsl_foundation::exec::Exec<'_>,
) -> EngineReport {
    use fsl_replay::statistical::StatisticalRefusal as R;
    EngineReport::Refused(match refusal {
        R::NativeConstruction(stop) => unsettled_statistical_refusal(
            fsl_replay::settle::UnsettledRefusal::NativeConstruction(stop),
        ),
        R::Admission(failure) => admission(&failure),
        R::Symmetry(_) => symmetry(),
        R::Workers => named_decline(INVALID_VALUE, "workers", "0".to_owned()),
        R::RequiresBound(_) => Refusal::RequiresBound,
        R::NotStatistical { .. } => Refusal::NotStatistical,
        R::PredicateRefused(outcome) if matches!(&outcome, ClauseOutcome::Allocation { .. }) => {
            unsettled_statistical_refusal(fsl_replay::settle::UnsettledRefusal::PredicateRefused(
                outcome,
            ))
        }
        R::PredicateShared(outcome)
            if matches!(outcome.as_ref(), ClauseOutcome::Allocation { .. }) =>
        {
            unsettled_statistical_refusal(fsl_replay::settle::UnsettledRefusal::PredicateShared(
                outcome,
            ))
        }
        // FR-192's map settles the rest, a refused predicate by FR-192-AC-7's
        // rows (its own code, or `incomplete`/`limit-reached`).
        settled => match settle_statistical_refusal(settled, exec) {
            Ok(record) => return EngineReport::Statistical(Box::new(record), Default::default()),
            Err(original) => unsettled_statistical_refusal(original),
        },
    })
}

/// Preserve physical allocation sources, including their original native location.
#[implements("FR-286-AC-43")]
fn unsettled_statistical_refusal(original: fsl_replay::settle::UnsettledRefusal) -> Refusal {
    if original.allocation().is_some() {
        return Refusal::NativeStatistical(original);
    }
    match original {
        fsl_replay::settle::UnsettledRefusal::NativeConstruction(stop) => match stop {
            fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                Refusal::Incomplete(crate::analyze::stop_cause(&record))
            }
            fsl_eval::simulation::ExpansionFailure::Fault(code) => Refusal::Failed(code),
            fsl_eval::simulation::ExpansionFailure::Allocation { requested_bytes } => {
                Refusal::Allocation {
                    requested: requested_bytes,
                    location: None,
                }
            }
        },
        _ => Refusal::Failed(BROKEN),
    }
}

/// FSL FR-1033-AC-5: a protocol binding the request's own input does not admit
/// settles `declined` `invalid-input`, its diagnostic naming the `member`
/// `name` it refused.
fn named_decline(code: CatalogCode, member: &str, name: String) -> Refusal {
    let mut detail = serde_json::Map::new();
    detail.insert(member.to_owned(), serde_json::json!(name));
    Refusal::declined_with_detail(
        ProofRefusalCause::InvalidInput,
        DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
        code,
        detail,
    )
}

#[cfg(test)]
mod tests;

/// Preserve the original physical constructor request without a configured
/// bound; a kernel stop the expansion carries stays that stop, as
/// [`kernel_stop_refusal`] settles it.
#[implements("FR-262-AC-14")]
pub(crate) fn native_construction(stop: fsl_eval::simulation::ExpansionFailure) -> Refusal {
    match stop {
        fsl_eval::simulation::ExpansionFailure::Allocation { requested_bytes } => {
            Refusal::Allocation {
                requested: requested_bytes,
                location: None,
            }
        }
        fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
            Refusal::Incomplete(crate::analyze::stop_cause(&record))
        }
        fsl_eval::simulation::ExpansionFailure::Fault(code) => Refusal::Failed(code),
    }
}

/// Preserve the physical constructor failure or the original request-owner
/// refusal without projecting or copying its certificate rejection locus.
#[implements("FSpec-FR-331-AC-87")]
#[implements("FR-255-AC-1", "FR-1051-AC-43")]
#[implements("FR-940-AC-22")]
pub(crate) fn model_settlement_refusal(
    error: fsl_replay::ModelCheckSettlementError,
) -> Result<Refusal, AnalyzeRefusal> {
    match error {
        fsl_replay::ModelCheckSettlementError::NativeConstruction(stop) => {
            Ok(native_construction(stop))
        }
        fsl_replay::ModelCheckSettlementError::OutputAdmission { rejection, failure } => {
            Err(AnalyzeRefusal::CertificateRetention { rejection, failure })
        }
        fsl_replay::ModelCheckSettlementError::ReplayMaterialization(original) => match *original {
            fsl_replay::ReplayRefusal::Provision(original) => match *original {
                fsl_package::ImportViewRefusal::RootEmission { refusal }
                    if matches!(
                        refusal.code(),
                        fsl_foundation::Code::RuntimeInvariant
                            | fsl_foundation::Code::OutputFailure
                    ) =>
                {
                    let fault = InternalFault::new("analyze", "package-emission");
                    Ok(Refusal::failed_with_detail(
                        fault.catalog_code(),
                        serde_json::Map::from_iter([
                            ("stage".to_owned(), fault.stage().into()),
                            ("invariant".to_owned(), fault.invariant().into()),
                        ]),
                    ))
                }
                fsl_package::ImportViewRefusal::RootEmission { refusal }
                | fsl_package::ImportViewRefusal::Emission {
                    refusal: Some(refusal),
                    ..
                } => Ok(Refusal::UnavailableEmission(refusal)),
                original => Err(AnalyzeRefusal::ModelSettlement(
                    fsl_replay::ModelCheckSettlementError::ReplayMaterialization(Box::new(
                        fsl_replay::ReplayRefusal::Provision(Box::new(original)),
                    )),
                )),
            },
            fsl_replay::ReplayRefusal::Admission(
                fsl_semantics::model::observation::AdmissionFailure::Incomplete(record),
            ) if record.catalog == fsl_foundation::diagnostic::ALLOCATION_FAILED => {
                Ok(Refusal::NativeReplayAllocation(record))
            }
            original => Err(AnalyzeRefusal::ModelSettlement(
                fsl_replay::ModelCheckSettlementError::ReplayMaterialization(Box::new(original)),
            )),
        },
        refusal => Err(AnalyzeRefusal::ModelSettlement(refusal)),
    }
}

/// Keep product construction refusals distinct from request-owned retention denial.
#[implements("FR-262-AC-14", "FSpec-FR-331-AC-87")]
#[implements("FR-255-AC-1")]
pub(super) fn product_settlement_refusal(
    original: fsl_replay::ProductClosureRefusal,
) -> Result<Refusal, AnalyzeRefusal> {
    if let fsl_replay::ProductClosureRefusal::Settlement(original) = original {
        return model_settlement_refusal(*original);
    }
    if let fsl_replay::ProductClosureRefusal::OutputAdmission { rejection, failure } = original {
        return Err(AnalyzeRefusal::CertificateRetention { rejection, failure });
    }
    if let fsl_replay::ProductClosureRefusal::Identity(error) = original {
        return Ok(Refusal::Identity(error));
    }
    if original.allocation_requested().is_some() {
        return Ok(Refusal::NativeProduct(original));
    }
    Ok(match original {
        fsl_replay::ProductClosureRefusal::Stopped(cause) => Refusal::Incomplete(cause),
        fsl_replay::ProductClosureRefusal::NativeConstruction(stop) => native_construction(stop),
        _ => Refusal::Failed(BROKEN),
    })
}

/// Retain the original exact-product construction source through settlement.
#[implements("FR-286-AC-43")]
pub(crate) fn native_exact_build_issue(issue: fsl_replay::ExactProbBuildIssue) -> Refusal {
    Refusal::NativeExactBuild(issue)
}

/// Preserve the original physical native clause failure at an engine boundary.
#[implements("FR-286-AC-43")]
pub(super) fn native_evaluation(outcome: fsl_eval::simulation::model::ClauseOutcome) -> Refusal {
    match outcome {
        fsl_eval::simulation::model::ClauseOutcome::Allocation {
            requested,
            location,
        } => Refusal::Allocation {
            requested,
            location,
        },
        fsl_eval::simulation::model::ClauseOutcome::KernelStopped(stop) => {
            kernel_stop_refusal(stop)
        }
        _ => Refusal::Failed(BROKEN),
    }
}
