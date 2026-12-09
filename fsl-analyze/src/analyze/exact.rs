// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-5's item adapter (FR-281, FR-203) builds and solves the supported
//! probabilistic products, writes the corresponding FR-201 document, and
//! settles `proved` only after independent source-subject checking accepts it.
//!
//! Each closed document profile owns its graph, binding and workload admission.
//! Unsupported forms remain explicit unsupported dispositions. Missed bounds
//! settle `refuted` only when FR-202 replay independently reproduces the
//! native path set or subsystem certificate; a solved value alone never does.

mod accounting;
mod bound_members;
mod candidate;
mod chain_search;
#[cfg(test)]
mod charge_tests;
mod claim_subject;
mod cyclic_admission;
mod elapsed;
mod fair_gate;
mod fairness_records;
mod instances;
mod keys;
mod long_run;
mod long_run_document;
mod long_run_subject;
mod mean_witness;
mod measure;
mod measure_document;
mod model_graph;
#[cfg(feature = "test-support")]
mod on_each;
mod on_each_instancing;
mod partial_document;
mod proof_document;
mod proof_mdp;
mod region_walk;
mod reset_long_run;
mod reward_admission;
mod subject_shape;
mod subsystem;
mod undefined;

use std::collections::BTreeSet;

use filament_exact::{Cancel, ObjectReference, Rational, WorkScope};
use fsl_eval::simulation::model::{ModelSimulationRequest, ModelSystem, TimedSystem};
use fsl_eval::simulation::TransitionSystem;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay::statistical::SubjectLimits;
use fsl_replay::{
    write_probability_certificate, write_probability_proof_document_with_work_scope,
    ExactProbBuildIssue, ExactProbBuildRecord, ExactProbabilityCertificate,
    ExactProbabilityCertificateCheck, ExactProbabilityGraphError, ExactProbabilityValue, Extremum,
    ModelCheckLimit, ProbabilityBoundSide, ProbabilityCertificateDocument, ProbabilityCheckSubject,
    ProbabilityDocumentError, ProbabilityDocumentLimits, ProbabilityObjective,
    ProbabilityProductKey, ProbabilitySubjectInput, TerminalRecord, TimedProbabilityForm,
    TimedProbabilityObjective, TimedProbabilityRoute,
};
use fsl_replay::{CertificateLocus, CertificateRule};
use fsl_replay::{
    IncompleteCause, InconclusiveCause, ProbabilityCertificateLocus, ProbabilityCertificateRule,
};
use fsl_replay::{
    ProbabilisticCounterexample, ProbabilityWitnessError, ProbabilityWitnessPath,
    ProbabilityWitnessReplay, ProbabilityWitnessStep, ReproducedProbabilityWitness,
};
use fsl_route::Mode;
use fsl_semantics::check::{
    Bound, Capability, CheckedInterval, CheckedProbabilisticClaim, DeclarationFamily, Event,
    FormulaNode, ProbForm, ProbScheduler, ReachTarget, UnaryTemporal,
};
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;
use num_bigint::BigInt;

#[cfg(feature = "test-support")]
pub use bound_members::proof_members;
#[cfg(not(feature = "test-support"))]
pub(crate) use claim_subject::{claim_binding, claim_identity};
#[cfg(feature = "test-support")]
pub use claim_subject::{claim_binding, claim_identity, monitor_context};
#[cfg(feature = "test-support")]
pub use cyclic_admission::{
    admit_cyclic_eventual_subject, admit_cyclic_eventual_subject_with_identity,
};
#[cfg(feature = "test-support")]
pub use fairness_records::{admit_fair_profile, fairness_records, write_timed_fair_document};
#[cfg(feature = "test-support")]
pub use long_run_document::{long_run_document, weighted_long_run_document};
#[cfg(feature = "test-support")]
pub use long_run_subject::{long_run_subject, LongRunSubject};
#[cfg(feature = "test-support")]
pub use measure_document::{
    measure_objective, measure_product_key, measure_rank, MeasureSelection,
};
#[cfg(feature = "test-support")]
pub use on_each::{on_each_outcome, OnEach};
pub(crate) use on_each_instancing::{on_each_has_instance, OnEachInstances};
#[cfg(feature = "test-support")]
pub use partial_document::partial_lower_proof_document;
#[cfg(feature = "test-support")]
pub use proof_document::{cyclic_mdp_proof_document, probability_proof_document};
#[cfg(feature = "test-support")]
pub use reward_admission::{
    admit_expected_reward_subject, admit_expected_reward_subject_with_identity,
};
#[cfg(feature = "test-support")]
pub use subject_shape::{acyclic_model_graph, acyclic_model_graph_with_identity};

use region_walk::initial_walk;

use super::items::{admission, instance_stop, InstanceStop, BROKEN, NOT_YET};
use super::timed_item::subject_refusal;
use super::{AnalyzeItem, EngineReport, Refusal};
use crate::exact_probabilistic::{
    admit_in_scope, build_retaining_monitor_in_scope, build_retaining_monitor_routed,
    decide_always, decide_bounded_event, decide_expected_reward, decide_reachability, decide_until,
    manifest as en5, settle_product_refusal, ExtRational, FhError, FhResult, ProbBuild,
    ProbProduct, ProductRefusal, ProductRequest, ProductStop, TimedRoute, UnboundedError,
    UnboundedObjective,
};
use crate::model_check::parameter_instances;

/// The certificate EN-5 produced and the core's checker accepted for a
/// `proved` item (FR-281-AC-1: the record carries the certificate).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExactProbabilityEvidence {
    /// One exact value for every state of the checker's graph.
    pub certificate: ExactProbabilityCertificate,
    /// The checked value at the initial state.
    pub value: Rational,
    /// The authored bound side that was checked.
    pub side: ProbabilityBoundSide,
}

/// Work phases exposed to the probabilistic integration tests.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExactWorkPhase {
    /// The first product construction.
    Product,
    /// The proof-only product used to discover an undefined path.
    ProofOnlyBuild,
    /// Re-exploration that retains the undefined path.
    UndefinedReexploration,
    /// Materializing the undefined witness.
    UndefinedMaterialization,
    /// Producing the certificate document and its wire bytes.
    CertificateProduction,
    /// Independently checking a produced certificate.
    CertificateCheck,
    /// Producing a counterexample witness.
    WitnessProduction,
    /// Searching a bounded early-refutation path set on a partial product.
    EarlyRefutationSearch,
    /// Independently replaying a produced witness.
    WitnessReplay,
    /// Independently replaying an undefined witness.
    UndefinedReplay,
}

/// A cumulative item-work boundary around one exact phase.
#[cfg(feature = "test-support")]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExactWorkCheckpoint {
    /// The phase at this boundary.
    pub phase: ExactWorkPhase,
    /// Cumulative units already admitted by the item scope.
    pub consumed: u64,
    /// Whether the phase returned its expected result.
    pub completed: bool,
}

#[cfg(feature = "test-support")]
thread_local! {
    static EXACT_WORK_CHECKPOINTS: std::cell::RefCell<Vec<ExactWorkCheckpoint>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

#[cfg(feature = "test-support")]
/// Clear phase checkpoints collected by the exact-item integration adapter.
pub fn reset_exact_work_checkpoints() {
    EXACT_WORK_CHECKPOINTS.with(|checkpoints| checkpoints.borrow_mut().clear());
}

#[cfg(feature = "test-support")]
/// Return the exact-item phase checkpoints collected on this thread.
pub fn exact_work_checkpoints() -> Vec<ExactWorkCheckpoint> {
    EXACT_WORK_CHECKPOINTS.with(|checkpoints| checkpoints.borrow().clone())
}

fn record_work_checkpoint(phase: ExactWorkPhase, work: &WorkScope, completed: bool) {
    #[cfg(feature = "test-support")]
    EXACT_WORK_CHECKPOINTS.with(|checkpoints| {
        checkpoints.borrow_mut().push(ExactWorkCheckpoint {
            phase,
            consumed: work.consumed_work(),
            completed,
        });
    });
    #[cfg(not(feature = "test-support"))]
    let _ = (phase, work, completed);
}

/// A reproduced path set's FR-286 spelling, written where the subject's system
/// is at hand.
pub(super) type ProbabilityWire = Result<serde_json::Value, fsl_replay::CounterexampleWireError>;

/// A reproduced path set with its spelling.
pub(crate) type SpelledWitness = (
    Box<ReproducedProbabilityWitness>,
    ProbabilityWire,
    Option<fsl_replay::ReferenceOutput>,
);

/// What EN-5 reports for one item.
pub(crate) enum ExactReport {
    /// Only independently reproduced path evidence can settle refuted.
    Refuted(
        Box<ReproducedProbabilityWitness>,
        Box<ProbabilityWire>,
        Option<fsl_replay::ReferenceOutput>,
    ),
    /// The checker accepted a refuting chain of an expected-elapsed claim
    /// (FR-922-AC-6).
    RefutedByChain(Box<fsl_replay::ReproducedTimedChain>),
    /// The `on each` claim has no instance to read (FR-875).
    NoInstance,
    /// The subject has no initial state (FR-125, FR-201 "Instancing outcomes").
    NoInitialState,
    /// A semantic replay disagreed with the produced path evidence.
    ReplayParity,
    /// Replay refused the witness's semantic content.
    ReplayRefused,
    /// The core rejected a probability value at a complete product state.
    Rejected {
        rule: CertificateRule,
        at: CertificateLocus,
    },
    /// The checker accepted the solver's certificate.
    Proved {
        /// Backend basis retained while the original runtime was live.
        backend_basis: Option<fsl_replay::ReferenceOutput>,
        /// The checker's acceptance, the only evidence a `proved` record
        /// is built from.
        check: ExactProbabilityCertificateCheck,
        /// The scheduler extremum the value is, absent for a workload.
        extremum: Option<Extremum>,
        /// The claim's one `over` instance, absent without `over`.
        binding: Option<ObjectReference>,
        /// The certificate the record carries.
        evidence: Option<Box<ExactProbabilityEvidence>>,
    },
    /// The checker accepted both documents of a sound interval (FR-1042):
    /// the claim side's and its counterpart's.
    ProvedBounds {
        /// Backend basis retained while the original runtime was live.
        backend_basis: Option<fsl_replay::ReferenceOutput>,
        /// The accepted document on the claim's side.
        claim: ExactProbabilityCertificateCheck,
        /// The accepted document of the other kind.
        counterpart: Box<ExactProbabilityCertificateCheck>,
        /// How the interval was produced.
        method: fsl_replay::BoundsMethod,
        /// The scheduler extremum the interval bounds, absent for a workload.
        extremum: Option<Extremum>,
        /// The claim's one `over` instance, absent without `over`.
        binding: Option<ObjectReference>,
        /// The claim side's certificate the record carries.
        evidence: Box<ExactProbabilityEvidence>,
    },
    /// The checker accepted a lower document on a partial product (FR-1042).
    ProvedPartialBounds {
        /// Backend basis retained while the original runtime was live.
        backend_basis: Option<fsl_replay::ReferenceOutput>,
        /// The claim-side lower document.
        claim: ExactProbabilityCertificateCheck,
        /// The objective's least upper bound for the unexplored product.
        upper: fsl_replay::ExactBound,
        /// How the lower values were produced.
        method: fsl_replay::BoundsMethod,
        /// The scheduler extremum, absent for a workload.
        extremum: Option<Extremum>,
        /// The claim's selected binding, absent without `over`.
        binding: Option<ObjectReference>,
        /// The accepted lower certificate.
        evidence: Box<ExactProbabilityEvidence>,
    },
    /// A construction overflow or actual allocator refusal exhausted resources.
    ResourceExhausted,
    /// FR-203's map settled a stop of the build or the check.
    Settled(ExactProbBuildRecord),
}

impl ExactReport {
    /// The terminal record and the evidence it carries.
    ///
    /// # Errors
    /// Retains the checker's original rule and locus when the request owner
    /// refuses the locus's shared storage.
    pub(crate) fn settle(
        self,
        index: RequestIndex,
        backend: BackendId,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<
        (
            TerminalRecord,
            Option<Box<ExactProbabilityEvidence>>,
            Option<SpelledWitness>,
        ),
        super::AnalyzeRefusal,
    > {
        let mut backend_basis = None;
        let (record, evidence) = match self {
            Self::Refuted(reproduced, wire, output) => {
                return Ok((
                    TerminalRecord::refuted_by_probability_witness(
                        index,
                        backend,
                        &reproduced.evidence().item,
                        &reproduced,
                    )
                    .expect("the token's own claim matches"),
                    None,
                    Some((reproduced, *wire, output)),
                ));
            }
            Self::RefutedByChain(reproduced) => {
                let record = TerminalRecord::refuted_by_timed_chain(
                    index,
                    backend.clone(),
                    reproduced.item(),
                    &reproduced,
                )
                .unwrap_or_else(|| TerminalRecord::failed_with(index, backend, BROKEN));
                return Ok((record, None, None));
            }
            Self::NoInstance => (
                TerminalRecord::inconclusive(index, backend, InconclusiveCause::NoInstance),
                None,
            ),
            Self::NoInitialState => (
                TerminalRecord::inconclusive(index, backend, InconclusiveCause::NoInitialState),
                None,
            ),
            Self::ReplayParity => (
                TerminalRecord::inconclusive(
                    index,
                    backend,
                    InconclusiveCause::ReplayParity(fsl_replay::DisagreementCause::NoValue {
                        proved: fsl_replay::ReplayResultVerdict::from_category(
                            filament_semantic_value::catalog::Category::Violation,
                        ),
                        replayed: fsl_replay::ReplayResultVerdict::from_category(
                            filament_semantic_value::catalog::Category::Inconclusive,
                        ),
                    }),
                ),
                None,
            ),
            Self::ReplayRefused => (
                TerminalRecord::inconclusive(
                    index,
                    backend,
                    InconclusiveCause::ReplayRefused(
                        fsl_foundation::diagnostic::Code::InvalidRuntimeInput,
                    ),
                ),
                None,
            ),
            Self::Rejected { rule, at } => {
                let at = fsl_replay::SharedCertificateLocus::try_new(at, output_owner).map_err(
                    |(at, failure)| super::AnalyzeRefusal::CertificateRetention {
                        rejection: fsl_replay::CertificateRejection { rule, at },
                        failure,
                    },
                )?;
                (
                    TerminalRecord::inconclusive(
                        index,
                        backend,
                        InconclusiveCause::CertificateRejected { rule, at },
                    ),
                    None,
                )
            }
            Self::Proved {
                backend_basis: basis,
                check,
                extremum,
                binding,
                evidence,
                ..
            } => {
                backend_basis = basis;
                match TerminalRecord::proved_by_exact_certificate(
                    index,
                    backend.clone(),
                    &check,
                    extremum,
                    binding,
                ) {
                    Some(record) => (record, evidence),
                    None => (TerminalRecord::failed_with(index, backend, BROKEN), None),
                }
            }
            Self::ProvedBounds {
                backend_basis: basis,
                claim,
                counterpart,
                method,
                extremum,
                binding,
                evidence,
                ..
            } => {
                backend_basis = basis;
                match TerminalRecord::proved_by_value_bounds(
                    index,
                    backend.clone(),
                    &claim,
                    counterpart.as_ref(),
                    method,
                    extremum,
                    binding,
                ) {
                    Some(record) => (record, Some(evidence)),
                    None => (TerminalRecord::failed_with(index, backend, BROKEN), None),
                }
            }
            Self::ProvedPartialBounds {
                backend_basis: basis,
                claim,
                upper,
                method,
                extremum,
                binding,
                evidence,
                ..
            } => {
                backend_basis = basis;
                match TerminalRecord::proved_by_partial_value_bounds(
                    index,
                    backend.clone(),
                    &claim,
                    upper,
                    method,
                    extremum,
                    binding,
                ) {
                    Some(record) => (record, Some(evidence)),
                    None => (TerminalRecord::failed_with(index, backend, BROKEN), None),
                }
            }
            Self::ResourceExhausted => (
                TerminalRecord::incomplete(
                    index,
                    backend,
                    fsl_replay::IncompleteCause::ResourceExhausted,
                ),
                None,
            ),
            Self::Settled(record) => (record.into_terminal(index, backend), None),
        };
        let record = match backend_basis {
            Some(basis) => record.with_backend_basis(basis),
            None => record,
        };
        Ok((record, evidence, None))
    }
}

/// The `probabilistic-satisfaction` item that runs `request` on EN-5 and
/// settles it by FR-203. It is `Supported(EN-5)` until the caller's
/// negotiation says otherwise ([`AnalyzeItem::disposed`]).
pub fn exact_probabilistic_item<'a>(
    index: RequestIndex,
    request: ProductRequest<'a>,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::ProbabilisticSatisfaction,
        Some(DeclarationFamily::Probabilistic),
        Mode::Unbounded,
        en5::BACKEND_ID,
        move |cancel, _engine, _claim, _diagnostic, _output_owner| {
            Ok(run_accounted(index, request, cancel, None, None, None))
        },
    )
}

/// Settle one test-only exact engine report without constructing a package
/// analyzer, so EN-5 refusal paths can be asserted directly.
///
/// # Errors
/// Preserves the originating request's terminal-settlement refusal.
#[cfg(feature = "test-support")]
pub fn settle_exact_engine_report(
    request: ProductRequest<'_>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
    cancel: &Cancel,
) -> Result<super::AnalyzeRecord, super::AnalyzeRefusal> {
    let engines = super::Engines::fsl().expect("the linked engines are admitted");
    let backend = BackendId::new(en5::BACKEND_ID);
    let engine = engines.get(&backend).expect("EN-5 is linked");
    super::settle(
        RequestIndex::new(0),
        Capability::ProbabilisticSatisfaction,
        engine,
        run_accounted(RequestIndex::new(0), request, cancel, None, None, None),
        output_owner,
    )
}

/// [`exact_probabilistic_item`] whose certificate `tamper` alters after the
/// solver built it and before the core's checker sees it: the way a test
/// shows a rejected certificate never settles `proved`.
#[cfg(feature = "test-support")]
pub fn exact_probabilistic_item_tampered<'a>(
    index: RequestIndex,
    request: ProductRequest<'a>,
    tamper: impl Fn(&mut ExactProbabilityCertificate) + 'a,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::ProbabilisticSatisfaction,
        Some(DeclarationFamily::Probabilistic),
        Mode::Unbounded,
        en5::BACKEND_ID,
        move |cancel, _engine, _claim, _diagnostic, _output_owner| {
            Ok(run_accounted(
                index,
                request,
                cancel,
                Some(&tamper),
                None,
                None,
            ))
        },
    )
}

/// [`exact_probabilistic_item`] whose refuting chain `tamper` alters after the
/// producer's search and before the checker's replay: the way a test shows a
/// chain the checker refuses never settles `refuted`.
#[cfg(feature = "test-support")]
pub fn exact_probabilistic_item_chain_tampered<'a>(
    index: RequestIndex,
    request: ProductRequest<'a>,
    tamper: impl Fn(&mut fsl_replay::TimedChain) + 'a,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::ProbabilisticSatisfaction,
        Some(DeclarationFamily::Probabilistic),
        Mode::Unbounded,
        en5::BACKEND_ID,
        move |cancel, _engine, _claim, _diagnostic, _output_owner| {
            Ok(run_accounted(
                index,
                request,
                cancel,
                None,
                None,
                Some(&tamper),
            ))
        },
    )
}

const ZERO_WEIGHT_COMPONENT: filament_semantic_value::catalog::CatalogCode =
    filament_semantic_value::catalog::CatalogCode::new(
        "unsupported_construct",
        "zero-weight-component",
    );

/// An `on each` claim requested with statistical evidence (FR-875 profile
/// boundary): the report of what EN-4's gate read.
pub(super) fn statistical_on_each(
    read: fsl_replay::statistical::OnEachRead,
    subject: SubjectLimits<'_>,
) -> EngineReport {
    instances::statistical(read, subject)
}

fn not_yet() -> EngineReport {
    EngineReport::Refused(Refusal::Unsupported(NOT_YET))
}

/// How a failed unbounded solve settles: a reached limit names itself, any
/// other fault is the engine's.
#[implements("FR-203-AC-28", "FR-203-AC-29", "FR-204-AC-45")]
fn unbounded_failure(
    error: UnboundedError,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    subject: SubjectLimits<'_>,
) -> EngineReport {
    match error {
        UnboundedError::MaxPolicyIterations => settled(
            ExactProbBuildIssue::Limit {
                limit: ModelCheckLimit::ExactProbMaxPolicyIterations,
                value: limits.max_policy_iterations,
            },
            subject,
        ),
        UnboundedError::MaxRationalBits => settled(
            ExactProbBuildIssue::Limit {
                limit: ModelCheckLimit::ExactProbMaxRationalBits,
                value: limits.max_rational_bits,
            },
            subject,
        ),
        UnboundedError::Accounting(error) => {
            document_failure(ProbabilityDocumentError::Accounting(error), subject)
        }
        UnboundedError::WorkLimit => settled(
            ExactProbBuildIssue::Limit {
                limit: ModelCheckLimit::EvaluationMeter {
                    counter: filament_exact::LimitKind::WorkUnits,
                },
                value: subject.meter.work_units,
            },
            subject,
        ),
        UnboundedError::MaxWorkingBytes => working_bytes_limit(limits, subject),
        UnboundedError::Cancelled(cause) => settled(ExactProbBuildIssue::Cancelled(cause), subject),
        _ => broken(),
    }
}

/// A witness producer found no path set whose mass exceeds the bound's margin,
/// on a run that reached it only because the solved values refute the bound.
/// The producer reads the solver's extremal policy (or, at a tie, the
/// scheduler that reaches a failure most), under which those values give the
/// refuting path mass, so finding none is a disagreement between the solver and
/// the producer: the engine's own fault, not an unbuilt form. A limit or a cancel
/// reaches the producer as an error and settles before this.
fn witness_absent() -> EngineReport {
    broken()
}

/// Require the witness a refuted bound implies. Keep every producer path on
/// this classification so a missing witness cannot silently become unbuilt.
fn require_witness<T>(witness: Option<T>) -> Result<T, Box<EngineReport>> {
    witness.ok_or_else(|| Box::new(witness_absent()))
}

fn is_unbounded_eventually_formula(formula: &fsl_semantics::check::CheckedTemporalFormula) -> bool {
    let formula = formula.formula();
    let Some(FormulaNode::Unary {
        operator: UnaryTemporal::Eventually,
        interval: None,
        operand,
    }) = formula.nodes().get(formula.root().index())
    else {
        return false;
    };
    matches!(
        formula.nodes().get(operand.index()),
        Some(FormulaNode::Holds { .. })
    )
}

fn is_origin_bounded_always_formula(
    claim: &fsl_semantics::check::CheckedProbabilisticClaim,
) -> bool {
    if !matches!(
        &claim.activation,
        fsl_semantics::check::ClaimActivation::Origin
    ) || !claim.fairness.is_empty()
    {
        return false;
    }
    let fsl_semantics::check::ProbForm::Probability {
        bound: Bound::AtLeast(_),
        event:
            Event::Formula {
                formula,
                timed_horizon: None,
                ..
            },
    } = &claim.form
    else {
        return false;
    };
    let formula = formula.formula();
    let Some(FormulaNode::Unary {
        operator: UnaryTemporal::Always,
        interval: Some(CheckedInterval::Steps(interval)),
        operand,
    }) = formula.nodes().get(formula.root().index())
    else {
        return false;
    };
    interval.lower() == 0
        && matches!(
            interval.upper(),
            filament_semantic_value::bound::TemporalUpper::Finite(_)
        )
        && matches!(
            formula.nodes().get(operand.index()),
            Some(FormulaNode::Holds { .. })
        )
}

struct EarlyBoundedRefutation<'a, 'p> {
    simulation: &'a ModelSimulationRequest<'p>,
    claim: &'a CheckedProbabilisticClaim,
    product: &'a ProbProduct,
    lower_product: &'a ProbProduct,
    monitor: Option<fsl_eval::automaton::Monitor<fsl_eval::automaton::PropertyAutomaton>>,
    limits: &'a crate::exact_probabilistic::ExactProbLimits,
    cancel: &'a Cancel,
    subject: SubjectLimits<'a>,
    tamper: Option<&'a dyn Fn(&mut ProbabilisticCounterexample)>,
    work: &'a WorkScope,
}

/// Settle a bounded-always refutation from only represented rejecting paths
/// of a partial product. The complete lower product selects one consistent
/// scheduler; it is never used as the source of counterexample paths.
#[implements("FR-203-AC-40")]
#[implements("FR-621-AC-37")]
fn try_early_bounded_always_refutation(
    request: EarlyBoundedRefutation<'_, '_>,
    accounting: &mut accounting::Capture,
) -> Option<EngineReport> {
    use crate::exact_probabilistic::{
        decide_measure_exact, produce_partial_rejecting_witness, FhObjective, FhResult,
        MonitorVerdict, PartialRejectingWitnessInput, ProductKind, WitnessError, WitnessScope,
    };

    let EarlyBoundedRefutation {
        simulation,
        claim,
        product,
        lower_product,
        monitor,
        limits,
        cancel,
        subject,
        tamper,
        work,
    } = request;
    record_work_checkpoint(ExactWorkPhase::EarlyRefutationSearch, work, false);
    let ProbForm::Probability {
        bound: Bound::AtLeast(threshold),
        event: Event::Formula { formula, .. },
    } = &claim.form
    else {
        return None;
    };
    let monitor = monitor?;

    let system = match ModelSystem::new_with_cancel(simulation.clone(), cancel) {
        Ok(system) => system,
        Err(failure) => return Some(build_refusal(ProductRefusal::Admission(failure), subject)),
    };
    let checker = match check_subject(simulation, cancel) {
        Some(Ok(checker)) => checker,
        Some(Err(failure)) => {
            return Some(build_refusal(ProductRefusal::Admission(failure), subject))
        }
        None => return Some(broken()),
    };
    let bindings = match claim_subject::claim_bindings(&system, claim) {
        Ok(bindings) => bindings,
        Err(error) => return Some(graph_failure_at_claim(error, limits, subject, Some(claim))),
    };
    // The existing checker API exposes one claim binding per witness. Keep
    // this shortcut to the single-binding product shape it can represent.
    if bindings.len() > 1 {
        return None;
    }

    // A bounded monitor's decided states are its complete terminal values.
    // The lower completion's synthetic reject sink is a solver device only.
    let document_limits = ProbabilityDocumentLimits::for_exact(limits, system.meter_limits());
    let mut budget = candidate::CandidateBudget::new(
        accounting::candidate(accounting, document_limits),
        work,
        cancel,
    );
    let mask_bytes = lower_product
        .states
        .len()
        .saturating_mul(std::mem::size_of::<Option<Rational>>())
        .saturating_add(product.states.len().saturating_mul(
            2 * std::mem::size_of::<bool>() + std::mem::size_of::<Option<usize>>(),
        ));
    if let Err(error) = budget.reserve(mask_bytes) {
        return Some(document_failure_at_claim(error, subject, claim));
    }
    for state in &product.states {
        if let Err(issue) =
            witness_charge(&mut budget.meter, &mut budget.retained, 0, limits, cancel)
        {
            return Some(settled(*issue, subject));
        }
        if state.pending.is_some() || state.accumulator.is_some() {
            return None;
        }
    }
    let mut terminal = vec![None; lower_product.states.len()];
    for (state, verdict) in &lower_product.decided {
        if let Err(issue) =
            witness_charge(&mut budget.meter, &mut budget.retained, 0, limits, cancel)
        {
            return Some(settled(*issue, subject));
        }
        let Some(value) = terminal.get_mut(state.index()) else {
            return Some(broken());
        };
        *value = Some(match verdict {
            MonitorVerdict::Accept => Rational::from_integer(1_i64.into()),
            MonitorVerdict::Reject => Rational::from_integer(0_i64.into()),
        });
    }
    let policy = if product.kind == ProductKind::Dtmc {
        vec![None; product.states.len()]
    } else {
        match decide_measure_exact(
            lower_product,
            &terminal,
            FhObjective::Min,
            accounting::rational_bits(accounting, limits.max_rational_bits),
            &mut budget.meter,
            &mut budget.retained,
            document_limits.storage_bytes,
        ) {
            Ok(FhResult::Exact { policy, .. }) => policy,
            Ok(FhResult::Bounds { .. } | FhResult::PrecisionBudget { .. }) => {
                return Some(rational_bits_limit(limits, subject));
            }
            Err(crate::exact_probabilistic::QualifiedFhError::Accounting(error)) => {
                return Some(document_failure_at_claim(
                    ProbabilityDocumentError::Accounting(error),
                    subject,
                    claim,
                ));
            }
            Err(crate::exact_probabilistic::QualifiedFhError::Storage { bound, actual }) => {
                return Some(document_failure_at_claim(
                    ProbabilityDocumentError::Limit {
                        limit: fsl_replay::ProbabilityDocumentLimit::StorageBytes,
                        bound,
                        actual,
                    },
                    subject,
                    claim,
                ));
            }
            Err(crate::exact_probabilistic::QualifiedFhError::RationalBits { bound, actual }) => {
                return Some(document_failure_at_claim(
                    ProbabilityDocumentError::Limit {
                        limit: fsl_replay::ProbabilityDocumentLimit::RationalBits,
                        bound,
                        actual,
                    },
                    subject,
                    claim,
                ));
            }
            Err(crate::exact_probabilistic::QualifiedFhError::Graph(
                crate::exact_probabilistic::FhError::Cancelled(cause),
            )) => return Some(settled(ExactProbBuildIssue::Cancelled(cause), subject)),
            Err(crate::exact_probabilistic::QualifiedFhError::Graph(_)) => return None,
        }
    };
    if policy.len() < product.states.len() {
        return Some(broken());
    }

    let context = match claim_subject::monitor_context(
        claim,
        bindings.first().map(|binding| &binding.reference),
    ) {
        Ok(context) => context,
        Err(error) => return Some(graph_failure_at_claim(error, limits, subject, Some(claim))),
    };
    let qualified_monitor = match fsl_eval::automaton::QualifiedBoundedMonitor::from_monitor(
        &formula.formula().evaluator_view(),
        &context,
        monitor,
        limits.model.max_automaton_states,
    ) {
        Ok(monitor) => monitor,
        Err(error) => return Some(bounded_monitor_failure(error, subject, claim)),
    };

    let mut rejecting = vec![false; product.states.len()];
    let mut stopped = vec![false; product.states.len()];
    for (state, verdict) in &product.decided {
        if let Err(issue) =
            witness_charge(&mut budget.meter, &mut budget.retained, 0, limits, cancel)
        {
            return Some(settled(*issue, subject));
        }
        let (Some(reject), Some(stop)) = (
            rejecting.get_mut(state.index()),
            stopped.get_mut(state.index()),
        ) else {
            return Some(broken());
        };
        *reject = *verdict == MonitorVerdict::Reject;
        *stop = true;
    }
    let past = Rational::from_integer(1_i64.into()).sub(threshold);
    let mut producer_issue = None;
    for (_, instance, initial) in &product.initial {
        let binding = match instance.as_ref() {
            Some(instance) => bindings
                .iter()
                .find(|binding| &binding.instance == instance),
            None => bindings.first(),
        };
        if !bindings.is_empty() && binding.is_none() {
            return Some(broken());
        }
        let reference = binding.map(|binding| &binding.reference);
        let witness_monitor = &qualified_monitor;
        let mut post_state_error = None;
        let witness = {
            let mut control = |charge: crate::exact_probabilistic::WitnessWork<'_>| {
                let result = witness_payload_bytes(charge, &system, |state| {
                    match keys::model_state_key(reference, &state.model, limits.document, cancel) {
                        Ok(key) => Ok(key.as_bytes().len()),
                        Err(error) => {
                            post_state_error = Some(error);
                            Err(Box::new(ExactProbBuildIssue::BrokenInvariant))
                        }
                    }
                })
                .and_then(|bytes| {
                    witness_charge(
                        &mut budget.meter,
                        &mut budget.retained,
                        bytes,
                        limits,
                        cancel,
                    )
                });
                result.map_err(|issue| {
                    producer_issue = Some(issue);
                    WitnessError::InvalidState
                })
            };
            produce_partial_rejecting_witness(
                PartialRejectingWitnessInput {
                    product,
                    policy_product: lower_product,
                    policy: &policy,
                    scope: match &claim.scheduler {
                        ProbScheduler::Every => WitnessScope::EveryScheduler,
                        ProbScheduler::Workload(_) => WitnessScope::Workload,
                    },
                    initial: *initial,
                    rejecting: &rejecting,
                    stopped: &stopped,
                    past: &past,
                    limits,
                },
                &mut control,
            )
        };
        if let Some(error) = post_state_error.take() {
            return Some(document_failure_at_claim(error, subject, claim));
        }
        if let Some(issue) = producer_issue.take() {
            return Some(settled(*issue, subject));
        }
        let witness = match witness {
            Ok(Some(witness)) => witness,
            Ok(None) => continue,
            Err(WitnessError::Limit { limit, value }) => {
                return Some(settled(
                    ExactProbBuildIssue::Limit { limit, value },
                    subject,
                ));
            }
            Err(_) => return None,
        };
        record_work_checkpoint(ExactWorkPhase::EarlyRefutationSearch, work, true);
        let report = replay_produced_witness(ReplayProducedWitness {
            system: &system,
            checker: &checker,
            claim,
            product,
            produced: witness,
            initial: *initial,
            binding: reference,
            monitor: Some(witness_monitor),
            limits,
            cancel,
            subject,
            tamper,
            producer_meter: budget.meter,
            producer_storage: budget.retained,
            work,
            accounting,
        });
        return match report {
            EngineReport::Exact(report)
                if matches!(
                    *report,
                    ExactReport::ReplayParity | ExactReport::ReplayRefused
                ) =>
            {
                None
            }
            report => Some(report),
        };
    }
    record_work_checkpoint(ExactWorkPhase::EarlyRefutationSearch, work, true);
    None
}

#[track_caller]
fn broken() -> EngineReport {
    EngineReport::Refused(Refusal::Failed(BROKEN))
}

fn is_nested_timed_profile(formula: &fsl_semantics::check::CheckedTemporalFormula) -> bool {
    let nodes = formula.formula().nodes();
    let Some(FormulaNode::Unary {
        operator: UnaryTemporal::Eventually,
        interval: Some(CheckedInterval::Timed(outer)),
        operand,
    }) = nodes.get(formula.formula().root().index())
    else {
        return false;
    };
    let Some(FormulaNode::Unary {
        operator: UnaryTemporal::Always,
        interval: Some(CheckedInterval::Timed(inner)),
        operand: atom,
    }) = nodes.get(operand.index())
    else {
        return false;
    };
    outer.upper().is_some()
        && outer.lower_closed()
        && outer.upper_closed()
        && inner.upper().is_some_and(|upper| upper == inner.lower())
        && inner.lower_closed()
        && inner.upper_closed()
        && matches!(nodes.get(atom.index()), Some(FormulaNode::Holds { .. }))
}

/// A dense exact linear system that would not fit the working-storage ceiling:
/// the run stopped at `certificate_check.max_working_bytes` before building it.
fn working_bytes_limit(
    limits: &crate::exact_probabilistic::ExactProbLimits,
    subject: SubjectLimits<'_>,
) -> EngineReport {
    settled(
        ExactProbBuildIssue::Limit {
            limit: ModelCheckLimit::CertificateMaxWorkingBytes,
            value: limits.document.storage_bytes,
        },
        subject,
    )
}

/// Settle failures from the shared finite-horizon solver.
fn bounded_solve_failure(
    error: FhError,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    subject: SubjectLimits<'_>,
) -> EngineReport {
    match error {
        FhError::PolicyIterationLimit => settled(
            ExactProbBuildIssue::Limit {
                limit: ModelCheckLimit::ExactProbMaxPolicyIterations,
                value: limits.max_policy_iterations,
            },
            subject,
        ),
        FhError::MaxWorkingBytes => working_bytes_limit(limits, subject),
        FhError::Cancelled(cause) => settled(ExactProbBuildIssue::Cancelled(cause), subject),
        _ => broken(),
    }
}

/// A product `max_states` cut short whose explored prefix settles nothing: the
/// run stopped at the caller's state budget (FR-203).
fn max_states_limit(
    limits: &crate::exact_probabilistic::ExactProbLimits,
    subject: SubjectLimits<'_>,
) -> EngineReport {
    settled(
        ExactProbBuildIssue::Limit {
            limit: ModelCheckLimit::ExactProbMaxStates,
            value: u64::try_from(limits.model.limits.max_states).unwrap_or(u64::MAX),
        },
        subject,
    )
}

/// A finite-horizon solve that held its probabilities only as outward-rounded
/// intervals for a form whose interval is not certified: the certificate carries
/// exact rationals, so the run stopped at the caller's `max_rational_bits`.
fn rational_bits_limit(
    limits: &crate::exact_probabilistic::ExactProbLimits,
    subject: SubjectLimits<'_>,
) -> EngineReport {
    settled(
        ExactProbBuildIssue::Limit {
            limit: ModelCheckLimit::ExactProbMaxRationalBits,
            value: limits.max_rational_bits,
        },
        subject,
    )
}

/// Settle an unsupported checker-graph shape at the selected claim's form
/// occurrence. A source-only claim has no FR-331 occurrence to write, so it
/// remains an invariant failure instead of receiving a misleading span locus.
#[implements(
    "FR-201-AC-87",
    "FR-203-AC-18",
    "FR-203-AC-19",
    "FR-203-AC-21",
    "FR-203-AC-22"
)]
pub(super) fn graph_failure_at_claim(
    error: ExactProbabilityGraphError,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    subject: SubjectLimits<'_>,
    claim: Option<&fsl_semantics::check::CheckedProbabilisticClaim>,
) -> EngineReport {
    if let Some(report) = unsupported_graph_failure(&error, claim) {
        return report;
    }

    let configured = |bound: usize| u64::try_from(bound).unwrap_or(u64::MAX);
    match error {
        ExactProbabilityGraphError::Cancelled(cause) => {
            settled(ExactProbBuildIssue::Cancelled(cause), subject)
        }
        ExactProbabilityGraphError::LimitReached => settled(
            ExactProbBuildIssue::Limit {
                limit: ModelCheckLimit::ExactProbMaxStates,
                value: configured(limits.model.limits.max_states),
            },
            subject,
        ),
        ExactProbabilityGraphError::EdgeLimitReached | ExactProbabilityGraphError::TooManyEdges => {
            settled(
                ExactProbBuildIssue::Limit {
                    limit: ModelCheckLimit::ExactProbMaxTransitions,
                    value: configured(limits.model.limits.max_transitions),
                },
                subject,
            )
        }
        ExactProbabilityGraphError::Cycle
        | ExactProbabilityGraphError::UnsupportedDraw
        | ExactProbabilityGraphError::UnsupportedInitial
        | ExactProbabilityGraphError::UnsupportedBinding
        | ExactProbabilityGraphError::UnsupportedClaimForm => not_yet(),
        ExactProbabilityGraphError::NoInitialState => {
            EngineReport::Exact(Box::new(ExactReport::NoInitialState))
        }
        ExactProbabilityGraphError::NoInstance => {
            EngineReport::Exact(Box::new(ExactReport::NoInstance))
        }
        ExactProbabilityGraphError::RequiresBound => EngineReport::Refused(Refusal::RequiresBound),
        ExactProbabilityGraphError::ExtentLimit => EngineReport::Refused(Refusal::Incomplete(
            fsl_replay::IncompleteCause::ResourceExhausted,
        )),
        ExactProbabilityGraphError::AutomatonStateLimit { limit } => settled(
            ExactProbBuildIssue::Limit {
                limit: ModelCheckLimit::ExactProbMaxAutomatonStates,
                value: limit,
            },
            subject,
        ),
        ExactProbabilityGraphError::NativeConstruction(stop) => {
            EngineReport::Refused(super::items::native_construction(stop))
        }
        ExactProbabilityGraphError::ExpansionRefused
        | ExactProbabilityGraphError::ConflictingIdentity => not_yet(),
        ExactProbabilityGraphError::MissingSuccessor
        | ExactProbabilityGraphError::InvalidDigitalKey
        | ExactProbabilityGraphError::ClaimNotBound
        // A claim identity carries no declared domains, so it never repeats one.
        | ExactProbabilityGraphError::ClaimIdentity(
            fsl_package::ObligationIdentityError::DuplicateDomainKey,
        ) => broken(),
        ExactProbabilityGraphError::ClaimIdentity(
            fsl_package::ObligationIdentityError::ClaimOrdinalOutOfRange { ordinal },
        ) => {
            let mut detail = serde_json::Map::new();
            detail.insert(
                "identity_error".to_owned(),
                serde_json::Value::String("claim-ordinal-out-of-range".to_owned()),
            );
            detail.insert("ordinal".to_owned(), serde_json::Value::from(ordinal));
            EngineReport::Refused(Refusal::failed_with_detail(BROKEN, detail))
        }
    }
}

#[implements("FR-203-AC-18", "FR-203-AC-19", "FR-203-AC-21", "FR-203-AC-22")]
fn unsupported_graph_failure(
    error: &ExactProbabilityGraphError,
    claim: Option<&fsl_semantics::check::CheckedProbabilisticClaim>,
) -> Option<EngineReport> {
    let unsupported_form = match error {
        ExactProbabilityGraphError::Cycle => Some("cycle-product"),
        ExactProbabilityGraphError::UnsupportedDraw => Some("multi-state-draw"),
        ExactProbabilityGraphError::UnsupportedBinding => Some("over-binding"),
        ExactProbabilityGraphError::UnsupportedClaimForm => {
            claim.map(|claim| claim_form_name(&claim.form))
        }
        _ => None,
    };
    if let Some(form) = unsupported_form {
        let Some(claim) = claim else {
            return Some(not_yet());
        };
        let Some(occurrence) = claim.occurrence() else {
            return Some(broken());
        };
        let Ok(locus) = fsl_replay::claim_locus_wire(occurrence) else {
            return Some(broken());
        };
        let mut detail = serde_json::Map::new();
        detail.insert("claim".to_owned(), claim.name.clone().into());
        detail.insert("form".to_owned(), form.into());
        detail.insert("locus".to_owned(), locus);
        return Some(EngineReport::Refused(Refusal::unsupported_with_detail(
            NOT_YET, detail,
        )));
    }
    None
}

/// Map an exact graph refusal when the caller has no selected-claim context,
/// including the FR-875 per-instance adapter whose boundary remains generic.
pub(super) fn graph_failure(
    error: ExactProbabilityGraphError,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    subject: SubjectLimits<'_>,
) -> EngineReport {
    graph_failure_at_claim(error, limits, subject, None)
}

/// Stable wire spelling for an exact claim form, used in typed refusal detail.
#[implements("FR-203-AC-22")]
fn claim_form_name(form: &ProbForm) -> &'static str {
    match form {
        ProbForm::Probability { .. } => "probability",
        ProbForm::Quantile { .. } => "quantile",
        ProbForm::MeanOfFraction { .. } => "mean-of-fraction",
        ProbForm::LongRunFraction { .. } => "long-run-fraction",
        ProbForm::Reach { .. } => "reachability",
        ProbForm::ExpectedReward { .. } => "expected-reward",
        ProbForm::MeanTime { .. } => "mean-time",
    }
}

/// How a failed qualified bounded monitor settles: a formula outside the
/// admitted shape is `not-yet-implemented`, the monitor's state budget is the
/// product's `max_automaton_states` (as the product build reports it), and any
/// other refusal is the engine's.
fn bounded_monitor_failure(
    error: fsl_eval::automaton::QualifiedBoundedError,
    subject: SubjectLimits<'_>,
    claim: &fsl_semantics::check::CheckedProbabilisticClaim,
) -> EngineReport {
    use fsl_eval::automaton::QualifiedBoundedError;
    match error {
        QualifiedBoundedError::Translation(_) => unsupported_graph_failure(
            &ExactProbabilityGraphError::UnsupportedClaimForm,
            Some(claim),
        )
        .unwrap_or_else(not_yet),
        QualifiedBoundedError::Automaton(error) => build_refusal(
            crate::exact_probabilistic::automaton_refusal(error),
            subject,
        ),
        QualifiedBoundedError::Key(_) => broken(),
    }
}

/// Dyadic refinement reached its maximum precision with the threshold still inside
/// `[lower, upper]`.
#[implements("FR-203-AC-2")]
fn precision_budget(lower: Rational, upper: Rational, subject: SubjectLimits<'_>) -> EngineReport {
    settled(
        ExactProbBuildIssue::PrecisionBudget { lower, upper },
        subject,
    )
}

fn settled(issue: ExactProbBuildIssue, subject: SubjectLimits<'_>) -> EngineReport {
    match fsl_replay::settle_exact_prob_build_issue(issue, subject) {
        Ok(record) => EngineReport::Exact(Box::new(ExactReport::Settled(record))),
        Err(issue) => EngineReport::Refused(super::items::native_exact_build_issue(issue)),
    }
}

#[implements(
    "FR-203-AC-18",
    "FR-203-AC-19",
    "FR-203-AC-21",
    "FR-203-AC-22",
    "FR-203-AC-29",
    "FR-203-AC-30",
    "FR-203-AC-31",
    "FR-203-AC-32"
)]
#[implements("FR-204-AC-1", "FR-204-AC-21")]
#[implements("FR-203-AC-27")]
#[implements("FR-875-AC-11")]
#[implements("FSpec-FR-421-AC-8")]
#[implements("FR-940-AC-39")]
#[implements("FR-621-AC-37")]
fn run_timed(
    request: ProductRequest<'_>,
    cancel: &Cancel,
    decided: Option<bool>,
    tamper: Option<&dyn Fn(&mut ExactProbabilityCertificate)>,
    tamper_witness: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
    accounting: &mut accounting::Capture,
) -> EngineReport {
    let claim = request.claim;
    let simulation = request.subject.simulation.clone();
    let Some(probabilistic) = simulation.input.source_probabilistic else {
        return not_yet();
    };
    let limits = request.limits;
    let meter = simulation.meter;
    let subject = SubjectLimits {
        expansion: simulation.expansion,
        meter: &meter,
    };
    let window = crate::exact_probabilistic::is_window_claim(claim);
    let mean = crate::exact_probabilistic::is_window_mean(claim);
    let bound = match &claim.form {
        ProbForm::Probability {
            bound,
            event:
                Event::Formula {
                    formula,
                    timed_horizon,
                    ..
                },
        } if timed_horizon.is_some() || is_nested_timed_profile(formula) => bound,
        ProbForm::Probability { bound, .. } | ProbForm::MeanOfFraction { bound, .. } if window => {
            bound
        }
        ProbForm::Probability {
            bound,
            event:
                Event::Compare {
                    measure:
                        fsl_semantics::check::BoundedMeasure::Steps {
                            timed_within: Some(_),
                            ..
                        }
                        | fsl_semantics::check::BoundedMeasure::Elapsed { .. },
                    ..
                },
        } => bound,
        _ => return not_yet(),
    };
    let document_limits = ProbabilityDocumentLimits::for_exact(&limits, meter);
    let interval_limits = ProbabilityDocumentLimits::for_interval(&limits, meter);
    let work = WorkScope::new(meter);
    let admitted = ModelSystem::new_with_cancel(simulation.clone(), cancel);
    let checker = check_subject(&simulation, cancel);
    if let Some(cause) = cancel.tripped() {
        return settled(ExactProbBuildIssue::Cancelled(cause), subject);
    }
    let system = match admitted {
        Ok(system) => system,
        Err(failure) => return build_refusal(ProductRefusal::Admission(failure), subject),
    };
    let checker = match checker {
        Some(Ok(checker)) => checker,
        Some(Err(failure)) => return build_refusal(ProductRefusal::Admission(failure), subject),
        None => return broken(),
    };
    let timed = match fsl_eval::simulation::model::TimedSystem::for_subject(&system, &claim.subject)
    {
        Ok(timed) => timed,
        Err(refusal) => return EngineReport::Refused(subject_refusal(&refusal)),
    };
    let region = match region_of(decided, &system, &timed, claim, &limits, cancel, accounting) {
        Ok(region) => region,
        Err(stop) => return settled(stop_issue(stop), subject),
    };
    // FR-204 "Time-window measures", pending QSL-3683: only the digital
    // product is decided here, and under a workload only with every delay
    // given. A fairness set and mixed delays are never digital (FR-204
    // "Route").
    let timed_steps_each = matches!(
        claim.activation,
        fsl_semantics::check::ClaimActivation::Each { .. }
    ) && matches!(
        &claim.form,
        ProbForm::Probability {
            event: Event::Compare {
                measure: fsl_semantics::check::BoundedMeasure::Steps {
                    timed_within: Some(_),
                    ..
                },
                ..
            },
            ..
        }
    );
    // QSL-3683 F2: a workload over free delays only is decided (the scheduler
    // picks the delay, FR-204-AC-54); mixed given and free delays stay pending.
    let free_under_workload = matches!(claim.scheduler, ProbScheduler::Workload(_))
        && !crate::exact_probabilistic::every_delay_given(&system, claim)
        && !crate::exact_probabilistic::every_delay_free(&system, claim);
    let free_timed_steps =
        timed_steps_each && !crate::exact_probabilistic::every_delay_given(&system, claim);
    if window && (region || free_under_workload || free_timed_steps) {
        return not_yet();
    }
    // An elapsed event over a region product has no checked certificate
    // (FR-204 "Pending QSL-3683" names the measure forms; the event's
    // certificate is digital only, FR-921).
    let elapsed_event = matches!(
        &claim.form,
        ProbForm::Probability {
            event: Event::Compare {
                measure: fsl_semantics::check::BoundedMeasure::Elapsed { .. },
                ..
            },
            ..
        }
    );
    if elapsed_event && region {
        return not_yet();
    }
    let route = if region {
        TimedProbabilityRoute::Region
    } else {
        TimedProbabilityRoute::Digital
    };
    let certificate_scale =
        match crate::exact_probabilistic::timed_certificate_scale(&system, &timed, claim, region) {
            Ok(scale) => scale,
            Err(refusal) => return build_refusal(refusal, subject),
        };
    let product_request = ProductRequest {
        subject: request.subject,
        claim,
        limits,
    };
    let built = match build_retaining_monitor_routed(
        accounting::timed_product(accounting, product_request),
        work.clone(),
        region,
        cancel,
    ) {
        Ok(built) => built,
        Err(refusal) => return build_refusal(refusal, subject),
    };
    let (built, monitor) = built;
    accounting::built(accounting, &built);
    let product = match built {
        ProbBuild::Built(product) => product,
        ProbBuild::ActivationFrontier { .. } => return not_yet(),
        ProbBuild::Partial { .. } => return not_yet(),
        ProbBuild::Undefined(path) => {
            return undefined::run(
                simulation,
                claim,
                path,
                monitor,
                &limits,
                cancel,
                subject,
                tamper_witness,
                &work,
                accounting,
            );
        }
    };
    let starts: Vec<_> = product.initial.iter().map(|(_, _, state)| *state).collect();
    if starts.is_empty() {
        return EngineReport::Exact(Box::new(ExactReport::NoInitialState));
    }
    let mut interval: Option<Interval> = None;
    let decided = if mean {
        // A window fraction's decided states pay their sums' `t/T`, kept in
        // the key; a time-lock before the window completes pays 0.
        let mut terminal = vec![None; product.states.len()];
        for (state, verdict) in &product.decided {
            let value = match verdict {
                crate::exact_probabilistic::MonitorVerdict::Reject => {
                    Rational::from_integer(0_i64.into())
                }
                crate::exact_probabilistic::MonitorVerdict::Accept => {
                    match &product.states[state.index()].accumulator {
                        Some(crate::exact_probabilistic::Accumulator::WeightedFraction {
                            true_sum,
                            total_sum,
                        }) => match true_sum.div(total_sum) {
                            Some(value) => value,
                            // The build settled a zero-weight window as an undefined
                            // path before this product existed.
                            None => return broken(),
                        },
                        _ => return broken(),
                    }
                }
            };
            terminal[state.index()] = Some(value);
        }
        crate::exact_probabilistic::decide_terminal_values(
            &product,
            &terminal,
            bound,
            accounting::bounded_solver(accounting, &limits),
            cancel,
        )
    } else {
        decide_bounded_event(
            &product,
            bound,
            accounting::bounded_solver(accounting, &limits),
            cancel,
        )
    };
    let (values, policy) = match decided {
        Ok(FhResult::Exact { values, policy }) => (values, policy),
        Ok(FhResult::Bounds {
            lower,
            upper,
            precision_bits,
            policy,
        }) => {
            let values = lower.iter().map(|end| end.rational()).collect();
            interval = Some(Interval {
                lower,
                upper,
                precision_bits,
                method: fsl_replay::BoundsMethod::BackwardInduction { precision_bits },
            });
            (values, policy)
        }
        Ok(FhResult::PrecisionBudget { lower, upper, .. }) => {
            return precision_budget(lower.rational(), upper.rational(), subject);
        }
        // A product with an instance that never activates leaves dead ends the
        // solver cannot value; the per-instance documents price such a claim.
        Err(error)
            if timed_steps_each
                && !matches!(
                    error,
                    FhError::Cancelled(_)
                        | FhError::PolicyIterationLimit
                        | FhError::MaxWorkingBytes
                ) =>
        {
            return not_yet();
        }
        Err(error) => return bounded_solve_failure(error, &limits, subject),
    };
    let each = matches!(
        claim.activation,
        fsl_semantics::check::ClaimActivation::Each { .. }
    );
    let start_values = starts
        .iter()
        .filter_map(|start| values.get(start.index()).map(|value| (*start, value)))
        .collect::<Vec<_>>();
    if start_values.len() != starts.len() {
        return broken();
    }
    let holds_at = |start: crate::exact_probabilistic::ProbStateId| {
        let value = values.get(start.index())?;
        Some(match (&interval, bound) {
            (Some(interval), Bound::AtMost(threshold)) => interval
                .upper
                .get(start.index())
                .is_some_and(|end| end.rational() <= *threshold),
            (Some(interval), Bound::AtLeast(threshold)) => interval
                .lower
                .get(start.index())
                .is_some_and(|end| end.rational() >= *threshold),
            (_, Bound::AtLeast(threshold)) => value >= threshold,
            (None, Bound::AtMost(threshold)) => value <= threshold,
        })
    };
    let adverse_start = match bound {
        Bound::AtLeast(_) => start_values
            .iter()
            .min_by(|(_, left), (_, right)| left.cmp(right)),
        Bound::AtMost(_) => start_values
            .iter()
            .max_by(|(_, left), (_, right)| left.cmp(right)),
    };
    let selected_start = if each {
        starts
            .iter()
            .copied()
            .find(|start| holds_at(*start) == Some(false))
            .or_else(|| adverse_start.map(|(start, _)| *start))
    } else {
        adverse_start.map(|(start, _)| *start)
    };
    let Some(start) = selected_start else {
        return broken();
    };
    // Every admitted product root must meet the claim. Bounds use the adverse
    // endpoint at each root and then the claim's global extremum.
    let holds = starts.iter().all(|start| holds_at(*start) == Some(true));

    // A holding on-each timed Steps claim would need a Proved certificate the
    // checker rebuilds per activation; only replayable refutations are supported.
    if timed_steps_each && each && holds && tamper.is_none() {
        return not_yet();
    }
    let values = values
        .into_iter()
        .map(ExtRational::Finite)
        .collect::<Vec<_>>();
    let identity = match claim_subject::claim_identity(claim) {
        Ok(identity) => identity,
        Err(error) => return graph_failure_at_claim(error, &limits, subject, Some(claim)),
    };
    let binding = match claim_binding(&system, claim) {
        Ok(binding) => binding,
        Err(error) => return graph_failure_at_claim(error, &limits, subject, Some(claim)),
    };
    // A set `tamper` (test support) builds the certificate of the claim's own
    // graph even where the bound fails, so a test can alter it and show the
    // checker rejecting it; unset, a failed bound is refuted as always.
    if !holds && tamper.is_none() {
        // FR-202: `Bounds` never becomes a bounded refutation, so the exact
        // budget is what stopped the run.
        if interval.is_some() {
            return rational_bits_limit(&limits, subject);
        }
        // A mean, and an event over a product with a zero-delay cycle (whose
        // path set has no finite price), refute by their subsystem document.
        if mean || (window && has_cycle(&product)) {
            let mut targets = if mean {
                Vec::new()
            } else {
                product
                    .decided
                    .iter()
                    .filter(|(_, verdict)| {
                        *verdict == crate::exact_probabilistic::MonitorVerdict::Accept
                    })
                    .filter_map(|(state, _)| {
                        product.states[state.index()].certificate_state.clone()
                    })
                    .collect::<Vec<_>>()
            };
            targets.sort();
            targets.dedup();
            return refute_window_subsystem(RefuteWindowSubsystem {
                system: &system,
                checker: &checker,
                claim,
                identity: &identity,
                product: &product,
                start,
                bound,
                targets,
                binding: binding.as_ref().map(|binding| &binding.reference),
                values: &values,
                policy: &policy,
                objective: TimedProbabilityObjective {
                    route,
                    unit: timed.source().unit_node.clone(),
                    scale: certificate_scale,
                    form: TimedProbabilityForm::TimeWindowMeasure,
                    chain: None,
                },
                limits: &limits,
                cancel,
                subject,
                tamper: tamper_witness,
                work: &work,
                accounting,
            });
        }
        return replay_timed_refutation(
            &system,
            &checker,
            claim,
            &product,
            &policy,
            start,
            bound,
            binding.as_ref().map(|binding| &binding.reference),
            &limits,
            cancel,
            subject,
            tamper_witness,
            &work,
            accounting,
        );
    }
    let mut targets = product
        .decided
        .iter()
        .filter(|(_, verdict)| *verdict == crate::exact_probabilistic::MonitorVerdict::Accept)
        .filter_map(|(state, _)| product.states[state.index()].certificate_state.clone())
        .collect::<Vec<_>>();
    if mean {
        // A mean's terminals are values, not an event's targets.
        targets.clear();
    }
    targets.sort();
    targets.dedup();
    // A workload leaves the scheduler no choice when the product is a chain
    // and the delay choices of FR-204 otherwise; the checker's own graph
    // decides which the document states, so the other spelling is the one
    // retry, and only when the checker names the spelling as the mismatch (a
    // route, unit, scale, form or target mismatch is a different error).
    let residual = match bound {
        Bound::AtLeast(_) => ProbabilityObjective::WorkloadMinimum,
        Bound::AtMost(_) => ProbabilityObjective::WorkloadMaximum,
    };
    let candidates = match &claim.scheduler {
        ProbScheduler::Every => vec![match bound {
            Bound::AtLeast(_) => ProbabilityObjective::Minimum,
            Bound::AtMost(_) => ProbabilityObjective::Maximum,
        }],
        ProbScheduler::Workload(_)
            if product.kind == crate::exact_probabilistic::ProductKind::Dtmc =>
        {
            vec![ProbabilityObjective::Workload, residual]
        }
        ProbScheduler::Workload(_) => vec![residual, ProbabilityObjective::Workload],
    };
    // Write `certificate` as an exact document, or as `side`'s end of an
    // interval, and have the checker accept or reject it.
    let verify = |certificate: &ExactProbabilityCertificate,
                  side: Option<fsl_replay::SubsystemBoundKind>,
                  limits: ProbabilityDocumentLimits| {
        let mut optimization = candidates[0];
        let mut checked = Err(ProbabilityDocumentError::OptimizationMismatch);
        for candidate in candidates.iter().copied() {
            optimization = candidate;
            let document = ProbabilityCertificateDocument {
                cyclic_dtmc: false,
                identity: identity.clone(),
                targets: targets.clone(),
                event: None,
                failures: Vec::new(),
                reward: None,
                optimization,
                timed: Some(TimedProbabilityObjective {
                    route,
                    unit: timed.source().unit_node.clone(),
                    scale: certificate_scale,
                    form: match &claim.form {
                        ProbForm::Probability {
                            event:
                                Event::Compare {
                                    measure: fsl_semantics::check::BoundedMeasure::Elapsed { .. },
                                    ..
                                },
                            ..
                        } => TimedProbabilityForm::BoundedMeasure,
                        _ if window => TimedProbabilityForm::TimeWindowMeasure,
                        _ if crate::exact_probabilistic::timed_window_form(claim) => {
                            TimedProbabilityForm::BoundedWindow
                        }
                        _ => TimedProbabilityForm::Deadline,
                    },
                    chain: None,
                }),
                values: certificate.values.clone(),
                ranking: Vec::new(),
                policy: None,
            };
            checked = (|| {
                let bytes = match side {
                    Some(side) => fsl_replay::write_value_bounds_certificate(
                        &document,
                        side,
                        bound_members::members(
                            bound_members::Base {
                                timed: true,
                                fair: false,
                                reward: false,
                                optimization,
                            },
                            side,
                        )?,
                        limits,
                        cancel,
                    )?,
                    None => write_probability_certificate(&document, limits, cancel)?,
                };
                checker.check_document_as_with_work_scope(
                    probabilistic.claims(),
                    &identity,
                    &bytes,
                    side.map_or(fsl_replay::CertificateRole::Claim, |side| {
                        interval_role(side, bound)
                    }),
                    limits,
                    cancel,
                    &work,
                )
            })();
            if !matches!(checked, Err(ProbabilityDocumentError::OptimizationMismatch)) {
                break;
            }
        }
        (checked, optimization)
    };
    let extremum_of = |optimization| match optimization {
        ProbabilityObjective::Minimum | ProbabilityObjective::WorkloadMinimum => {
            Some(Extremum::Min)
        }
        ProbabilityObjective::Maximum | ProbabilityObjective::WorkloadMaximum => {
            Some(Extremum::Max)
        }
        ProbabilityObjective::Workload => None,
    };
    if let Some(first) = interval {
        return raise_until_accepted(
            &product,
            bound,
            &limits,
            cancel,
            first,
            |interval, accounting| {
                let mut extremum = None;
                let mut documents = Vec::with_capacity(2);
                for (side, ends) in [
                    (fsl_replay::SubsystemBoundKind::Lower, &interval.lower),
                    (fsl_replay::SubsystemBoundKind::Upper, &interval.upper),
                ] {
                    let ends = ends
                        .iter()
                        .map(|end| ExtRational::Finite(end.rational()))
                        .collect::<Vec<_>>();
                    let mut certificate = match certificate_of(
                        &product,
                        None,
                        &ends,
                        accounting::io(
                            accounting,
                            fsl_replay::ProbabilityDocumentIoLimits {
                                bytes: document_limits.bytes,
                                storage_bytes: document_limits.storage_bytes,
                            },
                        ),
                        cancel,
                    ) {
                        Ok(certificate) => certificate,
                        Err(error) => return Ok(document_failure_at_claim(error, subject, claim)),
                    };
                    if let Some(tamper) = tamper {
                        tamper(&mut certificate);
                    }
                    let (checked, optimization) = verify(
                        &certificate,
                        Some(side),
                        accounting::document(accounting, interval_limits),
                    );
                    if interval_role(side, bound) == fsl_replay::CertificateRole::Claim {
                        extremum = extremum_of(optimization);
                    }
                    documents.push(checked.map(|check| (certificate, check)));
                }
                let mut documents = documents.into_iter();
                let (Some(lower), Some(upper)) = (documents.next(), documents.next()) else {
                    return Ok(broken());
                };
                finish_interval(
                    IntervalSettlement {
                        bound,
                        limits: &limits,
                        claim,
                        lower,
                        upper,
                        binding: binding.as_ref(),
                        extremum,
                        method: interval.method,
                    },
                    subject,
                    &system,
                    cancel,
                )
            },
            accounting,
        );
    }
    let mut certificate = match certificate_of(
        &product,
        None,
        &values,
        accounting::io(
            accounting,
            fsl_replay::ProbabilityDocumentIoLimits {
                bytes: document_limits.bytes,
                storage_bytes: document_limits.storage_bytes,
            },
        ),
        cancel,
    ) {
        Ok(certificate) => certificate,
        Err(error) => return document_failure_at_claim(error, subject, claim),
    };
    if let Some(tamper) = tamper {
        tamper(&mut certificate);
    }
    let (checked, optimization) = verify(
        &certificate,
        None,
        accounting::document(accounting, document_limits),
    );
    proof_output(
        checked_report_at_claim(
            checked,
            certificate,
            binding,
            extremum_of(optimization),
            subject,
            claim,
        ),
        &system,
        cancel,
    )
}

/// Build the independently checkable inner timed-window certificate for one
/// activation root of an `on each` instance. The caller supplies the already
/// admitted model, the root's timed state, and its instance binding; this
/// helper does not re-admit the source or choose activation mass.
#[implements("FR-204-AC-57")]
#[implements("FR-204-AC-59")]
#[allow(
    clippy::too_many_arguments,
    reason = "each parameter is a distinct input of this one call; a bundling struct would only rename them"
)]
#[implements("FR-621-AC-37")]
pub(super) fn on_each_window_document(
    system: &ModelSystem<'_>,
    timed: TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    item: &fsl_package::ObligationIdentity,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    document_limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    start: fsl_eval::simulation::model::TimedState,
    binding: (fsl_eval::model_subject::ModelInstance, ObjectReference),
    accounting: &mut accounting::Capture,
) -> Result<(Vec<u8>, ProbabilityProductKey, Rational), ProbabilityDocumentError> {
    let build_failure = |refusal: ProductRefusal| match refusal {
        ProductRefusal::Document(error) => *error,
        _ => ProbabilityDocumentError::Unsupported,
    };
    let unit = timed.source().unit_node.clone();
    let scale = crate::exact_probabilistic::timed_certificate_scale(system, &timed, claim, false)
        .map_err(build_failure)?;
    let built = crate::exact_probabilistic::build_digital_from_timed_roots(
        system,
        timed,
        claim,
        accounting::timed_model(accounting, limits),
        cancel,
        Some(false),
        crate::exact_probabilistic::TimedRoots {
            states: vec![start],
            binding,
        },
    )
    .map_err(build_failure)?;
    accounting::built(accounting, &built);
    let ProbBuild::Built(product) = built else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    let [(_, _, initial)] = product.initial.as_slice() else {
        return Err(ProbabilityDocumentError::Malformed);
    };
    let window_initial = product.states[initial.index()]
        .certificate_state
        .clone()
        .ok_or(ProbabilityDocumentError::Malformed)?;
    let bound = match &claim.form {
        ProbForm::Probability { bound, .. } | ProbForm::MeanOfFraction { bound, .. } => bound,
        _ => return Err(ProbabilityDocumentError::Unsupported),
    };
    let mean = crate::exact_probabilistic::is_window_mean(claim);
    let solved = if mean {
        let mut terminal = vec![None; product.states.len()];
        for (state, verdict) in &product.decided {
            let value = match verdict {
                crate::exact_probabilistic::MonitorVerdict::Reject => {
                    Rational::from_integer(0_i64.into())
                }
                crate::exact_probabilistic::MonitorVerdict::Accept => {
                    match &product.states[state.index()].accumulator {
                        Some(crate::exact_probabilistic::Accumulator::WeightedFraction {
                            true_sum,
                            total_sum,
                        }) => true_sum
                            .div(total_sum)
                            .ok_or(ProbabilityDocumentError::Unsupported)?,
                        _ => return Err(ProbabilityDocumentError::Malformed),
                    }
                }
            };
            terminal[state.index()] = Some(value);
        }
        crate::exact_probabilistic::decide_terminal_values(
            &product,
            &terminal,
            bound,
            accounting::bounded_solver(accounting, limits),
            cancel,
        )
    } else {
        crate::exact_probabilistic::decide_bounded_event(
            &product,
            bound,
            accounting::bounded_solver(accounting, limits),
            cancel,
        )
    }
    .inspect_err(|error| accounting::bounded_stop(accounting, limits, error))
    .map_err(|_| ProbabilityDocumentError::Unsupported)?;
    let values = match solved {
        crate::exact_probabilistic::FhResult::Exact { values, .. } => values,
        crate::exact_probabilistic::FhResult::Bounds { lower, .. } => {
            lower.into_iter().map(|end| end.rational()).collect()
        }
        crate::exact_probabilistic::FhResult::PrecisionBudget { .. } => {
            return Err(ProbabilityDocumentError::Unsupported);
        }
    };
    let post_value = values
        .get(initial.index())
        .cloned()
        .ok_or(ProbabilityDocumentError::Malformed)?;
    let mut targets = if mean {
        Vec::new()
    } else {
        product
            .decided
            .iter()
            .filter(|(_, verdict)| *verdict == crate::exact_probabilistic::MonitorVerdict::Accept)
            .filter_map(|(state, _)| product.states[state.index()].certificate_state.clone())
            .collect()
    };
    targets.sort();
    targets.dedup();
    let mut value_rows = product
        .states
        .iter()
        .zip(&values)
        .filter_map(|(state, value)| {
            state
                .certificate_state
                .clone()
                .map(|key| ExactProbabilityValue {
                    state: key,
                    value: value.clone(),
                })
        })
        .collect::<Vec<_>>();
    value_rows.sort_by(|left, right| left.state.cmp(&right.state));
    if value_rows
        .windows(2)
        .any(|pair| pair[0].state == pair[1].state && pair[0].value != pair[1].value)
    {
        return Err(ProbabilityDocumentError::Malformed);
    }
    value_rows.dedup_by(|right, left| right.state == left.state);
    let objective = ProbabilityCertificateDocument {
        cyclic_dtmc: false,
        identity: item.clone(),
        targets,
        event: None,
        failures: Vec::new(),
        reward: None,
        optimization: if product.kind == crate::exact_probabilistic::ProductKind::Dtmc {
            ProbabilityObjective::Workload
        } else {
            match bound {
                Bound::AtLeast(_) => ProbabilityObjective::WorkloadMinimum,
                Bound::AtMost(_) => ProbabilityObjective::WorkloadMaximum,
            }
        },
        timed: Some(TimedProbabilityObjective {
            route: TimedProbabilityRoute::Digital,
            unit,
            scale,
            form: TimedProbabilityForm::TimeWindowMeasure,
            chain: None,
        }),
        values: value_rows,
        ranking: Vec::new(),
        policy: None,
    };
    Ok((
        write_probability_certificate(
            &objective,
            accounting::document(accounting, document_limits),
            cancel,
        )?,
        window_initial,
        post_value,
    ))
}

/// Whether `product` has a cycle of positive-probability edges.
fn has_cycle(product: &ProbProduct) -> bool {
    let ids: Vec<_> = product.ids().collect();
    let count = ids.len();
    let mut colour = vec![0_u8; count];
    for root in 0..count {
        if colour[root] != 0 {
            continue;
        }
        let mut stack = vec![(root, false)];
        while let Some((state, done)) = stack.pop() {
            if done {
                colour[state] = 2;
                continue;
            }
            if colour[state] != 0 {
                continue;
            }
            colour[state] = 1;
            stack.push((state, true));
            for edge in product.outgoing(ids[state]) {
                if edge.probability.is_zero() {
                    continue;
                }
                match colour[edge.to.index()] {
                    1 => return true,
                    0 => stack.push((edge.to.index(), false)),
                    _ => {}
                }
            }
        }
    }
    false
}

/// The witness scheduler of a window subsystem under every scheduler: the
/// choice `policy` takes at each undecided state the chain it induces reaches
/// from `start`, in product-key order. Inside a zero-delay end component the
/// solver's policy is the one directed at the component's chosen exit.
fn window_witness_rows(
    system: &ModelSystem<'_>,
    product: &ProbProduct,
    policy: &[Option<usize>],
    start: crate::exact_probabilistic::ProbStateId,
    cancel: &Cancel,
) -> Result<
    Vec<(
        fsl_replay::ProbabilityProductKey,
        fsl_replay::ProbabilisticSchedulerChoice,
    )>,
    ProbabilityDocumentError,
> {
    let key_of = |state: &crate::exact_probabilistic::ProbKey| {
        state
            .certificate_state
            .clone()
            .ok_or(ProbabilityDocumentError::Malformed)
    };
    let chain = crate::exact_probabilistic::induced_chain(product, policy);
    let decided: BTreeSet<usize> = product
        .decided
        .iter()
        .map(|(state, _)| state.index())
        .collect();
    let ids: Vec<_> = chain.ids().collect();
    let mut seen = BTreeSet::new();
    let mut pending = vec![start.index()];
    let mut rows = Vec::new();
    while let Some(index) = pending.pop() {
        if let Some(cause) = cancel.tripped() {
            return Err(ProbabilityDocumentError::Cancelled(cause));
        }
        if !seen.insert(index) || decided.contains(&index) {
            continue;
        }
        let id = *ids.get(index).ok_or(ProbabilityDocumentError::Malformed)?;
        let edges = chain.outgoing(id);
        let Some(first) = edges.first() else {
            continue;
        };
        if matches!(
            first.choice,
            crate::exact_probabilistic::ProductAction::TerminalStutter
        ) {
            continue;
        }
        let state = product
            .states
            .get(index)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        rows.push((
            key_of(state)?,
            fsl_replay::ProbabilisticSchedulerChoice::Deterministic(canonical_action(
                system,
                product,
                &first.choice,
                &key_of,
            )?),
        ));
        pending.extend(
            edges
                .iter()
                .filter(|edge| !edge.probability.is_zero())
                .map(|edge| edge.to.index()),
        );
    }
    rows.sort_by(|left, right| left.0.cmp(&right.0));
    Ok(rows)
}

/// FSpec FR-413 "Subsystem certificate": refute a time-window measure (a
/// `mean of (fraction ...)`, or an event whose product has a cycle) by its
/// `time-window-measure` document, whose initial value is past the bound.
/// Under a workload it states the objective the checker's rebuild names (a
/// chain, or the workload's residual choices optimised for the bound); under
/// every scheduler the extremum against the bound, with the scheduler rows of
/// the chain `policy` induces.
struct RefuteWindowSubsystem<'a, 'model> {
    system: &'a ModelSystem<'model>,
    checker: &'a ProbabilityCheckSubject<'model>,
    claim: &'a fsl_semantics::check::CheckedProbabilisticClaim,
    identity: &'a fsl_package::ObligationIdentity,
    product: &'a ProbProduct,
    start: crate::exact_probabilistic::ProbStateId,
    bound: &'a Bound,
    targets: Vec<fsl_replay::ProbabilityProductKey>,
    binding: Option<&'a ObjectReference>,
    values: &'a [ExtRational],
    policy: &'a [Option<usize>],
    objective: TimedProbabilityObjective,
    limits: &'a crate::exact_probabilistic::ExactProbLimits,
    cancel: &'a Cancel,
    subject: SubjectLimits<'model>,
    tamper: Option<&'a dyn Fn(&mut ProbabilisticCounterexample)>,
    work: &'a WorkScope,
    accounting: &'a mut accounting::Capture,
}

#[implements(
    "FR-203-AC-18",
    "FR-203-AC-19",
    "FR-203-AC-21",
    "FR-203-AC-22",
    "FR-204-AC-27",
    "FR-204-AC-30",
    "FR-204-AC-34"
)]
#[implements("FR-621-AC-37")]
fn refute_window_subsystem(request: RefuteWindowSubsystem<'_, '_>) -> EngineReport {
    let RefuteWindowSubsystem {
        system,
        checker,
        claim,
        identity,
        product,
        start,
        bound,
        targets,
        binding,
        values,
        policy,
        objective,
        limits,
        cancel,
        subject,
        tamper,
        work,
        accounting,
    } = request;
    let document_limits = ProbabilityDocumentLimits::for_exact(limits, system.meter_limits());
    let certificate = match certificate_of(
        product,
        None,
        values,
        accounting::io(
            accounting,
            fsl_replay::ProbabilityDocumentIoLimits {
                bytes: document_limits.bytes,
                storage_bytes: document_limits.storage_bytes,
            },
        ),
        cancel,
    ) {
        Ok(certificate) => certificate,
        Err(error) => return document_failure_at_claim(error, subject, claim),
    };
    let initial_model = match model_initial_state(system, product, start) {
        Ok(Some(initial)) => initial,
        Ok(None) => return broken(),
        Err(stop) => return EngineReport::Refused(super::items::native_construction(stop)),
    };
    let Some(initial_key) = product
        .states
        .get(start.index())
        .and_then(|state| state.certificate_state.clone())
    else {
        return broken();
    };
    let residual = match bound {
        Bound::AtLeast(_) => ProbabilityObjective::WorkloadMinimum,
        Bound::AtMost(_) => ProbabilityObjective::WorkloadMaximum,
    };
    let (candidates, scheduler) = match claim.scheduler {
        ProbScheduler::Every => {
            let extremum = match bound {
                Bound::AtLeast(_) => ProbabilityObjective::Minimum,
                Bound::AtMost(_) => ProbabilityObjective::Maximum,
            };
            let rows = match window_witness_rows(system, product, policy, start, cancel) {
                Ok(rows) => rows,
                Err(error) => return document_failure_at_claim(error, subject, claim),
            };
            (vec![extremum], rows)
        }
        ProbScheduler::Workload(_)
            if product.kind == crate::exact_probabilistic::ProductKind::Dtmc =>
        {
            (vec![ProbabilityObjective::Workload, residual], Vec::new())
        }
        ProbScheduler::Workload(_) => (vec![residual, ProbabilityObjective::Workload], Vec::new()),
    };
    let mut replayed = Err(ProbabilityWitnessError::Refused);
    let mut witness = None;
    for optimization in candidates {
        let document = ProbabilityCertificateDocument {
            cyclic_dtmc: false,
            identity: identity.clone(),
            targets: targets.clone(),
            event: None,
            failures: Vec::new(),
            reward: None,
            optimization,
            timed: Some(objective.clone()),
            values: certificate.values.clone(),
            ranking: Vec::new(),
            policy: None,
        };
        let subsystem = match write_probability_certificate(
            &document,
            accounting::document(accounting, document_limits),
            cancel,
        )
        .and_then(|bytes| {
            fsl_replay::ProbabilitySubsystemCertificate::from_bytes(
                &bytes,
                accounting::document(accounting, document_limits),
                cancel,
            )
        }) {
            Ok(subsystem) => subsystem,
            Err(error) => return document_failure_at_claim(error, subject, claim),
        };
        let mut candidate = ProbabilisticCounterexample {
            item: identity.clone(),
            binding: binding.cloned(),
            instance: None,
            initial: initial_model.clone(),
            initial_key: initial_key.clone(),
            scheduler: scheduler.clone(),
            paths: Vec::new(),
            subsystem: Some(Box::new(subsystem)),
        };
        if let Some(tamper) = tamper {
            tamper(&mut candidate);
        }
        replayed = checker.replay_witness_with_work_scope(
            identity,
            &candidate,
            accounting::replay(accounting, limits),
            cancel,
            Some(work),
        );
        witness = Some(candidate);
        // A refused replay is the document naming the other objective.
        if !matches!(replayed, Err(ProbabilityWitnessError::Refused)) {
            break;
        }
    }
    let Some(witness) = witness else {
        return broken();
    };
    finish_replay(
        replayed,
        claim,
        system,
        ReplayWitness {
            witness: &witness,
            scheduler: &[],
        },
        limits,
        subject,
        cancel,
    )
}

#[implements("FR-201-AC-81", "FR-201-AC-82")]
fn mean_time_ranking(
    product: &ProbProduct,
    targets: &[bool],
    included: &[bool],
    policy: &[Option<usize>],
) -> Option<Vec<(ProbabilityProductKey, u64)>> {
    if targets.len() != product.states.len()
        || included.len() != product.states.len()
        || policy.len() != product.states.len()
    {
        return None;
    }
    let mut ranks = vec![None; product.states.len()];
    for (index, target) in targets.iter().enumerate() {
        if included[index] && *target {
            ranks[index] = Some(0_u64);
        }
    }
    while included
        .iter()
        .zip(&ranks)
        .any(|(included, rank)| *included && rank.is_none())
    {
        let mut changed = false;
        for index in 0..ranks.len() {
            if !included[index] || ranks[index].is_some() {
                continue;
            }
            let outgoing = product.outgoing(product.ids().nth(index)?);
            let mut choices: Vec<(&crate::exact_probabilistic::ProductAction, Vec<u64>)> =
                Vec::new();
            for edge in outgoing {
                let choice = match choices.iter_mut().find(|(choice, _)| {
                    crate::exact_probabilistic::same_action(choice, &edge.choice)
                }) {
                    Some((_, choice)) => choice,
                    None => {
                        choices.push((&edge.choice, Vec::new()));
                        &mut choices.last_mut()?.1
                    }
                };
                if edge.probability > Rational::from_integer(0_i64.into())
                    && included.get(edge.to.index()).copied().unwrap_or(false)
                {
                    if let Some(next_rank) = ranks.get(edge.to.index()).copied().flatten() {
                        choice.push(next_rank);
                    }
                }
            }
            let Some(selected) = policy[index] else {
                continue;
            };
            let (_, lower) = choices.get(selected)?;
            let Some(lower) = lower.iter().copied().min() else {
                continue;
            };
            ranks[index] = Some(lower.checked_add(1)?);
            changed = true;
        }
        if !changed {
            return None;
        }
    }
    let mut entries = product
        .states
        .iter()
        .zip(ranks)
        .zip(included)
        .filter(|(_, included)| **included)
        .map(|((state, rank), _)| Some((state.certificate_state.clone()?, rank?)))
        .collect::<Option<Vec<_>>>()?;
    entries.sort_by(|left, right| left.0.cmp(&right.0));
    Some(entries)
}

#[implements("FR-201-AC-81")]
fn mean_time_reachable_before_target(product: &ProbProduct, targets: &[bool]) -> Option<Vec<bool>> {
    if targets.len() != product.states.len() {
        return None;
    }
    let mut included = vec![false; product.states.len()];
    let mut pending = product
        .initial
        .iter()
        .map(|(_, _, state)| state.index())
        .collect::<Vec<_>>();
    while let Some(index) = pending.pop() {
        let seen = included.get_mut(index)?;
        if *seen {
            continue;
        }
        *seen = true;
        if targets[index] {
            continue;
        }
        for edge in product.outgoing(product.ids().nth(index)?) {
            pending.push(edge.to.index());
        }
    }
    Some(included)
}

fn same_mean_time_choice(
    left: &crate::exact_probabilistic::ProductAction,
    right: &crate::exact_probabilistic::ProductAction,
) -> bool {
    use crate::exact_probabilistic::ProductAction;
    match (left, right) {
        (ProductAction::Reset, ProductAction::Reset) => true,
        (ProductAction::Identity(left), ProductAction::Identity(right)) => left == right,
        (ProductAction::PostState(_), ProductAction::PostState(_))
        | (ProductAction::TerminalStutter, ProductAction::TerminalStutter)
        | (ProductAction::UnitDelay, ProductAction::UnitDelay)
        | (ProductAction::EnterIdleDelay, ProductAction::EnterIdleDelay)
        | (ProductAction::IdleDelay, ProductAction::IdleDelay)
        | (ProductAction::IdleObserve, ProductAction::IdleObserve) => true,
        (
            ProductAction::WorkloadResolve {
                identity: left_identity,
                delay: left_delay,
            },
            ProductAction::WorkloadResolve {
                identity: right_identity,
                delay: right_delay,
            },
        ) => left_identity == right_identity && left_delay == right_delay,
        (ProductAction::FreeDelays(left), ProductAction::FreeDelays(right)) => left == right,
        _ => false,
    }
}

#[implements("FR-203-AC-29", "FR-203-AC-30", "FR-203-AC-31", "FR-203-AC-32")]
#[implements("FR-204-AC-2")]
#[implements("FR-204-AC-24", "FR-204-AC-25")]
#[implements("FR-203-AC-18", "FR-203-AC-19", "FR-203-AC-21", "FR-203-AC-22")]
#[implements("FR-940-AC-39")]
#[implements("FR-1042-AC-11")]
#[implements("FR-201-AC-81", "FR-201-AC-82", "FR-202-AC-3")]
#[implements("FR-621-AC-37")]
fn run_timed_mean(
    request: ProductRequest<'_>,
    cancel: &Cancel,
    decided: Option<bool>,
    tamper: Option<&dyn Fn(&mut ExactProbabilityCertificate)>,
    tamper_chain: Option<&dyn Fn(&mut fsl_replay::TimedChain)>,
    tamper_witness: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
    accounting: &mut accounting::Capture,
) -> EngineReport {
    let claim = request.claim;
    let ProbForm::MeanTime { bound, .. } = &claim.form else {
        return not_yet();
    };
    let fair = !claim.fairness.is_empty();
    if !matches!(
        claim.scheduler,
        ProbScheduler::Every | ProbScheduler::Workload(_)
    ) || (fair && !matches!(claim.scheduler, ProbScheduler::Every))
    {
        return not_yet();
    }
    let simulation = request.subject.simulation.clone();
    let Some(source_probabilistic) = simulation.input.source_probabilistic else {
        return broken();
    };
    let claims = source_probabilistic.claims();
    let limits = request.limits;
    let meter = simulation.meter;
    let subject = SubjectLimits {
        expansion: simulation.expansion,
        meter: &meter,
    };
    let document_limits = ProbabilityDocumentLimits::for_exact(&limits, meter);
    let work = WorkScope::new(meter);
    let system = match ModelSystem::new_with_cancel(simulation.clone(), cancel) {
        Ok(system) => system,
        Err(failure) => return build_refusal(ProductRefusal::Admission(failure), subject),
    };
    let checker = match check_subject(&simulation, cancel) {
        Some(Ok(checker)) => checker,
        Some(Err(failure)) => return build_refusal(ProductRefusal::Admission(failure), subject),
        None => return broken(),
    };
    let timed = match fsl_eval::simulation::model::TimedSystem::for_subject(&system, &claim.subject)
    {
        Ok(timed) => timed,
        Err(refusal) => return EngineReport::Refused(subject_refusal(&refusal)),
    };
    let region = match region_of(decided, &system, &timed, claim, &limits, cancel, accounting) {
        Ok(region) => region,
        Err(stop) => return settled(stop_issue(stop), subject),
    };
    let route = if region {
        TimedProbabilityRoute::Region
    } else {
        TimedProbabilityRoute::Digital
    };
    let scale =
        match crate::exact_probabilistic::timed_certificate_scale(&system, &timed, claim, region) {
            Ok(scale) => scale,
            Err(refusal) => {
                return build_refusal(refusal, subject);
            }
        };
    let (built, monitor) = match build_retaining_monitor_routed(
        accounting::timed_product(
            accounting,
            ProductRequest {
                subject: request.subject,
                claim,
                limits,
            },
        ),
        work.clone(),
        region,
        cancel,
    ) {
        Ok(built) => built,
        Err(refusal) => {
            return build_refusal(refusal, subject);
        }
    };
    accounting::built(accounting, &built);
    let (product, lower_product) = match built {
        ProbBuild::Built(product) => (product, None),
        ProbBuild::Partial {
            product,
            lower_product,
        } => (product, Some(lower_product)),
        ProbBuild::ActivationFrontier { .. } => return not_yet(),
        ProbBuild::Undefined(path) => {
            return undefined::run(
                simulation,
                claim,
                path,
                monitor,
                &limits,
                cancel,
                subject,
                tamper_witness,
                &work,
                accounting,
            );
        }
    };
    let starts = product
        .initial
        .iter()
        .map(|(_, _, start)| start)
        .collect::<Vec<_>>();
    if starts.is_empty() {
        return EngineReport::Exact(Box::new(ExactReport::NoInitialState));
    }
    let solve_product = lower_product.as_ref().unwrap_or(&product);
    let mut target = solve_product
        .labels
        .iter()
        .map(|labels| labels.first().copied().unwrap_or(false))
        .collect::<Vec<_>>();
    if target.len() != solve_product.states.len() {
        return broken();
    }
    for omitted in target.iter_mut().skip(product.states.len()) {
        *omitted = true;
    }
    let (objective, extremum) = match bound {
        Bound::AtLeast(_) => (UnboundedObjective::Min, Some(Extremum::Min)),
        Bound::AtMost(_) => (UnboundedObjective::Max, Some(Extremum::Max)),
    };
    let solved = match decide_expected_reward(
        solve_product,
        &target,
        crate::exact_probabilistic::ELAPSED_REWARD,
        objective,
        accounting::solver(accounting, &limits),
        cancel,
    ) {
        Ok(solved) => solved,
        Err(UnboundedError::MaxPolicyIterations) => {
            return settled(
                ExactProbBuildIssue::Limit {
                    limit: ModelCheckLimit::ExactProbMaxPolicyIterations,
                    value: limits.max_policy_iterations,
                },
                subject,
            );
        }
        Err(UnboundedError::MaxRationalBits) => {
            return settled(
                ExactProbBuildIssue::Limit {
                    limit: ModelCheckLimit::ExactProbMaxRationalBits,
                    value: limits.max_rational_bits,
                },
                subject,
            );
        }
        Err(UnboundedError::MaxWorkingBytes) => {
            return working_bytes_limit(&limits, subject);
        }
        Err(UnboundedError::Cancelled(cause)) => {
            return settled(ExactProbBuildIssue::Cancelled(cause), subject);
        }
        Err(_) => {
            return broken();
        }
    };
    // An infinite least time holds any `>=` bound; its certificate carries no
    // value or rank, and the checker rederives it from its own graph.
    let infinite = starts.iter().all(|start| {
        matches!(
            solved.values.get(start.index()),
            Some(ExtRational::PlusInfinity)
        )
    });
    // Under a workload no checker reads a finite expected time, so only an
    // infinite one that holds its bound is decided.
    let workload = matches!(claim.scheduler, ProbScheduler::Workload(_));
    if workload && !(infinite && matches!(bound, Bound::AtLeast(_))) {
        return not_yet();
    }
    let holds_for = |start: &crate::exact_probabilistic::ProbStateId| match (
        solved.values.get(start.index()),
        bound,
    ) {
        (Some(ExtRational::PlusInfinity), Bound::AtLeast(_)) => true,
        (Some(ExtRational::Finite(value)), Bound::AtLeast(threshold)) => value >= threshold,
        (Some(ExtRational::Finite(value)), Bound::AtMost(threshold)) => value <= threshold,
        _ => false,
    };
    let holds = starts.iter().all(|start| holds_for(start));
    // FR-198: a fairness set builds no refuting chain. A bound that fails, or one
    // the fairness-free twin would search a chain for (every region route that
    // is not an infinite minimum), stays the typed fairness stop.
    if fair
        && lower_product.is_none()
        && (!holds || (region && !(infinite && matches!(bound, Bound::AtLeast(_)))))
    {
        return settled(
            ExactProbBuildIssue::RegionNotBuilt(fsl_eval::simulation::model::RegionCause::Fairness),
            subject,
        );
    }
    if lower_product.is_some() {
        if !holds || !matches!(bound, Bound::AtLeast(_)) || fair || workload {
            return max_states_limit(&limits, subject);
        }
        let checked = (|| {
            let identity = claim_subject::claim_identity(claim)?;
            let mut certificate = certificate_of(
                &product,
                None,
                &solved.values[..product.states.len()],
                accounting::io(
                    accounting,
                    fsl_replay::ProbabilityDocumentIoLimits {
                        bytes: document_limits.bytes,
                        storage_bytes: document_limits.storage_bytes,
                    },
                ),
                cancel,
            )?;
            if let Some(tamper) = tamper {
                tamper(&mut certificate);
            }
            let mut targets = product
                .labels
                .iter()
                .enumerate()
                .filter(|(_, labels)| labels.first().copied().unwrap_or(false))
                .filter_map(|(at, _)| product.states[at].certificate_state.clone())
                .collect::<Vec<_>>();
            targets.sort();
            targets.dedup();
            let base = fsl_replay::assemble_probability_proof_document(
                ProbabilityCertificateDocument {
                    cyclic_dtmc: false,
                    identity: identity.clone(),
                    targets,
                    event: None,
                    failures: Vec::new(),
                    reward: None,
                    optimization: ProbabilityObjective::Minimum,
                    timed: Some(TimedProbabilityObjective {
                        route,
                        unit: timed.source().unit_node.clone(),
                        scale,
                        form: TimedProbabilityForm::ExpectedElapsed,
                        chain: None,
                    }),
                    values: certificate.values.clone(),
                    ranking: Vec::new(),
                    policy: None,
                },
                fsl_replay::ProofProfile::Exact,
                Vec::new(),
            );
            let bytes = fsl_replay::write_value_bounds_proof_document(
                &base,
                fsl_replay::SubsystemBoundKind::Lower,
                fsl_replay::BoundMembers {
                    ranking: false,
                    policy: false,
                },
                accounting::document(accounting, document_limits),
                cancel,
                Some(&work),
            )?;
            let checked = checker.check_document_as_with_work_scope(
                claims,
                &identity,
                &bytes,
                fsl_replay::CertificateRole::Claim,
                accounting::document(accounting, document_limits),
                cancel,
                &work,
            )?;
            Ok::<_, ProbabilityDocumentError>((certificate, checked))
        })();
        let (certificate, check) = match checked {
            Ok(result) => result,
            Err(error) => return document_failure_at_claim(error, subject, claim),
        };
        let binding = match claim_binding(&system, claim) {
            Ok(binding) => binding,
            Err(error) => return graph_failure_at_claim(error, &limits, subject, Some(claim)),
        };
        let ExactProbabilityCertificateCheck::Accepted(accepted) = &check else {
            return proof_output(
                checked_report_at_claim(Ok(check), certificate, binding, extremum, subject, claim),
                &system,
                cancel,
            );
        };
        let evidence = Box::new(ExactProbabilityEvidence {
            certificate,
            value: accepted.value().clone(),
            side: accepted.side(),
        });
        return proof_output(
            EngineReport::Exact(Box::new(ExactReport::ProvedPartialBounds {
                backend_basis: None,
                claim: check,
                upper: fsl_replay::ExactBound::Infinity,
                method: fsl_replay::BoundsMethod::IntervalIteration {
                    precision_bits: limits.max_precision_bits,
                    sweeps: 0,
                },
                extremum,
                binding: binding.map(|bound| bound.reference),
                evidence,
            })),
            &system,
            cancel,
        );
    }
    // FR-922-AC-6: where the grid does not state the dense value (a region
    // route: it proves 39/10 for `<= 3.9` where a dense run reaches 98/25) or
    // the bound already fails, a finite chain the checker solves itself
    // refutes the bound, or the value route decides. A bound the grid holds
    // on a closed route is never searched.
    let unreachable_minimum = infinite && matches!(bound, Bound::AtLeast(_));
    let identity = claim_subject::claim_identity(claim);
    let binding = claim_binding(&system, claim);
    if !workload && !fair && !unreachable_minimum && (region || !holds) {
        // Without an identity or a binding there is no chain document to
        // write; the value route below reports the failure.
        if let (Ok(identity), Ok(binding)) = (&identity, &binding) {
            let refutation = chain_search::Refutation {
                system: &system,
                checker: &checker,
                timed: &timed,
                claim,
                identity,
                binding: binding.as_ref().map(|binding| &binding.reference),
                route,
                limits: &limits,
                document_limits,
                work: &work,
                cancel,
                subject,
                required: !holds,
                tamper: tamper_chain,
            };
            if claim.reads_clock() {
                if let Some(report) =
                    mean_witness::refute(&product, &target, &refutation, tamper_witness)
                {
                    return report;
                }
                return not_yet();
            }
            if let Some(report) = chain_search::refute(&refutation) {
                return report;
            }
        }
    }
    if !holds {
        return not_yet();
    }
    let identity = match identity {
        Ok(identity) => identity,
        Err(error) => return graph_failure_at_claim(error, &limits, subject, Some(claim)),
    };
    let mut certificate = if infinite {
        ExactProbabilityCertificate { values: Vec::new() }
    } else {
        match certificate_of(
            &product,
            None,
            &solved.values,
            accounting::io(
                accounting,
                fsl_replay::ProbabilityDocumentIoLimits {
                    bytes: document_limits.bytes,
                    storage_bytes: document_limits.storage_bytes,
                },
            ),
            cancel,
        ) {
            Ok(certificate) => certificate,
            Err(error) => {
                return document_failure_at_claim(error, subject, claim);
            }
        }
    };
    let included = match mean_time_reachable_before_target(&product, &target) {
        Some(included) => included,
        None => return broken(),
    };
    let included_keys = product
        .states
        .iter()
        .zip(&included)
        .filter(|(_, included)| **included)
        .filter_map(|(state, _)| state.certificate_state.clone())
        .collect::<std::collections::BTreeSet<_>>();
    certificate
        .values
        .retain(|value| included_keys.contains(&value.state));
    if let Some(tamper) = tamper {
        tamper(&mut certificate);
    }
    let mut targets = product
        .labels
        .iter()
        .enumerate()
        .filter(|(index, labels)| included[*index] && labels.first().copied().unwrap_or(false))
        .filter_map(|(index, _)| product.states[index].certificate_state.clone())
        .collect::<Vec<_>>();
    targets.sort();
    targets.dedup();
    let ranking = if infinite {
        Vec::new()
    } else {
        match mean_time_ranking(&product, &target, &included, &solved.policy) {
            Some(ranking) => ranking,
            None => return not_yet(),
        }
    };
    let optimization = match objective {
        _ if workload => ProbabilityObjective::Workload,
        UnboundedObjective::Min => ProbabilityObjective::Minimum,
        UnboundedObjective::Max => ProbabilityObjective::Maximum,
    };
    let document = ProbabilityCertificateDocument {
        cyclic_dtmc: false,
        identity: identity.clone(),
        targets,
        event: None,
        failures: Vec::new(),
        reward: None,
        optimization,
        timed: Some(TimedProbabilityObjective {
            route,
            unit: timed.source().unit_node.clone(),
            scale,
            form: TimedProbabilityForm::ExpectedElapsed,
            chain: None,
        }),
        values: certificate.values.clone(),
        ranking,
        policy: None,
    };
    let checked = (|| {
        let bytes = if fair {
            fairness_records::write_timed_fair_document(
                &system,
                claim,
                &document,
                accounting::document(accounting, document_limits),
                cancel,
            )?
        } else {
            write_probability_certificate(
                &document,
                accounting::document(accounting, document_limits),
                cancel,
            )?
        };
        checker.check_document_as_with_work_scope(
            claims,
            &identity,
            &bytes,
            fsl_replay::CertificateRole::Claim,
            accounting::document(accounting, document_limits),
            cancel,
            &work,
        )
    })();
    let binding = match binding {
        Ok(binding) => binding,
        Err(error) => return graph_failure_at_claim(error, &limits, subject, Some(claim)),
    };
    proof_output(
        checked_report_at_claim(
            checked,
            certificate,
            binding,
            extremum.filter(|_| !workload),
            subject,
            claim,
        ),
        &system,
        cancel,
    )
}

/// ADR-038 RL-3: a timed claim the route admission table takes off digital
/// clocks, whose region process is not built, settles `incomplete` before any
/// route reads a digital value or calls the form unsupported. `None` for
/// every other request, one whose subject does not admit included: the claim's
/// own route reports it.
#[implements(
    "FSpec-FR-421-AC-8",
    "FSpec-FR-421-AC-10",
    "FSpec-FR-421-AC-12",
    "FSpec-FR-421-AC-13",
    "FR-877-AC-6",
    "FR-940-AC-39"
)]
#[implements("FR-204-AC-45", "FR-204-AC-60")]
fn region_not_built(
    request: &ProductRequest<'_>,
    cancel: &Cancel,
    _accounting: &mut accounting::Capture,
) -> Result<Option<bool>, Box<EngineReport>> {
    // Long-run fractions own their source-specific routing. In particular,
    // the reset-position delay-ratio owner must inspect its original-source
    // premises before either computing a value or requiring the general MDP.
    if matches!(request.claim.form, ProbForm::LongRunFraction { .. })
        || matches!(
            request.claim.form,
            ProbForm::Quantile {
                measure: fsl_semantics::check::BoundedMeasure::Elapsed { .. },
                ..
            }
        )
    {
        return Ok(None);
    }
    let simulation = request.subject.simulation.clone();
    let meter = simulation.meter;
    let subject = SubjectLimits {
        expansion: simulation.expansion,
        meter: &meter,
    };
    let Ok(system) = ModelSystem::new_with_cancel(simulation, cancel) else {
        return Ok(None);
    };
    let Ok(timed) = TimedSystem::for_subject(&system, &request.claim.subject) else {
        return Ok(None);
    };
    let issue = match crate::exact_probabilistic::timed_route(
        &system,
        &timed,
        request.claim,
        &request.limits,
        cancel,
    ) {
        None => return Ok(None),
        Some(TimedRoute::Product { region: true })
            if (matches!(
                &request.claim.form,
                ProbForm::Reach {
                    target: ReachTarget::Eventually(_),
                    ..
                }
            ) || matches!(
                &request.claim.form,
                ProbForm::Probability {
                    event: Event::Formula { formula, timed_horizon: None, .. },
                    ..
                } if is_unbounded_eventually_formula(formula)
            )) && !crate::exact_probabilistic::every_delay_given(&system, request.claim)
                && !crate::exact_probabilistic::every_delay_free(&system, request.claim) =>
        {
            // The bounded mixed construction does not build this unbounded
            // objective. It must not enter the untimed candidate builder.
            if let Some(cause) = cancel.tripped() {
                ExactProbBuildIssue::Cancelled(cause)
            } else {
                ExactProbBuildIssue::RegionNotBuilt(
                    fsl_eval::simulation::model::RegionCause::MixedDelays,
                )
            }
        }
        Some(TimedRoute::RegionNotBuilt(fsl_eval::simulation::model::RegionCause::Fairness))
            if fair_gate::candidate(request.claim) =>
        {
            // FR-198: a claim whose only reason to be unbuilt is its fairness set
            // takes its fairness-free twin's route once the premise scan passes.
            fair_gate::admit(&system, &timed, request, cancel, subject)?;
            match crate::exact_probabilistic::fairness_free_route(
                &system,
                &timed,
                request.claim,
                &request.limits,
                cancel,
            ) {
                None => return Ok(None),
                Some(TimedRoute::Product { region }) => return Ok(Some(region)),
                Some(TimedRoute::RegionNotBuilt(cause)) => {
                    ExactProbBuildIssue::RegionNotBuilt(cause)
                }
                Some(TimedRoute::Stopped(stop)) => stop_issue(stop),
            }
        }
        Some(TimedRoute::Product { region }) => return Ok(Some(region)),
        Some(TimedRoute::RegionNotBuilt(cause)) => ExactProbBuildIssue::RegionNotBuilt(cause),
        Some(TimedRoute::Stopped(stop)) => stop_issue(stop),
    };
    Err(Box::new(settled(issue, subject)))
}

/// The route of a timed claim: the one `region_not_built` already read, or the
/// strict reading where the table does not apply.
fn region_of(
    decided: Option<bool>,
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: &fsl_semantics::check::CheckedProbabilisticClaim,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    cancel: &Cancel,
    _accounting: &mut accounting::Capture,
) -> Result<bool, ProductStop> {
    match decided {
        Some(region) => Ok(region),
        None => crate::exact_probabilistic::region_product(system, timed, claim, limits, cancel),
    }
}

/// The issue a stopped time-lock search settles.
fn stop_issue(stop: ProductStop) -> ExactProbBuildIssue {
    match stop {
        ProductStop::NativeConstruction(stop) => ExactProbBuildIssue::Expansion(stop),
        ProductStop::Limit { limit, value } => ExactProbBuildIssue::Limit { limit, value },
        ProductStop::Cancelled(cause) => ExactProbBuildIssue::Cancelled(cause),
    }
}

#[implements("FR-621-AC-37")]
pub(super) fn run_package_exact(
    index: RequestIndex,
    request: ProductRequest<'_>,
    cancel: &Cancel,
) -> EngineReport {
    run_accounted(index, request, cancel, None, None, None)
}

#[implements("FR-621-AC-37")]
fn run_accounted(
    index: RequestIndex,
    request: ProductRequest<'_>,
    cancel: &Cancel,
    tamper: Option<&dyn Fn(&mut ExactProbabilityCertificate)>,
    tamper_witness: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
    tamper_chain: Option<&dyn Fn(&mut fsl_replay::TimedChain)>,
) -> EngineReport {
    let mut accounting = fsl_replay::outcome::accounting::AccountingRecord::new(
        index,
        fsl_replay::outcome::accounting::AccountingSettlement::Result,
    );
    let report = run(
        request,
        cancel,
        tamper,
        tamper_witness,
        tamper_chain,
        &mut accounting,
    );
    accounting::stopped(&mut accounting, &report);
    report.with_accounting(accounting)
}

/// The report of a claim with no initial state, or of an `over` or `on each`
/// claim with no admitted instance, by FR-125's order over all of the
/// claim's object types (`parameter_instances`) and the one mapping to an
/// item outcome (`instance_stop`); `None` when the claim has what it needs or
/// the subject does not admit (the route's own admission then reports it).
#[implements("FR-203-AC-20", "FR-203-AC-34", "FR-203-AC-37")]
fn instancing_stop(request: &ProductRequest<'_>, cancel: &Cancel) -> Option<EngineReport> {
    let system = ModelSystem::new_with_cancel(request.subject.simulation.clone(), cancel).ok()?;
    let parameters = on_each_instancing::claim_parameters(&system, request.claim);
    let failure = parameter_instances(&[&system], &parameters).err()?;
    Some(match instance_stop(failure) {
        InstanceStop::Inconclusive(InconclusiveCause::NoInstance) => {
            EngineReport::Exact(Box::new(ExactReport::NoInstance))
        }
        InstanceStop::Inconclusive(InconclusiveCause::NoInitialState) => {
            EngineReport::Exact(Box::new(ExactReport::NoInitialState))
        }
        InstanceStop::Inconclusive(_) => broken(),
        InstanceStop::Refused(refusal) => EngineReport::Refused(refusal),
    })
}

#[implements(
    "FR-203-AC-18",
    "FR-203-AC-19",
    "FR-203-AC-21",
    "FR-203-AC-22",
    "FR-1042-AC-11",
    "FSpec-FR-411-AC-8",
    "FR-203-AC-29",
    "FR-203-AC-30",
    "FR-203-AC-31",
    "FR-203-AC-32",
    "FR-203-AC-33",
    "FR-203-AC-23",
    "FR-203-AC-24",
    "FR-875-AC-11"
)]
#[implements("FR-204-AC-41", "FR-204-AC-45")]
#[implements("FR-1042-AC-11", "FR-201-AC-81")]
#[implements("FR-201-AC-44", "FSpec-FR-412-AC-45")]
#[implements("FR-201-AC-62")]
#[implements("FR-1041-AC-1", "FR-1041-AC-3", "FR-1041-AC-8", "FR-1041-AC-9")]
#[implements("FR-621-AC-37")]
fn run(
    request: ProductRequest<'_>,
    cancel: &Cancel,
    tamper: Option<&dyn Fn(&mut ExactProbabilityCertificate)>,
    tamper_witness: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
    tamper_chain: Option<&dyn Fn(&mut fsl_replay::TimedChain)>,
    accounting: &mut accounting::Capture,
) -> EngineReport {
    // FSpec FR-420 "Windows on an idle tail": the exact routes do not read a
    // claim predicate at a timed state's clocks, so none is read as discrete.
    // FR-125 instancing precedes every form check (FR-203 "Initial states
    // and instances"), these two included.
    if request.claim.reads_clock()
        && !matches!(
            &request.claim.form,
            ProbForm::MeanTime { .. }
                | ProbForm::LongRunFraction {
                    weight: Some(fsl_semantics::check::Weighting::Delay),
                    ..
                }
        )
    {
        return instancing_stop(&request, cancel).unwrap_or_else(not_yet);
    }
    // The one reading of the route, and so of the time-lock search, per claim.
    let region = match region_not_built(&request, cancel, accounting) {
        Ok(region) => region,
        Err(report) => return instancing_stop(&request, cancel).unwrap_or(*report),
    };
    // Every `on each` form is settled by its instances first (FR-875), so an
    // empty instance set is `no-instance` whatever the form.
    if matches!(
        request.claim.activation,
        fsl_semantics::check::ClaimActivation::Each { .. }
    ) {
        // A timed Steps claim is first tried on the path-witness route (its
        // refutations replay as Paths, QSL-3838); when that route does not
        // settle it (a holding claim), the per-instance window documents of
        // QSL-3680 do. Every other `on each` form is settled by those
        // documents alone.
        let steps = matches!(
            &request.claim.form,
            ProbForm::Probability {
                event: Event::Compare {
                    measure: fsl_semantics::check::BoundedMeasure::Steps {
                        timed_within: Some(_),
                        ..
                    },
                    ..
                },
                ..
            }
        );
        if steps {
            if let Some(report) = instancing_stop(&request, cancel) {
                return report;
            }
            let retry = ProductRequest {
                subject: fsl_eval::model_subject::ModelSubject {
                    simulation: request.subject.simulation.clone(),
                    proof_bounds: request.subject.proof_bounds.clone(),
                },
                claim: request.claim,
                limits: request.limits,
            };
            let report = run_timed(request, cancel, region, tamper, tamper_witness, accounting);
            let unsettled = matches!(
                &report,
                EngineReport::Refused(Refusal::Unsupported(code)) if *code == NOT_YET
            );
            if !unsettled || retry.claim.over.is_some() {
                return report;
            }
            return instances::run(retry, cancel, tamper_witness, accounting);
        }
        return instances::run(request, cancel, tamper_witness, accounting);
    }
    // FR-125 instancing precedes every form check and `Plan::of`, so a claim
    // with no instance settles by its cause whatever its form.
    if let Some(report) = instancing_stop(&request, cancel) {
        return report;
    }
    if matches!(
        &request.claim.form,
        ProbForm::Quantile {
            measure: fsl_semantics::check::BoundedMeasure::Elapsed { .. },
            ..
        }
    ) {
        return elapsed::run(request, cancel, tamper, tamper_witness, accounting);
    }
    if matches!(
        &request.claim.form,
        ProbForm::Probability {
            event: Event::Compare {
                measure: fsl_semantics::check::BoundedMeasure::Elapsed { .. },
                ..
            },
            ..
        }
    ) {
        return run_timed(request, cancel, region, tamper, tamper_witness, accounting);
    }
    if crate::exact_probabilistic::is_window_quantile(request.claim) {
        return measure::run(request, cancel, tamper, tamper_witness, accounting);
    }
    // FR-204 "Time-window measures": decided over the digital timed product
    // with the window clock, certified as `time-window-measure`.
    if crate::exact_probabilistic::is_window_claim(request.claim) {
        return run_timed(request, cancel, region, tamper, tamper_witness, accounting);
    }
    if request.claim.bounded_measure() {
        return measure::run(request, cancel, tamper, tamper_witness, accounting);
    }
    if matches!(&request.claim.form, ProbForm::MeanTime { .. }) {
        return run_timed_mean(
            request,
            cancel,
            region,
            tamper,
            tamper_chain,
            tamper_witness,
            accounting,
        );
    }
    if matches!(
        &request.claim.form,
        ProbForm::Probability {
            event: Event::Formula {
                formula,
                timed_horizon,
                ..
            },
            ..
        } if timed_horizon.is_some() || is_nested_timed_profile(formula)
    ) {
        return run_timed(request, cancel, region, tamper, tamper_witness, accounting);
    }
    if matches!(request.claim.form, ProbForm::LongRunFraction { .. }) {
        if matches!(
            &request.claim.form,
            ProbForm::LongRunFraction {
                weight: Some(fsl_semantics::check::Weighting::Delay),
                ..
            }
        ) {
            return reset_long_run::run(request, cancel, tamper, tamper_witness, accounting);
        }
        return long_run::run(request, cancel, tamper, tamper_witness, accounting);
    }
    run_product(request, cancel, tamper, tamper_witness, accounting)
}

/// EN-5's product route for the claims the dispatch in [`run`] leaves to it:
/// build the product, solve it, and settle the verdict by a checked document,
/// a witness or an interval.
#[implements(
    "FR-203-AC-18",
    "FR-203-AC-19",
    "FR-203-AC-21",
    "FR-203-AC-22",
    "FR-1042-AC-11",
    "FSpec-FR-411-AC-8",
    "FR-203-AC-29",
    "FR-203-AC-30",
    "FR-203-AC-31",
    "FR-203-AC-32",
    "FR-203-AC-33",
    "FR-203-AC-23",
    "FR-203-AC-24"
)]
#[implements("FR-201-AC-44", "FSpec-FR-412-AC-45")]
#[implements("FR-1041-AC-1", "FR-1041-AC-3", "FR-1041-AC-8", "FR-1041-AC-9")]
#[implements("FR-621-AC-37")]
fn run_product(
    request: ProductRequest<'_>,
    cancel: &Cancel,
    tamper: Option<&dyn Fn(&mut ExactProbabilityCertificate)>,
    tamper_witness: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
    accounting: &mut accounting::Capture,
) -> EngineReport {
    let work = WorkScope::new(request.subject.simulation.meter);
    let simulation = request.subject.simulation.clone();
    let Some(source_probabilistic) = simulation.input.source_probabilistic else {
        return broken();
    };
    let cx = ProductCx {
        claim: request.claim,
        claims: source_probabilistic.claims(),
        limits: request.limits,
        meter: simulation.meter,
        simulation,
        work,
        cancel,
        tamper,
        tamper_witness,
    };
    let shape = match Shape::of(&cx) {
        Ok(shape) => shape,
        Err(report) => return *report,
    };
    let admitted = match admit_subjects(&cx, &shape) {
        Ok(admitted) => admitted,
        Err(report) => return *report,
    };
    let mut candidate_budget = shape.candidate_limits.map(|limits| {
        candidate::CandidateBudget::new(accounting::candidate(accounting, limits), &cx.work, cancel)
    });
    record_work_checkpoint(ExactWorkPhase::Product, &cx.work, false);
    let built = match build_product(&cx, request, candidate_budget.as_mut(), accounting) {
        Ok(built) => built,
        Err(report) => return *report,
    };
    let built = match resolve_build(&cx, &shape, admitted.stopped, built, accounting) {
        Ok(built) => built,
        Err(report) => return *report,
    };
    let (prep, monitor) = match prepare(&cx, &shape, admitted.undefined, built) {
        Ok(prepared) => prepared,
        Err(report) => return *report,
    };
    let solution = match solve(&cx, &shape, &prep, accounting) {
        Ok(solution) => solution,
        Err(report) => return *report,
    };
    let (start, holds) = match verdict(&cx, &shape, &prep, &solution) {
        Ok(verdict) => verdict,
        Err(report) => return *report,
    };
    let sys = match ClaimSystem::admit(&cx, admitted.system) {
        Ok(sys) => sys,
        Err(report) => return *report,
    };
    let Solution {
        values,
        policy,
        interval,
        fair_policy,
    } = solution;
    let at = Settling {
        cx: &cx,
        shape: &shape,
        prep: &prep,
        sys: &sys,
        values: &values,
        policy: &policy,
        fair_policy: fair_policy.as_deref(),
        start,
        holds,
    };
    if let Some(report) =
        settle_fair_proved(&at, interval.as_ref(), &mut candidate_budget, accounting)
    {
        return report;
    }
    if let Some(report) = settle_partial_lower(&at, interval.as_ref(), accounting) {
        return report;
    }
    if shape.fair_eventual && interval.is_none() && holds {
        return broken();
    }
    if !holds {
        return refute(
            &at,
            interval.as_ref(),
            monitor,
            &mut candidate_budget,
            accounting,
        );
    }
    if let Some(interval) = interval {
        return settle_interval_claim(&at, interval, monitor, accounting);
    }
    settle_certificate(&at, monitor, &mut candidate_budget, accounting)
}

/// An early settlement: the report that ends the item before the route's
/// last stage.
type Step<T> = Result<T, Box<EngineReport>>;

/// End the route with `report`.
fn stop<T>(report: EngineReport) -> Step<T> {
    Err(Box::new(report))
}

/// The property monitor a product build keeps beside its product.
type PropertyMonitor = fsl_eval::automaton::Monitor<fsl_eval::automaton::PropertyAutomaton>;

/// What every stage of the product route reads and none changes.
struct ProductCx<'a> {
    claim: &'a CheckedProbabilisticClaim,
    claims: &'a [CheckedProbabilisticClaim],
    limits: crate::exact_probabilistic::ExactProbLimits,
    meter: filament_exact::ScalarLimits,
    simulation: ModelSimulationRequest<'a>,
    work: WorkScope,
    cancel: &'a Cancel,
    tamper: Option<&'a dyn Fn(&mut ExactProbabilityCertificate)>,
    tamper_witness: Option<&'a dyn Fn(&mut ProbabilisticCounterexample)>,
}

impl ProductCx<'_> {
    /// The item's cumulative work allowance (FR-120, FR-203), which the product
    /// build and each cyclic-subject check spend.
    fn subject(&self) -> SubjectLimits<'_> {
        SubjectLimits {
            expansion: self.simulation.expansion,
            meter: &self.meter,
        }
    }
}

/// How the claim's form reads on this route: which solve and which settlement
/// it takes, and the limits its documents are written under.
struct Shape<'a> {
    bound: &'a Bound,
    bounded_formula: Option<&'a fsl_semantics::check::CheckedTemporalFormula>,
    state_predicate: bool,
    expected_reward: bool,
    bounded_fair: bool,
    fair_eventual: bool,
    document_limits: ProbabilityDocumentLimits,
    objective: UnboundedObjective,
    extremum: Option<Extremum>,
    /// The limits of the candidate budget, for the forms that keep one.
    candidate_limits: Option<ProbabilityDocumentLimits>,
}

impl<'a> Shape<'a> {
    /// Read the claim's form into the route's flags, and refuse the forms
    /// this route does not serve.
    fn of(cx: &ProductCx<'a>) -> Step<Self> {
        let claim = cx.claim;
        let limits = cx.limits;
        let meter = cx.meter;
        let (bound, event_formula) = match &claim.form {
            ProbForm::Reach {
                bound,
                target: ReachTarget::Eventually(_) | ReachTarget::Until(..) | ReachTarget::Always(_),
            } => (bound, None),
            ProbForm::ExpectedReward { bound, .. } => (bound, None),
            ProbForm::Probability {
                bound,
                event:
                    Event::Formula {
                        formula,
                        timed_horizon: None,
                        ..
                    },
            } => (bound, Some(formula)),
            _ => return stop(not_yet()),
        };
        // `bounded_formula` means a finite temporal horizon. Probability
        // `eventually holds(P)` also has a formula and monitor, but its interval is
        // unbounded and belongs to the fair-minimum route. Every other formula takes
        // the bounded route, which reports the shapes the qualified monitor does not
        // admit as not yet implemented.
        let bounded_formula =
            event_formula.filter(|formula| !is_unbounded_eventually_formula(formula));
        let unbounded_eventual_formula = event_formula.is_some_and(is_unbounded_eventually_formula);
        let state_predicate = matches!(
            &claim.form,
            ProbForm::Reach {
                target: ReachTarget::Until(..) | ReachTarget::Always(_),
                ..
            }
        );
        let expected_reward = matches!(&claim.form, ProbForm::ExpectedReward { .. });
        if (state_predicate || expected_reward)
            && fsl_semantics::check::TemporalProfile::from_identity(claim.profile.identity())
                != Some(fsl_semantics::check::TemporalProfile::InfiniteTrace)
        {
            return stop(not_yet());
        }
        let bounded_fair = !claim.fairness.is_empty()
            && bounded_formula.is_some()
            && matches!(claim.scheduler, ProbScheduler::Every);
        // FR-200: an unbounded eventual claim under every scheduler with a fairness set.
        let fair_eventual = !claim.fairness.is_empty()
            && matches!(claim.scheduler, ProbScheduler::Every)
            && matches!(
                claim.form,
                ProbForm::Reach {
                    target: ReachTarget::Eventually(_),
                    ..
                }
            );
        let fair_eventual = fair_eventual
            || (!claim.fairness.is_empty()
                && matches!(claim.scheduler, ProbScheduler::Every)
                && unbounded_eventual_formula);
        if !claim.fairness.is_empty() && !bounded_fair && !fair_eventual {
            return stop(not_yet());
        }
        let interval_limits = ProbabilityDocumentLimits::for_interval(&limits, meter);
        let document_limits = if fair_eventual {
            interval_limits
        } else {
            ProbabilityDocumentLimits::for_exact(&limits, meter)
        };
        let (objective, extremum) = match (&claim.scheduler, bound) {
            (ProbScheduler::Every, Bound::AtLeast(_)) => {
                (UnboundedObjective::Min, Some(Extremum::Min))
            }
            (ProbScheduler::Every, Bound::AtMost(_)) => {
                (UnboundedObjective::Max, Some(Extremum::Max))
            }
            (ProbScheduler::Workload(_), _) => (UnboundedObjective::Min, None),
        };

        let eventual = matches!(
            claim.form,
            ProbForm::Reach {
                target: ReachTarget::Eventually(_),
                ..
            }
        );
        let candidate_limits = (expected_reward
            || eventual
            || bounded_formula.is_some()
            || bounded_fair
            || fair_eventual)
            .then(|| {
                if bounded_formula.is_none() && !bounded_fair {
                    interval_limits
                } else {
                    document_limits
                }
            });
        Ok(Self {
            bound,
            bounded_formula,
            state_predicate,
            expected_reward,
            bounded_fair,
            fair_eventual,
            document_limits,
            objective,
            extremum,
            candidate_limits,
        })
    }
}

/// What the claim's form needs admitted before its product is built: the
/// model system an expected-reward or state-predicate claim reads, and what
/// the expected-reward admission found of its subject.
struct Admitted<'a> {
    system: Option<ModelSystem<'a>>,
    undefined: Option<ProbabilityDocumentError>,
    stopped: Option<ProbabilityDocumentError>,
}

/// The temporal profile of a bounded-formula claim. The checker refuses a
/// non-temporal profile (`not-temporal-profile`, fsl-semantics
/// probabilistic/claim.rs), so a checked claim has one.
fn temporal_profile_of(
    claim: &CheckedProbabilisticClaim,
) -> Step<fsl_semantics::check::TemporalProfile> {
    match fsl_semantics::check::TemporalProfile::from_identity(claim.profile.identity()) {
        Some(profile) => Ok(profile),
        None => stop(broken()),
    }
}

/// Admit the subject of an expected-reward or state-predicate claim, and
/// refuse a bounded formula the qualified monitor does not observe.
fn admit_subjects<'a>(cx: &ProductCx<'a>, shape: &Shape<'_>) -> Step<Admitted<'a>> {
    let claim = cx.claim;
    let limits = cx.limits;
    let cancel = cx.cancel;
    let simulation = &cx.simulation;
    let subject = cx.subject();
    let document_limits = shape.document_limits;
    let expected_reward = shape.expected_reward;
    let state_predicate = shape.state_predicate;
    let mut reward_subject_undefined = None;
    let mut reward_subject_stopped = None;
    let reward_system = if expected_reward {
        if let Err(error) = claim_subject::claim_identity(claim) {
            return stop(graph_failure_at_claim(error, &limits, subject, Some(claim)));
        }
        let admitted = ModelSystem::new_with_cancel(simulation.clone(), cancel);
        if let Some(cause) = cancel.tripped() {
            return stop(settled(ExactProbBuildIssue::Cancelled(cause), subject));
        }
        let system = match admitted {
            Ok(system) => system,
            Err(error) => return stop(build_refusal(ProductRefusal::Admission(error), subject)),
        };
        if let Err(error) =
            reward_admission::admit_expected_reward_subject(&system, claim, document_limits, cancel)
        {
            match error {
                error @ ProbabilityDocumentError::UndefinedPredicate(_) => {
                    // Let the product builder confirm that this is its first
                    // undefined read. The expected-reward undefined path is
                    // unbuilt; a later disagreement remains an engine fault.
                    reward_subject_undefined = Some(error);
                }
                // FSpec FR-411 "Evidence on a partial product": a `lower`
                // proof over an explored part may still settle the item, so
                // this stands only if the product is not partial.
                error @ ProbabilityDocumentError::Limit {
                    limit: fsl_replay::ProbabilityDocumentLimit::States,
                    ..
                } => reward_subject_stopped = Some(error),
                error => return stop(document_failure_at_claim(error, subject, claim)),
            }
        }
        Some(system)
    } else {
        None
    };
    let state_subject_system = if state_predicate {
        let system = match ModelSystem::new_with_cancel(simulation.clone(), cancel) {
            Ok(system) => system,
            Err(error) => return stop(build_refusal(ProductRefusal::Admission(error), subject)),
        };
        if let Some(cause) = cancel.tripped() {
            return stop(settled(ExactProbBuildIssue::Cancelled(cause), subject));
        }
        let initial = match system.try_initial() {
            Ok(initial) => initial,
            Err(expansion) => {
                return stop(settled(ExactProbBuildIssue::Expansion(expansion), subject))
            }
        };
        if initial.len() > 1 {
            return stop(not_yet());
        }
        let bindings = match claim_subject::claim_bindings(&system, claim) {
            Ok(bindings) => bindings,
            Err(error) => {
                return stop(graph_failure_at_claim(error, &limits, subject, Some(claim)))
            }
        };
        if bindings.len() > 1 {
            return stop(not_yet());
        }
        Some(system)
    } else {
        None
    };
    if let Some(formula) = shape.bounded_formula {
        let profile = temporal_profile_of(claim)?;
        if !fsl_eval::automaton::QualifiedBoundedMonitor::supports_observations(
            &formula.formula().evaluator_view(),
            fsl_semantics::evaluator::temporal_profile(profile),
        ) {
            return stop(not_yet());
        }
    }
    Ok(Admitted {
        system: reward_system.or(state_subject_system),
        undefined: reward_subject_undefined,
        stopped: reward_subject_stopped,
    })
}

/// The product build of the claim: under the candidate budget where the form
/// keeps one, with the undefined-read re-exploration of the budgeted builder.
fn build_product(
    cx: &ProductCx<'_>,
    mut request: ProductRequest<'_>,
    candidate_budget: Option<&mut candidate::CandidateBudget<'_>>,
    accounting: &mut accounting::Capture,
) -> Step<(ProbBuild, Option<PropertyMonitor>)> {
    let claim = cx.claim;
    let limits = cx.limits;
    let cancel = cx.cancel;
    let work = &cx.work;
    let simulation = &cx.simulation;
    let subject = cx.subject();
    let built = if let Some(budget) = candidate_budget {
        use crate::exact_probabilistic::{
            build_retaining_monitor_with_budget_in_scope, BudgetedProductError,
        };
        record_work_checkpoint(ExactWorkPhase::ProofOnlyBuild, &work, false);
        let identity = budget.identity;
        let mut admission = budget.admission();
        let proof_bounds = std::mem::take(&mut request.subject.proof_bounds);
        match build_retaining_monitor_with_budget_in_scope(
            accounting::product(accounting, request),
            identity,
            &mut admission,
            work.clone(),
            cancel,
        ) {
            Ok(built) => built,
            Err(BudgetedProductError::Product(error)) => {
                return stop(build_refusal(error, subject))
            }
            Err(BudgetedProductError::Key(error)) => {
                return stop(document_failure_at_claim(
                    admission.refusal(error),
                    subject,
                    claim,
                ));
            }
            Err(BudgetedProductError::Undefined(_)) => {
                record_work_checkpoint(ExactWorkPhase::ProofOnlyBuild, &work, true);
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
                record_work_checkpoint(ExactWorkPhase::UndefinedReexploration, &work, false);
                let result = build_retaining_monitor_in_scope(
                    accounting::product(accounting, undefined_request),
                    work.clone(),
                    cancel,
                );
                record_work_checkpoint(
                    ExactWorkPhase::UndefinedReexploration,
                    &work,
                    result.is_ok(),
                );
                match result {
                    Ok(built) => built,
                    Err(error) => return stop(build_refusal(error, subject)),
                }
            }
        }
    } else {
        match build_retaining_monitor_in_scope(
            accounting::product(accounting, request),
            work.clone(),
            cancel,
        ) {
            Ok(built) => built,
            Err(error) => return stop(build_refusal(error, subject)),
        }
    };
    Ok(built)
}

/// The product the build settled on, its lower completion when the build
/// stopped partway, and the property monitor it kept.
struct Built {
    product: ProbProduct,
    lower_product: Option<ProbProduct>,
    monitor: Option<PropertyMonitor>,
}

/// Take the build's product, or settle the build that has none: an activation
/// frontier, an undefined read, or a partial product no refutation covers.
#[implements("FR-1042-AC-11", "FSpec-FR-411-AC-8")]
fn resolve_build(
    cx: &ProductCx<'_>,
    shape: &Shape<'_>,
    admitted_stopped: Option<ProbabilityDocumentError>,
    built: (ProbBuild, Option<PropertyMonitor>),
    accounting: &mut accounting::Capture,
) -> Step<Built> {
    let claim = cx.claim;
    let limits = cx.limits;
    let cancel = cx.cancel;
    let work = &cx.work;
    let simulation = &cx.simulation;
    let subject = cx.subject();
    let bounded_formula = shape.bounded_formula;
    let tamper_witness = cx.tamper_witness;
    let reward_subject_stopped = admitted_stopped;
    accounting::built(accounting, &built.0);
    if let Some(error) = reward_subject_stopped {
        if !matches!(built.0, ProbBuild::Partial { .. }) {
            return stop(document_failure_at_claim(error, subject, claim));
        }
    }
    let (product, lower_product, monitor) = match built {
        (ProbBuild::Built(product), monitor) => (product, None, monitor),
        (ProbBuild::ActivationFrontier { .. }, _) => return stop(not_yet()),
        (
            ProbBuild::Partial {
                product,
                lower_product,
            },
            monitor,
        ) => {
            if bounded_formula.is_some()
                || matches!(
                    claim.form,
                    ProbForm::Reach {
                        target: ReachTarget::Always(_),
                        ..
                    }
                )
            {
                if is_origin_bounded_always_formula(claim) {
                    if let Some(report) = try_early_bounded_always_refutation(
                        EarlyBoundedRefutation {
                            simulation,
                            claim,
                            product: &product,
                            lower_product: &lower_product,
                            monitor,
                            limits: &limits,
                            cancel,
                            subject,
                            tamper: tamper_witness,
                            work,
                        },
                        accounting,
                    ) {
                        return stop(report);
                    }
                }
                return stop(max_states_limit(&limits, subject));
            }
            (product, Some(lower_product), monitor)
        }
        (ProbBuild::Undefined(path), monitor) => {
            return stop(undefined::run(
                simulation.clone(),
                claim,
                path,
                monitor,
                &limits,
                cancel,
                subject,
                tamper_witness,
                work,
                accounting,
            ));
        }
    };
    Ok(Built {
        product,
        lower_product,
        monitor,
    })
}

/// What the solve and the verdict read of the built product: the root states
/// (the first is the one the verdict starts from) and the target labelling.
struct Prepared {
    product: ProbProduct,
    lower_product: Option<ProbProduct>,
    first_start: crate::exact_probabilistic::ProbStateId,
    starts: Vec<crate::exact_probabilistic::ProbStateId>,
    target: Vec<bool>,
}

impl Prepared {
    /// The product the values are solved over: the complete lower completion
    /// of a partial product, otherwise the product itself.
    fn solve_product(&self) -> &ProbProduct {
        self.lower_product.as_ref().unwrap_or(&self.product)
    }
}

/// Check the built product against the claim's form and label its targets.
fn prepare(
    cx: &ProductCx<'_>,
    shape: &Shape<'_>,
    undefined: Option<ProbabilityDocumentError>,
    built: Built,
) -> Step<(Prepared, Option<PropertyMonitor>)> {
    let claim = cx.claim;
    let subject = cx.subject();
    let bounded_formula = shape.bounded_formula;
    let expected_reward = shape.expected_reward;
    let Built {
        product,
        lower_product,
        monitor,
    } = built;
    let solve_product = lower_product.as_ref().unwrap_or(&product);
    if let Some(error) = undefined {
        return stop(document_failure_at_claim(error, subject, claim));
    }
    if let Some(formula) = bounded_formula {
        let profile = temporal_profile_of(claim)?;
        if !fsl_eval::automaton::QualifiedBoundedMonitor::supports(
            &formula.formula().evaluator_view(),
            fsl_semantics::evaluator::temporal_profile(profile),
        ) {
            return stop(not_yet());
        }
    }
    let starts = product
        .initial
        .iter()
        .map(|(_, _, start)| *start)
        .collect::<Vec<_>>();
    let Some(&first_start) = starts.first() else {
        return stop(EngineReport::Exact(Box::new(ExactReport::NoInitialState)));
    };
    if bounded_formula.is_some()
        && product
            .states
            .iter()
            .any(|state| state.pending.is_some() || state.accumulator.is_some())
    {
        return stop(not_yet());
    }
    let mut target: Vec<bool> = solve_product
        .labels
        .iter()
        .map(|labels| labels.first().copied().unwrap_or(false))
        .collect();
    // FSpec FR-411 "Evidence on a partial product": an omitted successor counts
    // as the objective's least value. An expected reward is least, zero, with
    // the completion's sink counted as reached.
    if expected_reward {
        for sink in target.iter_mut().skip(product.states.len()) {
            *sink = true;
        }
    }
    Ok((
        Prepared {
            product,
            lower_product,
            first_start,
            starts,
            target,
        },
        monitor,
    ))
}

/// The values the solve decided over the product's states, the scheduler it
/// chose, and the interval (FR-1042) or fair policy (FR-1041) it settled on.
struct Solution {
    values: Vec<ExtRational>,
    policy: Vec<Option<usize>>,
    interval: Option<Interval>,
    fair_policy: Option<Vec<Option<crate::exact_probabilistic::SchedulerChoice>>>,
}

/// Solve the claim's objective over the prepared product by its form: the fair
/// minimum, the bounded formula, or the unbounded reachability family.
fn solve(
    cx: &ProductCx<'_>,
    shape: &Shape<'_>,
    prep: &Prepared,
    accounting: &mut accounting::Capture,
) -> Step<Solution> {
    let mut solution = if shape.fair_eventual {
        solve_fair(cx, shape, prep, accounting)?
    } else if shape.bounded_formula.is_some() {
        solve_bounded(cx, shape, prep, accounting)?
    } else {
        solve_unbounded(cx, shape, prep, accounting)?
    };
    let states = prep.product.states.len();
    solution.values.truncate(states);
    solution.policy.truncate(states);
    Ok(solution)
}

/// The fair-minimum solve of an unbounded eventual claim (FR-200, FR-1041).
#[implements("FR-1041-AC-1", "FR-1041-AC-3", "FR-1041-AC-8", "FR-1041-AC-9")]
fn solve_fair(
    cx: &ProductCx<'_>,
    shape: &Shape<'_>,
    prep: &Prepared,
    accounting: &mut accounting::Capture,
) -> Step<Solution> {
    let limits = cx.limits;
    let cancel = cx.cancel;
    let work = &cx.work;
    let subject = cx.subject();
    let objective = shape.objective;
    let solve_product = prep.solve_product();
    let target = &prep.target;
    let mut interval: Option<Interval> = None;
    let precision = limits.max_precision_bits;
    // The fair solve may need more bits than the request keeps, to round
    // values past the budget into FR-1042 bounds; the request's own
    // budget decides which basis is written (FR-1041).
    let mut solve_limits = limits;
    solve_limits.max_rational_bits = limits
        .max_rational_bits
        .max(u64::from(precision).saturating_mul(8));
    let mut refinement_meter = work.meter().with_cancel(cancel.clone());
    let fair = match crate::exact_probabilistic::decide_fair_reachability_with_meter(
        solve_product,
        None,
        &target,
        objective,
        accounting::solver(accounting, &solve_limits),
        cancel,
        &mut refinement_meter,
    ) {
        Ok(fair) => fair,
        Err(crate::exact_probabilistic::FairProductError::Product(error)) => {
            return stop(unbounded_failure(error, &limits, subject));
        }
        Err(_) => return stop(broken()),
    };
    if crate::exact_probabilistic::exceeds_rational_budget(
        &fair.values,
        accounting::rational_bits(accounting, limits.max_rational_bits),
    ) {
        let mut lower = Vec::with_capacity(fair.values.len());
        let mut upper = Vec::with_capacity(fair.values.len());
        for value in &fair.values {
            let ExtRational::Finite(value) = value else {
                return stop(broken());
            };
            let Ok(down) = crate::exact_probabilistic::round_probability(value, precision, false)
            else {
                return stop(broken());
            };
            let Ok(up) = crate::exact_probabilistic::round_probability(value, precision, true)
            else {
                return stop(broken());
            };
            lower.push(down);
            upper.push(up);
        }
        interval = Some(Interval {
            lower,
            upper,
            precision_bits: precision,
            method: fsl_replay::BoundsMethod::IntervalIteration {
                precision_bits: precision,
                sweeps: 0,
            },
        });
    }
    Ok(Solution {
        values: fair.values,
        policy: Vec::new(),
        interval,
        fair_policy: Some(fair.policy),
    })
}

/// The finite-horizon solve of a bounded-formula claim (FR-1042).
fn solve_bounded(
    cx: &ProductCx<'_>,
    shape: &Shape<'_>,
    prep: &Prepared,
    accounting: &mut accounting::Capture,
) -> Step<Solution> {
    let limits = cx.limits;
    let cancel = cx.cancel;
    let subject = cx.subject();
    let bound = shape.bound;
    let bounded_fair = shape.bounded_fair;
    let product = &prep.product;
    let mut interval: Option<Interval> = None;
    let outcome = if bounded_fair {
        crate::exact_probabilistic::decide_fair_bounded_event(
            &product,
            bound,
            accounting::bounded_solver(accounting, &limits),
            cancel,
        )
        .map(|result| result.outcome)
    } else {
        decide_bounded_event(
            &product,
            bound,
            accounting::bounded_solver(accounting, &limits),
            cancel,
        )
    };
    let (values, policy) = match outcome {
        Ok(FhResult::Exact { values, policy }) => (
            values.into_iter().map(ExtRational::Finite).collect(),
            policy,
        ),
        Ok(FhResult::Bounds {
            lower,
            upper,
            precision_bits,
            policy,
        }) if !bounded_fair => {
            let values = lower
                .iter()
                .map(|end| ExtRational::Finite(end.rational()))
                .collect();
            interval = Some(Interval {
                lower,
                upper,
                precision_bits,
                method: fsl_replay::BoundsMethod::BackwardInduction { precision_bits },
            });
            (values, policy)
        }
        Ok(FhResult::Bounds { .. }) => return stop(rational_bits_limit(&limits, subject)),
        Ok(FhResult::PrecisionBudget { lower, upper, .. }) => {
            return stop(precision_budget(
                lower.rational(),
                upper.rational(),
                subject,
            ));
        }
        Err(error) => return stop(bounded_solve_failure(error, &limits, subject)),
    };
    Ok(Solution {
        values,
        policy,
        interval,
        fair_policy: None,
    })
}

/// The unbounded reachability, until, always and expected-reward solve; a
/// solve that outgrows the rational budget falls back to interval iteration.
fn solve_unbounded(
    cx: &ProductCx<'_>,
    shape: &Shape<'_>,
    prep: &Prepared,
    accounting: &mut accounting::Capture,
) -> Step<Solution> {
    let claim = cx.claim;
    let limits = cx.limits;
    let cancel = cx.cancel;
    let subject = cx.subject();
    let objective = shape.objective;
    let solve_product = prep.solve_product();
    let target = &prep.target;
    let mut interval: Option<Interval> = None;
    let result = match &claim.form {
        ProbForm::Reach {
            target: ReachTarget::Until(..),
            ..
        } => {
            let until = solve_product
                .labels
                .iter()
                .map(|labels| labels.get(1).copied().unwrap_or(false))
                .collect::<Vec<_>>();
            decide_until(
                solve_product,
                &target,
                &until,
                objective,
                accounting::solver(accounting, &limits),
                cancel,
            )
        }
        ProbForm::Reach {
            target: ReachTarget::Always(_),
            ..
        } => decide_always(
            solve_product,
            &target,
            objective,
            accounting::solver(accounting, &limits),
            cancel,
        ),
        ProbForm::ExpectedReward { reward, .. } => decide_expected_reward(
            solve_product,
            &target,
            reward.as_str(),
            objective,
            accounting::solver(accounting, &limits),
            cancel,
        ),
        _ => decide_reachability(
            solve_product,
            &target,
            objective,
            accounting::solver(accounting, &limits),
            cancel,
        ),
    };
    let result = result.and_then(|solved| {
        if crate::exact_probabilistic::exceeds_rational_budget(
            &solved.values,
            accounting::rational_bits(accounting, limits.max_rational_bits),
        ) {
            Err(UnboundedError::MaxRationalBits)
        } else {
            Ok(solved)
        }
    });
    let solved = match result {
        Ok(solved) => solved,
        Err(UnboundedError::MaxRationalBits) if shape.bounded_formula.is_none() => {
            solve_cyclic_interval(cx, shape, prep, &mut interval, accounting)?
        }
        Err(error) => return stop(unbounded_failure(error, &limits, subject)),
    };
    Ok(Solution {
        values: solved.values,
        policy: solved.policy,
        interval,
        fair_policy: None,
    })
}

/// The solve that outgrew the rational budget, decided against the claim's
/// threshold by interval iteration (FR-1042) where the subject allows one.
fn solve_cyclic_interval(
    cx: &ProductCx<'_>,
    shape: &Shape<'_>,
    prep: &Prepared,
    interval: &mut Option<Interval>,
    accounting: &mut accounting::Capture,
) -> Step<crate::exact_probabilistic::UnboundedResult> {
    let claim = cx.claim;
    let limits = cx.limits;
    let cancel = cx.cancel;
    let work = &cx.work;
    let subject = cx.subject();
    let bound = shape.bound;
    let objective = shape.objective;
    let state_predicate = shape.state_predicate;
    let solve_product = prep.solve_product();
    let target = &prep.target;
    accounting::reached(
        accounting,
        ModelCheckLimit::ExactProbMaxRationalBits,
        limits.max_rational_bits,
    );
    // FR-201-AC-65: the cyclic until and always profiles are not
    // FR-1042 bases, so a cyclic subject has no interval document
    // and the budget is its stop.
    if state_predicate {
        // The scalar budget that stopped the solve does not bound
        // this question about the model graph's shape.
        let mut shape_limits = limits;
        shape_limits.max_rational_bits = u64::MAX;
        match acyclic_subject(
            cx.simulation.clone(),
            work.clone(),
            &shape_limits,
            cancel,
            subject,
        ) {
            Ok(true) => {}
            Ok(false) => return stop(rational_bits_limit(&limits, subject)),
            Err(report) => return stop(*report),
        }
    }
    let threshold = match bound {
        Bound::AtLeast(threshold) | Bound::AtMost(threshold) => threshold,
    };
    let interval_result = match &claim.form {
        ProbForm::Reach {
            target: ReachTarget::Until(..),
            ..
        } => {
            let until = solve_product
                .labels
                .iter()
                .map(|labels| labels.get(1).copied().unwrap_or(false))
                .collect::<Vec<_>>();
            crate::exact_probabilistic::decide_until_threshold(
                solve_product,
                &target,
                &until,
                objective,
                threshold,
                accounting::interval_solver(accounting, &limits),
                cancel,
            )
        }
        ProbForm::Reach {
            target: ReachTarget::Always(_),
            ..
        } => {
            let complement_target = target.iter().map(|value| !value).collect::<Vec<_>>();
            let complement_threshold = Rational::from_integer(1_i64.into()).sub(threshold);
            let complement_objective = match objective {
                UnboundedObjective::Min => UnboundedObjective::Max,
                UnboundedObjective::Max => UnboundedObjective::Min,
            };
            match crate::exact_probabilistic::decide_reachability_threshold(
                solve_product,
                &complement_target,
                complement_objective,
                &complement_threshold,
                accounting::interval_solver(accounting, &limits),
                cancel,
            ) {
                Ok(crate::exact_probabilistic::UnboundedOutcome::Bounds {
                    lower,
                    upper,
                    precision_bits,
                    sweeps,
                    policy,
                }) => Ok(crate::exact_probabilistic::UnboundedOutcome::Bounds {
                    lower: upper.iter().map(complement_dyadic).collect(),
                    upper: lower.iter().map(complement_dyadic).collect(),
                    precision_bits,
                    sweeps,
                    policy,
                }),
                Ok(crate::exact_probabilistic::UnboundedOutcome::Exact(mut solved)) => {
                    for value in &mut solved.values {
                        let ExtRational::Finite(finite) = value else {
                            return stop(unbounded_failure(
                                UnboundedError::InvalidState,
                                &limits,
                                subject,
                            ));
                        };
                        *finite = Rational::from_integer(1_i64.into()).sub(finite);
                    }
                    Ok(crate::exact_probabilistic::UnboundedOutcome::Exact(solved))
                }
                Ok(crate::exact_probabilistic::UnboundedOutcome::PrecisionBudget {
                    lower,
                    upper,
                }) => Ok(
                    crate::exact_probabilistic::UnboundedOutcome::PrecisionBudget {
                        lower: complement_dyadic(&upper),
                        upper: complement_dyadic(&lower),
                    },
                ),
                result
                @ (Ok(crate::exact_probabilistic::UnboundedOutcome::Stopped(_)) | Err(_)) => result,
            }
        }
        ProbForm::ExpectedReward { reward, .. } => {
            match crate::exact_probabilistic::decide_expected_reward_threshold(
                solve_product,
                &target,
                reward.as_str(),
                objective,
                threshold,
                accounting::interval_solver(accounting, &limits),
                cancel,
            ) {
                Ok(crate::exact_probabilistic::ExpectedRewardOutcome::Bounds {
                    lower,
                    upper,
                    precision_bits,
                    sweeps,
                }) => Ok(crate::exact_probabilistic::UnboundedOutcome::Bounds {
                    lower,
                    upper,
                    precision_bits,
                    sweeps,
                    policy: Vec::new(),
                }),
                Ok(crate::exact_probabilistic::ExpectedRewardOutcome::Exact(result)) => {
                    Ok(crate::exact_probabilistic::UnboundedOutcome::Exact(result))
                }
                Ok(crate::exact_probabilistic::ExpectedRewardOutcome::PrecisionBudget {
                    lower,
                    upper,
                }) => Ok(
                    crate::exact_probabilistic::UnboundedOutcome::PrecisionBudget { lower, upper },
                ),
                Err(error) => Err(error),
            }
        }
        _ => crate::exact_probabilistic::decide_reachability_threshold(
            solve_product,
            &target,
            objective,
            threshold,
            accounting::interval_solver(accounting, &limits),
            cancel,
        ),
    };
    let solved = match interval_result {
        Ok(crate::exact_probabilistic::UnboundedOutcome::Exact(solved)) => solved,
        Ok(crate::exact_probabilistic::UnboundedOutcome::Bounds {
            lower,
            upper,
            precision_bits,
            policy,
            sweeps,
        }) => {
            let values = lower
                .iter()
                .map(|end| ExtRational::Finite(end.rational()))
                .collect();
            *interval = Some(Interval {
                lower,
                upper,
                precision_bits,
                method: fsl_replay::BoundsMethod::IntervalIteration {
                    precision_bits,
                    sweeps,
                },
            });
            crate::exact_probabilistic::UnboundedResult {
                values,
                policy,
                policy_iterations: 0,
            }
        }
        Ok(crate::exact_probabilistic::UnboundedOutcome::PrecisionBudget { lower, upper }) => {
            return stop(precision_budget(
                lower.rational(),
                upper.rational(),
                subject,
            ))
        }
        Ok(crate::exact_probabilistic::UnboundedOutcome::Stopped(limit)) => {
            let (limit, value) = match limit {
                fsl_replay::ExactProbLimit::MaxIterations => (
                    ModelCheckLimit::ExactProbMaxIterations,
                    limits.max_iterations,
                ),
                fsl_replay::ExactProbLimit::MaxPrecisionBits => (
                    ModelCheckLimit::ExactProbMaxPrecisionBits,
                    u64::from(limits.max_precision_bits),
                ),
                fsl_replay::ExactProbLimit::MaxPolicyIterations => (
                    ModelCheckLimit::ExactProbMaxPolicyIterations,
                    limits.max_policy_iterations,
                ),
                _ => {
                    return stop(unbounded_failure(
                        UnboundedError::MaxRationalBits,
                        &limits,
                        subject,
                    ));
                }
            };
            return stop(settled(
                ExactProbBuildIssue::Limit { limit, value },
                subject,
            ));
        }
        Err(error) => return stop(unbounded_failure(error, &limits, subject)),
    };
    Ok(solved)
}

/// The root the verdict is read at and whether the claim's bound holds there.
/// Past the rational budget (FR-1041) the exact fair values decide the verdict
/// and the rounded bounds only certify it.
#[implements("FR-203-AC-23", "FR-203-AC-24")]
fn verdict(
    cx: &ProductCx<'_>,
    shape: &Shape<'_>,
    prep: &Prepared,
    solution: &Solution,
) -> Step<(crate::exact_probabilistic::ProbStateId, bool)> {
    let subject = cx.subject();
    let bound = shape.bound;
    let expected_reward = shape.expected_reward;
    let fair_eventual = shape.fair_eventual;
    let values = &solution.values;
    let interval = &solution.interval;
    let starts = &prep.starts;
    let lower_product = &prep.lower_product;
    let mut start = prep.first_start;
    // A positive-infinite expectation fails a finite `<=` bound (FR-203-AC-15);
    // it is refuted only through a replayed finite lower certificate.
    let starts_values = starts
        .iter()
        .filter_map(|start| values.get(start.index()))
        .collect::<Vec<_>>();
    if starts_values.len() != starts.len() {
        return stop(broken());
    }
    let (aggregate, start_value) = match bound {
        Bound::AtLeast(_) => starts
            .iter()
            .zip(&starts_values)
            .min_by(|(_, left), (_, right)| compare_ext_rational(left, right)),
        Bound::AtMost(_) => starts
            .iter()
            .zip(&starts_values)
            .max_by(|(_, left), (_, right)| compare_ext_rational(left, right)),
    }
    .map(|(start, value)| ((*value).clone(), *start))
    .unwrap_or((ExtRational::PlusInfinity, start));
    start = start_value;
    let holds = match (&aggregate, bound) {
        _ if interval.is_some() => {
            let ends = interval.as_ref().and_then(|interval| {
                Some((
                    starts
                        .iter()
                        .map(|start| interval.lower.get(start.index()).map(|v| v.rational()))
                        .collect::<Option<Vec<_>>>()?
                        .into_iter()
                        .reduce(|a, b| match bound {
                            Bound::AtLeast(_) => a.min(b),
                            Bound::AtMost(_) => a.max(b),
                        })?,
                    starts
                        .iter()
                        .map(|start| interval.upper.get(start.index()).map(|v| v.rational()))
                        .collect::<Option<Vec<_>>>()?
                        .into_iter()
                        .reduce(|a, b| match bound {
                            Bound::AtLeast(_) => a.min(b),
                            Bound::AtMost(_) => a.max(b),
                        })?,
                ))
            });
            let Some((lower, upper)) = ends else {
                return stop(broken());
            };
            match bound {
                Bound::AtLeast(threshold) => lower >= *threshold,
                Bound::AtMost(threshold) => upper <= *threshold,
            }
        }
        (ExtRational::Finite(value), Bound::AtLeast(threshold)) => value >= threshold,
        (ExtRational::Finite(value), Bound::AtMost(threshold)) => value <= threshold,
        (ExtRational::PlusInfinity, Bound::AtMost(_)) if expected_reward => false,
        (ExtRational::PlusInfinity, _) if expected_reward => {
            return stop(document_failure(
                ProbabilityDocumentError::MixedInfiniteCoverage,
                subject,
            ));
        }
        _ => return stop(broken()),
    };
    // FR-1041: past the budget the exact fair values decide the verdict and
    // the rounded bounds only certify it. A failing value takes the fair
    // witness below; a met value whose bounds at `max_precision_bits` still
    // contain the threshold has no higher precision to try. On a partial
    // product the values are a lower completion, not the fair value, so the
    // partial route below settles it.
    if fair_eventual && !holds && lower_product.is_none() {
        if let Some(interval) = interval.as_ref() {
            let exact_holds = match (values.get(start.index()), bound) {
                (Some(ExtRational::Finite(value)), Bound::AtLeast(threshold)) => value >= threshold,
                (Some(ExtRational::Finite(value)), Bound::AtMost(threshold)) => value <= threshold,
                _ => return stop(broken()),
            };
            if exact_holds {
                let (Some(lower), Some(upper)) = (
                    interval.lower.get(start.index()),
                    interval.upper.get(start.index()),
                ) else {
                    return stop(broken());
                };
                return stop(precision_budget(
                    lower.rational(),
                    upper.rational(),
                    subject,
                ));
            }
        }
    }
    Ok((start, holds))
}

/// The qualified bounded monitor of a formula claim, over the monitor its
/// product kept (FR-1042), or the report of why the claim has none.
fn qualified_monitor(
    cx: &ProductCx<'_>,
    formula: &fsl_semantics::check::CheckedTemporalFormula,
    monitor: PropertyMonitor,
    reference: Option<&ObjectReference>,
) -> Step<fsl_eval::automaton::QualifiedBoundedMonitor> {
    let claim = cx.claim;
    let subject = cx.subject();
    let context = match claim_subject::monitor_context(claim, reference) {
        Ok(context) => context,
        Err(error) => {
            return stop(graph_failure_at_claim(
                error,
                &cx.limits,
                subject,
                Some(claim),
            ))
        }
    };
    match fsl_eval::automaton::QualifiedBoundedMonitor::from_monitor(
        &formula.formula().evaluator_view(),
        &context,
        monitor,
        cx.limits.model.max_automaton_states,
    ) {
        Ok(monitor) => Ok(monitor),
        Err(error) => stop(bounded_monitor_failure(error, subject, claim)),
    }
}

/// The qualified monitor of a claim that may have no formula: none for a
/// claim without one, and an engine fault for a formula whose product kept
/// no monitor.
fn optional_monitor(
    cx: &ProductCx<'_>,
    formula: Option<&fsl_semantics::check::CheckedTemporalFormula>,
    monitor: Option<PropertyMonitor>,
    reference: Option<&ObjectReference>,
) -> Step<Option<fsl_eval::automaton::QualifiedBoundedMonitor>> {
    match (formula, monitor) {
        (Some(formula), Some(monitor)) => {
            qualified_monitor(cx, formula, monitor, reference).map(Some)
        }
        (None, _) => Ok(None),
        (Some(_), None) => stop(broken()),
    }
}

/// What the claim's subject is checked and written over: the admitted model
/// system, the independent checker, and the claim's bindings.
struct ClaimSystem<'a> {
    item: fsl_package::ObligationIdentity,
    system: ModelSystem<'a>,
    checker: ProbabilityCheckSubject<'a>,
    bindings: Vec<fsl_replay::ClaimBinding>,
    binding: Option<fsl_replay::ClaimBinding>,
}

impl<'a> ClaimSystem<'a> {
    /// Admit the claim's item identity, system, checker and bindings, reusing
    /// the system the form already admitted.
    fn admit(cx: &ProductCx<'a>, system: Option<ModelSystem<'a>>) -> Step<Self> {
        let claim = cx.claim;
        let limits = cx.limits;
        let cancel = cx.cancel;
        let simulation = &cx.simulation;
        let subject = cx.subject();
        let item = match claim_subject::claim_identity(claim) {
            Ok(item) => item,
            Err(error) => {
                return stop(graph_failure_at_claim(error, &limits, subject, Some(claim)))
            }
        };
        let admitted = match system {
            Some(system) => Ok(system),
            None => ModelSystem::new_with_cancel(simulation.clone(), cancel),
        };
        let checker = check_subject(simulation, cancel);
        if let Some(cause) = cancel.tripped() {
            return stop(settled(ExactProbBuildIssue::Cancelled(cause), subject));
        }
        let Ok(system) = admitted else {
            return stop(broken());
        };
        let Some(Ok(checker)) = checker else {
            return stop(broken());
        };
        let bindings = match claim_subject::claim_bindings(&system, claim) {
            Ok(bindings) => bindings,
            Err(error) => {
                return stop(graph_failure_at_claim(error, &limits, subject, Some(claim)))
            }
        };
        let binding = match bindings.as_slice() {
            [binding] => Some(binding.clone()),
            _ => None,
        };
        Ok(Self {
            item,
            system,
            checker,
            bindings,
            binding,
        })
    }

    /// The object the claim's first binding names.
    fn reference(&self) -> Option<&ObjectReference> {
        self.bindings.first().map(|binding| &binding.reference)
    }

    /// The object of the binding whose instance is the one `start` roots,
    /// else the first binding's.
    fn witness_reference(
        &self,
        product: &ProbProduct,
        start: crate::exact_probabilistic::ProbStateId,
    ) -> Option<&ObjectReference> {
        product
            .initial
            .iter()
            .find(|(_, _, initial)| *initial == start)
            .and_then(|(_, instance, _)| instance.as_ref())
            .and_then(|instance| {
                self.bindings
                    .iter()
                    .find(|binding| &binding.instance == instance)
            })
            .map(|binding| &binding.reference)
            .or_else(|| self.reference())
    }
}

/// The solved product a claim is settled over, with the verdict read at its
/// root. Every settlement stage below takes it whole.
#[derive(Clone, Copy)]
struct Settling<'s, 'a> {
    cx: &'s ProductCx<'a>,
    shape: &'s Shape<'a>,
    prep: &'s Prepared,
    sys: &'s ClaimSystem<'a>,
    values: &'s [ExtRational],
    policy: &'s [Option<usize>],
    fair_policy: Option<&'s [Option<crate::exact_probabilistic::SchedulerChoice>]>,
    start: crate::exact_probabilistic::ProbStateId,
    holds: bool,
}

/// The proved settlement of a fair eventual claim whose bound holds over the
/// complete product (FR-1041, FR-1042): from the interval's two documents when
/// the solve ended in one, else from the exact values.
#[implements("FR-1041-AC-1")]
fn settle_fair_proved(
    at: &Settling<'_, '_>,
    interval: Option<&Interval>,
    candidate_budget: &mut Option<candidate::CandidateBudget<'_>>,
    accounting: &mut accounting::Capture,
) -> Option<EngineReport> {
    let Settling {
        cx,
        shape,
        prep,
        sys,
        values,
        holds,
        ..
    } = *at;
    let claim = cx.claim;
    let claims = cx.claims;
    let limits = cx.limits;
    let cancel = cx.cancel;
    let work = &cx.work;
    let subject = cx.subject();
    let bound = shape.bound;
    let extremum = shape.extremum;
    let fair_eventual = shape.fair_eventual;
    let document_limits = shape.document_limits;
    let product = &prep.product;
    let lower_product = &prep.lower_product;
    let item = &sys.item;
    let system = &sys.system;
    let checker = &sys.checker;
    let bindings = &sys.bindings;
    if fair_eventual && holds && lower_product.is_none() {
        if let Some(interval) = interval {
            let Some(candidate_budget) = candidate_budget.as_mut() else {
                return Some(broken());
            };
            let mut make_document = |ends: &[crate::exact_probabilistic::Dyadic], side| {
                let values = ends
                    .iter()
                    .map(|end| ExtRational::Finite(end.rational()))
                    .collect::<Vec<_>>();
                let certificate =
                    candidate::values(&product, &bindings, &values, candidate_budget)?;
                let document = proof_document::probability_proof_document(
                    &system,
                    claim,
                    &item,
                    &certificate,
                    accounting::document(accounting, document_limits),
                    cancel,
                    Some(work),
                )?;
                let bytes = fsl_replay::write_value_bounds_proof_document(
                    &document,
                    side,
                    bound_members::proof_members(&document, side)?,
                    accounting::document(accounting, document_limits),
                    cancel,
                    Some(work),
                )?;
                let check = checker.check_document_as_with_work_scope(
                    claims,
                    &item,
                    &bytes,
                    interval_role(side, bound),
                    accounting::document(accounting, document_limits),
                    cancel,
                    &work,
                )?;
                Ok::<_, ProbabilityDocumentError>((certificate, check))
            };
            let lower = make_document(&interval.lower, fsl_replay::SubsystemBoundKind::Lower);
            let upper = make_document(&interval.upper, fsl_replay::SubsystemBoundKind::Upper);
            return Some(
                match finish_interval(
                    IntervalSettlement {
                        bound,
                        limits: &limits,
                        claim,
                        lower,
                        upper,
                        binding: sys.binding.as_ref(),
                        extremum,
                        method: interval.method,
                    },
                    subject,
                    &system,
                    cancel,
                ) {
                    Ok(report) => report,
                    Err(report) => *report,
                },
            );
        }
    }
    if fair_eventual && holds && lower_product.is_none() {
        let Some(candidate_budget) = candidate_budget.as_mut() else {
            return Some(broken());
        };
        let certificate = match candidate::values(&product, &bindings, &values, candidate_budget) {
            Ok(certificate) => certificate,
            Err(error) => return Some(document_failure_at_claim(error, subject, claim)),
        };
        let checked = proof_document::probability_proof_document(
            &system,
            claim,
            &item,
            &certificate,
            accounting::document(accounting, document_limits),
            cancel,
            Some(work),
        )
        .and_then(|document| {
            write_probability_proof_document_with_work_scope(
                &document,
                accounting::document(accounting, document_limits),
                cancel,
                &work,
            )
        })
        .and_then(|bytes| {
            checker.check_document_as_with_work_scope(
                claims,
                &item,
                &bytes,
                fsl_replay::CertificateRole::Claim,
                accounting::document(accounting, document_limits),
                cancel,
                &work,
            )
        });
        return Some(proof_output(
            checked_report_at_claim(
                checked,
                certificate,
                sys.binding.clone(),
                extremum,
                subject,
                claim,
            ),
            &system,
            cancel,
        ));
    }
    None
}

/// The proved settlement of a claim over a partial product (FSpec FR-411
/// "Evidence on a partial product"): a lower certificate for the bound of a
/// holding claim, and the state limit for every other.
#[implements("FR-1042-AC-11", "FSpec-FR-411-AC-8")]
fn settle_partial_lower(
    at: &Settling<'_, '_>,
    interval: Option<&Interval>,
    accounting: &mut accounting::Capture,
) -> Option<EngineReport> {
    let Settling {
        cx,
        shape,
        prep,
        sys,
        values,
        holds,
        ..
    } = *at;
    let claim = cx.claim;
    let claims = cx.claims;
    let limits = cx.limits;
    let cancel = cx.cancel;
    let work = &cx.work;
    let subject = cx.subject();
    let bound = shape.bound;
    let extremum = shape.extremum;
    let expected_reward = shape.expected_reward;
    let document_limits = shape.document_limits;
    let product = &prep.product;
    let lower_product = &prep.lower_product;
    let item = &sys.item;
    let system = &sys.system;
    let checker = &sys.checker;
    let reference = sys.reference();
    let tamper = cx.tamper;
    if lower_product.is_some() {
        if !holds || !matches!(bound, Bound::AtLeast(_)) {
            return Some(max_states_limit(&limits, subject));
        }
        let binding = sys.binding.clone();
        let io = fsl_replay::ProbabilityDocumentIoLimits {
            bytes: document_limits.bytes,
            storage_bytes: document_limits.storage_bytes,
        };
        let checked = (|| {
            let mut certificate = certificate_of(
                &product,
                reference,
                &values,
                accounting::io(accounting, io),
                cancel,
            )?;
            if let Some(tamper) = tamper {
                tamper(&mut certificate);
            }
            let document = partial_document::partial_lower_proof_document(
                &system,
                claim,
                &item,
                &certificate,
                accounting::document(accounting, document_limits),
                cancel,
                Some(work),
            )?;
            certificate.values = document.document().values.clone();
            let bytes = fsl_replay::write_value_bounds_proof_document(
                &document,
                fsl_replay::SubsystemBoundKind::Lower,
                bound_members::proof_members(&document, fsl_replay::SubsystemBoundKind::Lower)?,
                accounting::document(accounting, document_limits),
                cancel,
                Some(work),
            )?;
            let check = checker.check_document_as_with_work_scope(
                claims,
                &item,
                &bytes,
                fsl_replay::CertificateRole::Claim,
                accounting::document(accounting, document_limits),
                cancel,
                &work,
            )?;
            Ok::<_, ProbabilityDocumentError>((certificate, check))
        })();
        let (certificate, check) = match checked {
            Ok(checked) => checked,
            Err(error) => return Some(document_failure_at_claim(error, subject, claim)),
        };
        let ExactProbabilityCertificateCheck::Accepted(accepted) = &check else {
            return Some(proof_output(
                checked_report_at_claim(Ok(check), certificate, binding, extremum, subject, claim),
                &system,
                cancel,
            ));
        };
        let upper = if expected_reward {
            fsl_replay::ExactBound::Infinity
        } else {
            fsl_replay::ExactBound::Finite(fsl_replay::ExactRational::new(Rational::from_integer(
                1_i64.into(),
            )))
        };
        let evidence = Box::new(ExactProbabilityEvidence {
            certificate,
            value: accepted.value().clone(),
            side: accepted.side(),
        });
        let binding = binding.map(|bound| bound.reference);
        let method = interval.map_or(
            fsl_replay::BoundsMethod::IntervalIteration {
                precision_bits: limits.max_precision_bits,
                sweeps: limits.max_iterations,
            },
            |interval| interval.method,
        );
        return Some(proof_output(
            EngineReport::Exact(Box::new(ExactReport::ProvedPartialBounds {
                backend_basis: None,
                claim: check,
                upper,
                method,
                extremum,
                binding,
                evidence,
            })),
            &system,
            cancel,
        ));
    }
    None
}

/// The refutation of a claim whose bound does not hold: the fair witness, the
/// subsystem lower certificate, or the replayed path set, by the claim's form
/// and the subject's shape.
fn refute<'s>(
    at: &Settling<'s, '_>,
    interval: Option<&Interval>,
    monitor: Option<PropertyMonitor>,
    candidate_budget: &mut Option<candidate::CandidateBudget<'s>>,
    accounting: &mut accounting::Capture,
) -> EngineReport {
    let Settling {
        cx,
        shape,
        prep,
        sys,
        values,
        policy,
        fair_policy,
        start,
        ..
    } = *at;
    let claim = cx.claim;
    let limits = cx.limits;
    let cancel = cx.cancel;
    let work = &cx.work;
    let subject = cx.subject();
    let bound = shape.bound;
    let bounded_formula = shape.bounded_formula;
    let expected_reward = shape.expected_reward;
    let fair_eventual = shape.fair_eventual;
    let bounded_fair = shape.bounded_fair;
    let document_limits = shape.document_limits;
    let product = &prep.product;
    let target = &prep.target;
    let system = &sys.system;
    let checker = &sys.checker;
    let reference = sys.reference();
    let tamper_witness = cx.tamper_witness;
    let witness_reference = sys.witness_reference(product, start);
    if interval.is_some() && !fair_eventual {
        return rational_bits_limit(&limits, subject);
    }
    if bounded_fair {
        return not_yet();
    }
    if let Some(fair_policy) = fair_policy {
        let bounded_monitor = match optional_monitor(cx, bounded_formula, monitor, reference) {
            Ok(monitor) => monitor,
            Err(report) => return *report,
        };
        // FR-200, FR-413: replay checks every bottom component of the
        // induced randomized chain, including cyclic subjects.
        return replay_fair_refutation(ReplayFairRefutation {
            system: &system,
            checker: &checker,
            claim,
            product: &product,
            policy: fair_policy,
            initial: start,
            values: &values,
            target: &target,
            bound,
            binding: reference,
            limits: &limits,
            cancel,
            subject,
            monitor: bounded_monitor.as_ref(),
            tamper: tamper_witness,
            work: &work,
            accounting,
        });
    }
    let mut own_budget = candidate::CandidateBudget::new(
        accounting::candidate(accounting, document_limits),
        &work,
        cancel,
    );
    let mut subsystem_refutation = || {
        let budget = match candidate_budget.as_mut() {
            Some(budget) => budget,
            None => &mut own_budget,
        };
        subsystem::refute(
            &system,
            &checker,
            claim,
            &product,
            &policy,
            start,
            &values,
            witness_reference,
            &limits,
            cancel,
            subject,
            budget,
            tamper_witness,
            accounting,
        )
    };
    if expected_reward {
        return subsystem_refutation();
    }
    // The path-set search never starts on a cyclic subject (FR-202): an
    // unwindowed `eventually`, `always` or `until` there is refuted by
    // the event-avoidance lower certificate for its violation.
    if let ProbForm::Reach { .. } = &claim.form {
        match acyclic_subject(
            cx.simulation.clone(),
            work.clone(),
            &limits,
            cancel,
            subject,
        ) {
            Ok(true) => {}
            Ok(false) => return subsystem_refutation(),
            Err(report) => return *report,
        }
    }
    let bounded_monitor = match optional_monitor(cx, bounded_formula, monitor, reference) {
        Ok(monitor) => monitor,
        Err(report) => return *report,
    };
    replay_refutation(ReplayRefutation {
        system: &system,
        checker: &checker,
        claim,
        product: &product,
        policy: &policy,
        initial: start,
        target: &target,
        binding: reference,
        monitor: bounded_monitor.as_ref(),
        limits: &limits,
        cancel,
        subject,
        tamper: tamper_witness,
        work: &work,
        accounting,
    })
}

/// The proved settlement of a claim the solve ended in an interval for
/// (FR-1042): the interval's two documents, with precision raised until the
/// checker accepts them when the claim has a monitor.
fn settle_interval_claim(
    at: &Settling<'_, '_>,
    interval: Interval,
    monitor: Option<PropertyMonitor>,
    accounting: &mut accounting::Capture,
) -> EngineReport {
    let Settling {
        cx,
        shape,
        prep,
        sys,
        ..
    } = *at;
    let claim = cx.claim;
    let claims = cx.claims;
    let limits = cx.limits;
    let cancel = cx.cancel;
    let work = &cx.work;
    let subject = cx.subject();
    let bound = shape.bound;
    let extremum = shape.extremum;
    let bounded_formula = shape.bounded_formula;
    let product = &prep.product;
    let item = &sys.item;
    let system = &sys.system;
    let checker = &sys.checker;
    let binding = sys.binding.clone();
    let reference = sys.reference();
    let meter = cx.meter;
    let tamper = cx.tamper;
    let qualified = match (bounded_formula, monitor) {
        (Some(formula), Some(monitor)) => {
            match qualified_monitor(cx, formula, monitor, reference) {
                Ok(monitor) => Some(monitor),
                Err(report) => return *report,
            }
        }
        (None, None) => None,
        _ => return broken(),
    };
    let subject_of = IntervalSubject {
        system,
        checker,
        claims,
        claim,
        item,
        product,
        reference,
        monitor: qualified.as_ref(),
        bound,
        extremum,
        binding: binding.as_ref(),
        work,
        request_limits: &limits,
    };
    if subject_of.monitor.is_some() {
        return raise_until_accepted(
            &product,
            bound,
            &limits,
            cancel,
            interval,
            |interval, accounting| {
                settle_interval(
                    &subject_of,
                    interval,
                    ProbabilityDocumentLimits::for_interval(&limits, meter),
                    cancel,
                    tamper,
                    subject,
                    accounting,
                )
            },
            accounting,
        );
    }
    match settle_interval(
        &subject_of,
        &interval,
        ProbabilityDocumentLimits::for_interval(&limits, meter),
        cancel,
        tamper,
        subject,
        accounting,
    ) {
        Ok(report) => report,
        Err(report) => *report,
    }
}

/// The proved settlement of a claim whose bound holds with exact values:
/// the certificate, its proof document, and the checker's acceptance.
fn settle_certificate(
    at: &Settling<'_, '_>,
    monitor: Option<PropertyMonitor>,
    candidate_budget: &mut Option<candidate::CandidateBudget<'_>>,
    accounting: &mut accounting::Capture,
) -> EngineReport {
    let Settling {
        cx,
        shape,
        prep,
        sys,
        values,
        ..
    } = *at;
    let claim = cx.claim;
    let claims = cx.claims;
    let cancel = cx.cancel;
    let work = &cx.work;
    let subject = cx.subject();
    let extremum = shape.extremum;
    let bounded_formula = shape.bounded_formula;
    let expected_reward = shape.expected_reward;
    let state_predicate = shape.state_predicate;
    let document_limits = shape.document_limits;
    let product = &prep.product;
    let item = &sys.item;
    let system = &sys.system;
    let checker = &sys.checker;
    let bindings = &sys.bindings;
    let binding = sys.binding.clone();
    let reference = sys.reference();
    let tamper = cx.tamper;
    record_work_checkpoint(ExactWorkPhase::Product, work, true);
    record_work_checkpoint(ExactWorkPhase::CertificateProduction, work, false);
    let qualified = match (bounded_formula, monitor) {
        (Some(formula), Some(monitor)) => {
            match qualified_monitor(cx, formula, monitor, reference) {
                Ok(monitor) => Some(monitor),
                Err(report) => return *report,
            }
        }
        _ => None,
    };
    let certificate = match (bounded_formula, qualified.as_ref()) {
        (Some(_), Some(monitor)) => bounded_certificate_of(
            product,
            reference,
            values,
            monitor,
            accounting::io(
                accounting,
                fsl_replay::ProbabilityDocumentIoLimits {
                    bytes: document_limits.bytes,
                    storage_bytes: document_limits.storage_bytes,
                },
            ),
            cancel,
            candidate_budget.as_mut(),
        ),
        (None, _) if candidate_budget.is_some() => candidate::values(
            product,
            bindings,
            values,
            candidate_budget
                .as_mut()
                .expect("quantitative candidate budget"),
        ),
        (None, _) => certificate_of(
            product,
            reference,
            values,
            if state_predicate || expected_reward {
                accounting::io(
                    accounting,
                    fsl_replay::ProbabilityDocumentIoLimits {
                        bytes: document_limits.bytes,
                        storage_bytes: document_limits.storage_bytes,
                    },
                )
            } else {
                fsl_replay::ProbabilityDocumentIoLimits::default()
            },
            cancel,
        ),
        (Some(_), None) => return broken(),
    };
    let mut certificate = match certificate {
        Ok(certificate) => certificate,
        Err(error) => return document_failure_at_claim(error, subject, claim),
    };
    if let Some(tamper) = tamper {
        tamper(&mut certificate);
    }
    let positive_infinity_values = if expected_reward {
        let Some(budget) = candidate_budget.as_mut() else {
            return broken();
        };
        match candidate::positive_infinity_values(product, bindings, values, budget) {
            Ok(values) => values,
            Err(error) => return document_failure_at_claim(error, subject, claim),
        }
    } else {
        Vec::new()
    };
    let checked = (|| {
        let document = match qualified.as_ref() {
            Some(monitor) => proof_document::bounded_proof_document(
                system,
                claim,
                item,
                product,
                monitor,
                reference,
                &certificate,
                accounting::document(accounting, document_limits),
                cancel,
                Some(work),
            )?,
            None => {
                let mut cx = proof_document::Cx::new(document_limits, cancel, Some(work));
                proof_document::probability_proof_document_with_infinite_values(
                    system,
                    claim,
                    item,
                    &certificate,
                    &positive_infinity_values,
                    &mut cx,
                )?
            }
        };
        let document = document.with_positive_infinity_values(positive_infinity_values.clone());
        certificate.values = document.document().values.clone();
        let bytes = write_probability_proof_document_with_work_scope(
            &document,
            accounting::document(accounting, document_limits),
            cancel,
            work,
        )?;
        record_work_checkpoint(ExactWorkPhase::CertificateProduction, work, true);
        record_work_checkpoint(ExactWorkPhase::CertificateCheck, work, false);
        let check = checker.check_document_as_with_work_scope(
            claims,
            item,
            &bytes,
            fsl_replay::CertificateRole::Claim,
            accounting::document(accounting, document_limits),
            cancel,
            work,
        );
        record_work_checkpoint(ExactWorkPhase::CertificateCheck, work, check.is_ok());
        check
    })();
    proof_output(
        checked_report_at_claim(checked, certificate, binding, extremum, subject, claim),
        system,
        cancel,
    )
}

fn compare_ext_rational(
    left: &crate::exact_probabilistic::ExtRational,
    right: &crate::exact_probabilistic::ExtRational,
) -> std::cmp::Ordering {
    use crate::exact_probabilistic::ExtRational;
    match (left, right) {
        (ExtRational::Finite(left), ExtRational::Finite(right)) => left.cmp(right),
        (ExtRational::Finite(_), ExtRational::PlusInfinity) => std::cmp::Ordering::Less,
        (ExtRational::PlusInfinity, ExtRational::Finite(_)) => std::cmp::Ordering::Greater,
        (ExtRational::PlusInfinity, ExtRational::PlusInfinity) => std::cmp::Ordering::Equal,
    }
}

/// The model state named by a product root, for source-bound witness replay.
pub(super) fn model_initial_state(
    system: &ModelSystem<'_>,
    product: &ProbProduct,
    start: crate::exact_probabilistic::ProbStateId,
) -> Result<Option<fsl_eval::simulation::model::ModelSimState>, fsl_eval::simulation::ExpansionStop>
{
    let Some((index, _, _)) = product
        .initial
        .iter()
        .find(|(_, _, initial)| *initial == start)
    else {
        return Ok(None);
    };
    let Ok(index) = usize::try_from(*index) else {
        return Ok(None);
    };
    let initials = system.try_initial()?;
    Ok(initials.get(index).cloned())
}

/// Whether the subject's model graph is acyclic. The reading admits the model
/// and enumerates its graph under the item's `work` allowance, so it spends
/// only what the item's build left (FR-120, FR-203).
fn acyclic_subject(
    simulation: ModelSimulationRequest<'_>,
    work: WorkScope,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    cancel: &Cancel,
    subject: SubjectLimits<'_>,
) -> Result<bool, Box<EngineReport>> {
    let system = admit_in_scope(simulation, work, cancel)
        .map_err(|refusal| Box::new(build_refusal(refusal, subject)))?;
    subject_shape::acyclic_model_graph(&system, limits, cancel)
        .map_err(|error| Box::new(document_failure(error, subject)))
}

/// Prepare a complete genuine basis while its original runtime and invocation
/// policy are still available. Native accepted-token construction stays shared
/// with final settlement; only the transport's typed reference slots change.
#[implements("FR-940-AC-61", "FR-277-AC-14")]
fn proof_output(
    mut report: EngineReport,
    system: &ModelSystem<'_>,
    cancel: &Cancel,
) -> EngineReport {
    if system.input().reference_budget().is_none() {
        return report;
    }
    let EngineReport::Exact(exact) = &mut report else {
        return report;
    };
    let basis = match exact.as_ref() {
        ExactReport::Proved {
            check,
            extremum,
            binding,
            ..
        } => fsl_replay::ProofBasis::from_exact_probability(check, *extremum, binding.clone()),
        ExactReport::ProvedBounds {
            claim,
            counterpart,
            method,
            extremum,
            binding,
            ..
        } => fsl_replay::ProofBasis::from_probability_bounds(
            claim,
            counterpart,
            *method,
            *extremum,
            binding.clone(),
        ),
        ExactReport::ProvedPartialBounds {
            claim,
            upper,
            method,
            extremum,
            binding,
            ..
        } => fsl_replay::ProofBasis::from_partial_probability_bounds(
            claim,
            upper.clone(),
            *method,
            *extremum,
            binding.clone(),
        ),
        _ => return report,
    };
    let Some(basis) = basis else {
        return broken();
    };
    let wire = match serde_json::to_value(basis) {
        Ok(wire) => wire,
        Err(_) => return broken(),
    };
    let output = match super::reference_output::with_system(system, cancel, |scope| {
        scope.retain_output(&wire, fsl_replay::ReferenceOutputKind::ProofBasis)
    }) {
        Ok(output) => output,
        Err(cause) => return EngineReport::Refused(Refusal::ReferenceOutput(Box::new(cause))),
    };
    match exact.as_mut() {
        ExactReport::Proved { backend_basis, .. }
        | ExactReport::ProvedBounds { backend_basis, .. }
        | ExactReport::ProvedPartialBounds { backend_basis, .. } => *backend_basis = output,
        _ => unreachable!("a native proof basis was selected above"),
    }
    report
}

#[allow(clippy::too_many_arguments)]
fn checked_report_in(
    checked: Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError>,
    certificate: ExactProbabilityCertificate,
    binding: Option<fsl_replay::ClaimBinding>,
    extremum: Option<Extremum>,
    subject: SubjectLimits<'_>,
    system: &ModelSystem<'_>,
    cancel: &Cancel,
) -> EngineReport {
    proof_output(
        checked_report(checked, certificate, binding, extremum, subject),
        system,
        cancel,
    )
}

#[implements("FSpec-FR-331-AC-46", "FR-338-AC-12")]
fn checked_report(
    checked: Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError>,
    certificate: ExactProbabilityCertificate,
    binding: Option<fsl_replay::ClaimBinding>,
    extremum: Option<Extremum>,
    subject: SubjectLimits<'_>,
) -> EngineReport {
    checked_report_with_claim(checked, certificate, binding, extremum, subject, None)
}

#[implements("FR-203-AC-18", "FR-203-AC-19", "FR-203-AC-21", "FR-203-AC-22")]
fn checked_report_at_claim(
    checked: Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError>,
    certificate: ExactProbabilityCertificate,
    binding: Option<fsl_replay::ClaimBinding>,
    extremum: Option<Extremum>,
    subject: SubjectLimits<'_>,
    claim: &fsl_semantics::check::CheckedProbabilisticClaim,
) -> EngineReport {
    checked_report_with_claim(
        checked,
        certificate,
        binding,
        extremum,
        subject,
        Some(claim),
    )
}

#[implements("FR-203-AC-18", "FR-203-AC-19", "FR-203-AC-21", "FR-203-AC-22")]
fn checked_report_with_claim(
    checked: Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError>,
    certificate: ExactProbabilityCertificate,
    binding: Option<fsl_replay::ClaimBinding>,
    extremum: Option<Extremum>,
    subject: SubjectLimits<'_>,
    claim: Option<&fsl_semantics::check::CheckedProbabilisticClaim>,
) -> EngineReport {
    match checked {
        Ok(check) => match &check {
            ExactProbabilityCertificateCheck::Accepted(accepted) => {
                let evidence = Box::new(ExactProbabilityEvidence {
                    certificate,
                    value: accepted.value().clone(),
                    side: accepted.side(),
                });
                let binding = binding.map(|bound| bound.reference);
                EngineReport::Exact(Box::new(ExactReport::Proved {
                    backend_basis: None,
                    check,
                    extremum,
                    binding,
                    evidence: Some(evidence),
                }))
            }
            ExactProbabilityCertificateCheck::AcceptedVacuous(_)
            | ExactProbabilityCertificateCheck::AcceptedInfinite(_) => {
                EngineReport::Exact(Box::new(ExactReport::Proved {
                    backend_basis: None,
                    check,
                    extremum: None,
                    binding: None,
                    evidence: None,
                }))
            }
            ExactProbabilityCertificateCheck::NoInitialState => {
                EngineReport::Exact(Box::new(ExactReport::NoInitialState))
            }
            ExactProbabilityCertificateCheck::NoInstance => {
                EngineReport::Exact(Box::new(ExactReport::NoInstance))
            }
            ExactProbabilityCertificateCheck::Rejected(rejection) => {
                let rule = match rejection.rule {
                    ProbabilityCertificateRule::InequalityFails => CertificateRule::InequalityFails,
                    ProbabilityCertificateRule::ThresholdMissed => CertificateRule::ThresholdMissed,
                    ProbabilityCertificateRule::Malformed => CertificateRule::Malformed,
                    ProbabilityCertificateRule::RankMissing => CertificateRule::RankMissing,
                    ProbabilityCertificateRule::RankBroken => CertificateRule::RankBroken,
                };
                match &rejection.at {
                    ProbabilityCertificateLocus::ProductState(at) => {
                        EngineReport::Exact(Box::new(ExactReport::Rejected {
                            rule,
                            at: CertificateLocus::ProbabilityProductState(at.clone()),
                        }))
                    }
                    ProbabilityCertificateLocus::ProductPart { key, part } => {
                        EngineReport::Exact(Box::new(ExactReport::Rejected {
                            rule,
                            at: CertificateLocus::ProbabilityProductPart {
                                key: key.clone(),
                                part: *part,
                            },
                        }))
                    }
                    ProbabilityCertificateLocus::Member(name) => {
                        let Some(member) = fsl_replay::CertificateMember::ALL
                            .iter()
                            .find(|member| member.as_str() == *name)
                        else {
                            return broken();
                        };
                        EngineReport::Exact(Box::new(ExactReport::Rejected {
                            rule,
                            at: CertificateLocus::CertificateMember(*member),
                        }))
                    }
                }
            }
        },
        Err(error) => match claim {
            Some(claim) => document_failure_at_claim(error, subject, claim),
            None => document_failure(error, subject),
        },
    }
}

#[implements("FR-203-AC-20")]
fn document_failure(error: ProbabilityDocumentError, subject: SubjectLimits<'_>) -> EngineReport {
    match error {
        ProbabilityDocumentError::Subject(error) => {
            build_refusal(ProductRefusal::Admission(*error), subject)
        }
        ProbabilityDocumentError::Cancelled(cause) => {
            settled(ExactProbBuildIssue::Cancelled(cause), subject)
        }
        ProbabilityDocumentError::Limit { limit, bound, .. } => settled(
            ExactProbBuildIssue::Limit {
                limit: limit.model_limit(),
                value: bound,
            },
            subject,
        ),
        ProbabilityDocumentError::Accounting(incomplete) => settled(
            ExactProbBuildIssue::Limit {
                limit: ModelCheckLimit::EvaluationMeter {
                    counter: incomplete.limit_kind,
                },
                value: incomplete.limit,
            },
            subject,
        ),
        ProbabilityDocumentError::IntegerText { bit_bound, .. } => settled(
            ExactProbBuildIssue::Limit {
                limit: ModelCheckLimit::ExactProbMaxRationalBits,
                value: bit_bound,
            },
            subject,
        ),
        ProbabilityDocumentError::KeyEncoding(fsl_eval::simulation::EncodingRefusal::Limit(
            limit,
        )) => settled(
            ExactProbBuildIssue::Limit {
                limit: ModelCheckLimit::IdentityInputBytes,
                value: limit.configured_bound(),
            },
            subject,
        ),
        ProbabilityDocumentError::KeyEncoding(
            fsl_eval::simulation::EncodingRefusal::Allocation { requested },
        ) => EngineReport::Refused(Refusal::Allocation {
            requested,
            location: None,
        }),
        ProbabilityDocumentError::KeySizeOverflow => {
            EngineReport::Exact(Box::new(ExactReport::ResourceExhausted))
        }
        ProbabilityDocumentError::KeyEncoding(
            fsl_eval::simulation::EncodingRefusal::NoEncoding(_),
        ) => EngineReport::Refused(Refusal::Declined(
            fsl_replay::ProofRefusalCause::InvalidInput,
            fsl_replay::DeclineCode::Fsl(fsl_foundation::diagnostic::Code::InvalidRuntimeInput),
            filament_semantic_value::catalog::CatalogCode::new(
                "invalid_runtime_input",
                "invalid-value",
            ),
        )),
        ProbabilityDocumentError::KeyDenied => broken(),
        ProbabilityDocumentError::Build(issue) => settled(*issue, subject),
        ProbabilityDocumentError::BuildOutput { issue, transition } => {
            match fsl_replay::settle_exact_prob_build_issue(*issue, subject) {
                Ok(record) => EngineReport::Exact(Box::new(ExactReport::Settled(
                    record.with_backend_transition(transition),
                ))),
                Err(issue) => EngineReport::Refused(super::items::native_exact_build_issue(issue)),
            }
        }
        ProbabilityDocumentError::ReferenceOutput(cause) => {
            EngineReport::Refused(Refusal::ReferenceOutput(cause))
        }
        ProbabilityDocumentError::ZeroWeightComponent { .. } => {
            EngineReport::Refused(Refusal::Unsupported(ZERO_WEIGHT_COMPONENT))
        }
        ProbabilityDocumentError::WorkloadFreeDelays(refusal) => {
            EngineReport::Refused(Refusal::Unsupported(refusal.code()))
        }
        ProbabilityDocumentError::MixedInfiniteCoverage => EngineReport::Refused(
            Refusal::Unsupported(filament_semantic_value::catalog::CatalogCode::new(
                "unsupported_construct",
                "mixed-infinite-coverage",
            )),
        ),
        ProbabilityDocumentError::Unsupported => not_yet(),
        // The product build reports a first undefined read itself (`ProbBuild::Undefined`);
        // one the checker finds after a build that saw none is a disagreement between them.
        ProbabilityDocumentError::UndefinedPredicate(_)
        | ProbabilityDocumentError::MalformedMember(_)
        | ProbabilityDocumentError::Malformed
        | ProbabilityDocumentError::MissingMember(_)
        | ProbabilityDocumentError::MissingMemberAt { .. }
        | ProbabilityDocumentError::UnknownMember { .. }
        | ProbabilityDocumentError::Noncanonical
        | ProbabilityDocumentError::IdentityMismatch
        | ProbabilityDocumentError::ObjectiveMismatch
        | ProbabilityDocumentError::OptimizationMismatch
        | ProbabilityDocumentError::Chain(_) => broken(),
        ProbabilityDocumentError::Graph(fsl_replay::ExactProbabilityGraphError::NoInitialState) => {
            EngineReport::Exact(Box::new(ExactReport::NoInitialState))
        }
        ProbabilityDocumentError::Graph(_) => broken(),
    }
}

/// Preserve the selected claim's typed refusal when a checker reports an
/// unsupported exact graph shape through the document error channel.
#[implements("FR-203-AC-18", "FR-203-AC-19", "FR-203-AC-21", "FR-203-AC-22")]
pub(super) fn document_failure_at_claim(
    error: ProbabilityDocumentError,
    subject: SubjectLimits<'_>,
    claim: &fsl_semantics::check::CheckedProbabilisticClaim,
) -> EngineReport {
    match error {
        ProbabilityDocumentError::Graph(error) => unsupported_graph_failure(&error, Some(claim))
            .unwrap_or_else(|| document_failure(ProbabilityDocumentError::Graph(error), subject)),
        error => document_failure(error, subject),
    }
}

/// A finite-horizon interval EN-5 certifies at both ends instead of writing
/// it as an exact rational (FR-1042).
struct Interval {
    lower: Vec<crate::exact_probabilistic::Dyadic>,
    upper: Vec<crate::exact_probabilistic::Dyadic>,
    precision_bits: u32,
    method: fsl_replay::BoundsMethod,
}

fn complement_dyadic(
    value: &crate::exact_probabilistic::Dyadic,
) -> crate::exact_probabilistic::Dyadic {
    crate::exact_probabilistic::Dyadic {
        mantissa: (BigInt::from(1_u8) << value.exponent) - &value.mantissa,
        exponent: value.exponent,
    }
}

/// What a bounded interval's two documents are written and checked over.
struct IntervalSubject<'a> {
    system: &'a ModelSystem<'a>,
    checker: &'a ProbabilityCheckSubject<'a>,
    claims: &'a [fsl_semantics::check::CheckedProbabilisticClaim],
    claim: &'a fsl_semantics::check::CheckedProbabilisticClaim,
    item: &'a fsl_package::ObligationIdentity,
    product: &'a ProbProduct,
    reference: Option<&'a ObjectReference>,
    monitor: Option<&'a fsl_eval::automaton::QualifiedBoundedMonitor>,
    bound: &'a Bound,
    extremum: Option<Extremum>,
    binding: Option<&'a fsl_replay::ClaimBinding>,
    work: &'a WorkScope,
    request_limits: &'a crate::exact_probabilistic::ExactProbLimits,
}

/// FR-1042: settle an interval's documents, and when a self-checked document
/// is rejected raise the precision (doubling, up to `max_precision_bits`) and
/// try again. The last rejection settles when the cap is reached.
#[implements("FR-621-AC-37")]
fn raise_until_accepted(
    product: &ProbProduct,
    bound: &Bound,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    cancel: &Cancel,
    mut interval: Interval,
    mut settle: impl FnMut(
        &Interval,
        &mut accounting::Capture,
    ) -> Result<EngineReport, Box<EngineReport>>,
    accounting: &mut accounting::Capture,
) -> EngineReport {
    loop {
        let rejected = match settle(&interval, accounting) {
            Ok(report) => return report,
            Err(rejected) => rejected,
        };
        accounting::stopped(accounting, &rejected);
        let raised = interval
            .precision_bits
            .saturating_mul(2)
            .min(limits.max_precision_bits);
        if raised <= interval.precision_bits {
            return *rejected;
        }
        let next = crate::exact_probabilistic::ExactProbLimits {
            precision_bits: raised,
            ..*limits
        };
        match decide_bounded_event(
            product,
            bound,
            accounting::bounded_solver(accounting, &next),
            cancel,
        ) {
            Ok(FhResult::Bounds {
                lower,
                upper,
                precision_bits,
                ..
            }) if precision_bits > interval.precision_bits => {
                interval = Interval {
                    lower,
                    upper,
                    precision_bits,
                    method: fsl_replay::BoundsMethod::BackwardInduction { precision_bits },
                };
            }
            _ => return *rejected,
        }
    }
}

/// FR-1042: certify a decided interval with its `lower` and `upper` documents
/// and settle by the claim's side. Each document is checked before it is
/// reported, and a rejection of either settles `inconclusive`.
#[implements("FR-621-AC-37")]
fn settle_interval(
    subject_of: &IntervalSubject<'_>,
    interval: &Interval,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    tamper: Option<&dyn Fn(&mut ExactProbabilityCertificate)>,
    subject: SubjectLimits<'_>,
    accounting: &mut accounting::Capture,
) -> Result<EngineReport, Box<EngineReport>> {
    use fsl_replay::SubsystemBoundKind;
    let io = fsl_replay::ProbabilityDocumentIoLimits {
        bytes: limits.bytes,
        storage_bytes: limits.storage_bytes,
    };
    let mut sides = Vec::with_capacity(2);
    for (side, ends) in [
        (SubsystemBoundKind::Lower, &interval.lower),
        (SubsystemBoundKind::Upper, &interval.upper),
    ] {
        let values = ends
            .iter()
            .map(|end| ExtRational::Finite(end.rational()))
            .collect::<Vec<_>>();
        let checked = (|| {
            let mut certificate = match subject_of.monitor {
                Some(monitor) => bounded_certificate_of(
                    subject_of.product,
                    subject_of.reference,
                    &values,
                    monitor,
                    io,
                    cancel,
                    None,
                )?,
                None => certificate_of(
                    subject_of.product,
                    subject_of.reference,
                    &values,
                    accounting::io(accounting, io),
                    cancel,
                )?,
            };
            if let Some(tamper) = tamper {
                tamper(&mut certificate);
            }
            let document = match subject_of.monitor {
                Some(monitor) => proof_document::bounded_proof_document(
                    subject_of.system,
                    subject_of.claim,
                    subject_of.item,
                    subject_of.product,
                    monitor,
                    subject_of.reference,
                    &certificate,
                    limits,
                    cancel,
                    Some(subject_of.work),
                )?,
                None => proof_document::probability_proof_document(
                    subject_of.system,
                    subject_of.claim,
                    subject_of.item,
                    &certificate,
                    limits,
                    cancel,
                    Some(subject_of.work),
                )?,
            };
            certificate.values = document.document().values.clone();
            let bytes = fsl_replay::write_value_bounds_proof_document(
                &document,
                side,
                bound_members::proof_members(&document, side)?,
                limits,
                cancel,
                Some(subject_of.work),
            )?;
            let check = subject_of.checker.check_document_as_with_work_scope(
                subject_of.claims,
                subject_of.item,
                &bytes,
                interval_role(side, subject_of.bound),
                accounting::document(accounting, limits),
                cancel,
                subject_of.work,
            )?;
            Ok::<_, ProbabilityDocumentError>((certificate, check))
        })();
        sides.push((side, checked));
    }
    let mut documents = sides.into_iter().map(|(_, checked)| checked);
    let (Some(lower), Some(upper)) = (documents.next(), documents.next()) else {
        return Ok(broken());
    };
    finish_interval(
        IntervalSettlement {
            bound: subject_of.bound,
            limits: subject_of.request_limits,
            claim: subject_of.claim,
            lower,
            upper,
            binding: subject_of.binding,
            extremum: subject_of.extremum,
            method: interval.method,
        },
        subject,
        subject_of.system,
        cancel,
    )
}

/// FR-1042: a value-bounds document of `side` is the claim side of `bound`
/// when it bounds the value from the side the claim compares it: `lower` for
/// `AtLeast`, `upper` for `AtMost`; otherwise it is the counterpart.
fn interval_role(
    side: fsl_replay::SubsystemBoundKind,
    bound: &Bound,
) -> fsl_replay::CertificateRole {
    match (side, bound) {
        (fsl_replay::SubsystemBoundKind::Lower, Bound::AtLeast(_))
        | (fsl_replay::SubsystemBoundKind::Upper, Bound::AtMost(_)) => {
            fsl_replay::CertificateRole::Claim
        }
        (fsl_replay::SubsystemBoundKind::Lower, Bound::AtMost(_))
        | (fsl_replay::SubsystemBoundKind::Upper, Bound::AtLeast(_)) => {
            fsl_replay::CertificateRole::Counterpart
        }
    }
}

/// A stop of an interval document names the setting that raises its bound
/// (FR-255): `max_precision_bits` when the widened term binds it, else
/// `max_rational_bits`.
fn interval_failure(
    error: ProbabilityDocumentError,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    subject: SubjectLimits<'_>,
) -> EngineReport {
    let scalar_stop = matches!(
        &error,
        ProbabilityDocumentError::Limit {
            limit: fsl_replay::ProbabilityDocumentLimit::RationalBits,
            ..
        } | ProbabilityDocumentError::IntegerText { .. }
    );
    if !scalar_stop {
        return document_failure(error, subject);
    }
    let (limit, value) = ProbabilityDocumentLimits::interval_scalar_setting(limits);
    settled(ExactProbBuildIssue::Limit { limit, value }, subject)
}

#[implements("FR-203-AC-18", "FR-203-AC-19", "FR-203-AC-21", "FR-203-AC-22")]
fn interval_failure_at_claim(
    error: ProbabilityDocumentError,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    subject: SubjectLimits<'_>,
    claim: &fsl_semantics::check::CheckedProbabilisticClaim,
) -> EngineReport {
    if matches!(
        &error,
        ProbabilityDocumentError::Limit {
            limit: fsl_replay::ProbabilityDocumentLimit::RationalBits,
            ..
        } | ProbabilityDocumentError::IntegerText { .. }
    ) {
        interval_failure(error, limits, subject)
    } else {
        document_failure_at_claim(error, subject, claim)
    }
}

/// An interval end's certificate and the checker's verdict on its document.
type IntervalDocument = Result<
    (
        ExactProbabilityCertificate,
        ExactProbabilityCertificateCheck,
    ),
    ProbabilityDocumentError,
>;

struct IntervalSettlement<'a> {
    bound: &'a Bound,
    limits: &'a crate::exact_probabilistic::ExactProbLimits,
    claim: &'a fsl_semantics::check::CheckedProbabilisticClaim,
    lower: IntervalDocument,
    upper: IntervalDocument,
    binding: Option<&'a fsl_replay::ClaimBinding>,
    extremum: Option<Extremum>,
    method: fsl_replay::BoundsMethod,
}

/// Settle a decided interval from its two checked documents: `proved` with
/// `ValueBounds` only when the claim side's document and its counterpart are
/// both accepted, and a rejection of either as that document's rejection.
#[implements(
    "FR-1042-AC-1",
    "FR-203-AC-18",
    "FR-203-AC-19",
    "FR-203-AC-21",
    "FR-203-AC-22"
)]
fn finish_interval(
    settlement: IntervalSettlement<'_>,
    subject: SubjectLimits<'_>,
    system: &ModelSystem<'_>,
    cancel: &Cancel,
) -> Result<EngineReport, Box<EngineReport>> {
    let IntervalSettlement {
        bound,
        limits,
        claim: selected_claim,
        lower,
        upper,
        binding,
        extremum,
        method,
    } = settlement;
    let (claim, counterpart) = match bound {
        Bound::AtLeast(_) => (lower, upper),
        Bound::AtMost(_) => (upper, lower),
    };
    let (certificate, claim_check) = match claim {
        Ok(accepted) => accepted,
        Err(error) => {
            return Ok(interval_failure_at_claim(
                error,
                limits,
                subject,
                selected_claim,
            ))
        }
    };
    let (_, counterpart_check) = match counterpart {
        Ok(accepted) => accepted,
        Err(error) => {
            return Ok(interval_failure_at_claim(
                error,
                limits,
                subject,
                selected_claim,
            ))
        }
    };
    let accepted = |check: &ExactProbabilityCertificateCheck| {
        matches!(check, ExactProbabilityCertificateCheck::Accepted(_))
    };
    let rejected = if !accepted(&claim_check) {
        Some(claim_check.clone())
    } else if !accepted(&counterpart_check) {
        Some(counterpart_check.clone())
    } else {
        None
    };
    if let Some(check) = rejected {
        return Err(Box::new(checked_report(
            Ok(check),
            certificate,
            binding.cloned(),
            extremum,
            subject,
        )));
    }
    let ExactProbabilityCertificateCheck::Accepted(accepted_claim) = &claim_check else {
        return Ok(broken());
    };
    let evidence = Box::new(ExactProbabilityEvidence {
        certificate,
        value: accepted_claim.value().clone(),
        side: accepted_claim.side(),
    });
    let binding = binding.map(|bound| bound.reference.clone());
    Ok(proof_output(
        EngineReport::Exact(Box::new(ExactReport::ProvedBounds {
            backend_basis: None,
            claim: claim_check,
            counterpart: Box::new(counterpart_check),
            method,
            extremum,
            binding,
            evidence,
        })),
        system,
        cancel,
    ))
}

fn bounded_certificate_of(
    product: &ProbProduct,
    binding: Option<&ObjectReference>,
    values: &[ExtRational],
    monitor: &fsl_eval::automaton::QualifiedBoundedMonitor,
    io: fsl_replay::ProbabilityDocumentIoLimits,
    cancel: &Cancel,
    mut budget: Option<&mut candidate::CandidateBudget<'_>>,
) -> Result<ExactProbabilityCertificate, ProbabilityDocumentError> {
    if values.len() != product.states.len() {
        return Err(ExactProbabilityGraphError::MissingSuccessor.into());
    }
    if let Some(budget) = budget.as_mut() {
        budget.reserve(
            product
                .states
                .len()
                .saturating_mul(std::mem::size_of::<ExactProbabilityValue>()),
        )?;
    }
    let mut entries = Vec::with_capacity(product.states.len());
    for (state, value) in product.states.iter().zip(values) {
        if state.accumulator.is_some() || state.pending.is_some() {
            return Err(ExactProbabilityGraphError::UnsupportedDraw.into());
        }
        let ExtRational::Finite(value) = value else {
            return Err(ExactProbabilityGraphError::ExpansionRefused.into());
        };
        let key = match budget.as_mut() {
            Some(budget) => {
                let key = bounded_monitor_key(state, monitor)?;
                let identity = budget.identity;
                let mut admission = budget.admission();
                keys::formula_state_key_with_budget(
                    binding,
                    &state.model,
                    &key,
                    identity,
                    &mut admission,
                    cancel,
                )
                .map_err(|error| admission.refusal(error))?
            }
            None => bounded_product_key(state, binding, monitor, io, cancel)?,
        };
        if let Some(budget) = budget.as_mut() {
            budget.reserve(candidate::rational_bytes(value))?;
        }
        entries.push(ExactProbabilityValue {
            state: key,
            value: value.clone(),
        });
    }
    if let Some(budget) = budget {
        candidate::sort(&mut entries, |row| &row.state, &mut budget.meter, cancel)?;
    } else {
        entries.sort_by(|left, right| left.state.cmp(&right.state));
    }
    if entries
        .windows(2)
        .any(|pair| pair[0].state == pair[1].state)
    {
        return Err(ExactProbabilityGraphError::ExpansionRefused.into());
    }
    Ok(ExactProbabilityCertificate { values: entries })
}

fn bounded_product_key(
    state: &crate::exact_probabilistic::ProbKey,
    binding: Option<&ObjectReference>,
    monitor: &fsl_eval::automaton::QualifiedBoundedMonitor,
    io: fsl_replay::ProbabilityDocumentIoLimits,
    cancel: &Cancel,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    let key = bounded_monitor_key(state, monitor)?;
    keys::formula_state_key(binding, &state.model, &key, io, cancel)
}

fn bounded_monitor_key(
    state: &crate::exact_probabilistic::ProbKey,
    monitor: &fsl_eval::automaton::QualifiedBoundedMonitor,
) -> Result<fsl_eval::automaton::AutomatonStateKey, ProbabilityDocumentError> {
    use crate::exact_probabilistic::{FormulaState, MonitorState, MonitorVerdict};
    let key = match state.monitor {
        Some(MonitorState::Formula(FormulaState::Running(state))) => monitor.key(state),
        Some(MonitorState::Formula(FormulaState::Decided(verdict))) => {
            monitor.decision_key(verdict == MonitorVerdict::Accept)
        }
        _ => return Err(ExactProbabilityGraphError::UnsupportedClaimForm.into()),
    }
    .map_err(|_| ExactProbabilityGraphError::ExpansionRefused)?;
    Ok(key)
}

#[implements("FR-204-AC-59")]
fn build_refusal(refusal: ProductRefusal, subject: SubjectLimits<'_>) -> EngineReport {
    match settle_product_refusal(refusal, subject) {
        Ok(record) => EngineReport::Exact(Box::new(ExactReport::Settled(record))),
        Err(ProductRefusal::BuildIssue(issue)) => {
            EngineReport::Refused(super::items::native_exact_build_issue(*issue))
        }
        Err(ProductRefusal::ReferenceOutput(cause)) => {
            EngineReport::Refused(Refusal::ReferenceOutput(cause))
        }
        Err(ProductRefusal::Document(error)) => match *error {
            ProbabilityDocumentError::Limit {
                limit,
                bound,
                actual,
            } => EngineReport::Refused(Refusal::Incomplete(IncompleteCause::LimitReached {
                limit: limit.model_limit(),
                value: bound,
                required: Some(actual.into()),
            })),
            other => document_failure(other, subject),
        },
        Err(ProductRefusal::Admission(failure)) => EngineReport::Refused(admission(&failure)),
        Err(ProductRefusal::NotSimulated(fsl_eval::simulation::NotSimulated::RequiresBound(_))) => {
            EngineReport::Refused(Refusal::RequiresBound)
        }
        Err(ProductRefusal::NotStochastic { .. }) => not_yet(),
        Err(ProductRefusal::WorkloadFreeDelays(refusal)) => {
            EngineReport::Refused(Refusal::Unsupported(refusal.code()))
        }
        Err(_) => broken(),
    }
}

/// FR-201's certificate for `product`: the solved value of every state, under
/// the key the checker gives the same model state.
#[implements("FR-201-AC-1")]
fn certificate_of(
    product: &ProbProduct,
    binding: Option<&ObjectReference>,
    values: &[ExtRational],
    io: fsl_replay::ProbabilityDocumentIoLimits,
    cancel: &Cancel,
) -> Result<ExactProbabilityCertificate, ProbabilityDocumentError> {
    if values.len() != product.states.len() {
        return Err(ExactProbabilityGraphError::MissingSuccessor.into());
    }
    let mut storage = 0_u64;
    let rows = u64::try_from(product.states.len()).unwrap_or(u64::MAX);
    reserve_certificate_storage(
        &mut storage,
        io.storage_bytes,
        rows.saturating_mul(std::mem::size_of::<ExactProbabilityValue>() as u64),
    )?;
    for value in values {
        let ExtRational::Finite(value) = value else {
            return Err(ExactProbabilityGraphError::ExpansionRefused.into());
        };
        reserve_certificate_storage(
            &mut storage,
            io.storage_bytes,
            value
                .numerator()
                .magnitude_bits()
                .div_ceil(8)
                .saturating_add(value.denominator().magnitude_bits().div_ceil(8)),
        )?;
    }
    let mut entries = Vec::with_capacity(product.states.len());
    for (state, value) in product.states.iter().zip(values) {
        let ExtRational::Finite(value) = value else {
            return Err(ExactProbabilityGraphError::ExpansionRefused.into());
        };
        let key = match &state.certificate_state {
            Some(key) => key.clone(),
            None => keys::model_state_key(
                binding,
                &state.model,
                fsl_replay::ProbabilityDocumentIoLimits {
                    storage_bytes: io.storage_bytes.saturating_sub(storage),
                    ..io
                },
                cancel,
            )?,
        };
        reserve_certificate_storage(&mut storage, io.storage_bytes, key.as_bytes().len() as u64)?;
        entries.push(ExactProbabilityValue {
            state: key,
            value: value.clone(),
        });
    }
    entries.sort_unstable_by(|a, b| a.state.cmp(&b.state));
    if entries
        .windows(2)
        .any(|pair| pair[0].state == pair[1].state)
    {
        return Err(ExactProbabilityGraphError::ExpansionRefused.into());
    }
    Ok(ExactProbabilityCertificate { values: entries })
}

fn reserve_certificate_storage(
    used: &mut u64,
    bound: u64,
    bytes: u64,
) -> Result<(), ProbabilityDocumentError> {
    let actual = used.saturating_add(bytes);
    if actual > bound {
        return Err(ProbabilityDocumentError::Limit {
            limit: fsl_replay::ProbabilityDocumentLimit::StorageBytes,
            bound,
            actual,
        });
    }
    *used = actual;
    Ok(())
}

fn witness_payload_bytes(
    work: crate::exact_probabilistic::WitnessWork<'_>,
    system: &ModelSystem<'_>,
    mut post_state_bytes: impl FnMut(
        &crate::exact_probabilistic::ProbKey,
    ) -> Result<usize, Box<ExactProbBuildIssue>>,
) -> Result<usize, Box<ExactProbBuildIssue>> {
    use crate::exact_probabilistic::{ProductAction, WitnessWork};
    let mut action_bytes = |action: &ProductAction| -> Result<usize, Box<ExactProbBuildIssue>> {
        match action {
            ProductAction::Identity(identity) => system
                .scheduled_identity_key(identity)
                .map(|bytes| bytes.len())
                .map_err(|stop| Box::new(ExactProbBuildIssue::Expansion(stop))),
            ProductAction::TerminalStutter => Ok(0),
            ProductAction::PostState(target) => post_state_bytes(target),
            _ => Err(Box::new(ExactProbBuildIssue::BrokenInvariant)),
        }
    };
    match work {
        WitnessWork::Visit | WitnessWork::MaterializedStep => Ok(0),
        WitnessWork::Rational(probability) => {
            Ok([probability.numerator(), probability.denominator()]
                .iter()
                .map(|integer| {
                    usize::try_from(integer.as_big().bits().div_ceil(8)).unwrap_or(usize::MAX)
                })
                .fold(0usize, usize::saturating_add))
        }
        WitnessWork::Slots(bytes) => Ok(bytes),
        WitnessWork::Action(action) => action_bytes(action),
        WitnessWork::Step {
            action,
            draw,
            probability,
            rewards,
        } => {
            let mut bytes = action_bytes(action)?;
            let mut value_bytes =
                |value: &filament_exact::Value| -> Result<(), Box<ExactProbBuildIssue>> {
                    let key = system
                        .value_key(value)
                        .map_err(|_| Box::new(ExactProbBuildIssue::BrokenInvariant))?;
                    bytes = bytes.saturating_add(key.len());
                    Ok(())
                };
            for value in draw.into_iter().flatten() {
                value_bytes(value)?;
            }
            for (_, value) in rewards {
                value_bytes(value)?;
            }
            bytes = bytes.saturating_add(draw.map_or(0, |draw| {
                draw.len()
                    .saturating_mul(std::mem::size_of::<filament_exact::Value>())
            }));
            for (name, _) in rewards {
                bytes =
                    bytes
                        .saturating_add(name.as_str().len())
                        .saturating_add(std::mem::size_of::<(
                            filament_exact::Identifier,
                            filament_exact::Value,
                        )>());
            }
            for integer in [probability.numerator(), probability.denominator()] {
                bytes = bytes.saturating_add(
                    usize::try_from(integer.as_big().bits().div_ceil(8)).unwrap_or(usize::MAX),
                );
            }
            Ok(bytes)
        }
    }
}

fn witness_charge(
    meter: &mut filament_exact::Meter,
    storage: &mut u64,
    bytes: usize,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    cancel: &Cancel,
) -> Result<(), Box<ExactProbBuildIssue>> {
    if cancel.poll() {
        if let Some(cause) = cancel.tripped() {
            return Err(Box::new(ExactProbBuildIssue::Cancelled(cause)));
        }
    }
    *storage = storage.saturating_add(u64::try_from(bytes).unwrap_or(u64::MAX));
    if *storage > limits.document.storage_bytes {
        return Err(Box::new(ExactProbBuildIssue::Limit {
            limit: ModelCheckLimit::CertificateMaxWorkingBytes,
            value: limits.document.storage_bytes,
        }));
    }
    meter
        .charge(filament_exact::Charge::new(
            filament_exact::ChargePoint::CollectionVisit,
        ))
        .map_err(|incomplete| {
            if let Some(cause) = cancel.tripped() {
                return Box::new(ExactProbBuildIssue::Cancelled(cause));
            }
            Box::new(ExactProbBuildIssue::Predicate(
                fsl_eval::simulation::model::ClauseOutcome::Incomplete(incomplete),
            ))
        })
}

struct ReplayRefutation<'a, 'model> {
    system: &'a ModelSystem<'model>,
    checker: &'a ProbabilityCheckSubject<'model>,
    claim: &'a fsl_semantics::check::CheckedProbabilisticClaim,
    product: &'a ProbProduct,
    policy: &'a [Option<usize>],
    initial: crate::exact_probabilistic::ProbStateId,
    target: &'a [bool],
    binding: Option<&'a ObjectReference>,
    monitor: Option<&'a fsl_eval::automaton::QualifiedBoundedMonitor>,
    limits: &'a crate::exact_probabilistic::ExactProbLimits,
    cancel: &'a Cancel,
    subject: SubjectLimits<'model>,
    tamper: Option<&'a dyn Fn(&mut ProbabilisticCounterexample)>,
    work: &'a WorkScope,
    accounting: &'a mut accounting::Capture,
}

#[implements("FR-203-AC-31")]
#[implements("FR-621-AC-37")]
fn replay_refutation(request: ReplayRefutation<'_, '_>) -> EngineReport {
    let ReplayRefutation {
        system,
        checker,
        claim,
        product,
        policy,
        initial,
        target,
        binding,
        monitor,
        limits,
        cancel,
        subject,
        tamper,
        work,
        accounting,
    } = request;
    use crate::exact_probabilistic::{
        FormulaState, MonitorState, MonitorVerdict, ProductAction, WitnessScope,
    };
    let mut producer_meter = work.meter().with_cancel(cancel.clone());
    let mut producer_storage = 0u64;
    record_work_checkpoint(ExactWorkPhase::Product, work, true);
    record_work_checkpoint(ExactWorkPhase::WitnessProduction, work, false);
    // Classify direct state boundaries in one pass over the source-labelled
    // product. The replay core independently derives the same outcomes.
    let state_outcomes = match &claim.form {
        ProbForm::Reach {
            target: target @ (ReachTarget::Until(..) | ReachTarget::Always(_)),
            ..
        } => {
            if let Err(issue) = witness_charge(
                &mut producer_meter,
                &mut producer_storage,
                product.states.len().saturating_mul(
                    std::mem::size_of::<bool>() + std::mem::size_of::<Option<bool>>(),
                ),
                limits,
                cancel,
            ) {
                return settled(*issue, subject);
            }
            let mut terminal = Vec::new();
            let mut outcomes = Vec::new();
            if terminal.try_reserve(product.states.len()).is_err()
                || outcomes.try_reserve(product.states.len()).is_err()
            {
                return settled(
                    ExactProbBuildIssue::Limit {
                        limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                        value: limits.document.storage_bytes,
                    },
                    subject,
                );
            }
            terminal.resize(product.states.len(), true);
            for edge in &product.edges {
                if let Err(issue) = witness_charge(
                    &mut producer_meter,
                    &mut producer_storage,
                    0,
                    limits,
                    cancel,
                ) {
                    return settled(*issue, subject);
                }
                if !matches!(
                    edge.choice,
                    ProductAction::Identity(_) | ProductAction::TerminalStutter
                ) {
                    return not_yet();
                }
                if !matches!(edge.choice, ProductAction::TerminalStutter) {
                    let Some(terminal) = terminal.get_mut(edge.from.index()) else {
                        return broken();
                    };
                    *terminal = false;
                }
            }
            for (index, labels) in product.labels.iter().enumerate() {
                if let Err(issue) = witness_charge(
                    &mut producer_meter,
                    &mut producer_storage,
                    0,
                    limits,
                    cancel,
                ) {
                    return settled(*issue, subject);
                }
                let Some(terminal) = terminal.get(index).copied() else {
                    return broken();
                };
                let first = labels.first().copied().unwrap_or(false);
                let verdict = match target {
                    ReachTarget::Until(..) => {
                        if labels.get(1).copied().unwrap_or(false) {
                            Some(true)
                        } else if !first || terminal {
                            Some(false)
                        } else {
                            None
                        }
                    }
                    ReachTarget::Always(_) => {
                        if !first {
                            Some(false)
                        } else if terminal {
                            Some(true)
                        } else {
                            None
                        }
                    }
                    ReachTarget::Eventually(_) => return broken(),
                };
                outcomes.push(verdict);
            }
            Some(outcomes)
        }
        _ => None,
    };
    let (accepting, past) = match (&claim.form, state_outcomes.as_deref()) {
        (ProbForm::Reach { bound, .. }, Some(outcomes)) => (
            outcomes
                .iter()
                .map(|outcome| *outcome == Some(matches!(bound, Bound::AtMost(_))))
                .collect(),
            match bound {
                Bound::AtMost(threshold) => threshold.clone(),
                Bound::AtLeast(threshold) => Rational::from_integer(1_i64.into()).sub(threshold),
            },
        ),
        (ProbForm::Probability { bound, .. }, _) if monitor.is_some() => (
            product
                .states
                .iter()
                .map(|state| {
                    matches!(
                        (bound, state.monitor),
                        (
                            Bound::AtMost(_),
                            Some(MonitorState::Formula(FormulaState::Decided(
                                MonitorVerdict::Accept
                            )))
                        ) | (
                            Bound::AtLeast(_),
                            Some(MonitorState::Formula(FormulaState::Decided(
                                MonitorVerdict::Reject
                            )))
                        )
                    )
                })
                .collect(),
            match bound {
                Bound::AtMost(threshold) => threshold.clone(),
                Bound::AtLeast(threshold) => Rational::from_integer(1_i64.into()).sub(threshold),
            },
        ),
        (ProbForm::Reach { bound, .. }, _) => reach_accepting(product, bound, target),
        _ => return not_yet(),
    };
    let scope = match claim.scheduler {
        ProbScheduler::Every => WitnessScope::EveryScheduler,
        ProbScheduler::Workload(_) => WitnessScope::Workload,
    };
    let stopped = state_outcomes
        .as_ref()
        .map(|outcomes| outcomes.iter().map(Option::is_some).collect::<Vec<_>>());
    let mut producer_issue = None;
    let mut control = |work: crate::exact_probabilistic::WitnessWork<'_>| {
        let result = witness_payload_bytes(work, system, |_| {
            Err(Box::new(ExactProbBuildIssue::BrokenInvariant))
        })
        .and_then(|bytes| {
            witness_charge(
                &mut producer_meter,
                &mut producer_storage,
                bytes,
                limits,
                cancel,
            )
        });
        result.map_err(|issue| {
            producer_issue = Some(issue);
            crate::exact_probabilistic::WitnessError::InvalidState
        })
    };
    let mut produce = |policy: &[Option<usize>]| {
        let result = if let Some(stopped) = stopped.as_deref() {
            crate::exact_probabilistic::produce_witness_stopping(
                product,
                policy,
                scope,
                initial,
                &accepting,
                Some(stopped),
                &past,
                limits,
                &mut control,
            )
        } else {
            crate::exact_probabilistic::produce_witness_stopping(
                product,
                policy,
                scope,
                initial,
                &accepting,
                None,
                &past,
                limits,
                &mut control,
            )
        };
        result
    };
    let mut produced = produce(policy);
    if matches!(produced, Ok(None)) {
        // Actions tied at the optimal value need not reach a failure: a
        // minimizing scheduler may loop where it is free to lose. Whatever
        // scheduler's failure paths outweigh `past` refutes the bound, so
        // retry with the one that reaches a failure most, never continuing
        // past a state a direct event has already decided.
        let retried = match stopped.as_deref() {
            None => {
                decide_reachability(product, &accepting, UnboundedObjective::Max, limits, cancel)
            }
            Some(stopped) => {
                let open = stopped.iter().map(|stopped| !stopped).collect::<Vec<_>>();
                decide_until(
                    product,
                    &open,
                    &accepting,
                    UnboundedObjective::Max,
                    limits,
                    cancel,
                )
            }
        };
        match retried {
            Ok(result) => produced = produce(&result.policy),
            Err(error) => return unbounded_failure(error, limits, subject),
        }
    }
    if cancel.poll() {
        if let Some(cause) = cancel.tripped() {
            return settled(ExactProbBuildIssue::Cancelled(cause), subject);
        }
    }
    if let Some(issue) = producer_issue {
        return settled(*issue, subject);
    }
    let produced = match produced {
        Ok(witness) => match require_witness(witness) {
            Ok(witness) => witness,
            Err(report) => return *report,
        },
        Err(crate::exact_probabilistic::WitnessError::Limit { limit, value }) => {
            return settled(ExactProbBuildIssue::Limit { limit, value }, subject);
        }
        Err(_) => return broken(),
    };
    record_work_checkpoint(ExactWorkPhase::WitnessProduction, work, true);
    record_work_checkpoint(ExactWorkPhase::WitnessReplay, work, false);
    let replayed = replay_produced_witness(ReplayProducedWitness {
        system,
        checker,
        claim,
        product,
        produced,
        initial,
        binding,
        monitor,
        limits,
        cancel,
        subject,
        tamper,
        producer_meter,
        producer_storage,
        work,
        accounting,
    });
    record_work_checkpoint(
        ExactWorkPhase::WitnessReplay,
        work,
        matches!(&replayed, EngineReport::Exact(report) if matches!(report.as_ref(), ExactReport::Refuted(..))),
    );
    replayed
}

/// The accepting states and the mass a refutation must pass for an unwindowed
/// `eventually` claim: the target against `<=`, the failing terminal states
/// against `>=` (FR-202).
fn reach_accepting(product: &ProbProduct, bound: &Bound, target: &[bool]) -> (Vec<bool>, Rational) {
    match bound {
        Bound::AtMost(threshold) => (target.to_vec(), threshold.clone()),
        Bound::AtLeast(threshold) => (
            product
                .states
                .iter()
                .enumerate()
                .map(|(index, _)| {
                    !target.get(index).copied().unwrap_or(false)
                        && product
                            .edges
                            .iter()
                            .filter(|edge| edge.from.index() == index)
                            .all(|edge| {
                                matches!(
                                    edge.choice,
                                    crate::exact_probabilistic::ProductAction::TerminalStutter
                                )
                            })
                })
                .collect(),
            Rational::from_integer(1_i64.into()).sub(threshold),
        ),
    }
}

/// Refute an unbounded eventual claim under every scheduler with a fairness
/// set (FR-200, FR-413): a memoryless randomized fair witness over an acyclic
/// subject, replayed independently, including the fairness check (FS-9).
struct ReplayFairRefutation<'a, 'model> {
    system: &'a ModelSystem<'model>,
    checker: &'a ProbabilityCheckSubject<'model>,
    claim: &'a fsl_semantics::check::CheckedProbabilisticClaim,
    product: &'a ProbProduct,
    policy: &'a [Option<crate::exact_probabilistic::SchedulerChoice>],
    initial: crate::exact_probabilistic::ProbStateId,
    values: &'a [ExtRational],
    target: &'a [bool],
    bound: &'a Bound,
    binding: Option<&'a ObjectReference>,
    limits: &'a crate::exact_probabilistic::ExactProbLimits,
    cancel: &'a Cancel,
    subject: SubjectLimits<'model>,
    monitor: Option<&'a fsl_eval::automaton::QualifiedBoundedMonitor>,
    tamper: Option<&'a dyn Fn(&mut ProbabilisticCounterexample)>,
    work: &'a WorkScope,
    accounting: &'a mut accounting::Capture,
}

#[implements("FR-203-AC-31")]
#[implements("FR-621-AC-37")]
fn replay_fair_refutation(request: ReplayFairRefutation<'_, '_>) -> EngineReport {
    let ReplayFairRefutation {
        system,
        checker,
        claim,
        product,
        policy,
        initial,
        values,
        target,
        bound,
        binding,
        limits,
        cancel,
        subject,
        monitor,
        tamper,
        work,
        accounting,
    } = request;
    let (accepting, past) = reach_accepting(product, bound, target);
    let mut producer_meter = work.meter().with_cancel(cancel.clone());
    let mut producer_storage = 0u64;
    let mut producer_issue = None;
    let mut control = |work: crate::exact_probabilistic::WitnessWork<'_>| {
        let result = witness_payload_bytes(work, system, |_| {
            Err(Box::new(ExactProbBuildIssue::BrokenInvariant))
        })
        .and_then(|bytes| {
            witness_charge(
                &mut producer_meter,
                &mut producer_storage,
                bytes,
                limits,
                cancel,
            )
        });
        result.map_err(|issue| {
            producer_issue = Some(issue);
            crate::exact_probabilistic::WitnessError::InvalidState
        })
    };
    let produced = crate::exact_probabilistic::produce_randomized_witness(
        product,
        policy,
        initial,
        &accepting,
        &past,
        limits,
        &mut control,
    );
    if cancel.poll() {
        if let Some(cause) = cancel.tripped() {
            return settled(ExactProbBuildIssue::Cancelled(cause), subject);
        }
    }
    if let Some(issue) = producer_issue {
        return settled(*issue, subject);
    }
    let produced = match produced {
        Ok(Some(witness)) => witness,
        Ok(None) => {
            let mut deterministic = vec![None; product.states.len()];
            for (state, choice) in policy.iter().enumerate() {
                match choice {
                    None => {}
                    Some(crate::exact_probabilistic::SchedulerChoice::Deterministic(
                        crate::exact_probabilistic::ActionChoice(index),
                    )) => deterministic[state] = Some(*index),
                    Some(crate::exact_probabilistic::SchedulerChoice::Randomized(rows))
                        if rows.len() == 1
                            && rows[0].1
                                == Rational::from_integer(filament_exact::Integer::from(1i64)) =>
                    {
                        deterministic[state] = Some(rows[0].0 .0);
                    }
                    Some(crate::exact_probabilistic::SchedulerChoice::Randomized(_)) => {
                        return not_yet();
                    }
                }
            }
            let mut budget = candidate::CandidateBudget::new(
                accounting::candidate(
                    accounting,
                    ProbabilityDocumentLimits::for_exact(limits, system.meter_limits()),
                ),
                work,
                cancel,
            );
            return subsystem::refute(
                system,
                checker,
                claim,
                product,
                &deterministic,
                initial,
                values,
                binding,
                limits,
                cancel,
                subject,
                &mut budget,
                tamper,
                accounting,
            );
        }
        Err(crate::exact_probabilistic::WitnessError::Limit { limit, value }) => {
            return settled(ExactProbBuildIssue::Limit { limit, value }, subject);
        }
        Err(_) => return broken(),
    };
    replay_produced_witness(ReplayProducedWitness {
        system,
        checker,
        claim,
        product,
        produced,
        initial,
        binding,
        monitor,
        limits,
        cancel,
        subject,
        tamper,
        producer_meter,
        producer_storage,
        work,
        accounting,
    })
}

struct ReplayProducedWitness<'a, 'model, Produced> {
    system: &'a ModelSystem<'model>,
    checker: &'a ProbabilityCheckSubject<'model>,
    claim: &'a fsl_semantics::check::CheckedProbabilisticClaim,
    product: &'a ProbProduct,
    produced: Produced,
    initial: crate::exact_probabilistic::ProbStateId,
    binding: Option<&'a ObjectReference>,
    monitor: Option<&'a fsl_eval::automaton::QualifiedBoundedMonitor>,
    limits: &'a crate::exact_probabilistic::ExactProbLimits,
    cancel: &'a Cancel,
    subject: SubjectLimits<'model>,
    tamper: Option<&'a dyn Fn(&mut ProbabilisticCounterexample)>,
    producer_meter: filament_exact::Meter,
    producer_storage: u64,
    work: &'a WorkScope,
    accounting: &'a mut accounting::Capture,
}

#[implements(
    "FR-203-AC-18",
    "FR-203-AC-19",
    "FR-203-AC-21",
    "FR-203-AC-22",
    "FR-203-AC-32",
    "FR-204-AC-56"
)]
#[implements("FR-621-AC-37")]
fn replay_produced_witness<
    Produced: Into<crate::exact_probabilistic::ProducedRandomizedWitness>,
>(
    request: ReplayProducedWitness<'_, '_, Produced>,
) -> EngineReport {
    let ReplayProducedWitness {
        system,
        checker,
        claim,
        product,
        produced,
        initial,
        binding,
        monitor,
        limits,
        cancel,
        subject,
        tamper,
        mut producer_meter,
        mut producer_storage,
        work,
        accounting,
    } = request;
    let produced = produced.into();
    use crate::exact_probabilistic::ProductAction;
    let measure = claim.bounded_measure();
    let item = match claim_subject::claim_identity(claim) {
        Ok(item) => item,
        Err(error) => return graph_failure_at_claim(error, limits, subject, Some(claim)),
    };
    let key_of = |state: &crate::exact_probabilistic::ProbKey| {
        if let Some(key) = &state.certificate_state {
            return Ok(key.clone());
        }
        if let Some(monitor) = monitor {
            bounded_product_key(state, binding, monitor, limits.document, cancel)
        } else {
            keys::model_state_key(binding, &state.model, limits.document, cancel)
        }
    };
    let replay_choice = |choice: &ProductAction| canonical_action(system, product, choice, &key_of);
    let Some(initial_state) = product.states.get(initial.index()) else {
        return broken();
    };
    let initial_model = match model_initial_state(system, product, initial) {
        Ok(Some(initial)) => initial,
        Ok(None) => return broken(),
        Err(stop) => return EngineReport::Refused(super::items::native_construction(stop)),
    };
    let initial_key = match key_of(initial_state) {
        Ok(key) => key,
        Err(error) => return document_failure_at_claim(error, subject, claim),
    };
    let mut scheduler: Vec<(
        ProbabilityProductKey,
        fsl_replay::ProbabilisticSchedulerChoice,
    )> = Vec::new();
    let mut spelled_scheduler = Vec::new();
    for (state, entry) in produced.entries {
        let Some(state) = product.states.get(state.index()) else {
            return broken();
        };
        let key = match key_of(state) {
            Ok(key) => key,
            Err(error) => return document_failure_at_claim(error, subject, claim),
        };
        let state_key =
            fsl_eval::simulation::StateKey::from_canonical_bytes(key.as_bytes().to_vec());
        match entry {
            crate::exact_probabilistic::EntryChoice::Action(action) => {
                // Terminal stutter carries no scheduler decision. Evidence paths
                // stop at first hits or independently checked nonreach leaves.
                if matches!(&action, ProductAction::TerminalStutter) {
                    continue;
                }
                if let ProductAction::Identity(identity) = &action {
                    spelled_scheduler.push((state_key, identity.clone()));
                }
                let action = match replay_choice(&action) {
                    Ok(action) => action,
                    Err(error) => return document_failure_at_claim(error, subject, claim),
                };
                scheduler.push((
                    key,
                    fsl_replay::ProbabilisticSchedulerChoice::Deterministic(action),
                ));
            }
            crate::exact_probabilistic::EntryChoice::Randomized(alternatives) => {
                let mut distribution = Vec::with_capacity(alternatives.len());
                for (action, weight) in alternatives {
                    if let ProductAction::Identity(identity) = &action {
                        spelled_scheduler.push((state_key.clone(), identity.clone()));
                    }
                    match replay_choice(&action) {
                        Ok(action) => distribution.push((action, weight)),
                        Err(error) => return document_failure_at_claim(error, subject, claim),
                    }
                }
                scheduler.push((
                    key,
                    fsl_replay::ProbabilisticSchedulerChoice::Randomized(distribution),
                ));
            }
        }
    }
    scheduler.sort_by(|a, b| a.0.cmp(&b.0));
    let mut paths = Vec::new();
    let mut conversion_work = 0usize;
    let mut residual_used = std::collections::BTreeSet::new();
    for path in produced.paths {
        let mut partials = vec![(initial_model.clone(), Vec::new())];
        let mut produced_steps = path.steps.into_iter();
        while let Some(mut step) = produced_steps.next() {
            if measure
                && product
                    .states
                    .get(step.to.index())
                    .is_some_and(|state| state.pending.is_some())
            {
                let Some(resolved) = produced_steps.next() else {
                    return broken();
                };
                if !matches!(step.action, ProductAction::Identity(_))
                    || !matches!(resolved.action, ProductAction::PostState(_))
                    || resolved.probability != Rational::from_integer(1_i64.into())
                {
                    return broken();
                }
                let Some(pending) = product.states.get(step.to.index()) else {
                    return broken();
                };
                let pending = match key_of(pending) {
                    Ok(key) => key,
                    Err(error) => return document_failure_at_claim(error, subject, claim),
                };
                if let Err(issue) = witness_charge(
                    &mut producer_meter,
                    &mut producer_storage,
                    pending.as_bytes().len(),
                    limits,
                    cancel,
                ) {
                    return settled(*issue, subject);
                }
                residual_used.insert(pending);
                step.to = resolved.to;
            }
            if cancel.poll() {
                if let Some(cause) = cancel.tripped() {
                    return settled(ExactProbBuildIssue::Cancelled(cause), subject);
                }
            }
            if !measure && matches!(&step.action, ProductAction::TerminalStutter) {
                // Qualified replay derives false extension at an actual leaf;
                // closure consumes no model step or draw.
                continue;
            }
            let choice = match replay_choice(&step.action) {
                Ok(choice) => choice,
                Err(error) => return document_failure_at_claim(error, subject, claim),
            };
            let Some(to) = product.states.get(step.to.index()) else {
                return broken();
            };
            let post_key = match key_of(to) {
                Ok(key) => key,
                Err(error) => return document_failure_at_claim(error, subject, claim),
            };
            let mut next = Vec::new();
            for (state, steps) in partials {
                conversion_work = conversion_work.saturating_add(1);
                if conversion_work > limits.model.limits.max_transitions {
                    return settled(
                        ExactProbBuildIssue::Limit {
                            limit: ModelCheckLimit::ExactProbMaxTransitions,
                            value: u64::try_from(limits.model.limits.max_transitions)
                                .unwrap_or(u64::MAX),
                        },
                        subject,
                    );
                }
                if let Err(issue) = witness_charge(
                    &mut producer_meter,
                    &mut producer_storage,
                    std::mem::size_of::<ProbabilityWitnessStep>(),
                    limits,
                    cancel,
                ) {
                    return settled(*issue, subject);
                }
                let ProductAction::Identity(identity) = &step.action else {
                    if !matches!(
                        &choice,
                        fsl_replay::ProductAction::PostState(_)
                            | fsl_replay::ProductAction::TerminalStutter
                            | fsl_replay::ProductAction::UnitDelay
                            | fsl_replay::ProductAction::EnterIdleDelay
                            | fsl_replay::ProductAction::EnterIdleTail
                            | fsl_replay::ProductAction::IdleDelay
                            | fsl_replay::ProductAction::IdleObserve
                    ) {
                        return not_yet();
                    }
                    let mut extended = steps.clone();
                    extended.push(ProbabilityWitnessStep {
                        choice: choice.clone(),
                        action: None,
                        transition: None,
                        draw: None,
                        post: state.clone(),
                        post_key: post_key.clone(),
                        resolved: None,
                        elapsed: step.elapsed.clone(),
                    });
                    next.push((state, extended));
                    continue;
                };
                let result = system.actions_with_cancel(&state, cancel);
                if let Some(cause) = cancel.tripped() {
                    return settled(ExactProbBuildIssue::Cancelled(cause), subject);
                }
                let actions = match result {
                    Ok(Ok(actions)) => actions,
                    Err(stop) => return settled(ExactProbBuildIssue::Expansion(stop), subject),
                    Ok(Err(_)) => return broken(),
                };
                let mut candidates = Vec::new();
                for action in actions {
                    if &action.identity != identity {
                        continue;
                    }
                    for draw in action.draws {
                        if step.draw.as_ref().is_some_and(|expected| {
                            !fsl_eval::simulation::model::same_values(expected, &draw.random)
                        }) {
                            continue;
                        }
                        for (transition, post) in draw.successors {
                            let post_model = system
                                .state_key(
                                    &post,
                                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                                )
                                .ok()
                                .map(|key| key.0);
                            if post_model.as_ref().is_some_and(|actual| {
                                replay_model_state_matches(to, actual.as_slice())
                            }) {
                                if let Err(issue) = witness_charge(
                                    &mut producer_meter,
                                    &mut producer_storage,
                                    post_key.as_bytes().len().saturating_mul(2),
                                    limits,
                                    cancel,
                                ) {
                                    return settled(*issue, subject);
                                }
                                if candidates.try_reserve(1).is_err() {
                                    return settled(
                                        ExactProbBuildIssue::Limit {
                                            limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                                            value: limits.document.storage_bytes,
                                        },
                                        subject,
                                    );
                                }
                                candidates.push(ProbabilityWitnessStep {
                                    choice: choice.clone(),
                                    action: Some(identity.clone()),
                                    transition: Some(transition),
                                    draw: Some(draw.random.clone()),
                                    post,
                                    post_key: post_key.clone(),
                                    resolved: None,
                                    elapsed: step.elapsed.clone(),
                                });
                            }
                        }
                    }
                }
                if candidates.is_empty() {
                    return broken();
                }
                for candidate in candidates {
                    if u64::try_from(next.len().saturating_add(paths.len())).unwrap_or(u64::MAX)
                        >= limits.max_witness_paths
                    {
                        return settled(
                            ExactProbBuildIssue::Limit {
                                limit: ModelCheckLimit::ExactProbMaxWitnessPaths,
                                value: limits.max_witness_paths,
                            },
                            subject,
                        );
                    }
                    if let Err(issue) = witness_charge(
                        &mut producer_meter,
                        &mut producer_storage,
                        steps
                            .len()
                            .saturating_add(1)
                            .saturating_mul(std::mem::size_of::<ProbabilityWitnessStep>())
                            .saturating_add(post_key.as_bytes().len()),
                        limits,
                        cancel,
                    ) {
                        return settled(*issue, subject);
                    }
                    if next.try_reserve(1).is_err() {
                        return settled(
                            ExactProbBuildIssue::Limit {
                                limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                                value: limits.document.storage_bytes,
                            },
                            subject,
                        );
                    }
                    let mut extended = Vec::new();
                    if extended.try_reserve(steps.len().saturating_add(1)).is_err() {
                        return settled(
                            ExactProbBuildIssue::Limit {
                                limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                                value: limits.document.storage_bytes,
                            },
                            subject,
                        );
                    }
                    extended.extend(steps.iter().cloned());
                    let post = candidate.post.clone();
                    extended.push(candidate);
                    next.push((post, extended));
                }
            }
            partials = next;
        }
        paths.extend(
            partials
                .into_iter()
                .map(|(_, steps)| ProbabilityWitnessPath { steps }),
        );
    }
    if monitor.is_some() || measure {
        // A finite-horizon policy only needs entries for represented choices.
        // The unbounded producer retains its continuation policy contract.
        let mut used = std::collections::BTreeSet::new();
        for path in &paths {
            let mut key = &initial_key;
            for step in &path.steps {
                used.insert(key.clone());
                key = &step.post_key;
            }
        }
        scheduler.retain(|(key, _)| used.contains(key) || residual_used.contains(key));
    }
    let mut witness = ProbabilisticCounterexample {
        item: item.clone(),
        binding: binding.cloned(),
        instance: match activation_reference(system, claim, &product.states[initial.index()]) {
            Ok(instance) => instance,
            Err(error) => return document_failure(error, subject),
        },
        initial: initial_model,
        initial_key,
        scheduler,
        paths,
        subsystem: None,
    };
    if let Some(tamper) = tamper {
        tamper(&mut witness);
    }
    finish_replay(
        checker.replay_witness_with_work_scope(
            &item,
            &witness,
            accounting::replay(accounting, limits),
            cancel,
            Some(work),
        ),
        claim,
        system,
        ReplayWitness {
            witness: &witness,
            scheduler: &spelled_scheduler,
        },
        limits,
        subject,
        cancel,
    )
}

/// Compare a concrete model successor with the model projection in its timed
/// digital certificate key (a digital key whose projection cannot be decoded
/// matches nothing), or with the stored model key for any other state.
#[implements("FR-204-AC-56")]
fn replay_model_state_matches(key: &crate::exact_probabilistic::ProbKey, actual: &[u8]) -> bool {
    match &key.certificate_state {
        Some(certificate_state) if fsl_replay::is_digital_timed_key(certificate_state) => {
            // The checker's own decoder of the key's model projection (ADR-038 RL-5).
            fsl_replay::timed_certificate_model_state(certificate_state).is_some_and(|model| {
                serde_json::from_slice::<serde_json::Value>(actual)
                    .is_ok_and(|actual| actual == model)
            })
        }
        _ => untimed_model_state_matches(key, actual),
    }
}

/// An untimed or region product state names its model successor by the stored
/// model bytes (a refuted untimed measure replays by them, FR-1043-AC-2).
#[implements("FR-1043-AC-2")]
fn untimed_model_state_matches(key: &crate::exact_probabilistic::ProbKey, actual: &[u8]) -> bool {
    key.model == actual
}

/// The checker's own subject over the package `simulation` is over
/// (FR-1051 "No producer objects"): the producer hands the checker the
/// package and the request's inputs, and the checker builds its own
/// `ModelSystem` from them. The source route builds from the checked package,
/// the package route from the admitted package's owner; `None` when the
/// request is over neither.
///
/// The build polls `cancel` as the producer's own admission does, and the
/// caller settles its failure as it settles that admission's. Like that
/// admission (`ModelSystem::new_with_cancel` at the same call sites), it runs
/// on its own meter, not on the item's work scope, so the item's work total
/// is the one the producer's product, production and replay charge.
pub(super) fn check_subject<'p>(
    simulation: &ModelSimulationRequest<'p>,
    cancel: &Cancel,
) -> Option<Result<ProbabilityCheckSubject<'p>, AdmissionFailure>> {
    let input = ProbabilitySubjectInput {
        packages: simulation.packages,
        normalization: simulation.normalization,
        snapshots: simulation.snapshots,
        initial: simulation.initial.clone(),
        universes: simulation.universes.clone(),
        observation: simulation.observation,
        expansion: simulation.expansion,
        meter: simulation.meter,
        emit: simulation.emit,
    };
    if let Some(package) = simulation.source_package() {
        return Some(ProbabilityCheckSubject::from_checked(
            package, input, cancel,
        ));
    }
    let owner = simulation.input.package_owner()?;
    Some(ProbabilityCheckSubject::from_package(owner, input, cancel))
}

/// The report a witness replay settles: refuted on a reproduction, otherwise
/// the typed reason it did not.
#[implements("FR-940-AC-61")]
fn refuted_output(
    token: Box<ReproducedProbabilityWitness>,
    wire: ProbabilityWire,
    system: &ModelSystem<'_>,
    cancel: &Cancel,
) -> EngineReport {
    let output = match &wire {
        Ok(wire) => match super::reference_output::with_system(system, cancel, |scope| {
            scope.retain_output(wire, fsl_replay::ReferenceOutputKind::ProbabilisticWitness)
        }) {
            Ok(output) => output,
            Err(cause) => return EngineReport::Refused(Refusal::ReferenceOutput(Box::new(cause))),
        },
        Err(_) => None,
    };
    EngineReport::Exact(Box::new(ExactReport::Refuted(
        token,
        Box::new(wire),
        output,
    )))
}

struct ReplayWitness<'a> {
    witness: &'a ProbabilisticCounterexample,
    scheduler: &'a [(
        fsl_eval::simulation::StateKey,
        fsl_eval::simulation::model::ScheduledIdentity,
    )],
}

#[implements("FR-940-AC-61")]
fn finish_replay(
    replayed: Result<ProbabilityWitnessReplay, ProbabilityWitnessError>,
    claim: &fsl_semantics::check::CheckedProbabilisticClaim,
    system: &ModelSystem<'_>,
    evidence: ReplayWitness<'_>,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    subject: SubjectLimits<'_>,
    cancel: &Cancel,
) -> EngineReport {
    let ReplayWitness {
        witness,
        scheduler: spelled_scheduler,
    } = evidence;
    match replayed {
        Ok(ProbabilityWitnessReplay::Reproduced(token)) => {
            let input = system.input();
            let Some(bound) = fsl_replay::shared_wire::ProbabilisticBound::of_claim(&claim.form)
            else {
                return not_yet();
            };
            let state_key = |state: &fsl_eval::simulation::model::ModelSimState| {
                system
                    .state_key(
                        state,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                    )
                    .ok()
                    .map(|(_, key)| key)
            };
            let value_schema = fsl_replay::ProbabilisticValueSchema::new(
                input.types,
                input.variant_types,
                input.enums,
            );
            let value_schema = match input.enum_members {
                Some(enum_members) => value_schema.with_enum_members(enum_members),
                None => value_schema,
            };
            let wire = fsl_replay::probabilistic_wire(
                witness,
                &bound,
                &value_schema,
                &state_key,
                spelled_scheduler,
            );
            refuted_output(token, wire, system, cancel)
        }
        Ok(ProbabilityWitnessReplay::Parity) => {
            EngineReport::Exact(Box::new(ExactReport::ReplayParity))
        }
        Err(ProbabilityWitnessError::Subject(error)) => {
            build_refusal(ProductRefusal::Admission(*error), subject)
        }
        Err(ProbabilityWitnessError::Build(issue)) => settled(*issue, subject),
        Err(ProbabilityWitnessError::CertificateRejected(rejection)) => checked_report(
            Ok(ExactProbabilityCertificateCheck::Rejected(rejection)),
            ExactProbabilityCertificate { values: Vec::new() },
            None,
            None,
            subject,
        ),
        Err(ProbabilityWitnessError::Refused) => {
            EngineReport::Exact(Box::new(ExactReport::ReplayRefused))
        }
        Err(ProbabilityWitnessError::Limit { limit, value }) => {
            settled(ExactProbBuildIssue::Limit { limit, value }, subject)
        }
        Err(ProbabilityWitnessError::Graph(error)) => {
            graph_failure_at_claim(error, limits, subject, Some(claim))
        }
    }
}

/// A stopped expansion keeps its budget; any other schedule failure is a
/// product the engine built that the system cannot write.
fn schedule_failure(error: fsl_replay::ProductActionError) -> ProbabilityDocumentError {
    match error {
        fsl_replay::ProductActionError::Stopped(stop) => {
            ProbabilityDocumentError::Build(Box::new(ExactProbBuildIssue::Expansion(stop)))
        }
        _ => ProbabilityDocumentError::Malformed,
    }
}

#[implements("FR-196-AC-16", "FR-202-AC-3", "FR-204-AC-57")]
fn canonical_action(
    system: &ModelSystem<'_>,
    product: &ProbProduct,
    choice: &crate::exact_probabilistic::ProductAction,
    key_of: &impl Fn(
        &crate::exact_probabilistic::ProbKey,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError>,
) -> Result<fsl_replay::ProductAction, ProbabilityDocumentError> {
    canonical_action_with_keys(system, choice, &|target| {
        let target = product
            .states
            .iter()
            .find(|state| *state == target)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        key_of(target)
    })
}

/// Convert the original choice with its caller-authenticated complete keys.
#[implements("FR-196-AC-16", "FR-202-AC-3", "FR-204-AC-57")]
fn canonical_action_with_keys(
    system: &ModelSystem<'_>,
    choice: &crate::exact_probabilistic::ProductAction,
    key_of: &impl Fn(
        &crate::exact_probabilistic::ProbKey,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError>,
) -> Result<fsl_replay::ProductAction, ProbabilityDocumentError> {
    let unscheduled = schedule_failure;
    use crate::exact_probabilistic::ProductAction as AnalyzerAction;
    Ok(match choice {
        AnalyzerAction::Reset => fsl_replay::ProductAction::Reset,
        AnalyzerAction::Identity(identity) => fsl_replay::ProductAction::Identity(
            fsl_replay::Schedule::of(system, identity).map_err(unscheduled)?,
        ),
        AnalyzerAction::PostState(target) => fsl_replay::ProductAction::PostState(key_of(target)?),
        AnalyzerAction::TerminalStutter => fsl_replay::ProductAction::TerminalStutter,
        AnalyzerAction::UnitDelay => fsl_replay::ProductAction::UnitDelay,
        AnalyzerAction::EnterIdleDelay => fsl_replay::ProductAction::EnterIdleDelay,
        AnalyzerAction::EnterIdleTail => fsl_replay::ProductAction::EnterIdleTail,
        AnalyzerAction::IdleDelay => fsl_replay::ProductAction::IdleDelay,
        AnalyzerAction::IdleObserve => fsl_replay::ProductAction::IdleObserve,
        AnalyzerAction::WorkloadResolve { identity, delay } => {
            fsl_replay::ProductAction::WorkloadResolve {
                schedule: fsl_replay::Schedule::of(system, identity).map_err(unscheduled)?,
                delay: *delay,
            }
        }
        AnalyzerAction::FreeDelays(rows) => {
            fsl_replay::ProductAction::free_delays(system, rows).map_err(unscheduled)?
        }
    })
}

/// Test seam altering produced typed evidence before independent replay.
#[cfg(feature = "test-support")]
pub fn exact_probabilistic_item_witness_tampered<'a>(
    index: RequestIndex,
    request: ProductRequest<'a>,
    tamper: impl Fn(&mut ProbabilisticCounterexample) + 'a,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::ProbabilisticSatisfaction,
        Some(DeclarationFamily::Probabilistic),
        Mode::Unbounded,
        en5::BACKEND_ID,
        move |cancel, _engine, _claim, _diagnostic, _output_owner| {
            Ok(run_accounted(
                index,
                request,
                cancel,
                None,
                Some(&tamper),
                None,
            ))
        },
    )
}

/// FR-923: refute a timed deadline claim with a path set over the timed
/// product, which the checker's own replay of the same product must reproduce.
///
/// The product's policy picks, per state, the choice that reaches the decided
/// states the bound forbids; the paths are read from it. Each path step
/// carries the product-state key it reaches (the key is what the checker
/// replays) and, where the step takes an operation, the operation, draw and
/// post-state it resolves to in the model.
#[implements(
    "FR-203-AC-18",
    "FR-203-AC-19",
    "FR-203-AC-21",
    "FR-203-AC-22",
    "FR-203-AC-31",
    "FR-203-AC-32",
    "FR-204-AC-1",
    "FR-204-AC-5"
)]
#[allow(clippy::too_many_arguments)]
#[implements("FR-621-AC-37")]
fn replay_timed_refutation(
    system: &ModelSystem<'_>,
    checker: &ProbabilityCheckSubject<'_>,
    claim: &fsl_semantics::check::CheckedProbabilisticClaim,
    product: &ProbProduct,
    policy: &[Option<usize>],
    initial: crate::exact_probabilistic::ProbStateId,
    bound: &Bound,
    binding: Option<&ObjectReference>,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    cancel: &Cancel,
    subject: SubjectLimits<'_>,
    tamper: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
    work: &WorkScope,
    accounting: &mut accounting::Capture,
) -> EngineReport {
    use crate::exact_probabilistic::{produce_witness_stopping, MonitorVerdict, WitnessScope};
    let forbidden = match bound {
        Bound::AtMost(_) => MonitorVerdict::Accept,
        Bound::AtLeast(_) => MonitorVerdict::Reject,
    };
    let mut accepting = vec![false; product.states.len()];
    for (state, verdict) in &product.decided {
        if *verdict == forbidden {
            if let Some(target) = accepting.get_mut(state.index()) {
                *target = true;
            }
        }
    }
    let past = match bound {
        Bound::AtMost(threshold) => threshold.clone(),
        Bound::AtLeast(threshold) => Rational::from_integer(1_i64.into()).sub(threshold),
    };
    let scope = match claim.scheduler {
        ProbScheduler::Every => WitnessScope::EveryScheduler,
        ProbScheduler::Workload(_) => WitnessScope::Workload,
    };
    let mut producer_meter = work.meter().with_cancel(cancel.clone());
    let mut producer_storage = 0;
    let mut producer_issue = None;
    let mut control = |_: crate::exact_probabilistic::WitnessWork<'_>| {
        witness_charge(
            &mut producer_meter,
            &mut producer_storage,
            0,
            limits,
            cancel,
        )
        .map_err(|issue| {
            producer_issue = Some(issue);
            crate::exact_probabilistic::WitnessError::InvalidState
        })
    };
    let produced = produce_witness_stopping(
        product,
        policy,
        scope,
        initial,
        &accepting,
        None,
        &past,
        limits,
        &mut control,
    );
    if let Some(issue) = producer_issue {
        return settled(*issue, subject);
    }
    let produced = match produced {
        Ok(produced) => produced,
        Err(crate::exact_probabilistic::WitnessError::Limit { limit, value }) => {
            return settled(ExactProbBuildIssue::Limit { limit, value }, subject);
        }
        Err(_) => return broken(),
    };
    let produced = match require_witness(produced) {
        Ok(produced) => produced,
        Err(report) => return *report,
    };
    replay_timed_paths(
        system, checker, claim, product, produced, initial, binding, limits, cancel, subject,
        tamper, work, accounting,
    )
}

/// Read a produced path set over a timed product as a witness (each step with
/// the product key it reaches and, for an operation, its model step) and
/// settle it through the checker's own replay.
#[implements(
    "FR-203-AC-18",
    "FR-203-AC-19",
    "FR-203-AC-21",
    "FR-203-AC-22",
    "FR-203-AC-32",
    "FR-204-AC-1",
    "FR-204-AC-5"
)]
#[allow(clippy::too_many_arguments)]
#[implements("FR-203-AC-27", "FR-877-AC-20", "FR-877-AC-22")]
#[implements("FR-202-AC-2", "FR-204-AC-38")]
#[implements("FR-621-AC-37")]
fn replay_timed_paths(
    system: &ModelSystem<'_>,
    checker: &ProbabilityCheckSubject<'_>,
    claim: &fsl_semantics::check::CheckedProbabilisticClaim,
    product: &ProbProduct,
    produced: crate::exact_probabilistic::ProducedWitness,
    initial: crate::exact_probabilistic::ProbStateId,
    binding: Option<&ObjectReference>,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    cancel: &Cancel,
    subject: SubjectLimits<'_>,
    tamper: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
    work: &WorkScope,
    accounting: &mut accounting::Capture,
) -> EngineReport {
    use crate::exact_probabilistic::ProductAction;
    let item = match claim_subject::claim_identity(claim) {
        Ok(item) => item,
        Err(error) => return graph_failure_at_claim(error, limits, subject, Some(claim)),
    };
    let key_of = |state: &crate::exact_probabilistic::ProbKey| {
        state
            .certificate_state
            .clone()
            .ok_or(ProbabilityDocumentError::Malformed)
    };
    let Some(initial_state) = product.states.get(initial.index()) else {
        return broken();
    };
    let initial_model = match model_initial_state(system, product, initial) {
        Ok(Some(initial)) => initial,
        Ok(None) => return broken(),
        Err(stop) => return EngineReport::Refused(super::items::native_construction(stop)),
    };
    let initial_key = match key_of(initial_state) {
        Ok(key) => key,
        Err(error) => return document_failure_at_claim(error, subject, claim),
    };
    let region = region_walk::is_region_key(&initial_key);
    let mut paths: Vec<ProbabilityWitnessPath> = Vec::with_capacity(produced.paths.len());
    // The search for the operations of a tied instant is charged to the item's
    // work and polls its cancellation.
    let mut search_meter = work.meter().with_cancel(cancel.clone());
    let mut search_storage = 0u64;
    let mut charge = |bytes: usize| {
        witness_charge(
            &mut search_meter,
            &mut search_storage,
            bytes,
            limits,
            cancel,
        )
        .map_err(TimedStepFailure::Issue)
    };
    record_work_checkpoint(ExactWorkPhase::WitnessProduction, work, false);
    for path in produced.paths {
        let mut previous_key = initial_key.clone();
        let mut state = initial_model.clone();
        let mut walk = if region {
            match initial_walk(system, claim, &initial_key, &initial_model) {
                Ok(Some(walk)) => Some(walk),
                Ok(None) => return not_yet(),
                Err(stop) => return EngineReport::Refused(super::items::native_construction(stop)),
            }
        } else {
            None
        };
        let mut steps = Vec::with_capacity(path.steps.len());
        let mut from = initial;
        for mut step in path.steps {
            // Read before the realiser replaces the product's stated delay.
            let runs = step_runs(product, from, &step);
            let realised_action = product
                .outgoing(from)
                .get(step.edge)
                .map(|edge| &edge.choice)
                .unwrap_or(&step.action);
            from = step.to;
            if cancel.poll() {
                if let Some(cause) = cancel.tripped() {
                    return settled(ExactProbBuildIssue::Cancelled(cause), subject);
                }
            }
            let Some(to) = product.states.get(step.to.index()) else {
                return broken();
            };
            let post_key = match key_of(to) {
                Ok(key) => key,
                Err(error) => return document_failure_at_claim(error, subject, claim),
            };
            // A region delay edge has no fixed delay: the realiser gives it the
            // exact delay that puts the threaded valuation in the target region.
            if let Some(walk) = walk.as_ref() {
                match walk.elapsed_of(
                    system,
                    claim,
                    (&state, cancel),
                    realised_action,
                    &post_key,
                    &step.elapsed,
                ) {
                    Some(elapsed) => step.elapsed = elapsed,
                    None => return not_yet(),
                }
            }
            let mut stepped = None;
            let choice = match canonical_action(system, product, &step.action, &key_of) {
                Ok(choice) => choice,
                Err(error) => return document_failure_at_claim(error, subject, claim),
            };
            let (action, transition, draw, post, resume) = match &step.action {
                ProductAction::Identity(_)
                | ProductAction::WorkloadResolve { .. }
                | ProductAction::FreeDelays(_) => {
                    // One product edge resolves all tied operations of an
                    // instant, so its model state may be several transitions
                    // beyond the source state's discrete value.
                    let wanted = timed_key_discrete(&post_key);
                    // A free-delays step records no operation; it still runs
                    // the one its edge runs, for that operation's resets.
                    let records = !matches!(step.action, ProductAction::FreeDelays(_));
                    // The transitions of the operation the edge runs, and the
                    // first of them that reaches the wanted state unaided.
                    let mut found = None;
                    let own = match &runs {
                        None => None,
                        Some(ran) => {
                            let result = system.actions_with_cancel(&state, cancel);
                            if let Some(cause) = cancel.tripped() {
                                return settled(ExactProbBuildIssue::Cancelled(cause), subject);
                            }
                            let actions = match result {
                                Ok(Ok(actions)) => actions,
                                Err(stop) => {
                                    return settled(ExactProbBuildIssue::Expansion(stop), subject);
                                }
                                Ok(Err(_)) => return broken(),
                            };
                            let draws = actions
                                .into_iter()
                                .filter(|action| &action.identity == ran)
                                .flat_map(|action| action.draws)
                                .filter(|draw| {
                                    step.draw.as_ref().is_none_or(|expected| {
                                        fsl_eval::simulation::model::same_values(
                                            expected,
                                            &draw.random,
                                        )
                                    })
                                });
                            let mut own = Vec::new();
                            for draw in draws {
                                for (transition, post) in draw.successors {
                                    let reaches = found.is_none()
                                        && system
                                            .state_key(
                                                &post,
                                                filament_semantic_value::identity_limits::IdentityLimits::default(),
                                            )
                                            .ok()
                                            .and_then(|key| serde_json::from_slice(&key.0).ok())
                                            .is_some_and(|discrete: serde_json::Value| {
                                                Some(&discrete) == wanted.as_ref()
                                            });
                                    if reaches {
                                        found =
                                            Some((transition.clone(), draw.random.clone(), post));
                                    }
                                    own.push(transition);
                                }
                            }
                            Some(own)
                        }
                    };
                    match found.filter(|_| records && walk.is_none()) {
                        Some((transition, random, post)) => {
                            let resume = post.clone();
                            (runs.clone(), Some(transition), Some(random), post, resume)
                        }
                        None => {
                            // A clock-guarded operation is not enabled at the bare
                            // model state; take its step from the timed state the
                            // previous key names.
                            let (transition, post, resume, clocks) = match timed_step_for(
                                system,
                                claim,
                                &state,
                                &previous_key,
                                walk.as_ref().map(|walk| &walk.clocks),
                                own.as_deref(),
                                &step.elapsed,
                                wanted.as_ref(),
                                &mut charge,
                            ) {
                                Ok(found) => found,
                                Err(failure) => {
                                    return timed_step_failure(failure, cancel, subject);
                                }
                            };
                            stepped = Some(clocks);
                            if records {
                                (runs.clone(), transition, step.draw.clone(), post, resume)
                            } else {
                                (None, None, None, post, resume)
                            }
                        }
                    }
                }
                _ => (None, None, None, state.clone(), state.clone()),
            };
            if let Some(walk) = walk.as_mut() {
                if walk
                    .advance(system, claim, &step.elapsed, stepped, &post_key)
                    .is_none()
                {
                    return not_yet();
                }
            }
            let next_key = post_key.clone();
            steps.push(ProbabilityWitnessStep {
                choice,
                action,
                transition,
                draw,
                post: post.clone(),
                post_key,
                resolved: None,
                elapsed: step.elapsed,
            });
            state = resume;
            previous_key = next_key;
        }
        // Different given delays can reach the same saturated terminal key.
        // Extraction has already counted their full kernel mass; replay prices
        // that kernel independently and needs one concrete run per key walk.
        // Workload orders can remain distinct runs with the same keys.
        if !matches!(claim.scheduler, ProbScheduler::Workload(_)) {
            let mut duplicate = false;
            for previous in &paths {
                if let Err(failure) = charge(0) {
                    return timed_step_failure(failure, cancel, subject);
                }
                if previous.steps.len() != steps.len() {
                    continue;
                }
                let mut same = true;
                for (left, right) in previous.steps.iter().zip(&steps) {
                    if let Err(failure) = charge(0) {
                        return timed_step_failure(failure, cancel, subject);
                    }
                    if left.post_key != right.post_key {
                        same = false;
                        break;
                    }
                }
                if same {
                    duplicate = true;
                    break;
                }
            }
            if duplicate {
                continue;
            }
        }
        paths.push(ProbabilityWitnessPath { steps });
    }
    let mut scheduler = Vec::with_capacity(produced.entries.len());
    for (state, entry) in produced.entries {
        let Some(state) = product.states.get(state.index()) else {
            return broken();
        };
        if matches!(&entry, ProductAction::TerminalStutter) {
            continue;
        }
        let key = match key_of(state) {
            Ok(key) => key,
            Err(error) => return document_failure_at_claim(error, subject, claim),
        };
        let action = match canonical_action(system, product, &entry, &key_of) {
            Ok(action) => action,
            Err(error) => return document_failure_at_claim(error, subject, claim),
        };
        scheduler.push((
            key,
            fsl_replay::ProbabilisticSchedulerChoice::Deterministic(action),
        ));
    }
    scheduler.sort_by(|left, right| left.0.cmp(&right.0));
    record_work_checkpoint(ExactWorkPhase::WitnessProduction, work, true);
    let mut witness = ProbabilisticCounterexample {
        item: item.clone(),
        binding: binding.cloned(),
        instance: match activation_reference(system, claim, initial_state) {
            Ok(instance) => instance,
            Err(error) => return document_failure(error, subject),
        },
        initial: initial_model,
        initial_key,
        scheduler,
        paths,
        subsystem: None,
    };
    if let Some(tamper) = tamper {
        tamper(&mut witness);
    }
    finish_replay(
        checker.replay_witness_with_work_scope(
            &item,
            &witness,
            accounting::replay(accounting, limits),
            cancel,
            Some(work),
        ),
        claim,
        system,
        ReplayWitness {
            witness: &witness,
            scheduler: &[],
        },
        limits,
        subject,
        cancel,
    )
}

/// Recover the `on each` object named by the product root for its witness.
#[implements("FR-875-AC-11")]
fn activation_reference(
    system: &ModelSystem<'_>,
    claim: &fsl_semantics::check::CheckedProbabilisticClaim,
    state: &crate::exact_probabilistic::ProbKey,
) -> Result<Option<ObjectReference>, ProbabilityDocumentError> {
    let Some(instance) = state.activation_binding.as_ref() else {
        return Ok(None);
    };
    let fsl_semantics::check::ClaimActivation::Each { value_type, .. } = &claim.activation else {
        return Err(ProbabilityDocumentError::Malformed);
    };
    let filament_exact::ValueType::Reference(object) = &**value_type else {
        return Err(ProbabilityDocumentError::Malformed);
    };
    system
        .written_reference(object.clone(), instance)
        .map(Some)
        .map_err(|_| ProbabilityDocumentError::Malformed)
}

/// The operation the product edge behind a produced step runs, if it runs one.
/// A race's choice names a representative identity and its edge may only pass
/// time (a drawn delay, a tie's delay), so the edge's own operation is read,
/// never the choice's. The step names its edge: the orders of a workload tie
/// that meet in one state with one weight differ in nothing else.
#[implements("FR-204-AC-38")]
fn step_runs(
    product: &ProbProduct,
    from: crate::exact_probabilistic::ProbStateId,
    step: &crate::exact_probabilistic::ProducedStep,
) -> Option<fsl_eval::simulation::model::ScheduledIdentity> {
    product.outgoing(from).get(step.edge)?.action.clone()
}

/// The discrete model-state component of a timed product-state key.
fn timed_key_discrete(key: &ProbabilityProductKey) -> Option<serde_json::Value> {
    let root: serde_json::Value = serde_json::from_slice(key.as_bytes()).ok()?;
    root.get(4)?.get(1)?.get(1).cloned()
}

/// The model step of the operation a timed digital witness step took, found
/// from the timed state its previous key names: the clocks as keyed (placed
/// by clock identity), or those delayed by the step's elapsed time first.
///
/// The product resolves every tied zero-time operation of an instant in one
/// step, so the step's model state can lie several operations after the first.
/// The search follows a chain whose FIRST transition is one of `runs` (the
/// edge's own operation with its arguments and draw) and returns it, the model
/// state right after it (what a single recorded transition produces) and the
/// model state at the end of the chain (what the product key names, and where
/// the next step starts).
/// An edge that runs no operation (`runs` is none: a drawn delay) and leaves
/// the discrete state unchanged returns no transition. An edge that runs one
/// takes it even when the discrete state is unchanged, so the returned clocks
/// carry its resets.
/// A region key names a region, not a valuation (D-001): the caller threads the
/// valuation itself through `threaded`, recomputed from the stated delays. A
/// previous digital key is read as before. A search that found no chain and
/// left one that would repeat a transition is [`TimedStepFailure::Unbuilt`];
/// a step expansion or key encoding that stops names its stop; only a search
/// that exhausted every chain without reaching the wanted state is a fault.
/// The chains of a tie grow with the subsets of its operations, so `charge` is
/// called at each expansion, successor and comparison, and its stop ends the
/// search.
#[implements("FR-204-AC-21", "FR-204-AC-38")]
#[allow(clippy::too_many_arguments)]
fn timed_step_for(
    system: &ModelSystem<'_>,
    claim: &fsl_semantics::check::CheckedProbabilisticClaim,
    state: &fsl_eval::simulation::model::ModelSimState,
    previous: &ProbabilityProductKey,
    threaded: Option<&fsl_eval::simulation::model::ClockValuation>,
    runs: Option<&[filament_semantic_value::model_transition::ModelTransition]>,
    elapsed: &Rational,
    wanted: Option<&serde_json::Value>,
    charge: &mut dyn FnMut(usize) -> Result<(), TimedStepFailure>,
) -> Result<
    (
        Option<filament_semantic_value::model_transition::ModelTransition>,
        fsl_eval::simulation::model::ModelSimState,
        fsl_eval::simulation::model::ModelSimState,
        fsl_eval::simulation::model::ClockValuation,
    ),
    TimedStepFailure,
> {
    use fsl_eval::simulation::model::{TimedState, TimedSystem};
    let valuation = match threaded {
        Some(threaded) => threaded.clone(),
        None => crate::exact_probabilistic::digital_clock_valuation(system, claim, previous)
            .ok_or(TimedStepFailure::Unbuilt)?,
    };
    let timed =
        TimedSystem::for_subject(system, &claim.subject).map_err(TimedStepFailure::Subject)?;
    type First = Option<(
        filament_semantic_value::model_transition::ModelTransition,
        fsl_eval::simulation::model::ModelSimState,
    )>;
    type Found = (
        Option<filament_semantic_value::model_transition::ModelTransition>,
        fsl_eval::simulation::model::ModelSimState,
        fsl_eval::simulation::model::ModelSimState,
        fsl_eval::simulation::model::ClockValuation,
    );
    // One chain part way: its state, first transition and all transitions.
    struct Chain {
        at: TimedState,
        key: Vec<u8>,
        first: First,
        taken: Vec<filament_semantic_value::model_transition::ModelTransition>,
    }
    // The chain found, or whether the search left a chain it did not follow.
    // A tie takes each tied identity once, so no chain repeats a transition;
    // chains reaching one state by the same transitions are followed once.
    let mut reaches = |from: TimedState| -> Result<Result<Found, bool>, TimedStepFailure> {
        let mut frontier = vec![Chain {
            at: from,
            key: Vec::new(),
            first: None,
            taken: Vec::new(),
        }];
        let mut left = false;
        while !frontier.is_empty() {
            let mut next: Vec<Chain> = Vec::new();
            for Chain {
                at, first, taken, ..
            } in frontier
            {
                // A delay product edge may advance only the clocks. Its
                // discrete model state is unchanged, even when an operation
                // happens to be enabled at the resulting time. An edge that
                // runs an operation always takes it: one that only resets
                // clocks also leaves the discrete state unchanged.
                if first.is_none() && runs.is_none() {
                    let key = system
                        .state_key(
                            at.discrete(),
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                        )
                        .map_err(|error| {
                            TimedStepFailure::Key(ProbabilityDocumentError::KeyEncoding(error))
                        })?
                        .0;
                    let discrete: serde_json::Value =
                        serde_json::from_slice(&key).map_err(|_| TimedStepFailure::Fault)?;
                    if Some(&discrete) == wanted {
                        let state = at.discrete().clone();
                        return Ok(Ok((None, state.clone(), state, at.clocks().clone())));
                    }
                }
                charge(0)?;
                let steps = timed.steps(&at).map_err(TimedStepFailure::Stopped)?;
                for (step, post) in steps {
                    charge(0)?;
                    if taken.contains(step.transition()) {
                        left = true;
                        continue;
                    }
                    let first = if taken.is_empty() {
                        if runs.is_some_and(|runs| !runs.contains(step.transition())) {
                            continue;
                        }
                        Some((step.transition().clone(), post.discrete().clone()))
                    } else {
                        first.clone()
                    };
                    let key = system
                        .state_key(
                            post.discrete(),
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                        )
                        .map_err(|error| {
                            TimedStepFailure::Key(ProbabilityDocumentError::KeyEncoding(error))
                        })?
                        .0;
                    let discrete: serde_json::Value =
                        serde_json::from_slice(&key).map_err(|_| TimedStepFailure::Fault)?;
                    if Some(&discrete) == wanted {
                        let (transition, after_first) = first.ok_or(TimedStepFailure::Fault)?;
                        return Ok(Ok((
                            Some(transition),
                            after_first,
                            post.discrete().clone(),
                            post.clocks().clone(),
                        )));
                    }
                    let mut taken = taken.clone();
                    taken.push(step.transition().clone());
                    let mut known = false;
                    for other in &next {
                        charge(0)?;
                        known = other.key == key
                            && other.at.clocks() == post.clocks()
                            && other.first.as_ref().map(|first| &first.0)
                                == first.as_ref().map(|first| &first.0)
                            && other.taken.len() == taken.len()
                            && other.taken.iter().all(|one| taken.contains(one));
                        if known {
                            break;
                        }
                    }
                    if !known {
                        charge(key.len())?;
                        next.push(Chain {
                            at: post,
                            key,
                            first,
                            taken,
                        });
                    }
                }
            }
            frontier = next;
        }
        Ok(Err(left))
    };
    let mut open = false;
    for clocks in [valuation.delayed(elapsed), valuation] {
        match reaches(TimedState::new(state.clone(), clocks))? {
            Ok(found) => return Ok(found),
            Err(still_open) => open |= still_open,
        }
    }
    Err(if open {
        TimedStepFailure::Unbuilt
    } else {
        TimedStepFailure::Fault
    })
}

/// Why a timed witness step could not be realized in the model.
enum TimedStepFailure {
    /// A region key, or a zero-time chain that repeats a transition: a
    /// generality of the replay that is not built.
    Unbuilt,
    /// The timed subject could not be built again.
    Subject(fsl_eval::simulation::model::TimedSubjectRefusal),
    /// A step expansion stopped.
    Stopped(fsl_eval::simulation::model::TimedStop),
    /// A state key did not encode.
    Key(ProbabilityDocumentError),
    /// The search reached a work or storage limit, or was cancelled.
    Issue(Box<ExactProbBuildIssue>),
    /// Every chain was searched and none reaches the model state the engine
    /// produced.
    Fault,
}

/// How a timed step the replay could not realize settles.
fn timed_step_failure(
    failure: TimedStepFailure,
    cancel: &Cancel,
    subject: SubjectLimits<'_>,
) -> EngineReport {
    use fsl_eval::simulation::model::TimedStop;
    if let Some(cause) = cancel.tripped() {
        return settled(ExactProbBuildIssue::Cancelled(cause), subject);
    }
    match failure {
        TimedStepFailure::Unbuilt => not_yet(),
        TimedStepFailure::Subject(refusal) => EngineReport::Refused(subject_refusal(&refusal)),
        TimedStepFailure::Stopped(TimedStop::MaxClocks { max_clocks }) => settled(
            ExactProbBuildIssue::Limit {
                limit: ModelCheckLimit::MaxClocks,
                value: max_clocks,
            },
            subject,
        ),
        TimedStepFailure::Stopped(TimedStop::Expansion(stop)) => {
            settled(ExactProbBuildIssue::Expansion(stop), subject)
        }
        TimedStepFailure::Stopped(_) => settled(ExactProbBuildIssue::UndecidedSuccessor, subject),
        TimedStepFailure::Key(error) => document_failure(error, subject),
        TimedStepFailure::Issue(issue) => settled(*issue, subject),
        TimedStepFailure::Fault => broken(),
    }
}
#[cfg(test)]
mod threshold_tests {
    use super::*;
    use fsl_replay::{ProbabilityCertificateRejection, TerminalValue};
    use ix_trace_rs::trace;

    #[test]
    fn delay_key_document_failures_preserve_original_denial_cancel_and_allocator() {
        let meter = fsl_replay::AccountingLimits::default().0;
        let subject = SubjectLimits {
            expansion: fsl_eval::simulation::model::ExpansionLimits { max_candidates: 1 },
            meter: &meter,
        };
        let denied = build_refusal(
            ProductRefusal::Document(Box::new(ProbabilityDocumentError::Limit {
                limit: fsl_replay::ProbabilityDocumentLimit::StorageBytes,
                bound: 37,
                actual: 41,
            })),
            subject,
        );
        assert!(matches!(
            denied,
            EngineReport::Refused(Refusal::Incomplete(IncompleteCause::LimitReached {
                limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                value: 37,
                required: Some(ref required),
            })) if required == &filament_exact::Integer::from(41_u64)
        ));
        let cancelled = build_refusal(
            ProductRefusal::Document(Box::new(ProbabilityDocumentError::Cancelled(
                filament_exact::CancelCause::Deadline,
            ))),
            subject,
        );
        let EngineReport::Exact(cancelled) = cancelled else {
            panic!("a settled cancel");
        };
        let ExactReport::Settled(cancelled) = *cancelled else {
            panic!("a settled cancel");
        };
        assert!(matches!(
            cancelled.value().incomplete_cause(),
            Some(IncompleteCause::Cancelled {
                source: filament_exact::CancelCause::Deadline
            })
        ));
        let allocation = build_refusal(
            ProductRefusal::Document(Box::new(ProbabilityDocumentError::KeyEncoding(
                fsl_eval::simulation::EncodingRefusal::Allocation { requested: 19 },
            ))),
            subject,
        );
        assert!(matches!(
            allocation,
            EngineReport::Refused(Refusal::Allocation {
                requested: 19,
                location: None,
            })
        ));
    }

    /// New timed metadata members retain their native malformed-member locus
    /// through engine settlement, with no exact value or refutation token.
    #[trace("FSpec-FR-331-AC-46", "FR-338-AC-12", "FR-920-AC-7")]
    #[test]
    fn reset_metadata_rejections_retain_the_closed_native_member() {
        let request_limits =
            super::super::AnalyzeLimits::published(super::super::DeadlineSupply::Unbounded);
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: request_limits.accounting.work_units,
                output_bytes: request_limits.emit.output_bytes,
            },
        );

        let meter = fsl_replay::AccountingLimits::default().0;
        let subject = SubjectLimits {
            expansion: fsl_eval::simulation::model::ExpansionLimits { max_candidates: 1 },
            meter: &meter,
        };
        for (name, member) in [
            ("reading", fsl_replay::CertificateMember::Reading),
            ("anchors", fsl_replay::CertificateMember::Anchors),
            ("scope", fsl_replay::CertificateMember::Scope),
        ] {
            let report = checked_report(
                Ok(ExactProbabilityCertificateCheck::Rejected(
                    ProbabilityCertificateRejection {
                        rule: ProbabilityCertificateRule::Malformed,
                        at: ProbabilityCertificateLocus::Member(name),
                    },
                )),
                ExactProbabilityCertificate { values: Vec::new() },
                None,
                None,
                subject,
            );
            let EngineReport::Exact(report) = report else {
                panic!("{name} must retain a typed certificate rejection");
            };
            let (terminal, evidence, counterexample) = (*report)
                .settle(
                    RequestIndex::new(0),
                    BackendId::new("en-5"),
                    &mut output_owner,
                )
                .expect("the declared request owner admits the original terminal");
            let TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { rule, at }) =
                terminal.value()
            else {
                panic!("{name}: the actual rejection remains inconclusive");
            };
            assert_eq!(*rule, CertificateRule::Malformed, "{name}");
            assert!(
                matches!(at.as_locus(), CertificateLocus::CertificateMember(actual) if *actual == member),
                "{name}"
            );
            assert!(terminal.exact_certificate_document().is_none());
            assert!(evidence.is_none() && counterexample.is_none());
        }
    }

    #[trace("TC-1197", "FR-201-AC-6", "FR-203-AC-3")]
    #[test]
    fn threshold_rejection_retains_its_rule_and_complete_product_key() {
        let request_limits =
            super::super::AnalyzeLimits::published(super::super::DeadlineSupply::Unbounded);
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: request_limits.accounting.work_units,
                output_bytes: request_limits.emit.output_bytes,
            },
        );

        let key = ProbabilityProductKey::for_model_state(
            None,
            include_bytes!(
                "../../../tools/fsl-probability-check/tests/fixtures/link.model-key-0.json"
            ),
        )
        .expect("the key encodes");
        let (terminal, evidence, counterexample) = ExactReport::Rejected {
            rule: CertificateRule::ThresholdMissed,
            at: CertificateLocus::ProbabilityProductState(key.clone()),
        }
        .settle(
            RequestIndex::new(0),
            BackendId::new("en-5"),
            &mut output_owner,
        )
        .expect("the declared request owner admits the original terminal");
        let TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { rule, at }) =
            terminal.value()
        else {
            panic!("the original product-key rejection remains inconclusive");
        };
        assert_eq!(*rule, CertificateRule::ThresholdMissed);
        let CertificateLocus::ProbabilityProductState(actual) = at.as_locus() else {
            panic!("the rejection retains its complete original product state");
        };
        assert_eq!(actual.as_bytes(), key.as_bytes());
        assert!(evidence.is_none());
        assert!(counterexample.is_none());
    }
    #[trace("FSpec-FR-331-AC-87")]
    #[test]
    fn exact_certificate_retention_denial_preserves_the_original_rejection() {
        let mut request_limits =
            super::super::AnalyzeLimits::published(super::super::DeadlineSupply::Unbounded);
        request_limits.emit.output_bytes = 0;
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: request_limits.accounting.work_units,
                output_bytes: request_limits.emit.output_bytes,
            },
        );
        let key = ProbabilityProductKey::for_model_state(
            None,
            include_bytes!(
                "../../../tools/fsl-probability-check/tests/fixtures/link.model-key-0.json"
            ),
        )
        .expect("the original complete key encodes");
        let original_bytes = key.as_bytes().as_ptr();
        let original_length = key.as_bytes().len();
        let result = ExactReport::Rejected {
            rule: CertificateRule::ThresholdMissed,
            at: CertificateLocus::ProbabilityProductState(key),
        }
        .settle(
            RequestIndex::new(0),
            BackendId::new("en-5"),
            &mut output_owner,
        );
        let Err(super::super::AnalyzeRefusal::CertificateRetention { rejection, failure }) = result
        else {
            panic!("zero output allowance must retain the original rejected source");
        };
        assert_eq!(rejection.rule, CertificateRule::ThresholdMissed);
        let CertificateLocus::ProbabilityProductState(returned) = rejection.at else {
            panic!("the complete original product key remains the rejection locus");
        };
        assert_eq!(returned.as_bytes().as_ptr(), original_bytes);
        assert_eq!(returned.as_bytes().len(), original_length);
        assert!(matches!(
            failure,
            fsl_foundation::budget::OutputAdmissionFailure::OutputBytes {
                limit: 0,
                consumed: 0,
                requested,
            } if requested > 0
        ));
    }

    #[trace("FR-203-AC-11")]
    #[test]
    fn an_engine_proved_assertion_without_checker_acceptance_fails_invariant() {
        let request_limits =
            super::super::AnalyzeLimits::published(super::super::DeadlineSupply::Unbounded);
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: request_limits.accounting.work_units,
                output_bytes: request_limits.emit.output_bytes,
            },
        );

        let check = ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
            rule: ProbabilityCertificateRule::InequalityFails,
            at: ProbabilityCertificateLocus::Member("values"),
        });
        let (terminal, evidence, counterexample) = ExactReport::Proved {
            backend_basis: None,
            check,
            extremum: None,
            binding: None,
            evidence: None,
        }
        .settle(
            RequestIndex::new(0),
            BackendId::new("en-5"),
            &mut output_owner,
        )
        .expect("the declared request owner admits the original terminal");
        assert!(matches!(terminal.value(), TerminalValue::Failed));
        assert!(
            matches!(terminal.diagnostic(), Some(actual) if actual.code() == BROKEN.code() && actual.cause() == BROKEN.cause())
        );
        assert!(terminal.exact_certificate_document().is_none());
        assert!(evidence.is_none() && counterexample.is_none());
    }

    fn is_fault(report: &EngineReport) -> bool {
        matches!(report, EngineReport::Refused(Refusal::Failed(code)) if *code == BROKEN)
    }

    fn is_not_yet(report: &EngineReport) -> bool {
        matches!(report, EngineReport::Refused(Refusal::Unsupported(code)) if *code == NOT_YET)
    }

    /// The witness classifier maps an absent value to the broken-invariant
    /// report. This unit test covers the helper directly, not a claim route.
    #[test]
    fn require_witness_rejects_none_as_a_broken_invariant() {
        let report = match require_witness::<()>(None) {
            Ok(()) => panic!("a missing witness cannot be accepted"),
            Err(report) => report,
        };
        assert!(is_fault(&report));
        assert!(!is_not_yet(&report));
    }

    /// QSL-2850 FR-281 "Engine refusals": a swallowed identity, binding or
    /// schedule error settles as its own outcome (a stopped expansion or a
    /// cancel is a limit, a graph the claim was never bound to is a fault),
    /// never as `not-yet-implemented`.
    #[trace("TC-763", "FR-281-AC-11", "FR-621-AC-37", "FR-621-AC-10")]
    #[test]
    fn swallowed_exact_errors_settle_as_their_own_outcome() {
        let meter = fsl_replay::AccountingLimits::default().0;
        let subject = SubjectLimits {
            expansion: fsl_eval::simulation::model::ExpansionLimits { max_candidates: 1 },
            meter: &meter,
        };
        let limits = crate::exact_probabilistic::ExactProbLimits::default();
        let stop = fsl_eval::simulation::ExpansionStop {
            allocation_requested: None,
            cause: filament_semantic_value::catalog::CatalogCode::new(
                "resource_exhausted",
                "insufficient-next-charge",
            ),
            limit: Some(fsl_eval::simulation::ExpansionLimit::MaxCandidates),
        };
        let stopped = document_failure(
            schedule_failure(fsl_replay::ProductActionError::Stopped(stop)),
            subject,
        );
        assert!(
            matches!(&stopped, EngineReport::Exact(report) if matches!(**report, ExactReport::Settled(_))),
            "a stopped expansion keeps its budget"
        );
        let mut accounting: accounting::Capture =
            fsl_replay::outcome::accounting::AccountingRecord::new(
                RequestIndex::new(17),
                fsl_replay::outcome::accounting::AccountingSettlement::Result,
            );
        accounting::limit(
            &mut accounting,
            ModelCheckLimit::MaxCandidates,
            subject.expansion.max_candidates,
        );
        accounting::stopped(&mut accounting, &stopped);
        assert_eq!(
            serde_json::to_value(accounting.expect("a genuine finite expansion stop"))
                .expect("accounting serializes"),
            serde_json::json!({
                "request_index": 17,
                "settled_by": "result",
                "limits": {"max_candidates": 1},
                "reached": ["max_candidates"]
            }),
        );
        for unwritable in [
            fsl_replay::ProductActionError::Schedule,
            fsl_replay::ProductActionError::Canonical,
        ] {
            assert!(is_fault(&document_failure(
                schedule_failure(unwritable),
                subject
            )));
        }
        assert!(is_fault(&graph_failure_at_claim(
            ExactProbabilityGraphError::ClaimNotBound,
            &limits,
            subject,
            None,
        )));
        let cancelled = graph_failure_at_claim(
            ExactProbabilityGraphError::Cancelled(filament_exact::CancelCause::Requested),
            &limits,
            subject,
            None,
        );
        assert!(!is_not_yet(&cancelled) && !is_fault(&cancelled));
        assert!(matches!(
            graph_failure_at_claim(
                ExactProbabilityGraphError::RequiresBound,
                &limits,
                subject,
                None,
            ),
            EngineReport::Refused(Refusal::RequiresBound)
        ));
        assert!(is_fault(&document_failure(
            ProbabilityDocumentError::UndefinedPredicate(
                fsl_eval::temporal::UndefinedCause::Kernel(
                    filament_exact::Undefined::DivisionByZero
                )
            ),
            subject
        )));
    }

    #[trace("FR-203-AC-11")]
    #[test]
    fn an_inequality_rejection_settles_inconclusive_at_the_same_complete_key() {
        let request_limits =
            super::super::AnalyzeLimits::published(super::super::DeadlineSupply::Unbounded);
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: request_limits.accounting.work_units,
                output_bytes: request_limits.emit.output_bytes,
            },
        );

        let key = ProbabilityProductKey::for_model_state(
            None,
            include_bytes!(
                "../../../tools/fsl-probability-check/tests/fixtures/link.model-key-0.json"
            ),
        )
        .unwrap();
        let (terminal, evidence, counterexample) = ExactReport::Rejected {
            rule: CertificateRule::InequalityFails,
            at: CertificateLocus::ProbabilityProductState(key.clone()),
        }
        .settle(
            RequestIndex::new(0),
            BackendId::new("en-5"),
            &mut output_owner,
        )
        .expect("the declared request owner admits the original terminal");
        let TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { rule, at }) =
            terminal.value()
        else {
            panic!("the original product-key rejection remains inconclusive");
        };
        assert_eq!(*rule, CertificateRule::InequalityFails);
        let CertificateLocus::ProbabilityProductState(actual) = at.as_locus() else {
            panic!("the rejection retains its complete original product state");
        };
        assert_eq!(actual.as_bytes(), key.as_bytes());
        assert!(terminal.exact_certificate_document().is_none());
        assert!(evidence.is_none() && counterexample.is_none());
    }
}

#[cfg(test)]
mod model_state_match_tests {
    use super::*;
    use crate::exact_probabilistic::ProbKey;
    use ix_trace_rs::trace;

    fn key(model: &[u8], certificate: Option<&str>) -> ProbKey {
        ProbKey {
            binding: None,
            activation_binding: None,
            model: model.to_vec(),
            monitor: None,
            accumulator: None,
            pending: None,
            certificate_state: certificate.map(|text| {
                fsl_replay::ProbabilityProductKey::from_canonical_bytes(text.as_bytes().to_vec())
            }),
        }
    }

    /// An untimed key carries a certificate state whose model member is a plain
    /// state key; it matches its own bytes and no other.
    #[trace("FR-1043-AC-2")]
    #[test]
    fn an_untimed_key_with_a_certificate_state_matches_equal_bytes_only() {
        let untimed = r#"["v1",null,null,null,["state-key",{"a":1}]]"#;
        let state = key(b"state-bytes", Some(untimed));
        assert!(replay_model_state_matches(&state, b"state-bytes"));
        assert!(!replay_model_state_matches(&state, b"other-bytes"));
    }

    /// A digital key whose model projection cannot be decoded matches nothing,
    /// even a successor equal to its stored bytes.
    #[trace("FR-204-AC-56")]
    #[test]
    fn a_digital_key_with_an_undecodable_state_is_rejected() {
        let digital = r#"["v1",null,null,null,[0,["digital",{"a":1}]]]"#;
        let state = key(b"{\"a\":1}", Some(digital));
        assert!(fsl_replay::is_digital_timed_key(
            state.certificate_state.as_ref().unwrap()
        ));
        assert!(!replay_model_state_matches(&state, b"{\"a\":1}"));
    }
}
