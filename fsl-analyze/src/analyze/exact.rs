// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-5's item adapter (FR-281, FR-203) builds and solves probabilistic
//! products and settles their exact values, intervals and refutations.
//! Checked requests use FR-201 documents and FR-202 witness replay.

mod timed_route;
use timed_route::{fairness_free_route, region_product, timed_route, TimedRoute};
mod accounting;
pub(super) mod arithmetic;
mod bound_members;
mod candidate;
mod product;
mod ordinary;
use crate::exact_probabilistic::route::ProbabilityFunding;
use candidate::build_product;
mod chain_search;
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
mod partial_document;
mod proof_document;
mod proof_mdp;
mod region_walk;
mod reset_long_run;
mod reward_admission;
mod subject_shape;
mod subsystem;
mod undefined;

use filament_checked::model::temporal::FormulaNode;
use filament_checked::model::temporal::UnaryTemporal;
use std::collections::BTreeSet;

use filament_checked::model::capability::Capability;
use filament_checked::model::capability::DeclarationFamily;
use filament_checked::model::probabilistic::Bound;
use filament_checked::model::probabilistic::CheckedProbabilisticClaim;
use filament_checked::model::probabilistic::Event;
use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::ProbScheduler;
use filament_checked::model::probabilistic::ReachTarget;
use filament_checked::model::temporal::CheckedInterval;
use filament_exact::{Cancel, ObjectReference, Rational, ValueLimits};
use filament_semantic_value::catalog::CatalogCode;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelSimulationRequest, ModelSystem, TimedSystem};
use fsl_eval::simulation::TransitionSystem;
use fsl_foundation::budget::Budget;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay::settle::{ProofBasisSettlement, TerminalRecordSettlement};
use fsl_replay::statistical::SubjectLimits;
use fsl_replay::{
    write_probability_certificate, write_probability_proof_document, ExactProbBuildIssue,
    ExactProbBuildRecord, ExactProbabilityCertificate, ExactProbabilityCertificateCheck,
    ExactProbabilityGraphError, ExactProbabilityValue, Extremum, ModelCheckLimit,
    ProbabilityBoundSide, ProbabilityCertificateDocument, ProbabilityCheckSubject,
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
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;
use num_bigint::BigInt;

#[cfg(feature = "test-support")]
pub use bound_members::proof_members;
#[cfg(not(feature = "test-support"))]
pub(crate) use claim_subject::claim_binding;
#[cfg(feature = "test-support")]
pub use claim_subject::{claim_binding, monitor_context};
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
use crate::analyze::settlement::settle_product_refusal;
use crate::engine_kernel::instance_tuples::parameter_instances;
use crate::exact_probabilistic::{
    admit_in_scope, build_retaining_monitor_in_scope, build_retaining_monitor_routed,
    decide_always, decide_bounded_event, decide_expected_reward, decide_reachability, decide_until,
    manifest as en5, ExtRational, Fail, FhError, FhResult, ItemExec, ProbBuild, ProbProduct,
    ProductRefusal, ProductRequest, ProductStop, UnboundedError, UnboundedObjective,
};

/// The certificate EN-5 produced and the core's checker accepted for a
/// `proved` item (FR-281-AC-1: the record carries the certificate).
#[derive(Debug, Eq, PartialEq)]
pub struct ExactProbabilityEvidence {
    /// One exact value for every state of the checker's graph.
    pub certificate: ExactProbabilityCertificate,
    /// The checked value at the initial state.
    pub value: Rational,
    /// The authored bound side that was checked.
    pub side: ProbabilityBoundSide,
}

/// A reproduced path set's FR-286 spelling, written where the subject's system
/// is at hand.
pub(super) type ProbabilityWire = Result<serde_json::Value, fsl_replay::CounterexampleWireError>;

type NativeProbabilityWitness = ProbabilisticCounterexample;

/// A reproduced path set with its spelling.
pub(crate) enum SpelledWitness {
    /// A witness the core independently reproduced.
    Replayed {
        found: Box<ReproducedProbabilityWitness>,
        wire: ProbabilityWire,
        output: Option<fsl_replay::ReferenceOutput>,
    },
    /// The exact producer's concrete refuting witness, with no replay claim.
    Unchecked {
        found: Box<NativeProbabilityWitness>,
        wire: ProbabilityWire,
        output: Option<fsl_replay::ReferenceOutput>,
    },
}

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
        /// The candidate used by the validator, retained for checked output.
        certificate: Option<ExactProbabilityCertificate>,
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
        /// The claim-side candidate used by the validator.
        certificate: ExactProbabilityCertificate,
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
        /// The lower candidate used by the validator.
        certificate: ExactProbabilityCertificate,
    },
    /// A native exact product result whose independently checkable evidence
    /// was not requested. Only the three established exact proof bases are
    /// accepted by replay settlement, with Uncertified status.
    NativeProved {
        basis: fsl_replay::ProofBasis,
        output: Option<fsl_replay::ReferenceOutput>,
    },
    /// A native exact product refutation retained with its producer witness,
    /// but without independent replay.
    NativeRefuted {
        witness: Box<NativeProbabilityWitness>,
        wire: ProbabilityWire,
        output: Option<fsl_replay::ReferenceOutput>,
    },
    /// A construction overflow or actual allocator refusal exhausted resources.
    ResourceExhausted,
    /// FR-203's map settled a stop of the build or the check.
    Settled(ExactProbBuildRecord),
    /// A proof was settled while its item route was still live.
    SettledProof {
        backend_basis: Option<fsl_replay::ReferenceOutput>,
        record: TerminalRecord,
        evidence: Option<Box<ExactProbabilityEvidence>>,
    },
}

/// The terminal record, its probability evidence and its spelled witness.
type SettledExactReport = (
    TerminalRecord,
    Option<Box<ExactProbabilityEvidence>>,
    Option<SpelledWitness>,
);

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
        exec: &fsl_eval::context::EvalContext<'_>,
    ) -> Result<SettledExactReport, super::AnalyzeRefusal> {
        let mut backend_basis = None;
        let (record, evidence) = match self {
            Self::Refuted(reproduced, wire, output) => {
                return Ok((
                    <TerminalRecord as TerminalRecordSettlement>::refuted_by_probability_witness(
                        index,
                        backend,
                        &reproduced.evidence().item,
                        &reproduced,
                    )
                    .expect("the token's own claim matches"),
                    None,
                    Some(SpelledWitness::Replayed {
                        found: reproduced,
                        wire: *wire,
                        output,
                    }),
                ));
            }
            Self::NativeProved { basis, output } => {
                backend_basis = output;
                let record =
                    <TerminalRecord as TerminalRecordSettlement>::proved_by_native_probability(
                        index, backend.clone(), basis,
                    )
                    .unwrap_or_else(|| TerminalRecord::failed(index, backend));
                (record, None)
            }
            Self::NativeRefuted {
                witness,
                wire,
                output,
            } => {
                let record =
                    <TerminalRecord as TerminalRecordSettlement>::refuted_by_native_probability(
                        index, backend.clone(), &witness,
                    )
                    .unwrap_or_else(|| TerminalRecord::failed(index, backend));
                return Ok((
                    record,
                    None,
                    Some(SpelledWitness::Unchecked {
                        found: witness,
                        wire,
                        output,
                    }),
                ));
            }
            Self::RefutedByChain(reproduced) => {
                let record = <TerminalRecord as TerminalRecordSettlement>::refuted_by_timed_chain(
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
                let at =
                    fsl_replay::SharedCertificateLocus::try_new(at, exec.bounds(), exec.builder())
                        .map_err(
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
            Self::Proved { .. } | Self::ProvedBounds { .. } | Self::ProvedPartialBounds { .. } => {
                (TerminalRecord::failed_with(index, backend, BROKEN), None)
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
            Self::SettledProof {
                backend_basis: basis,
                record,
                evidence,
            } => {
                backend_basis = basis;
                (record, evidence)
            }
        };
        let record = match backend_basis {
            Some(basis) => record.with_backend_basis(basis),
            None => record,
        };
        Ok((record, evidence, None))
    }
}

/// Settle accepted proof records before the route root is dropped. The
/// accepted certificate copies may stop, so they must still have the route
/// that owns their bounds and storage budget.
#[implements("FR-203-AC-42")]
fn settle_proof_report(
    report: EngineReport,
    index: RequestIndex,
    backend: BackendId,
    exec: &fsl_foundation::exec::Exec<'_>,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
) -> EngineReport {
    let EngineReport::Exact(report) = report else {
        return report;
    };
    let settle =
        |result: Result<Option<TerminalRecord>, filament_exact::Stop>, backend_basis, evidence| {
            let record = match result {
                Ok(Some(record)) => record,
                Ok(None) => TerminalRecord::failed_with(index, backend.clone(), BROKEN),
                Err(stop) => match exec.stop_record(stop) {
                    Ok(record) => TerminalRecord::incomplete(
                        index,
                        backend.clone(),
                        crate::analyze::stop_cause(&record),
                    ),
                    Err(_) => TerminalRecord::failed_with(index, backend.clone(), BROKEN),
                },
            };
            ExactReport::SettledProof {
                backend_basis,
                record,
                evidence,
            }
        };
    // Several exact routes still require the inequalities, progress, or
    // strategy validation that produces an accepted document. Use that
    // validation without retaining a second copy as independent evidence.
    let settle_validated = |basis: Result<Option<fsl_replay::ProofBasis>, _>, backend_basis| {
        settle(
            basis.map(|basis| {
                basis.and_then(|basis| {
                    <TerminalRecord as TerminalRecordSettlement>::proved_by_native_probability(
                        index,
                        backend.clone(),
                        basis,
                    )
                })
            }),
            backend_basis,
            None,
        )
    };
    let report = match *report {
        ExactReport::Refuted(validated, wire, output) if !evidence_mode.is_checked() => {
            ExactReport::NativeRefuted {
                witness: Box::new(validated.into_evidence()),
                wire: *wire,
                output,
            }
        }
        ExactReport::Proved {
            backend_basis,
            check,
            extremum,
            binding,
            certificate,
        } => {
            if evidence_mode.is_checked() {
                let (result, evidence) =
                    checked_probability_result(certificate, &check, exec, || {
                        <TerminalRecord as TerminalRecordSettlement>::proved_by_exact_certificate(
                            index,
                            backend.clone(),
                            &check,
                            extremum,
                            binding,
                            exec,
                        )
                    });
                settle(result, backend_basis, evidence)
            } else {
                settle_validated(
                    <fsl_replay::ProofBasis as ProofBasisSettlement>::from_exact_probability(
                        &check, extremum, binding, exec,
                    ),
                    backend_basis,
                )
            }
        }
        ExactReport::ProvedBounds {
            backend_basis,
            claim,
            counterpart,
            method,
            extremum,
            binding,
            certificate,
        } => {
            if evidence_mode.is_checked() {
                let (result, evidence) =
                    checked_probability_result(Some(certificate), &claim, exec, || {
                        <TerminalRecord as TerminalRecordSettlement>::proved_by_value_bounds(
                            (index, backend.clone()),
                            &claim,
                            counterpart.as_ref(),
                            method,
                            extremum,
                            binding,
                            exec,
                        )
                    });
                settle(result, backend_basis, evidence)
            } else {
                settle_validated(
                    <fsl_replay::ProofBasis as ProofBasisSettlement>::from_probability_bounds(
                        &claim,
                        &counterpart,
                        method,
                        extremum,
                        binding,
                        exec,
                    ),
                    backend_basis,
                )
            }
        }
        ExactReport::ProvedPartialBounds {
            backend_basis,
            claim,
            upper,
            method,
            extremum,
            binding,
            certificate,
        } => {
            if evidence_mode.is_checked() {
                let (result, evidence) = checked_probability_result(
                    Some(certificate),
                    &claim,
                    exec,
                    || {
                        <TerminalRecord as TerminalRecordSettlement>::proved_by_partial_value_bounds(
                            (index, backend.clone()),
                            &claim,
                            upper,
                            method,
                            extremum,
                            binding,
                            exec,
                        )
                    },
                );
                settle(result, backend_basis, evidence)
            } else {
                settle_validated(
                    <fsl_replay::ProofBasis as ProofBasisSettlement>::from_partial_probability_bounds(
                        &claim, upper, method, extremum, binding, exec,
                    ),
                    backend_basis,
                )
            }
        }
        report => report,
    };
    EngineReport::Exact(Box::new(report))
}

fn checked_probability_result(
    certificate: Option<ExactProbabilityCertificate>,
    check: &ExactProbabilityCertificateCheck,
    exec: &fsl_foundation::exec::Exec<'_>,
    terminal: impl FnOnce() -> Result<Option<TerminalRecord>, filament_exact::Stop>,
) -> (
    Result<Option<TerminalRecord>, filament_exact::Stop>,
    Option<Box<ExactProbabilityEvidence>>,
) {
    let evidence = match (certificate, check) {
        (Some(certificate), ExactProbabilityCertificateCheck::Accepted(accepted)) => {
            let value = match accepted
                .value()
                .checked_copy(exec.bounds(), exec.storage().budget())
            {
                Ok(value) => value,
                Err(stop) => return (Err(stop), None),
            };
            Some(Box::new(ExactProbabilityEvidence {
                certificate,
                value,
                side: accepted.side(),
            }))
        }
        _ => None,
    };
    (terminal(), evidence)
}

/// The `probabilistic-satisfaction` item that runs `request` on EN-5 and
/// settles it by FR-203. It is `Supported(EN-5)` until the caller's
/// negotiation says otherwise ([`AnalyzeItem::disposed`]).
///
/// `value` bounds every value the item's route evaluates; the item owns the
/// route's execution context.
#[implements("FR-203-AC-42")]
pub fn exact_probabilistic_item<'a>(
    index: RequestIndex,
    request: ProductRequest<'a>,
    value: ValueLimits,
) -> AnalyzeItem<'a> {
    exact_probabilistic_item_with_evidence(
        index,
        request,
        value,
        fsl_foundation::evidence::EvidenceMode::Checked,
    )
}

/// The FR-203 route with the caller's independent-evidence policy.
pub fn exact_probabilistic_item_with_evidence<'a>(
    index: RequestIndex,
    request: ProductRequest<'a>,
    value: ValueLimits,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new_with_observed_work(
        index,
        Capability::ProbabilisticSatisfaction,
        Some(DeclarationFamily::Probabilistic),
        Mode::Unbounded,
        en5::BACKEND_ID,
        move |cancel, _engine, _claim, _diagnostic, _output_owner, phases| {
            Ok(run_accounted_with_evidence(
                index,
                request,
                cancel,
                value,
                None,
                None,
                None,
                phases,
                evidence_mode,
            ))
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
    value: ValueLimits,
) -> Result<super::AnalyzeRecord, super::AnalyzeRefusal> {
    let engines = super::Engines::fsl().expect("the linked engines are admitted");
    let backend = BackendId::new(en5::BACKEND_ID);
    let engine = engines.get(&backend).expect("EN-5 is linked");
    let bounds = fsl_replay_spine::route::route_bounds(value, cancel);
    let exec = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    super::settle(
        RequestIndex::new(0),
        Capability::ProbabilisticSatisfaction,
        engine,
        run_accounted(
            RequestIndex::new(0),
            request,
            cancel,
            value,
            None,
            None,
            None,
            None,
        ),
        output_owner,
        &exec,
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
    value: ValueLimits,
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
                value,
                Some(&tamper),
                None,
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
    value: ValueLimits,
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
                value,
                None,
                None,
                Some(&tamper),
                None,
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
    exec: &ItemExec<'_>,
) -> EngineReport {
    instances::statistical(read, subject, exec)
}

#[implements("FR-281-AC-11")]
fn not_yet(reason: CatalogCode) -> EngineReport {
    EngineReport::Refused(Refusal::Unsupported(reason))
}

/// How a failed unbounded solve settles: a reached limit names itself, any
/// other fault is the engine's.
#[implements("FR-203-AC-28", "FR-203-AC-29", "FR-204-AC-45")]
fn unbounded_failure(
    error: UnboundedError,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    subject: SubjectLimits<'_>,
    exec: &ItemExec<'_>,
) -> EngineReport {
    match error {
        UnboundedError::MaxPolicyIterations => settled(
            ExactProbBuildIssue::Limit {
                limit: ModelCheckLimit::ExactProbMaxPolicyIterations,
                value: limits.max_policy_iterations,
            },
            subject,
            exec,
        ),
        UnboundedError::MaxRationalBits => settled(
            ExactProbBuildIssue::Limit {
                limit: ModelCheckLimit::ExactProbMaxRationalBits,
                value: limits.max_rational_bits,
            },
            subject,
            exec,
        ),
        UnboundedError::Stopped(record) => stopped(&record.0),
        UnboundedError::MaxWorkingBytes => working_bytes_limit(limits, subject, exec),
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

fn is_unbounded_eventually_formula(
    formula: &filament_checked::model::probabilistic::CheckedTemporalFormula,
) -> bool {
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
        Some(FormulaNode::Holds)
    )
}

fn is_origin_bounded_always_formula(claim: fsl_replay::ClaimRef<'_>) -> bool {
    if claim.activation().is_each() || !claim.fairness().is_empty() {
        return false;
    }
    let filament_checked::model::probabilistic::ProbForm::Probability {
        bound: Bound::AtLeast(_),
        event:
            Event::Formula {
                formula,
                timed_horizon: None,
                ..
            },
    } = &claim.form()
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
            Some(FormulaNode::Holds)
        )
}

struct EarlyBoundedRefutation<'a, 'p, 'e> {
    simulation: &'a ModelSimulationRequest<'p>,
    claim: fsl_replay::ClaimRef<'a>,
    product: &'a ProbProduct,
    lower_product: &'a ProbProduct,
    monitor: Option<fsl_eval::automaton::Monitor<fsl_eval::automaton::PropertyAutomaton>>,
    limits: &'a crate::exact_probabilistic::ExactProbLimits,
    cancel: &'a Cancel,
    subject: SubjectLimits<'a>,
    tamper: Option<&'a dyn Fn(&mut ProbabilisticCounterexample)>,
    exec: &'a ItemExec<'e>,
}

/// Settle a bounded-always refutation from only represented rejecting paths
/// of a partial product. The complete lower product selects one consistent
/// scheduler; it is never used as the source of counterexample paths.
#[implements("FR-203-AC-40")]
#[implements("FR-621-AC-37")]
fn try_early_bounded_always_refutation(
    request: EarlyBoundedRefutation<'_, '_, '_>,
    accounting: &mut accounting::Capture,
) -> Option<EngineReport> {
    use crate::exact_probabilistic::{
        decide_measure_exact, produce_partial_rejecting_witness, Fail, FhObjective, FhResult,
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
        exec,
    } = request;
    let ProbForm::Probability {
        bound: Bound::AtLeast(threshold),
        event: Event::Formula { formula, .. },
    } = &claim.form()
    else {
        return None;
    };
    let monitor = monitor?;

    let system = match ModelSystem::new(simulation.clone(), &mut exec.ctx_mut()) {
        Ok(system) => system,
        Err(failure) => {
            return Some(build_refusal(
                ProductRefusal::admission(failure),
                subject,
                exec,
            ))
        }
    };
    let checker = match optional_check_subject(simulation, exec) {
        Ok(checker) => checker,
        Err(report) => return Some(*report),
    };
    let bindings = match claim_subject::claim_bindings(&system, claim, exec) {
        Ok(bindings) => bindings,
        Err(error) => {
            return Some(document_failure_at_claim(
                reward_admission::claim_subject_error(error),
                subject,
                claim,
                exec,
            ))
        }
    };
    // The existing checker API exposes one claim binding per witness. Keep
    // this shortcut to the single-binding product shape it can represent.
    if bindings.len() > 1 {
        return None;
    }

    // A bounded monitor's decided states are its complete terminal values.
    // The lower completion's synthetic reject sink is a solver device only.
    let document_limits = ProbabilityDocumentLimits::for_exact(limits);
    let mut budget =
        candidate::CandidateBudget::new(accounting::candidate(accounting, document_limits), exec);
    let mask_bytes = lower_product
        .states
        .len()
        .saturating_mul(std::mem::size_of::<Option<Rational>>())
        .saturating_add(product.states.len().saturating_mul(
            2 * std::mem::size_of::<bool>() + std::mem::size_of::<Option<usize>>(),
        ));
    if let Err(error) = budget.reserve(mask_bytes) {
        return Some(document_failure_at_claim(error, subject, claim, exec));
    }
    for state in &product.states {
        if let Err(record) = exec.poll() {
            return Some(stopped(&record));
        }
        if let Err(issue) = reserve_witness_storage(&mut budget.retained, 0, limits, cancel) {
            return Some(settled(*issue, subject, exec));
        }
        if state.pending.is_some() || state.accumulator.is_some() {
            return None;
        }
    }
    let mut terminal = vec![None; lower_product.states.len()];
    for (state, verdict) in &lower_product.decided {
        if let Err(record) = exec.poll() {
            return Some(stopped(&record));
        }
        if let Err(issue) = reserve_witness_storage(&mut budget.retained, 0, limits, cancel) {
            return Some(settled(*issue, subject, exec));
        }
        let Some(value) = terminal.get_mut(state.index()) else {
            return Some(broken());
        };
        let integer = match verdict {
            MonitorVerdict::Accept => 1_i64.into(),
            MonitorVerdict::Reject => 0_i64.into(),
        };
        *value = Some(match arithmetic::from_integer(exec, &integer) {
            Ok(value) => value,
            Err(Fail::Stopped(record)) => return Some(stopped(&record)),
            Err(Fail::Kernel(_)) => return Some(broken()),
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
            exec,
        ) {
            Ok(FhResult::Exact { policy, .. }) => policy,
            Ok(FhResult::Bounds { .. } | FhResult::PrecisionBudget { .. }) => {
                return Some(rational_bits_limit(limits, subject, exec));
            }
            Err(crate::exact_probabilistic::FhError::Stopped(stop)) => {
                return Some(document_failure_at_claim(
                    ProbabilityDocumentError::Stopped(stop.0),
                    subject,
                    claim,
                    exec,
                ));
            }
            Err(crate::exact_probabilistic::FhError::RationalBits { bound, actual }) => {
                return Some(document_failure_at_claim(
                    ProbabilityDocumentError::Limit {
                        limit: fsl_replay::ProbabilityDocumentLimit::RationalBits,
                        bound,
                        actual,
                    },
                    subject,
                    claim,
                    exec,
                ));
            }
            Err(crate::exact_probabilistic::FhError::MaxWorkingBytes) => {
                return Some(working_bytes_limit(limits, subject, exec));
            }
            Err(_) => return None,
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
        Err(error) => {
            return Some(graph_failure_at_claim(
                error,
                limits,
                subject,
                Some(claim),
                exec,
            ))
        }
    };
    let qualified_monitor = match fsl_eval::automaton::QualifiedBoundedMonitor::from_monitor(
        formula.formula(),
        &context,
        monitor,
        limits.model.max_automaton_states,
    ) {
        Ok(monitor) => monitor,
        Err(error) => return Some(bounded_monitor_failure(error, subject, claim, exec)),
    };

    let mut rejecting = vec![false; product.states.len()];
    let mut is_stopped = vec![false; product.states.len()];
    for (state, verdict) in &product.decided {
        if let Err(record) = exec.poll() {
            return Some(stopped(&record));
        }
        if let Err(issue) = reserve_witness_storage(&mut budget.retained, 0, limits, cancel) {
            return Some(settled(*issue, subject, exec));
        }
        let (Some(reject), Some(stop)) = (
            rejecting.get_mut(state.index()),
            is_stopped.get_mut(state.index()),
        ) else {
            return Some(broken());
        };
        *reject = *verdict == MonitorVerdict::Reject;
        *stop = true;
    }
    let one = match arithmetic::from_integer(exec, &1_i64.into()) {
        Ok(value) => value,
        Err(Fail::Stopped(record)) => return Some(stopped(&record)),
        Err(Fail::Kernel(_)) => return Some(broken()),
    };
    let past = match arithmetic::sub(exec, &one, threshold) {
        Ok(value) => value,
        Err(Fail::Stopped(record)) => return Some(stopped(&record)),
        Err(Fail::Kernel(_)) => return Some(broken()),
    };
    for (_, instance, initial) in &product.initial {
        if let Err(record) = exec.poll() {
            return Some(stopped(&record));
        }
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
        let witness = produce_partial_rejecting_witness(
            PartialRejectingWitnessInput {
                product,
                policy_product: lower_product,
                policy: &policy,
                scope: match &claim.scheduler() {
                    ProbScheduler::Every => WitnessScope::EveryScheduler,
                    ProbScheduler::Workload(_) => WitnessScope::Workload,
                },
                initial: *initial,
                rejecting: &rejecting,
                stopped: &is_stopped,
                past: &past,
                limits,
            },
            exec,
        );
        let witness = match witness {
            Ok(Some(witness)) => witness,
            Ok(None) => continue,
            Err(WitnessError::Limit { limit, value }) => {
                return Some(settled(
                    ExactProbBuildIssue::Limit { limit, value },
                    subject,
                    exec,
                ));
            }
            Err(_) => return None,
        };
        let report = replay_produced_witness(
            ReplayProducedWitness {
                system: &system,
                checker: checker.as_ref(),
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
                producer_storage: budget.retained,
                accounting,
                phases: None,
            },
            exec,
        );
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
    None
}

#[track_caller]
fn broken() -> EngineReport {
    EngineReport::Refused(Refusal::Failed(BROKEN))
}

fn is_nested_timed_profile(
    formula: &filament_checked::model::probabilistic::CheckedTemporalFormula,
) -> bool {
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
        && matches!(nodes.get(atom.index()), Some(FormulaNode::Holds))
}

/// A dense exact linear system that would not fit the working-storage ceiling:
/// the run stopped at `certificate_check.max_working_bytes` before building it.
fn working_bytes_limit(
    limits: &crate::exact_probabilistic::ExactProbLimits,
    subject: SubjectLimits<'_>,
    exec: &ItemExec<'_>,
) -> EngineReport {
    settled(
        ExactProbBuildIssue::Limit {
            limit: ModelCheckLimit::CertificateMaxWorkingBytes,
            value: limits.document.storage_bytes,
        },
        subject,
        exec,
    )
}

/// Settle failures from the shared finite-horizon solver.
fn bounded_solve_failure(
    error: FhError,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    subject: SubjectLimits<'_>,
    exec: &ItemExec<'_>,
) -> EngineReport {
    match error {
        FhError::PolicyIterationLimit => settled(
            ExactProbBuildIssue::Limit {
                limit: ModelCheckLimit::ExactProbMaxPolicyIterations,
                value: limits.max_policy_iterations,
            },
            subject,
            exec,
        ),
        FhError::MaxWorkingBytes => working_bytes_limit(limits, subject, exec),
        FhError::Stopped(stop) => stopped(&stop.0),
        _ => broken(),
    }
}

/// A product `max_states` cut short whose explored prefix settles nothing: the
/// run stopped at the caller's state budget (FR-203).
fn max_states_limit(
    limits: &crate::exact_probabilistic::ExactProbLimits,
    subject: SubjectLimits<'_>,
    exec: &ItemExec<'_>,
) -> EngineReport {
    settled(
        ExactProbBuildIssue::Limit {
            limit: ModelCheckLimit::ExactProbMaxStates,
            value: u64::try_from(limits.model.limits.max_states).unwrap_or(u64::MAX),
        },
        subject,
        exec,
    )
}

/// A finite-horizon solve that held its probabilities only as outward-rounded
/// intervals for a form whose interval is not certified: the certificate carries
/// exact rationals, so the run stopped at the caller's `max_rational_bits`.
fn rational_bits_limit(
    limits: &crate::exact_probabilistic::ExactProbLimits,
    subject: SubjectLimits<'_>,
    exec: &ItemExec<'_>,
) -> EngineReport {
    settled(
        ExactProbBuildIssue::Limit {
            limit: ModelCheckLimit::ExactProbMaxRationalBits,
            value: limits.max_rational_bits,
        },
        subject,
        exec,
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
    claim: Option<fsl_replay::ClaimRef<'_>>,
    exec: &ItemExec<'_>,
) -> EngineReport {
    if let Some(report) = unsupported_graph_failure(&error, claim) {
        return report;
    }

    let configured = |bound: usize| u64::try_from(bound).unwrap_or(u64::MAX);
    match error {
        ExactProbabilityGraphError::Cancelled(cause) => {
            settled(ExactProbBuildIssue::Cancelled(cause), subject, exec)
        }
        ExactProbabilityGraphError::LimitReached => settled(
            ExactProbBuildIssue::Limit {
                limit: ModelCheckLimit::ExactProbMaxStates,
                value: configured(limits.model.limits.max_states),
            },
            subject,
            exec,
        ),
        ExactProbabilityGraphError::EdgeLimitReached | ExactProbabilityGraphError::TooManyEdges => {
            settled(
                ExactProbBuildIssue::Limit {
                    limit: ModelCheckLimit::ExactProbMaxTransitions,
                    value: configured(limits.model.limits.max_transitions),
                },
                subject,
                exec,
            )
        }
        ExactProbabilityGraphError::Cycle
        | ExactProbabilityGraphError::UnsupportedDraw
        | ExactProbabilityGraphError::UnsupportedInitial
        | ExactProbabilityGraphError::UnsupportedBinding
        | ExactProbabilityGraphError::UnsupportedClaimForm => not_yet(NOT_YET),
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
            exec,
        ),
        ExactProbabilityGraphError::NativeConstruction(stop) => {
            EngineReport::Refused(super::items::native_construction(stop))
        }
        ExactProbabilityGraphError::ExpansionRefused => broken(),
        ExactProbabilityGraphError::ConflictingIdentity => EngineReport::Refused(
            Refusal::InvalidRequest(CatalogCode::new(
                "invalid_runtime_input",
                "conflicting-identity",
            )),
        ),
        ExactProbabilityGraphError::MissingSuccessor
        | ExactProbabilityGraphError::InvalidDigitalKey
        | ExactProbabilityGraphError::ClaimNotBound
        // A claim identity carries no declared domains, so it never repeats one.
        | ExactProbabilityGraphError::ClaimIdentity(
            fsl_package_base::ObligationIdentityError::DuplicateDomainKey,
        ) => broken(),
        ExactProbabilityGraphError::ClaimIdentity(
            fsl_package_base::ObligationIdentityError::ClaimOrdinalOutOfRange { ordinal },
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
    claim: Option<fsl_replay::ClaimRef<'_>>,
) -> Option<EngineReport> {
    let unsupported_form = match error {
        ExactProbabilityGraphError::Cycle => Some("cycle-product"),
        ExactProbabilityGraphError::UnsupportedDraw => Some("multi-state-draw"),
        ExactProbabilityGraphError::UnsupportedBinding => Some("over-binding"),
        ExactProbabilityGraphError::UnsupportedClaimForm => {
            claim.map(|claim| claim_form_name(claim.form()))
        }
        _ => None,
    };
    if let Some(form) = unsupported_form {
        let Some(claim) = claim else {
            return Some(not_yet(NOT_YET));
        };
        let Some(occurrence) = claim.claim().occurrence() else {
            return Some(broken());
        };
        let Ok(locus) = fsl_replay::claim_locus_wire(occurrence) else {
            return Some(broken());
        };
        let mut detail = serde_json::Map::new();
        detail.insert("claim".to_owned(), claim.name().into());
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
    exec: &ItemExec<'_>,
) -> EngineReport {
    graph_failure_at_claim(error, limits, subject, None, exec)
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
    claim: fsl_replay::ClaimRef<'_>,
    exec: &ItemExec<'_>,
) -> EngineReport {
    use fsl_eval::automaton::QualifiedBoundedError;
    match error {
        QualifiedBoundedError::Translation(_) => unsupported_graph_failure(
            &ExactProbabilityGraphError::UnsupportedClaimForm,
            Some(claim),
        )
        .unwrap_or_else(|| not_yet(NOT_YET)),
        QualifiedBoundedError::Automaton(error) => build_refusal(
            crate::exact_probabilistic::automaton_refusal(error),
            subject,
            exec,
        ),
        QualifiedBoundedError::Key(_) => broken(),
    }
}

/// Dyadic refinement reached its maximum precision with the threshold still inside
/// `[lower, upper]`.
#[implements("FR-203-AC-2")]
fn precision_budget(
    lower: Rational,
    upper: Rational,
    subject: SubjectLimits<'_>,
    exec: &ItemExec<'_>,
) -> EngineReport {
    settled(
        ExactProbBuildIssue::PrecisionBudget { lower, upper },
        subject,
        exec,
    )
}

/// A stopped context settles incomplete, never as a verdict: a deadline is
/// `timed_out`, a cancel is `cancelled` and every bound stop is a resource
/// stop.
fn stopped(record: &fsl_foundation::stop_record::StopRecord) -> EngineReport {
    EngineReport::Refused(Refusal::Incomplete(crate::analyze::stop_cause(record)))
}

/// Preserve configured-limit details from checker routes at the settlement
/// boundary. Deadline and cancellation keep their existing top-level causes.
fn stopped_with_record(record: &fsl_foundation::stop_record::StopRecord) -> EngineReport {
    use fsl_foundation::stop_record::StopCause;
    if matches!(record.cause, StopCause::Deadline | StopCause::Cancelled) {
        stopped(record)
    } else {
        EngineReport::Refused(Refusal::Incomplete(IncompleteCause::Stopped {
            stop: Box::new(record.clone()),
        }))
    }
}

fn settled(
    issue: ExactProbBuildIssue,
    subject: SubjectLimits<'_>,
    exec: &ItemExec<'_>,
) -> EngineReport {
    match fsl_replay::settle_exact_prob_build_issue(issue, subject, exec.route()) {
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
#[implements("FR-197-AC-4", "FR-203-AC-23")]
fn run_timed<'a>(
    request: ProductRequest<'a>,
    cancel: &'a Cancel,
    exec: &'a ItemExec<'a>,
    decided: Option<bool>,
    tamper: Option<&'a dyn Fn(&mut ExactProbabilityCertificate)>,
    tamper_witness: Option<&'a dyn Fn(&mut ProbabilisticCounterexample)>,
    accounting: &mut accounting::Capture,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
) -> EngineReport {
    let claim = request.claim;
    let simulation = request.subject.simulation.clone();
    let Some(probabilistic) = simulation.input.source_probabilistic else {
        return not_yet(NOT_YET);
    };
    let limits = request.limits;
    let subject = SubjectLimits {
        expansion: simulation.limits.expansion,
        meter: exec.bounds().limits(),
    };
    let window = crate::exact_probabilistic::is_window_claim(claim);
    let mean = crate::exact_probabilistic::is_window_mean(claim);
    let bound = match &claim.form() {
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
                        filament_checked::model::probabilistic::BoundedMeasure::Steps {
                            timed_within: Some(_),
                            ..
                        }
                        | filament_checked::model::probabilistic::BoundedMeasure::Elapsed { .. },
                    ..
                },
        } => bound,
        _ => return not_yet(NOT_YET),
    };
    let document_limits = ProbabilityDocumentLimits::for_exact(&limits);
    let interval_limits = ProbabilityDocumentLimits::for_interval(&limits);
    let admitted = ModelSystem::new(simulation.clone(), &mut exec.ctx_mut());
    let checker = if evidence_mode == fsl_foundation::evidence::EvidenceMode::Checked {
        Some(check_subject(&simulation, exec))
    } else {
        None
    };
    if let Some(cause) = cancel.tripped() {
        return settled(ExactProbBuildIssue::Cancelled(cause), subject, exec);
    }
    let system = match admitted {
        Ok(system) => system,
        Err(failure) => return build_refusal(ProductRefusal::admission(failure), subject, exec),
    };
    let checker = match checker {
        Some(Some(Ok(checker))) => Some(checker),
        Some(Some(Err(failure))) => {
            return build_refusal(ProductRefusal::admission(failure), subject, exec)
        }
        Some(None) => return broken(),
        None => None,
    };
    let timed = match fsl_eval::simulation::model::TimedSystem::for_subject(
        &system,
        claim.subject(),
        &exec.ctx(),
    ) {
        Ok(timed) => timed,
        Err(refusal) => return EngineReport::Refused(subject_refusal(&refusal)),
    };
    let region = match region_of(decided, &system, &timed, claim, &limits, exec, accounting) {
        Ok(region) => region,
        Err(stop) => {
            return match stop_issue(stop) {
                Ok(issue) => settled(issue, subject, exec),
                Err(record) => stopped(&record),
            };
        }
    };
    // FR-204 "Time-window measures", pending QSL-3683: only the digital
    // product is decided here, and under a workload only with every delay
    // given. A fairness set and mixed delays are never digital (FR-204
    // "Route").
    let timed_steps_each = claim.activation().is_each()
        && matches!(
            &claim.form(),
            ProbForm::Probability {
                event: Event::Compare {
                    measure: filament_checked::model::probabilistic::BoundedMeasure::Steps {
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
    let free_under_workload = matches!(claim.scheduler(), ProbScheduler::Workload(_))
        && !crate::exact_probabilistic::every_delay_given(&system, claim)
        && !crate::exact_probabilistic::every_delay_free(&system, claim);
    let free_timed_steps =
        timed_steps_each && !crate::exact_probabilistic::every_delay_given(&system, claim);
    if window && (region || free_under_workload || free_timed_steps) {
        return not_yet(NOT_YET);
    }
    // An elapsed event over a region product has no checked certificate
    // (FR-204 "Pending QSL-3683" names the measure forms; the event's
    // certificate is digital only, FR-921).
    let elapsed_event = matches!(
        &claim.form(),
        ProbForm::Probability {
            event: Event::Compare {
                measure: filament_checked::model::probabilistic::BoundedMeasure::Elapsed { .. },
                ..
            },
            ..
        }
    );
    if elapsed_event && region {
        return not_yet(NOT_YET);
    }
    let route = if region {
        TimedProbabilityRoute::Region
    } else {
        TimedProbabilityRoute::Digital
    };
    let certificate_scale = match crate::exact_probabilistic::timed_certificate_scale(
        &system, &timed, claim, region, exec,
    ) {
        Ok(scale) => scale,
        Err(refusal) => return build_refusal(refusal, subject, exec),
    };
    let product_request = ProductRequest {
        subject: request.subject,
        claim,
        limits,
    };
    let built = match build_retaining_monitor_routed(
        accounting::timed_product(accounting, product_request),
        exec,
        region,
        cancel,
        candidate::NativeProbabilityOperations,
    ) {
        Ok(built) => built,
        Err(refusal) => return build_refusal(refusal, subject, exec),
    };
    let (built, monitor) = built;
    accounting::built(accounting, &built);
    let product = match built {
        ProbBuild::Built(product) => product,
        ProbBuild::ActivationFrontier { .. } => return not_yet(NOT_YET),
        ProbBuild::Partial { .. } => return not_yet(NOT_YET),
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
                exec,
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
        let mut terminal = std::iter::repeat_with(|| None)
            .take(product.states.len())
            .collect::<Vec<Option<crate::exact_probabilistic::Q>>>();
        for (state, verdict) in &product.decided {
            let value = match verdict {
                crate::exact_probabilistic::MonitorVerdict::Reject => match exec.zero() {
                    Ok(value) => value,
                    Err(Fail::Stopped(record)) => return stopped(&record),
                    Err(Fail::Kernel(_)) => return broken(),
                },
                crate::exact_probabilistic::MonitorVerdict::Accept => {
                    match &product.states[state.index()].accumulator {
                        Some(crate::exact_probabilistic::Accumulator::WeightedFraction {
                            true_sum,
                            total_sum,
                        }) => match exec.div(true_sum, total_sum) {
                            Ok(Some(value)) => value,
                            // The build settled a zero-weight window as an undefined
                            // path before this product existed.
                            Ok(None) => return broken(),
                            Err(Fail::Stopped(record)) => return stopped(&record),
                            Err(Fail::Kernel(_)) => return broken(),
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
            exec,
        )
    } else {
        decide_bounded_event(
            &product,
            bound,
            accounting::bounded_solver(accounting, &limits),
            exec,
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
            let values = match lower
                .iter()
                .map(|end| end.rational(exec))
                .collect::<Result<Vec<_>, _>>()
            {
                Ok(values) => values,
                Err(error) => return bounded_solve_failure(error, &limits, subject, exec),
            };
            interval = Some(Interval {
                lower,
                upper,
                precision_bits,
                method: fsl_replay::BoundsMethod::BackwardInduction { precision_bits },
            });
            (values, policy)
        }
        Ok(FhResult::PrecisionBudget { lower, upper }) => {
            return finite_horizon_budget(bound, &starts, &lower, &upper, &limits, subject, exec);
        }
        // A product with an instance that never activates leaves dead ends the
        // solver cannot value; the per-instance documents price such a claim.
        Err(error)
            if timed_steps_each
                && !matches!(
                    error,
                    FhError::Stopped(_) | FhError::PolicyIterationLimit | FhError::MaxWorkingBytes
                ) =>
        {
            return not_yet(NOT_YET);
        }
        Err(error) => return bounded_solve_failure(error, &limits, subject, exec),
    };
    let each = claim.activation().is_each();
    let start_values = starts
        .iter()
        .filter_map(|start| values.get(start.index()).map(|value| (*start, value)))
        .collect::<Vec<_>>();
    if start_values.len() != starts.len() {
        return broken();
    }
    let holds_at =
        |start: crate::exact_probabilistic::ProbStateId| -> Result<Option<bool>, FhError> {
            let Some(value) = values.get(start.index()) else {
                return Ok(None);
            };
            let endpoint = match (&interval, bound) {
                (Some(interval), Bound::AtMost(_)) => interval.upper.get(start.index()),
                (Some(interval), Bound::AtLeast(_)) => interval.lower.get(start.index()),
                _ => None,
            };
            let threshold = match bound {
                Bound::AtMost(threshold) | Bound::AtLeast(threshold) => threshold,
            };
            let ordering = if let Some(endpoint) = endpoint {
                let value = endpoint.rational(exec)?;
                arithmetic::compare(exec, &value, threshold)?
            } else {
                arithmetic::compare(exec, value, threshold)?
            };
            Ok(Some(match bound {
                Bound::AtMost(_) => ordering != std::cmp::Ordering::Greater,
                Bound::AtLeast(_) => ordering != std::cmp::Ordering::Less,
            }))
        };
    let mut holds_by_start = Vec::with_capacity(starts.len());
    for start in &starts {
        match holds_at(*start) {
            Ok(holds) => holds_by_start.push(holds),
            Err(error) => return bounded_solve_failure(error, &limits, subject, exec),
        }
    }
    let holds_at = |start: crate::exact_probabilistic::ProbStateId| {
        starts
            .iter()
            .position(|candidate| *candidate == start)
            .and_then(|index| holds_by_start.get(index).copied().flatten())
    };
    let mut adverse_start = None;
    for candidate in &start_values {
        let Some((_, current)) = adverse_start else {
            adverse_start = Some(*candidate);
            continue;
        };
        let ordering = match arithmetic::compare(exec, candidate.1, current) {
            Ok(ordering) => ordering,
            Err(Fail::Stopped(record)) => return stopped(&record),
            Err(Fail::Kernel(_)) => return broken(),
        };
        let more_adverse = match bound {
            Bound::AtLeast(_) => ordering == std::cmp::Ordering::Less,
            Bound::AtMost(_) => ordering == std::cmp::Ordering::Greater,
        };
        if more_adverse {
            adverse_start = Some(*candidate);
        }
    }
    let selected_start = if each {
        starts
            .iter()
            .copied()
            .find(|start| holds_at(*start) == Some(false))
            .or_else(|| adverse_start.map(|(start, _)| start))
    } else {
        adverse_start.map(|(start, _)| start)
    };
    let Some(start) = selected_start else {
        return broken();
    };
    // Every admitted product root must meet the claim. Bounds use the adverse
    // endpoint at each root and then the claim's global extremum.
    let holds = starts.iter().all(|start| holds_at(*start) == Some(true));

    // A holding on-each timed Steps claim would need a Proved certificate the
    // checker rebuilds per activation; only replayable refutations are supported.
    if evidence_mode == fsl_foundation::evidence::EvidenceMode::Checked
        && timed_steps_each
        && each
        && holds
        && tamper.is_none()
    {
        return not_yet(NOT_YET);
    }
    let values = values
        .into_iter()
        .map(ExtRational::Finite)
        .collect::<Vec<_>>();
    let identity = match crate::engine_kernel::claim_identity::claim_identity(claim) {
        Ok(identity) => identity,
        Err(error) => return graph_failure_at_claim(error, &limits, subject, Some(claim), exec),
    };
    let binding = match claim_binding(&system, claim, exec) {
        Ok(binding) => binding,
        Err(error) => {
            return document_failure_at_claim(
                reward_admission::claim_subject_error(error),
                subject,
                claim,
                exec,
            )
        }
    };
    if evidence_mode == fsl_foundation::evidence::EvidenceMode::Off && holds {
        let extremum = match (claim.scheduler(), bound) {
            (ProbScheduler::Every, Bound::AtLeast(_)) => Some(Extremum::Min),
            (ProbScheduler::Every, Bound::AtMost(_)) => Some(Extremum::Max),
            (ProbScheduler::Workload(_), _) => None,
        };
        let binding = binding.map(|binding| binding.reference);
        let mut entries = Vec::with_capacity(starts.len());
        let mut selected_value = None;
        let mut selected_lower = None;
        let mut selected_upper = None;
        for (initial, start_state) in starts.iter().enumerate() {
            let Some(state) = product.states.get(start_state.index()) else {
                return broken();
            };
            let initial = match u32::try_from(initial) {
                Ok(initial) => initial,
                Err(_) => return broken(),
            };
            let instance = match activation_reference(&system, claim, state, exec) {
                Ok(instance) => instance,
                Err(error) => return document_failure_at_claim(error, subject, claim, exec),
            };
            let entry_value = if let Some(interval) = interval.as_ref() {
                let Some(lower) = interval.lower.get(start_state.index()) else {
                    return broken();
                };
                let Some(upper) = interval.upper.get(start_state.index()) else {
                    return broken();
                };
                let lower = match lower.rational(exec) {
                    Ok(value) => value,
                    Err(error) => return bounded_solve_failure(error, &limits, subject, exec),
                };
                let upper = match upper.rational(exec) {
                    Ok(value) => value,
                    Err(error) => return bounded_solve_failure(error, &limits, subject, exec),
                };
                let lower = match arithmetic::owned_copy(exec, &lower) {
                    Ok(value) => value,
                    Err(Fail::Stopped(record)) => return stopped(&record),
                    Err(Fail::Kernel(_)) => return broken(),
                };
                let upper = match arithmetic::owned_copy(exec, &upper) {
                    Ok(value) => value,
                    Err(Fail::Stopped(record)) => return stopped(&record),
                    Err(Fail::Kernel(_)) => return broken(),
                };
                let lower = match fsl_replay::ExactRational::new(
                    lower,
                    exec.bounds(),
                    exec.storage(),
                ) {
                    Ok(value) => value,
                    Err(stop) => match exec.fail(stop) {
                        Fail::Stopped(record) => return stopped(&record),
                        Fail::Kernel(_) => return broken(),
                    },
                };
                let upper = match fsl_replay::ExactRational::new(
                    upper,
                    exec.bounds(),
                    exec.storage(),
                ) {
                    Ok(value) => value,
                    Err(stop) => match exec.fail(stop) {
                        Fail::Stopped(record) => return stopped(&record),
                        Fail::Kernel(_) => return broken(),
                    },
                };
                if *start_state == start {
                    selected_lower = Some(match arithmetic::owned_copy(exec, lower.value()) {
                        Ok(value) => value,
                        Err(Fail::Stopped(record)) => return stopped(&record),
                        Err(Fail::Kernel(_)) => return broken(),
                    });
                    selected_upper = Some(match arithmetic::owned_copy(exec, upper.value()) {
                        Ok(value) => value,
                        Err(Fail::Stopped(record)) => return stopped(&record),
                        Err(Fail::Kernel(_)) => return broken(),
                    });
                }
                fsl_replay::ExactOrBounds::Bounds {
                    lower,
                    upper: fsl_replay::ExactBound::Finite(upper),
                }
            } else {
                let Some(ExtRational::Finite(value)) = values.get(start_state.index()) else {
                    return broken();
                };
                let value = match arithmetic::owned_copy(exec, value) {
                    Ok(value) => value,
                    Err(Fail::Stopped(record)) => return stopped(&record),
                    Err(Fail::Kernel(_)) => return broken(),
                };
                let exact = match fsl_replay::ExactRational::new(
                    value,
                    exec.bounds(),
                    exec.storage(),
                ) {
                    Ok(value) => value,
                    Err(stop) => match exec.fail(stop) {
                        Fail::Stopped(record) => return stopped(&record),
                        Fail::Kernel(_) => return broken(),
                    },
                };
                if *start_state == start {
                    selected_value = Some(match arithmetic::owned_copy(exec, exact.value()) {
                        Ok(value) => value,
                        Err(Fail::Stopped(record)) => return stopped(&record),
                        Err(Fail::Kernel(_)) => return broken(),
                    });
                }
                fsl_replay::ExactOrBounds::Exact { value: exact }
            };
            entries.push(fsl_replay::ExactEntry {
                initial,
                binding: binding.clone(),
                instance,
                value: entry_value,
                extremum,
            });
        }
        let basis = match interval.as_ref() {
            Some(interval) => {
                let (Some(lower), Some(upper)) = (selected_lower, selected_upper) else {
                    return broken();
                };
                let lower = match fsl_replay::ExactRational::new(
                    lower,
                    exec.bounds(),
                    exec.storage(),
                ) {
                    Ok(value) => value,
                    Err(stop) => match exec.fail(stop) {
                        Fail::Stopped(record) => return stopped(&record),
                        Fail::Kernel(_) => return broken(),
                    },
                };
                let upper = match fsl_replay::ExactRational::new(
                    upper,
                    exec.bounds(),
                    exec.storage(),
                ) {
                    Ok(value) => value,
                    Err(stop) => match exec.fail(stop) {
                        Fail::Stopped(record) => return stopped(&record),
                        Fail::Kernel(_) => return broken(),
                    },
                };
                fsl_replay::ProofBasis::ValueBounds {
                    lower,
                    upper: fsl_replay::ExactBound::Finite(upper),
                    method: interval.method.clone(),
                    exploration: fsl_replay::BoundsExploration::Complete,
                    entries,
                    reductions: Vec::new(),
                }
            }
            None => {
                let Some(value) = selected_value else {
                    return broken();
                };
                let value = match fsl_replay::ExactRational::new(
                    value,
                    exec.bounds(),
                    exec.storage(),
                ) {
                    Ok(value) => value,
                    Err(stop) => match exec.fail(stop) {
                        Fail::Stopped(record) => return stopped(&record),
                        Fail::Kernel(_) => return broken(),
                    },
                };
                fsl_replay::ProofBasis::ExactValue {
                    value,
                    entries,
                    reductions: Vec::new(),
                }
            }
        };
        return ordinary::proof(basis, &system, exec);
    }
    // A set `tamper` (test support) builds the certificate of the claim's own
    // graph even where the bound fails, so a test can alter it and show the
    // checker rejecting it; unset, a failed bound is refuted as always.
    if !holds && tamper.is_none() {
        // FR-202: `Bounds` never becomes a bounded refutation, so the exact
        // budget is what stopped the run.
        if interval.is_some() {
            return rational_bits_limit(&limits, subject, exec);
        }
        // A mean, and an event over a product with a zero-delay cycle (whose
        // path set has no finite price), refute by their subsystem document.
        let cycle = if mean {
            false
        } else if window {
            match has_cycle(&product, exec) {
                Ok(cycle) => cycle,
                Err(error) => return document_failure_at_claim(error, subject, claim, exec),
            }
        } else {
            false
        };
        if mean || cycle {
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
            return refute_window_subsystem(
                RefuteWindowSubsystem {
                    system: &system,
                    checker: checker.as_ref(),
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
                        unit: timed.source().unit_node().clone(),
                        scale: certificate_scale,
                        form: TimedProbabilityForm::TimeWindowMeasure,
                        chain: None,
                    },
                    limits: &limits,
                    cancel,
                    subject,
                    tamper: tamper_witness,
                    accounting,
                },
                exec,
            );
        }
        return replay_timed_refutation(
            &system,
            checker.as_ref(),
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
            exec,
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
    let candidates = match &claim.scheduler() {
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
    let Some(checker) = checker else {
        return broken();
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
            let values = match copy_exact_probability_values(exec, &certificate.values) {
                Ok(values) => values,
                Err(error) => return (Err(error), optimization),
            };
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
                    unit: timed.source().unit_node().clone(),
                    scale: certificate_scale,
                    form: match &claim.form() {
                        ProbForm::Probability {
                            event:
                                Event::Compare {
                                    measure: filament_checked::model::probabilistic::BoundedMeasure::Elapsed { .. },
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
                values,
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
                checker.check_document_as(
                    probabilistic.claims(),
                    &identity,
                    &bytes,
                    side.map_or(fsl_replay::CertificateRole::Claim, |side| {
                        interval_role(side, bound)
                    }),
                    limits,
                    cancel,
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
            exec,
            first,
            |interval, accounting| {
                let mut extremum = None;
                let mut documents = Vec::with_capacity(2);
                for (side, ends) in [
                    (fsl_replay::SubsystemBoundKind::Lower, &interval.lower),
                    (fsl_replay::SubsystemBoundKind::Upper, &interval.upper),
                ] {
                    let ends = match ends
                        .iter()
                        .map(|end| end.rational(exec).map(ExtRational::Finite))
                        .collect::<Result<Vec<_>, _>>()
                    {
                        Ok(ends) => ends,
                        Err(error) => {
                            return Ok(bounded_solve_failure(error, &limits, subject, exec))
                        }
                    };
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
                        exec,
                    ) {
                        Ok(certificate) => certificate,
                        Err(error) => {
                            return Ok(document_failure_at_claim(error, subject, claim, exec))
                        }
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
                    exec,
                )
            },
            accounting,
            None,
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
        exec,
    ) {
        Ok(certificate) => certificate,
        Err(error) => return document_failure_at_claim(error, subject, claim, exec),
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
            exec,
        ),
        &system,
        exec,
    )
}

/// Solve the inner timed window for one original activation state and binding.
#[implements("FR-204-AC-57")]
#[implements("FR-204-AC-59")]
#[implements("FR-203-AC-42")]
#[implements("FR-197-AC-3", "FR-197-AC-4")]
#[allow(
    clippy::too_many_arguments,
    reason = "each parameter is a distinct input of this one call; a bundling struct would only rename them"
)]
#[implements("FR-621-AC-37")]
fn solve_on_each_window<'item>(
    system: &ModelSystem<'_>,
    timed: TimedSystem<'_, '_>,
    claim: fsl_replay::ClaimRef<'_>,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    exec: &'item ItemExec<'item>,
    start: fsl_eval::simulation::model::TimedState,
    binding: (fsl_eval::model_subject::ModelInstance, ObjectReference),
    accounting: &mut accounting::Capture,
) -> Result<SolvedOnEachWindow, ProbabilityDocumentError> {
    let build_failure = |refusal: ProductRefusal| match refusal {
        ProductRefusal::Document(error) => *error,
        _ => ProbabilityDocumentError::Unsupported,
    };
    let unit = timed.source().unit_node().clone();
    let scale =
        crate::exact_probabilistic::timed_certificate_scale(system, &timed, claim, false, exec)
            .map_err(build_failure)?;
    let built = crate::exact_probabilistic::build_digital_from_timed_roots(
        system,
        timed,
        claim,
        crate::exact_probabilistic::ExactProbabilityControls {
            limits: accounting::timed_model(accounting, limits),
            item: exec,
        },
        Some(false),
        crate::exact_probabilistic::TimedRoots {
            states: vec![start],
            binding,
        },
        candidate::NativeProbabilityOperations,
    )
    .map_err(build_failure)?;
    accounting::built(accounting, &built);
    let ProbBuild::Built(product) = built else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    let Some((_, _, initial)) = single_initial(&product.initial) else {
        return Err(ProbabilityDocumentError::Malformed);
    };
    let initial = *initial;
    let bound = match &claim.form() {
        ProbForm::Probability { bound, .. } | ProbForm::MeanOfFraction { bound, .. } => bound,
        _ => return Err(ProbabilityDocumentError::Unsupported),
    };
    let mean = crate::exact_probabilistic::is_window_mean(claim);
    let solved = if mean {
        let mut terminal = std::iter::repeat_with(|| None)
            .take(product.states.len())
            .collect::<Vec<Option<crate::exact_probabilistic::Q>>>();
        for (state, verdict) in &product.decided {
            let value = match verdict {
                crate::exact_probabilistic::MonitorVerdict::Reject => {
                    exec.zero().map_err(|failure| match failure {
                        Fail::Stopped(record) => ProbabilityDocumentError::Stopped(record),
                        Fail::Kernel(stop) => ProbabilityDocumentError::Kernel(stop),
                    })?
                }
                crate::exact_probabilistic::MonitorVerdict::Accept => {
                    match &product.states[state.index()].accumulator {
                        Some(crate::exact_probabilistic::Accumulator::WeightedFraction {
                            true_sum,
                            total_sum,
                        }) => exec
                            .div(true_sum, total_sum)
                            .map_err(|failure| match failure {
                                Fail::Stopped(record) => ProbabilityDocumentError::Stopped(record),
                                Fail::Kernel(stop) => ProbabilityDocumentError::Kernel(stop),
                            })?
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
            exec,
        )
    } else {
        crate::exact_probabilistic::decide_bounded_event(
            &product,
            bound,
            accounting::bounded_solver(accounting, limits),
            exec,
        )
    }
    .inspect_err(|error| accounting::bounded_stop(accounting, limits, error))
    .map_err(|_| ProbabilityDocumentError::Unsupported)?;
    let (values, post_upper) = match solved {
        FhResult::Exact { values, .. } => (values, None),
        FhResult::Bounds {
            lower,
            upper,
            precision_bits,
            ..
        } => {
            let upper = upper
                .into_iter()
                .nth(initial.index())
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let values = lower
                .iter()
                .map(|end| end.rational(exec))
                .collect::<Result<Vec<_>, _>>()
                .map_err(|error| match error {
                    FhError::Stopped(stop) => ProbabilityDocumentError::Stopped(stop.0),
                    _ => ProbabilityDocumentError::Unsupported,
                })?;
            (values, Some((upper, precision_bits)))
        }
        crate::exact_probabilistic::FhResult::PrecisionBudget { .. } => {
            return Err(ProbabilityDocumentError::Unsupported);
        }
    };
    let post_value = values
        .get(initial.index())
        .ok_or(ProbabilityDocumentError::Malformed)
        .and_then(|value| {
            arithmetic::owned_copy(exec, value).map_err(|fail| match fail {
                crate::exact_probabilistic::Fail::Stopped(record) => {
                    ProbabilityDocumentError::Stopped(record)
                }
                crate::exact_probabilistic::Fail::Kernel(_) => ProbabilityDocumentError::Malformed,
            })
        })?;
    Ok(SolvedOnEachWindow {
        product,
        initial,
        values,
        post_value,
        unit,
        scale,
        post_upper,
    })
}

struct SolvedOnEachWindow {
    product: ProbProduct,
    initial: crate::exact_probabilistic::ProbStateId,
    values: Vec<crate::exact_probabilistic::Q>,
    post_value: Rational,
    unit: filament_exact::NodeKey,
    scale: u64,
    /// The second endpoint and its computation precision for an inexact
    /// initial payoff. The existing document still uses the lower rows.
    post_upper: Option<(crate::exact_probabilistic::Dyadic, u32)>,
}

#[implements("FR-203-AC-42", "FR-204-AC-57", "FR-204-AC-59", "FR-621-AC-37")]
fn on_each_window_document(
    solved: SolvedOnEachWindow,
    claim: fsl_replay::ClaimRef<'_>,
    item: &fsl_package_base::ObligationIdentity,
    document_limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    exec: &ItemExec<'_>,
    accounting: &mut accounting::Capture,
) -> Result<(Vec<u8>, ProbabilityProductKey), ProbabilityDocumentError> {
    let SolvedOnEachWindow {
        product,
        initial,
        values,
        unit,
        scale,
        ..
    } = solved;
    let window_initial = product.states[initial.index()]
        .certificate_state
        .clone()
        .ok_or(ProbabilityDocumentError::Malformed)?;
    let bound = match &claim.form() {
        ProbForm::Probability { bound, .. } | ProbForm::MeanOfFraction { bound, .. } => bound,
        _ => return Err(ProbabilityDocumentError::Unsupported),
    };
    let mut targets = if crate::exact_probabilistic::is_window_mean(claim) {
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
        .filter_map(|(state, value)| state.certificate_state.clone().map(|key| (key, value)))
        .map(|(key, value)| {
            arithmetic::owned_copy(exec, value)
                .map(|value| ExactProbabilityValue { state: key, value })
                .map_err(|fail| match fail {
                    crate::exact_probabilistic::Fail::Stopped(record) => {
                        ProbabilityDocumentError::Stopped(record)
                    }
                    crate::exact_probabilistic::Fail::Kernel(_) => {
                        ProbabilityDocumentError::Malformed
                    }
                })
        })
        .collect::<Result<Vec<_>, _>>()?;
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
    ))
}

/// Whether `product` has a cycle of positive-probability edges.
fn has_cycle(product: &ProbProduct, exec: &ItemExec<'_>) -> Result<bool, ProbabilityDocumentError> {
    let mut ids = Vec::new();
    for id in product.ids() {
        exec.poll().map_err(ProbabilityDocumentError::Stopped)?;
        ids.push(id);
    }
    let count = ids.len();
    let mut colour = vec![0_u8; count];
    for root in 0..count {
        exec.poll().map_err(ProbabilityDocumentError::Stopped)?;
        if colour[root] != 0 {
            continue;
        }
        let mut stack = vec![(root, false)];
        while let Some((state, done)) = stack.pop() {
            exec.poll().map_err(ProbabilityDocumentError::Stopped)?;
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
                exec.poll().map_err(ProbabilityDocumentError::Stopped)?;
                if edge.probability.is_zero() {
                    continue;
                }
                match colour[edge.to.index()] {
                    1 => return Ok(true),
                    0 => stack.push((edge.to.index(), false)),
                    _ => {}
                }
            }
        }
    }
    Ok(false)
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
    exec: &ItemExec<'_>,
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
    let chain =
        crate::exact_probabilistic::induced_chain(product, policy, exec).map_err(|error| {
            match error {
                crate::exact_probabilistic::WitnessError::Stopped(stop) => {
                    ProbabilityDocumentError::Stopped(stop.0)
                }
                _ => ProbabilityDocumentError::Malformed,
            }
        })?;
    let mut decided = BTreeSet::new();
    for (state, _) in &product.decided {
        exec.poll().map_err(ProbabilityDocumentError::Stopped)?;
        decided.insert(state.index());
    }
    let mut ids = Vec::new();
    for id in chain.ids() {
        exec.poll().map_err(ProbabilityDocumentError::Stopped)?;
        ids.push(id);
    }
    let mut seen = BTreeSet::new();
    let mut pending = vec![start.index()];
    let mut rows = Vec::new();
    while let Some(index) = pending.pop() {
        exec.poll().map_err(ProbabilityDocumentError::Stopped)?;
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
                exec,
                &key_of,
            )?),
        ));
        for edge in edges {
            exec.poll().map_err(ProbabilityDocumentError::Stopped)?;
            if !edge.probability.is_zero() {
                pending.push(edge.to.index());
            }
        }
    }
    candidate::sort(&mut rows, |row| &row.0, exec)?;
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
    checker: Option<&'a ProbabilityCheckSubject<'model>>,
    claim: fsl_replay::ClaimRef<'a>,
    identity: &'a fsl_package_base::ObligationIdentity,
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
fn refute_window_subsystem(
    request: RefuteWindowSubsystem<'_, '_>,
    exec: &ItemExec<'_>,
) -> EngineReport {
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
        accounting,
    } = request;
    let document_limits = ProbabilityDocumentLimits::for_exact(limits);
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
        exec,
    ) {
        Ok(certificate) => certificate,
        Err(error) => return document_failure_at_claim(error, subject, claim, exec),
    };
    let initial_model = match model_initial_state(system, product, start, exec) {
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
    let candidates = match claim.scheduler() {
        ProbScheduler::Every => {
            let extremum = match bound {
                Bound::AtLeast(_) => ProbabilityObjective::Minimum,
                Bound::AtMost(_) => ProbabilityObjective::Maximum,
            };
            vec![extremum]
        }
        ProbScheduler::Workload(_)
            if product.kind == crate::exact_probabilistic::ProductKind::Dtmc =>
        {
            vec![ProbabilityObjective::Workload, residual]
        }
        ProbScheduler::Workload(_) => vec![residual, ProbabilityObjective::Workload],
    };
    let mut replayed = Err(ProbabilityWitnessError::Refused);
    let mut witness = None;
    for optimization in candidates {
        let scheduler = if matches!(claim.scheduler(), ProbScheduler::Every) {
            match window_witness_rows(system, product, policy, start, exec) {
                Ok(rows) => rows,
                Err(error) => return document_failure_at_claim(error, subject, claim, exec),
            }
        } else {
            Vec::new()
        };
        let document = ProbabilityCertificateDocument {
            cyclic_dtmc: false,
            identity: identity.clone(),
            targets: targets.clone(),
            event: None,
            failures: Vec::new(),
            reward: None,
            optimization,
            timed: Some(TimedProbabilityObjective {
                route: objective.route,
                unit: objective.unit.clone(),
                scale: objective.scale,
                form: objective.form,
                chain: None,
            }),
            values: match copy_exact_probability_values(exec, &certificate.values) {
                Ok(values) => values,
                Err(error) => return document_failure_at_claim(error, subject, claim, exec),
            },
            ranking: Vec::new(),
            policy: None,
        };
        let subsystem = match write_probability_certificate(
            &document,
            accounting::document(accounting, document_limits),
            cancel,
        )
        .and_then(|bytes| {
            fsl_replay::subsystem_from_bytes(
                &bytes,
                accounting::document(accounting, document_limits),
                cancel,
            )
        }) {
            Ok(subsystem) => subsystem,
            Err(error) => return document_failure_at_claim(error, subject, claim, exec),
        };
        let mut candidate = ProbabilisticCounterexample {
            item: identity.clone(),
            binding: binding.cloned(),
            instance: None,
            initial: initial_model.clone(),
            initial_key: initial_key.clone(),
            scheduler,
            paths: Vec::new(),
            subsystem: Some(Box::new(subsystem)),
        };
        if let Some(tamper) = tamper {
            tamper(&mut candidate);
        }
        let Some(checker) = checker else {
            return unchecked_probability_output(candidate, claim, system, &[], exec);
        };
        replayed = checker.replay_witness(
            identity,
            &candidate,
            accounting::replay(accounting, limits),
            cancel,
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
        exec,
    )
}

#[implements("FR-201-AC-81", "FR-201-AC-82")]
fn mean_time_ranking(
    product: &ProbProduct,
    targets: &[bool],
    included: &[bool],
    policy: &[Option<usize>],
    exec: &ItemExec<'_>,
) -> Option<Vec<(ProbabilityProductKey, u64)>> {
    if targets.len() != product.states.len()
        || included.len() != product.states.len()
        || policy.len() != product.states.len()
    {
        return None;
    }
    let mut ranks = vec![None; product.states.len()];
    let zero = arithmetic::from_integer(exec, &0_i64.into()).ok()?;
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
                if arithmetic::compare(exec, &edge.probability, &zero).ok()?
                    == std::cmp::Ordering::Greater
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

#[implements("FR-203-AC-29", "FR-203-AC-30", "FR-203-AC-31", "FR-203-AC-32")]
#[implements("FR-204-AC-2")]
#[implements("FR-204-AC-24", "FR-204-AC-25")]
#[implements("FR-203-AC-18", "FR-203-AC-19", "FR-203-AC-21", "FR-203-AC-22")]
#[implements("FR-940-AC-39")]
#[implements("FR-1042-AC-11")]
#[implements("FR-201-AC-81", "FR-201-AC-82", "FR-202-AC-3")]
#[implements("FR-922-AC-15")]
#[implements("FR-621-AC-37")]
#[implements("FR-203-AC-2")]
#[implements("FR-203-AC-8", "FR-203-AC-24", "FR-203-AC-42")]
fn run_timed_mean<'a>(
    request: ProductRequest<'a>,
    cancel: &'a Cancel,
    exec: &'a ItemExec<'a>,
    decided: Option<bool>,
    tamper: Option<&'a dyn Fn(&mut ExactProbabilityCertificate)>,
    tamper_chain: Option<&'a dyn Fn(&mut fsl_replay::TimedChain)>,
    tamper_witness: Option<&'a dyn Fn(&mut ProbabilisticCounterexample)>,
    accounting: &mut accounting::Capture,
) -> EngineReport {
    let claim = request.claim;
    let ProbForm::MeanTime { bound, .. } = &claim.form() else {
        return not_yet(NOT_YET);
    };
    let fair = !claim.fairness().is_empty();
    if !matches!(
        claim.scheduler(),
        ProbScheduler::Every | ProbScheduler::Workload(_)
    ) || (fair && !matches!(claim.scheduler(), ProbScheduler::Every))
    {
        return not_yet(NOT_YET);
    }
    let simulation = request.subject.simulation.clone();
    let Some(source_probabilistic) = simulation.input.source_probabilistic else {
        return broken();
    };
    let claims = source_probabilistic.claims();
    let limits = request.limits;
    let policy_budget = Budget::from_settings(&limits, cancel);
    let subject = SubjectLimits {
        expansion: simulation.limits.expansion,
        meter: exec.bounds().limits(),
    };
    let document_limits = ProbabilityDocumentLimits::for_exact(&limits);
    let system = match ModelSystem::new(simulation.clone(), &mut exec.ctx_mut()) {
        Ok(system) => system,
        Err(failure) => return build_refusal(ProductRefusal::admission(failure), subject, exec),
    };
    let timed = match fsl_eval::simulation::model::TimedSystem::for_subject(
        &system,
        claim.subject(),
        &exec.ctx(),
    ) {
        Ok(timed) => timed,
        Err(refusal) => return EngineReport::Refused(subject_refusal(&refusal)),
    };
    let (region, scale) = match timed_mean_configuration(
        decided, &system, &timed, claim, &limits, exec, accounting, subject,
    ) {
        Ok(configuration) => configuration,
        Err(report) => return report,
    };
    let route = if region {
        TimedProbabilityRoute::Region
    } else {
        TimedProbabilityRoute::Digital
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
        exec,
        region,
        cancel,
        candidate::NativeProbabilityOperations,
    ) {
        Ok(built) => built,
        Err(refusal) => {
            return build_refusal(refusal, subject, exec);
        }
    };
    accounting::built(accounting, &built);
    let (product, lower_product) = match built {
        ProbBuild::Built(product) => (product, None),
        ProbBuild::Partial {
            product,
            lower_product,
            ..
        } => (product, Some(lower_product)),
        ProbBuild::ActivationFrontier { .. } => return not_yet(NOT_YET),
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
                exec,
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
    let solved = match crate::exact_probabilistic::decide_expected_reward(
        solve_product,
        &target,
        crate::exact_probabilistic::ELAPSED_REWARD,
        objective,
        accounting::solver(accounting, &limits),
        exec,
    ) {
        Ok(solved) => solved,
        Err(UnboundedError::MaxPolicyIterations) => {
            return settled(
                ExactProbBuildIssue::Limit {
                    limit: ModelCheckLimit::ExactProbMaxPolicyIterations,
                    value: limits.max_policy_iterations,
                },
                subject,
                exec,
            );
        }
        Err(UnboundedError::MaxRationalBits) => {
            return settled(
                ExactProbBuildIssue::Limit {
                    limit: ModelCheckLimit::ExactProbMaxRationalBits,
                    value: limits.max_rational_bits,
                },
                subject,
                exec,
            );
        }
        Err(UnboundedError::MaxWorkingBytes) => {
            return working_bytes_limit(&limits, subject, exec);
        }
        Err(UnboundedError::Stopped(record)) => return stopped(&record.0),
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
    let workload = matches!(claim.scheduler(), ProbScheduler::Workload(_));
    if workload && !(infinite && matches!(bound, Bound::AtLeast(_))) {
        return not_yet(NOT_YET);
    }
    let mut holds = true;
    for start in &starts {
        let Some(value) = solved.values.get(start.index()) else {
            return broken();
        };
        let holds_at_start = match (value, bound) {
            (ExtRational::PlusInfinity, Bound::AtLeast(_)) => true,
            (ExtRational::Finite(value), Bound::AtLeast(threshold)) => {
                match arithmetic::compare(exec, value, threshold) {
                    Ok(ordering) => ordering != std::cmp::Ordering::Less,
                    Err(Fail::Stopped(record)) => return stopped(&record),
                    Err(Fail::Kernel(_)) => return broken(),
                }
            }
            (ExtRational::Finite(value), Bound::AtMost(threshold)) => {
                match arithmetic::compare(exec, value, threshold) {
                    Ok(ordering) => ordering != std::cmp::Ordering::Greater,
                    Err(Fail::Stopped(record)) => return stopped(&record),
                    Err(Fail::Kernel(_)) => return broken(),
                }
            }
            _ => false,
        };
        holds &= holds_at_start;
    }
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
            exec,
        );
    }
    let ordinary_holding = !exec.evidence_mode().is_checked() && !fair && !region && holds;
    let ordinary_complete = ordinary_holding
        && lower_product.is_none()
        && single_initial(&product.initial).is_some()
        && !fsl_semantics::check::claim_reads_clock(claim.claim())
        && solved.values.len() == product.states.len()
        && if workload {
            // The declared delays and workload weights resolve the race.
            crate::exact_probabilistic::every_delay_given(&system, claim)
        } else {
            crate::exact_probabilistic::every_delay_free(&system, claim)
        };
    if ordinary_complete && infinite && matches!(bound, Bound::AtLeast(_)) {
        // The exact minimum is infinite only when no scheduler reaches
        // the target almost surely. The complete product includes the
        // permitted quiescent continuations.
        return ordinary::proof(fsl_replay::ProofBasis::Exhaustive, &system, exec);
    }
    let finite_holding = ordinary_holding
        && !workload
        && starts.iter().all(|start| {
            matches!(
                solved.values.get(start.index()),
                Some(ExtRational::Finite(_))
            )
        });
    let native_holding = if !finite_holding {
        false
    } else if lower_product.is_some() {
        matches!(bound, Bound::AtLeast(_))
    } else {
        // A first hit at the admitted initial ends the priced computation
        // before any delay, race or quiescent continuation.
        let initial_hit = single_initial(&product.initial).is_some_and(|(_, _, start)| {
            target[start.index()]
                && matches!(
                    solved.values.get(start.index()),
                    Some(ExtRational::Finite(value)) if value.is_zero()
                )
        });
        let native_initial_hit = initial_hit
            && solved.values.len() == product.states.len()
            && solved
                .values
                .iter()
                .all(|value| matches!(value, ExtRational::Finite(_)))
            && !timed.carries_clocks()
            && !fsl_semantics::check::claim_reads_clock(claim.claim())
            && crate::exact_probabilistic::every_delay_given(&system, claim);
        // The finite absorbing digital profile prices every admitted action
        // until the target. An idle-tail action needs the separate TS-5
        // continuation contract.
        native_initial_hit
            || (ordinary_complete
                && solved
                    .values
                    .iter()
                    .all(|value| matches!(value, ExtRational::Finite(_)))
                && !product.edges.iter().any(|edge| {
                    matches!(
                        edge.choice,
                        crate::exact_probabilistic::ProductAction::EnterIdleDelay
                            | crate::exact_probabilistic::ProductAction::EnterIdleTail
                            | crate::exact_probabilistic::ProductAction::IdleDelay
                            | crate::exact_probabilistic::ProductAction::IdleObserve
                    ) && !target[edge.from.index()]
                }))
    };
    if native_holding {
        let binding = match claim_binding(&system, claim, exec) {
            Ok(binding) => binding,
            Err(error) => {
                return document_failure_at_claim(
                    reward_admission::claim_subject_error(error),
                    subject,
                    claim,
                    exec,
                )
            }
        };
        let Some(values) = solved.values.get(..product.states.len()) else {
            return broken();
        };
        let basis = match ordinary::product_value_basis(
            &product,
            values,
            binding.as_ref(),
            bound,
            extremum,
            exec,
        ) {
            Ok(basis) => basis,
            Err(report) => return *report,
        };
        if lower_product.is_none() {
            return ordinary::proof(basis, &system, exec);
        }
        // Continuing an omitted edge with zero future time can only lower
        // the hitting time. The completion retained that edge's own cost.
        let method = fsl_replay::BoundsMethod::IntervalIteration {
            precision_bits: limits.max_precision_bits,
            sweeps: 0,
        };
        return match ordinary::partial_lower_basis(basis, method, None, exec) {
            Ok(basis) => ordinary::proof(basis, &system, exec),
            Err(report) => *report,
        };
    }
    let partial_inconclusive =
        lower_product.is_some() && (!holds || !matches!(bound, Bound::AtLeast(_)));
    if partial_inconclusive
        && !exec.evidence_mode().is_checked()
        && !fair
        && !workload
        && !region
    {
        if let Err(stop) = exec.poll() {
            return stopped(&stop);
        }
        return max_states_limit(&limits, subject, exec);
    }
    let checker = match check_subject(&simulation, exec) {
        Some(Ok(checker)) => checker,
        Some(Err(failure)) => {
            return build_refusal(ProductRefusal::admission(failure), subject, exec)
        }
        None => return broken(),
    };
    if lower_product.is_some() {
        if partial_inconclusive || fair || workload {
            return max_states_limit(&limits, subject, exec);
        }
        let checked = (|| {
            let identity = crate::engine_kernel::claim_identity::claim_identity(claim)?;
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
                exec,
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
                        unit: timed.source().unit_node().clone(),
                        scale,
                        form: TimedProbabilityForm::ExpectedElapsed,
                        chain: None,
                    }),
                    values: copy_exact_probability_values(exec, &certificate.values)?,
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
                None,
            )?;
            let checked = checker.check_document_as(
                claims,
                &identity,
                &bytes,
                fsl_replay::CertificateRole::Claim,
                accounting::document(accounting, document_limits),
                cancel,
            )?;
            Ok::<_, ProbabilityDocumentError>((certificate, checked))
        })();
        let (certificate, check) = match checked {
            Ok(result) => result,
            Err(error) => return document_failure_at_claim(error, subject, claim, exec),
        };
        let binding = match claim_binding(&system, claim, exec) {
            Ok(binding) => binding,
            Err(error) => {
                return document_failure_at_claim(
                    reward_admission::claim_subject_error(error),
                    subject,
                    claim,
                    exec,
                )
            }
        };
        let ExactProbabilityCertificateCheck::Accepted(_) = &check else {
            return proof_output(
                checked_report_at_claim(
                    Ok(check),
                    certificate,
                    binding,
                    extremum,
                    subject,
                    claim,
                    exec,
                ),
                &system,
                exec,
            );
        };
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
                certificate,
            })),
            &system,
            exec,
        );
    }
    // FR-922-AC-6: where the grid does not state the dense value (a region
    // route: it proves 39/10 for `<= 3.9` where a dense run reaches 98/25) or
    // the bound already fails, a finite chain the checker solves itself
    // refutes the bound, or the value route decides. A bound the grid holds
    // on a closed route is never searched.
    let unreachable_minimum = infinite && matches!(bound, Bound::AtLeast(_));
    let identity = crate::engine_kernel::claim_identity::claim_identity(claim);
    let binding = claim_binding(&system, claim, exec);
    if !workload
        && !fair
        && !unreachable_minimum
        && crate::exact_probabilistic::every_delay_free(&system, claim)
        && (region || !holds)
    {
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
                cancel,
                subject,
                required: !holds,
                tamper: tamper_chain,
            };
            if fsl_semantics::check::claim_reads_clock(claim.claim()) {
                if let Some(report) =
                    mean_witness::refute(&product, &target, &refutation, tamper_witness, exec)
                {
                    return report;
                }
                return not_yet(NOT_YET);
            }
            if let Some(report) = chain_search::refute(&refutation, exec) {
                return report;
            }
        }
    }
    if !holds {
        return not_yet(NOT_YET);
    }
    let identity = match identity {
        Ok(identity) => identity,
        Err(error) => return graph_failure_at_claim(error, &limits, subject, Some(claim), exec),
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
            exec,
        ) {
            Ok(certificate) => certificate,
            Err(error) => {
                return document_failure_at_claim(error, subject, claim, exec);
            }
        }
    };
    let included = match mean_time_reachable_before_target(&product, &target) {
        Some(included) => included,
        None => return broken(),
    };
    let included_keys = mean_time_included_keys(&product, &included);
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
        match mean_time_ranking(&product, &target, &included, &solved.policy, exec) {
            Some(ranking) => ranking,
            None => return not_yet(NOT_YET),
        }
    };
    let optimization = match objective {
        _ if workload => ProbabilityObjective::Workload,
        UnboundedObjective::Min => ProbabilityObjective::Minimum,
        UnboundedObjective::Max => ProbabilityObjective::Maximum,
    };
    let values = match copy_exact_probability_values(exec, &certificate.values) {
        Ok(values) => values,
        Err(error) => return document_failure_at_claim(error, subject, claim, exec),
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
            unit: timed.source().unit_node().clone(),
            scale,
            form: TimedProbabilityForm::ExpectedElapsed,
            chain: None,
        }),
        values,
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
                exec,
            )?
        } else {
            write_probability_certificate(
                &document,
                accounting::document(accounting, document_limits),
                cancel,
            )?
        };
        checker.check_document_as(
            claims,
            &identity,
            &bytes,
            fsl_replay::CertificateRole::Claim,
            accounting::document(accounting, document_limits),
            cancel,
        )
    })();
    let binding = match binding {
        Ok(binding) => binding,
        Err(error) => {
            return document_failure_at_claim(
                reward_admission::claim_subject_error(error),
                subject,
                claim,
                exec,
            )
        }
    };
    proof_output(
        checked_report_at_claim(
            checked,
            certificate,
            binding,
            extremum.filter(|_| !workload),
            subject,
            claim,
            exec,
        ),
        &system,
        exec,
    )
}

#[implements("FR-201-AC-81")]
fn mean_time_included_keys(
    product: &ProbProduct,
    included: &[bool],
) -> std::collections::BTreeSet<fsl_replay::ProbabilityProductKey> {
    product
        .states
        .iter()
        .zip(included)
        .filter(|(_, included)| **included)
        .filter_map(|(state, _)| state.certificate_state.clone())
        .collect()
}

#[allow(clippy::too_many_arguments)]
#[expect(
    clippy::result_large_err,
    reason = "FR-169-AC-8 and FR-331-AC-87 require the original state-graph instance to return without allocation on denial; the shared graph refusal remains inline."
)]
fn timed_mean_configuration(
    decided: Option<bool>,
    system: &fsl_eval::simulation::model::ModelSystem<'_>,
    timed: &fsl_eval::simulation::model::TimedSystem<'_, '_>,
    claim: fsl_replay::ClaimRef<'_>,
    limits: &fsl_replay::ExactProbLimits,
    exec: &ItemExec<'_>,
    accounting: &mut accounting::Capture,
    subject: SubjectLimits<'_>,
) -> Result<(bool, u64), EngineReport> {
    let region =
        region_of(decided, system, timed, claim, limits, exec, accounting).map_err(|stop| {
            match stop_issue(stop) {
                Ok(issue) => settled(issue, subject, exec),
                Err(record) => stopped(&record),
            }
        })?;
    let scale =
        crate::exact_probabilistic::timed_certificate_scale(system, timed, claim, region, exec)
            .map_err(|refusal| build_refusal(refusal, subject, exec))?;
    Ok((region, scale))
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
fn region_not_built<'i>(
    request: &ProductRequest<'_>,
    cancel: &Cancel,
    exec: &'i ItemExec<'i>,
    _accounting: &mut accounting::Capture,
) -> Result<Option<bool>, Box<EngineReport>> {
    // Long-run fractions own their source-specific routing. In particular,
    // the reset-position delay-ratio owner must inspect its original-source
    // premises before either computing a value or requiring the general MDP.
    if matches!(request.claim.form(), ProbForm::LongRunFraction { .. })
        || matches!(
            request.claim.form(),
            ProbForm::Quantile {
                measure: filament_checked::model::probabilistic::BoundedMeasure::Elapsed { .. },
                ..
            }
        )
    {
        return Ok(None);
    }
    let selected = request.claim.subject();
    let input = &request.subject.simulation.input;
    if input
        .timed_model_in(&selected.alias, &selected.package.identity)
        .is_none_or(|timed| !input.time_sources.iter().any(|source| timed.is_timed_by(source)))
    {
        return Ok(None);
    }
    let simulation = request.subject.simulation.clone();
    let subject = SubjectLimits {
        expansion: simulation.limits.expansion,
        meter: exec.bounds().limits(),
    };
    let Ok(system) = ModelSystem::new(simulation, &mut exec.ctx_mut()) else {
        return Ok(None);
    };
    let Ok(timed) = TimedSystem::for_subject(&system, request.claim.subject(), &exec.ctx()) else {
        return Ok(None);
    };
    let issue = match timed_route(&system, &timed, request.claim, &request.limits, exec) {
        None => return Ok(None),
        Some(TimedRoute::Product { region: true })
            if (matches!(
                &request.claim.form(),
                ProbForm::Reach {
                    target: ReachTarget::Eventually(_),
                    ..
                }
            ) || matches!(
                &request.claim.form(),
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
            fair_gate::admit(&system, &timed, request, cancel, exec, subject)?;
            match fairness_free_route(&system, &timed, request.claim, &request.limits, exec) {
                None => return Ok(None),
                Some(TimedRoute::Product { region }) => return Ok(Some(region)),
                Some(TimedRoute::RegionNotBuilt(cause)) => {
                    ExactProbBuildIssue::RegionNotBuilt(cause)
                }
                Some(TimedRoute::Stopped(stop)) => match stop_issue(stop) {
                    Ok(issue) => issue,
                    Err(record) => return Err(Box::new(stopped(&record))),
                },
            }
        }
        Some(TimedRoute::Product { region }) => return Ok(Some(region)),
        Some(TimedRoute::RegionNotBuilt(cause)) => ExactProbBuildIssue::RegionNotBuilt(cause),
        Some(TimedRoute::Stopped(stop)) => match stop_issue(stop) {
            Ok(issue) => issue,
            Err(record) => return Err(Box::new(stopped(&record))),
        },
    };
    Err(Box::new(settled(issue, subject, exec)))
}

/// The route of a timed claim: the one `region_not_built` already read, or the
/// strict reading where the table does not apply.
fn region_of(
    decided: Option<bool>,
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: fsl_replay::ClaimRef<'_>,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    exec: &ItemExec<'_>,
    _accounting: &mut accounting::Capture,
) -> Result<bool, ProductStop> {
    match decided {
        Some(region) => Ok(region),
        None => region_product(system, timed, claim, limits, exec),
    }
}

/// The issue a stopped time-lock search settles.
fn stop_issue(
    stop: ProductStop,
) -> Result<ExactProbBuildIssue, Box<fsl_foundation::stop_record::StopRecord>> {
    match stop {
        ProductStop::NativeConstruction(stop) => Ok(ExactProbBuildIssue::Expansion(*stop)),
        ProductStop::Limit { limit, value } => Ok(ExactProbBuildIssue::Limit { limit, value }),
        ProductStop::Record(record) => Err(record),
        ProductStop::Cancelled(cause) => Ok(ExactProbBuildIssue::Cancelled(cause)),
    }
}

#[implements("FR-621-AC-37")]
pub(super) fn run_package_exact(
    index: RequestIndex,
    request: ProductRequest<'_>,
    cancel: &Cancel,
    value: ValueLimits,
) -> EngineReport {
    run_accounted(index, request, cancel, value, None, None, None, None)
}

pub(super) fn run_package_exact_with_evidence(
    index: RequestIndex,
    request: ProductRequest<'_>,
    cancel: &Cancel,
    value: ValueLimits,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
) -> EngineReport {
    run_accounted_with_evidence(
        index,
        request,
        cancel,
        value,
        None,
        None,
        None,
        None,
        evidence_mode,
    )
}

/// The item root of an exact item: it owns the route's execution context and
/// every stage borrows it.
#[implements("FR-621-AC-37")]
#[implements("FR-203-AC-42")]
fn run_accounted(
    index: RequestIndex,
    request: ProductRequest<'_>,
    cancel: &Cancel,
    value: ValueLimits,
    tamper: Option<&dyn Fn(&mut ExactProbabilityCertificate)>,
    tamper_witness: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
    tamper_chain: Option<&dyn Fn(&mut fsl_replay::TimedChain)>,
    phases: Option<super::AnalyzePhaseObserver<'_>>,
) -> EngineReport {
    run_accounted_with_evidence(
        index,
        request,
        cancel,
        value,
        tamper,
        tamper_witness,
        tamper_chain,
        phases,
        fsl_foundation::evidence::EvidenceMode::Checked,
    )
}

fn run_accounted_with_evidence(
    index: RequestIndex,
    request: ProductRequest<'_>,
    cancel: &Cancel,
    value: ValueLimits,
    tamper: Option<&dyn Fn(&mut ExactProbabilityCertificate)>,
    tamper_witness: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
    tamper_chain: Option<&dyn Fn(&mut fsl_replay::TimedChain)>,
    phases: Option<super::AnalyzePhaseObserver<'_>>,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
) -> EngineReport {
    let mut accounting = fsl_replay::outcome::accounting::AccountingRecord::new(
        index,
        fsl_replay::outcome::accounting::AccountingSettlement::Result,
    );
    let bounds = fsl_replay_spine::route::route_bounds(value, cancel);
    let ctx = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let exec = ItemExec::with_evidence_mode(ctx, request.limits.max_state_edge_visits, evidence_mode);
    let observe_primary = |mut event: super::AnalyzePhaseObservation| {
        if matches!(
            event.phase,
            super::AnalyzePhase::ExactEvidence | super::AnalyzePhase::IndependentChecking
        ) {
            event.phase = super::AnalyzePhase::ExactValidation;
        }
        if let Some(observer) = phases {
            observer(event);
        }
    };
    let observed_phases = if evidence_mode.is_checked() {
        phases
    } else {
        phases.map(|_| &observe_primary as super::AnalyzePhaseObserver<'_>)
    };
    let report = run_with_evidence(
        request,
        cancel,
        &exec,
        tamper,
        tamper_witness,
        tamper_chain,
        &mut accounting,
        observed_phases,
        evidence_mode,
    );
    let report = settle_proof_report(
        report,
        index,
        BackendId::new(en5::BACKEND_ID),
        exec.route(),
        evidence_mode,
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
fn instancing_stop(request: &ProductRequest<'_>, exec: &ItemExec<'_>) -> Option<EngineReport> {
    let system = ModelSystem::new(request.subject.simulation.clone(), &mut exec.ctx_mut()).ok()?;
    let parameters =
        crate::engine_kernel::on_each_instancing::claim_parameters(&system, request.claim.claim());
    let failure =
        parameter_instances(&[&system], &parameters, exec.bounds(), exec.storage()).err()?;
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
#[implements("FR-203-AC-42")]
fn run_with_evidence<'item>(
    request: ProductRequest<'item>,
    cancel: &'item Cancel,
    exec: &'item ItemExec<'item>,
    tamper: Option<&'item dyn Fn(&mut ExactProbabilityCertificate)>,
    tamper_witness: Option<&'item dyn Fn(&mut ProbabilisticCounterexample)>,
    tamper_chain: Option<&'item dyn Fn(&mut fsl_replay::TimedChain)>,
    accounting: &mut accounting::Capture,
    phases: Option<super::AnalyzePhaseObserver<'item>>,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
) -> EngineReport {
    // FSpec FR-420 "Windows on an idle tail": the exact routes do not read a
    // claim predicate at a timed state's clocks, so none is read as discrete.
    // FR-125 instancing precedes every form check (FR-203 "Initial states
    // and instances"), these two included.
    if fsl_semantics::check::claim_reads_clock(request.claim.claim())
        && !matches!(
            &request.claim.form(),
            ProbForm::MeanTime { .. }
                | ProbForm::LongRunFraction {
                    weight: Some(filament_checked::model::probabilistic::Weighting::Delay),
                    ..
                }
        )
    {
        return instancing_stop(&request, exec).unwrap_or_else(|| not_yet(NOT_YET));
    }
    // The one reading of the route, and so of the time-lock search, per claim.
    let region = match region_not_built(&request, cancel, exec, accounting) {
        Ok(region) => region,
        Err(report) => return instancing_stop(&request, exec).unwrap_or(*report),
    };
    // Every `on each` form is settled by its instances first (FR-875), so an
    // empty instance set is `no-instance` whatever the form.
    if request.claim.activation().is_each() {
        // A timed Steps claim is first tried on the path-witness route (its
        // refutations replay as Paths, QSL-3838); when that route does not
        // settle it (a holding claim), the per-instance window documents of
        // QSL-3680 do. Every other `on each` form is settled by those
        // documents alone.
        let steps = matches!(
            &request.claim.form(),
            ProbForm::Probability {
                event: Event::Compare {
                    measure: filament_checked::model::probabilistic::BoundedMeasure::Steps {
                        timed_within: Some(_),
                        ..
                    },
                    ..
                },
                ..
            }
        );
        if steps {
            if let Some(report) = instancing_stop(&request, exec) {
                return report;
            }
            let subject = SubjectLimits {
                expansion: request.subject.simulation.limits.expansion,
                meter: exec.bounds().limits(),
            };
            let retry = ProductRequest {
                subject: fsl_eval::model_subject::ModelSubject {
                    simulation: request.subject.simulation.clone(),
                    proof_bounds: match request
                        .subject
                        .proof_bounds
                        .iter()
                        .map(|bound| bound.checked_copy(exec.bounds(), exec.storage()))
                        .collect::<Result<Vec<_>, _>>()
                    {
                        Ok(bounds) => bounds,
                        Err(stop) => {
                            return document_failure(
                                candidate::stop_error(&exec.ctx(), stop),
                                subject,
                                exec,
                            )
                        }
                    },
                },
                claim: request.claim,
                limits: request.limits,
            };
            let report = run_timed(
                request,
                cancel,
                exec,
                region,
                tamper,
                tamper_witness,
                accounting,
                evidence_mode,
            );
            let unsettled = matches!(
                &report,
                EngineReport::Refused(Refusal::Unsupported(code)) if *code == NOT_YET
            );
            if !unsettled || retry.claim.over().is_some() {
                return report;
            }
            return instances::run(retry, cancel, exec, tamper_witness, accounting);
        }
        return instances::run(request, cancel, exec, tamper_witness, accounting);
    }
    // FR-125 instancing precedes every form check and `Plan::of`, so a claim
    // with no instance settles by its cause whatever its form.
    if let Some(report) = instancing_stop(&request, exec) {
        return report;
    }
    if matches!(
        &request.claim.form(),
        ProbForm::Quantile {
            measure: filament_checked::model::probabilistic::BoundedMeasure::Elapsed { .. },
            ..
        }
    ) {
        return elapsed::run(request, cancel, exec, tamper, tamper_witness, accounting);
    }
    if matches!(
        &request.claim.form(),
        ProbForm::Probability {
            event: Event::Compare {
                measure: filament_checked::model::probabilistic::BoundedMeasure::Elapsed { .. },
                ..
            },
            ..
        }
    ) {
        return run_timed(
            request,
            cancel,
            exec,
            region,
            tamper,
            tamper_witness,
            accounting,
            evidence_mode,
        );
    }
    if crate::exact_probabilistic::is_window_quantile(request.claim) {
        return measure::run(request, cancel, exec, tamper, tamper_witness, accounting);
    }
    // FR-204 "Time-window measures": decided over the digital timed product
    // with the window clock, certified as `time-window-measure`.
    if crate::exact_probabilistic::is_window_claim(request.claim) {
        return run_timed(
            request,
            cancel,
            exec,
            region,
            tamper,
            tamper_witness,
            accounting,
            evidence_mode,
        );
    }
    if fsl_semantics::check::claim_bounded_measure(request.claim.claim()) {
        return measure::run(request, cancel, exec, tamper, tamper_witness, accounting);
    }
    if matches!(&request.claim.form(), ProbForm::MeanTime { .. }) {
        return run_timed_mean(
            request,
            cancel,
            exec,
            region,
            tamper,
            tamper_chain,
            tamper_witness,
            accounting,
        );
    }
    if matches!(
        &request.claim.form(),
        ProbForm::Probability {
            event: Event::Formula {
                formula,
                timed_horizon,
                ..
            },
            ..
        } if timed_horizon.is_some() || is_nested_timed_profile(formula)
    ) {
        return run_timed(
            request,
            cancel,
            exec,
            region,
            tamper,
            tamper_witness,
            accounting,
            evidence_mode,
        );
    }
    if matches!(request.claim.form(), ProbForm::LongRunFraction { .. }) {
        if matches!(
            &request.claim.form(),
            ProbForm::LongRunFraction {
                weight: Some(filament_checked::model::probabilistic::Weighting::Delay),
                ..
            }
        ) {
            return reset_long_run::run(request, cancel, exec, tamper, tamper_witness, accounting);
        }
        return long_run::run(request, cancel, exec, tamper, tamper_witness, accounting);
    }
    product::run_product(
        request,
        cancel,
        exec,
        tamper,
        tamper_witness,
        accounting,
        phases,
    )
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

/// What every stage of the product route reads. It also retains the one item
/// execution context shared by every product and evidence operation.
struct ProductCx<'a> {
    claim: fsl_replay::ClaimRef<'a>,
    claims: &'a [CheckedProbabilisticClaim],
    limits: crate::exact_probabilistic::ExactProbLimits,
    simulation: ModelSimulationRequest<'a>,
    policy_budget: Budget,
    cancel: &'a Cancel,
    exec: &'a ItemExec<'a>,
    tamper: Option<&'a dyn Fn(&mut ExactProbabilityCertificate)>,
    tamper_witness: Option<&'a dyn Fn(&mut ProbabilisticCounterexample)>,
    phases: Option<super::AnalyzePhaseObserver<'a>>,
}

impl ProductCx<'_> {
    fn subject(&self) -> SubjectLimits<'_> {
        SubjectLimits {
            expansion: self.simulation.limits.expansion,
            meter: self.exec.bounds().limits(),
        }
    }
}

/// How the claim's form reads on this route: which solve and which settlement
/// it takes, and the limits its documents are written under.
struct Shape<'a> {
    bound: &'a Bound,
    bounded_formula: Option<&'a filament_checked::model::probabilistic::CheckedTemporalFormula>,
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
        let claim = cx.claim.claim();
        let limits = cx.limits;
        let (bound, event_formula) = match &claim.form() {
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
            _ => return stop(not_yet(NOT_YET)),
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
            &claim.form(),
            ProbForm::Reach {
                target: ReachTarget::Until(..) | ReachTarget::Always(_),
                ..
            }
        );
        let expected_reward = matches!(&claim.form(), ProbForm::ExpectedReward { .. });
        if (state_predicate || expected_reward)
            && fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
                != Some(filament_checked::model::temporal::TemporalProfile::InfiniteTrace)
        {
            return stop(not_yet(NOT_YET));
        }
        let bounded_fair = !claim.fairness().is_empty()
            && bounded_formula.is_some()
            && matches!(claim.scheduler(), ProbScheduler::Every);
        // FR-200: an unbounded eventual claim under every scheduler with a fairness set.
        let fair_eventual = !claim.fairness().is_empty()
            && matches!(claim.scheduler(), ProbScheduler::Every)
            && matches!(
                claim.form(),
                ProbForm::Reach {
                    target: ReachTarget::Eventually(_),
                    ..
                }
            );
        let fair_eventual = fair_eventual
            || (!claim.fairness().is_empty()
                && matches!(claim.scheduler(), ProbScheduler::Every)
                && unbounded_eventual_formula);
        if !claim.fairness().is_empty() && !bounded_fair && !fair_eventual {
            return stop(not_yet(NOT_YET));
        }
        let interval_limits = ProbabilityDocumentLimits::for_interval(&limits);
        let document_limits = if fair_eventual {
            interval_limits
        } else {
            ProbabilityDocumentLimits::for_exact(&limits)
        };
        let (objective, extremum) = match (&claim.scheduler(), bound) {
            (ProbScheduler::Every, Bound::AtLeast(_)) => {
                (UnboundedObjective::Min, Some(Extremum::Min))
            }
            (ProbScheduler::Every, Bound::AtMost(_)) => {
                (UnboundedObjective::Max, Some(Extremum::Max))
            }
            (ProbScheduler::Workload(_), _) => (UnboundedObjective::Min, None),
        };

        let eventual = matches!(
            claim.form(),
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
    claim: fsl_replay::ClaimRef<'_>,
) -> Step<filament_checked::model::temporal::TemporalProfile> {
    match fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity()) {
        Some(profile) => Ok(profile),
        None => stop(broken()),
    }
}

/// Admit the subject of an expected-reward or state-predicate claim, and
/// refuse a bounded formula the qualified monitor does not observe.
#[implements("FR-201-AC-62", "FR-203-AC-23")]
fn admit_subjects<'a>(
    cx: &ProductCx<'a>,
    shape: &Shape<'_>,
    exec: &ItemExec<'_>,
) -> Step<Admitted<'a>> {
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
        if let Err(error) = crate::engine_kernel::claim_identity::claim_identity(claim) {
            return stop(graph_failure_at_claim(
                error,
                &limits,
                subject,
                Some(claim),
                exec,
            ));
        }
        let admitted = ModelSystem::new(simulation.clone(), &mut exec.ctx_mut());
        if let Some(cause) = cancel.tripped() {
            return stop(settled(
                ExactProbBuildIssue::Cancelled(cause),
                subject,
                exec,
            ));
        }
        let system = match admitted {
            Ok(system) => system,
            Err(error) => {
                return stop(build_refusal(
                    ProductRefusal::admission(error),
                    subject,
                    exec,
                ))
            }
        };
        if let Err(error) = reward_admission::admit_expected_reward_subject(
            &system,
            claim,
            document_limits,
            cancel,
            exec,
        ) {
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
                error => return stop(document_failure_at_claim(error, subject, claim, exec)),
            }
        }
        Some(system)
    } else {
        None
    };
    let state_subject_system = if state_predicate {
        let system = match ModelSystem::new(simulation.clone(), &mut exec.ctx_mut()) {
            Ok(system) => system,
            Err(error) => {
                return stop(build_refusal(
                    ProductRefusal::admission(error),
                    subject,
                    exec,
                ))
            }
        };
        if let Some(cause) = cancel.tripped() {
            return stop(settled(
                ExactProbBuildIssue::Cancelled(cause),
                subject,
                exec,
            ));
        }
        if let Err(expansion) = system.try_initial(&mut exec.ctx_mut()) {
            return stop(settled(
                ExactProbBuildIssue::Expansion(expansion),
                subject,
                exec,
            ));
        }
        let bindings = match claim_subject::claim_bindings(&system, claim, exec) {
            Ok(bindings) => bindings,
            Err(error) => {
                return stop(document_failure_at_claim(
                    reward_admission::claim_subject_error(error),
                    subject,
                    claim,
                    exec,
                ))
            }
        };
        if bindings.len() > 1 {
            return stop(not_yet(NOT_YET));
        }
        Some(system)
    } else {
        None
    };
    if let Some(formula) = shape.bounded_formula {
        let profile = temporal_profile_of(claim)?;
        if !fsl_eval::automaton::QualifiedBoundedMonitor::supports_observations(
            formula.formula(),
            profile,
        ) {
            return stop(not_yet(NOT_YET));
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
///
/// The product the build settled on, its lower completion when the build
/// stopped partway, and the property monitor it kept.
struct Built {
    product: ProbProduct,
    lower_product: Option<ProbProduct>,
    unique_draw_successors: bool,
    monitor: Option<PropertyMonitor>,
}

/// Take the build's product or settle its early outcome. Origin-bounded always
/// retains its early witness path. Other ordinary bounded lower proofs use the
/// rejecting completion.
#[implements("FR-203-AC-8", "FR-1042-AC-11", "FSpec-FR-411-AC-8")]
fn resolve_build(
    cx: &ProductCx<'_>,
    shape: &Shape<'_>,
    admitted_stopped: Option<ProbabilityDocumentError>,
    built: (ProbBuild, Option<PropertyMonitor>),
    exec: &ItemExec<'_>,
    accounting: &mut accounting::Capture,
) -> Step<Built> {
    let claim = cx.claim;
    let limits = cx.limits;
    let cancel = cx.cancel;
    let simulation = &cx.simulation;
    let subject = cx.subject();
    let bounded_formula = shape.bounded_formula;
    let tamper_witness = cx.tamper_witness;
    let reward_subject_stopped = admitted_stopped;
    accounting::built(accounting, &built.0);
    if let Some(error) = reward_subject_stopped {
        if !matches!(built.0, ProbBuild::Partial { .. }) {
            return stop(document_failure_at_claim(error, subject, claim, exec));
        }
    }
    let (product, lower_product, unique_draw_successors, monitor) = match built {
        (ProbBuild::Built(product), monitor) => (product, None, false, monitor),
        (ProbBuild::ActivationFrontier { .. }, _) => return stop(not_yet(NOT_YET)),
        (
            ProbBuild::Partial {
                product,
                lower_product,
                unique_draw_successors,
            },
            monitor,
        ) => {
            if bounded_formula.is_some()
                || matches!(
                    claim.form(),
                    ProbForm::Reach {
                        target: ReachTarget::Always(_),
                        ..
                    }
                )
            {
                if is_origin_bounded_always_formula(claim) {
                    let report = try_early_bounded_always_refutation(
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
                            exec,
                        },
                        accounting,
                    );
                    return stop(report.unwrap_or_else(|| max_states_limit(&limits, subject, exec)));
                }
                let ordinary_bounded_lower = bounded_formula.is_some()
                    && !shape.bounded_fair
                    && matches!(shape.bound, Bound::AtLeast(_))
                    && !exec.evidence_mode().is_checked();
                if !ordinary_bounded_lower {
                    return stop(max_states_limit(&limits, subject, exec));
                }
            }
            (product, Some(lower_product), unique_draw_successors, monitor)
        }
        (ProbBuild::Undefined(path), monitor) => {
            return stop(undefined::run(
                cx.simulation.clone(),
                cx.claim,
                path,
                monitor,
                &cx.limits,
                cx.cancel,
                cx.subject(),
                cx.tamper_witness,
                cx.exec,
                accounting,
            ));
        }
    };
    Ok(Built {
        product,
        lower_product,
        unique_draw_successors,
        monitor,
    })
}

/// What the solve and the verdict read of the built product: the root states
/// (the first is the one the verdict starts from) and the target labelling.
struct Prepared {
    product: ProbProduct,
    lower_product: Option<ProbProduct>,
    unique_draw_successors: bool,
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
        unique_draw_successors,
        monitor,
    } = built;
    let solve_product = lower_product.as_ref().unwrap_or(&product);
    if let Some(error) = undefined {
        return stop(document_failure_at_claim(error, subject, claim, cx.exec));
    }
    if let Some(formula) = bounded_formula {
        let profile = temporal_profile_of(claim)?;
        if !fsl_eval::automaton::QualifiedBoundedMonitor::supports(formula.formula(), profile) {
            return stop(not_yet(NOT_YET));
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
        return stop(not_yet(NOT_YET));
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
            unique_draw_successors,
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
#[implements("FR-203-AC-23", "FR-203-AC-24", "FSpec-FR-411-AC-8")]
fn solve(
    cx: &ProductCx<'_>,
    shape: &Shape<'_>,
    prep: &Prepared,
    exec: &ItemExec<'_>,
    accounting: &mut accounting::Capture,
    sparse_work: Option<&dyn Fn(std::time::Duration)>,
) -> Step<Solution> {
    #[cfg(feature = "test-support")]
    fsl_engine_probabilistic::exact_probabilistic::observe_solve();
    let mut solution = if shape.fair_eventual {
        solve_fair(cx, shape, prep, exec, accounting)?
    } else if shape.bounded_formula.is_some() {
        solve_bounded(cx, shape, prep, accounting, sparse_work)?
    } else {
        solve_unbounded(cx, shape, prep, exec, accounting)?
    };
    let states = prep.product.states.len();
    solution.values.truncate(states);
    solution.policy.truncate(states);
    if let Some(interval) = &mut solution.interval {
        let solved_states = prep.solve_product().states.len();
        if interval.lower.len() != solved_states || interval.upper.len() != solved_states {
            return stop(broken());
        }
        interval.lower.truncate(states);
        interval.upper.truncate(states);
    }
    Ok(solution)
}

/// The fair-minimum solve of an unbounded eventual claim (FR-200, FR-1041).
#[implements("FR-1041-AC-1", "FR-1041-AC-3", "FR-1041-AC-8", "FR-1041-AC-9")]
fn solve_fair(
    cx: &ProductCx<'_>,
    shape: &Shape<'_>,
    prep: &Prepared,
    exec: &ItemExec<'_>,
    accounting: &mut accounting::Capture,
) -> Step<Solution> {
    let limits = cx.limits;
    let cancel = cx.cancel;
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
    let fair = match crate::exact_probabilistic::decide_fair_reachability(
        solve_product,
        None,
        target,
        objective,
        accounting::solver(accounting, &solve_limits),
        exec,
    ) {
        Ok(fair) => fair,
        Err(crate::exact_probabilistic::FairProductError::Product(error)) => {
            return stop(unbounded_failure(error, &limits, subject, exec));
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
            let Ok(down) =
                crate::exact_probabilistic::round_probability(value, precision, false, exec)
            else {
                return stop(broken());
            };
            let Ok(up) =
                crate::exact_probabilistic::round_probability(value, precision, true, exec)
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
#[implements("FR-197-AC-4", "FR-203-AC-23", "FR-203-AC-42")]
fn solve_bounded(
    cx: &ProductCx<'_>,
    shape: &Shape<'_>,
    prep: &Prepared,
    accounting: &mut accounting::Capture,
    sparse_work: Option<&dyn Fn(std::time::Duration)>,
) -> Step<Solution> {
    let limits = cx.limits;
    let cancel = cx.cancel;
    let subject = cx.subject();
    let bound = shape.bound;
    let bounded_fair = shape.bounded_fair;
    let mut interval: Option<Interval> = None;
    let outcome = if bounded_fair {
        crate::exact_probabilistic::decide_fair_bounded_event(
            &prep.product,
            bound,
            accounting::bounded_solver(accounting, &limits),
            cx.exec,
        )
        .map(|result| result.outcome)
    } else {
        crate::exact_probabilistic::decide_bounded_event_observing_sparse_work(
            prep.solve_product(),
            bound,
            accounting::bounded_solver(accounting, &limits),
            cx.exec,
            sparse_work,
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
            let values = match lower
                .iter()
                .map(|end| end.rational(cx.exec).map(ExtRational::Finite))
                .collect::<Result<Vec<_>, _>>()
            {
                Ok(values) => values,
                Err(error) => return stop(bounded_solve_failure(error, &limits, subject, cx.exec)),
            };
            interval = Some(Interval {
                lower,
                upper,
                precision_bits,
                method: fsl_replay::BoundsMethod::BackwardInduction { precision_bits },
            });
            (values, policy)
        }
        Ok(FhResult::Bounds { .. }) => return stop(rational_bits_limit(&limits, subject, cx.exec)),
        Ok(FhResult::PrecisionBudget { lower, upper }) => {
            return stop(finite_horizon_budget(
                bound,
                &prep.starts,
                &lower,
                &upper,
                &limits,
                subject,
                cx.exec,
            ));
        }
        Err(error) => return stop(bounded_solve_failure(error, &limits, subject, cx.exec)),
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
    exec: &ItemExec<'_>,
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
    let result = match &claim.form() {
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
                target,
                &until,
                objective,
                accounting::solver(accounting, &limits),
                exec,
            )
        }
        ProbForm::Reach {
            target: ReachTarget::Always(_),
            ..
        } => decide_always(
            solve_product,
            target,
            objective,
            accounting::solver(accounting, &limits),
            exec,
        ),
        ProbForm::ExpectedReward { reward, .. } => decide_expected_reward(
            solve_product,
            target,
            reward.as_str(),
            objective,
            accounting::solver(accounting, &limits),
            exec,
        ),
        _ => decide_reachability(
            solve_product,
            target,
            objective,
            accounting::solver(accounting, &limits),
            exec,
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
        // The item's integer ceiling is that same budget, so exact arithmetic
        // past it stops inside the solve before any value is compared.
        Err(UnboundedError::Stopped(record))
            if shape.bounded_formula.is_none()
                && record.0.setting == Some("exact_prob.max_rational_bits") =>
        {
            solve_cyclic_interval(cx, shape, prep, &mut interval, accounting)?
        }
        Err(error) => return stop(unbounded_failure(error, &limits, subject, cx.exec)),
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
#[implements("FR-198-AC-8", "FR-198-AC-10", "FR-203-AC-23", "FR-203-AC-24")]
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
            cx.exec,
            &shape_limits,
            cancel,
            subject,
        ) {
            Ok(true) => {}
            Ok(false) => return stop(rational_bits_limit(&limits, subject, cx.exec)),
            Err(report) => return stop(*report),
        }
    }
    let threshold = match bound {
        Bound::AtLeast(threshold) | Bound::AtMost(threshold) => threshold,
    };
    let interval_result = match &claim.form() {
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
                target,
                &until,
                objective,
                threshold,
                accounting::interval_solver(accounting, &limits),
                cx.exec,
            )
        }
        ProbForm::Reach {
            target: ReachTarget::Always(_),
            ..
        } => {
            let complement_target = target.iter().map(|value| !value).collect::<Vec<_>>();
            let one = match cx.exec.one() {
                Ok(one) => one,
                Err(Fail::Stopped(record)) => return stop(stopped(&record)),
                Err(Fail::Kernel(_)) => return stop(broken()),
            };
            let complement_threshold = match arithmetic::sub(cx.exec, &one, threshold) {
                Ok(value) => value,
                Err(Fail::Stopped(record)) => return stop(stopped(&record)),
                Err(Fail::Kernel(_)) => return stop(broken()),
            };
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
                cx.exec,
            ) {
                Ok(crate::exact_probabilistic::UnboundedOutcome::Bounds {
                    lower,
                    upper,
                    precision_bits,
                    sweeps,
                    policy,
                }) => {
                    let complement = |values: &[crate::exact_probabilistic::Dyadic]| {
                        values
                            .iter()
                            .map(|value| complement_dyadic(value, cx.exec))
                            .collect::<Result<Vec<_>, _>>()
                    };
                    let (lower, upper) = match (complement(&upper), complement(&lower)) {
                        (Ok(lower), Ok(upper)) => (lower, upper),
                        (Err(Fail::Stopped(record)), _) | (_, Err(Fail::Stopped(record))) => {
                            return stop(stopped(&record))
                        }
                        _ => return stop(broken()),
                    };
                    Ok(crate::exact_probabilistic::UnboundedOutcome::Bounds {
                        lower,
                        upper,
                        precision_bits,
                        sweeps,
                        policy,
                    })
                }
                Ok(crate::exact_probabilistic::UnboundedOutcome::Exact(mut solved)) => {
                    for value in &mut solved.values {
                        let ExtRational::Finite(finite) = value else {
                            return stop(unbounded_failure(
                                UnboundedError::InvalidState,
                                &limits,
                                subject,
                                cx.exec,
                            ));
                        };
                        let one = match cx.exec.one() {
                            Ok(one) => one,
                            Err(Fail::Stopped(record)) => return stop(stopped(&record)),
                            Err(Fail::Kernel(_)) => return stop(broken()),
                        };
                        let complement = match arithmetic::sub(cx.exec, &one, finite) {
                            Ok(value) => value,
                            Err(Fail::Stopped(record)) => return stop(stopped(&record)),
                            Err(Fail::Kernel(_)) => return stop(broken()),
                        };
                        *finite = match arithmetic::copy(cx.exec, &complement) {
                            Ok(value) => value,
                            Err(Fail::Stopped(record)) => return stop(stopped(&record)),
                            Err(Fail::Kernel(_)) => return stop(broken()),
                        };
                    }
                    Ok(crate::exact_probabilistic::UnboundedOutcome::Exact(solved))
                }
                Ok(crate::exact_probabilistic::UnboundedOutcome::PrecisionBudget {
                    lower,
                    upper,
                }) => {
                    let complement = |values: &[crate::exact_probabilistic::Dyadic]| {
                        values
                            .iter()
                            .map(|value| complement_dyadic(value, cx.exec))
                            .collect::<Result<Vec<_>, _>>()
                    };
                    let (lower, upper) = match (complement(&upper), complement(&lower)) {
                        (Ok(lower), Ok(upper)) => (lower, upper),
                        (Err(Fail::Stopped(record)), _) | (_, Err(Fail::Stopped(record))) => {
                            return stop(stopped(&record))
                        }
                        _ => return stop(broken()),
                    };
                    Ok(
                        crate::exact_probabilistic::UnboundedOutcome::PrecisionBudget {
                            lower,
                            upper,
                        },
                    )
                }
                result
                @ (Ok(crate::exact_probabilistic::UnboundedOutcome::Stopped(_)) | Err(_)) => result,
            }
        }
        ProbForm::ExpectedReward { reward, .. } => {
            match crate::exact_probabilistic::decide_expected_reward_threshold(
                solve_product,
                target,
                reward.as_str(),
                objective,
                threshold,
                accounting::interval_solver(accounting, &limits),
                cx.exec,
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
            target,
            objective,
            threshold,
            accounting::interval_solver(accounting, &limits),
            cx.exec,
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
            let values = match lower
                .iter()
                .map(|end| end.rational(cx.exec).map(ExtRational::Finite))
                .collect::<Result<Vec<_>, _>>()
            {
                Ok(values) => values,
                Err(error) => return stop(bounded_solve_failure(error, &limits, subject, cx.exec)),
            };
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
            let (lower, upper) = match claim_ends(bound, &prep.starts, &lower, &upper, cx.exec) {
                Ok(Some(ends)) => ends,
                Ok(None) => return stop(broken()),
                Err(ClaimEndsFailure::Interval(error)) => {
                    return stop(bounded_solve_failure(error, &limits, subject, cx.exec))
                }
                Err(ClaimEndsFailure::Arithmetic(Fail::Stopped(record))) => {
                    return stop(stopped(&record))
                }
                Err(ClaimEndsFailure::Arithmetic(Fail::Kernel(_))) => return stop(broken()),
            };
            return stop(precision_budget(lower, upper, subject, cx.exec));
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
                        cx.exec,
                    ));
                }
            };
            return stop(settled(
                ExactProbBuildIssue::Limit { limit, value },
                subject,
                cx.exec,
            ));
        }
        Err(error) => return stop(unbounded_failure(error, &limits, subject, cx.exec)),
    };
    Ok(solved)
}

/// A finite-horizon budget stop, reported as the claim's interval over every
/// initial product state.
#[implements("FR-197-AC-4", "FR-203-AC-23")]
fn finite_horizon_budget(
    bound: &Bound,
    starts: &[crate::exact_probabilistic::ProbStateId],
    lower: &[crate::exact_probabilistic::Dyadic],
    upper: &[crate::exact_probabilistic::Dyadic],
    limits: &crate::exact_probabilistic::ExactProbLimits,
    subject: SubjectLimits<'_>,
    exec: &ItemExec<'_>,
) -> EngineReport {
    match claim_ends(bound, starts, lower, upper, exec) {
        Ok(Some((lower, upper))) => precision_budget(lower, upper, subject, exec),
        Ok(None) => broken(),
        Err(ClaimEndsFailure::Interval(error)) => {
            bounded_solve_failure(error, limits, subject, exec)
        }
        Err(ClaimEndsFailure::Arithmetic(Fail::Stopped(record))) => stopped(&record),
        Err(ClaimEndsFailure::Arithmetic(Fail::Kernel(_))) => broken(),
    }
}

enum ClaimEndsFailure {
    Interval(crate::exact_probabilistic::FhError),
    Arithmetic(Fail),
}

/// The claim's interval over every initial product state: the least ends under
/// `>=` and the greatest under `<=`. `None` with no initial state or an end
/// missing.
#[implements("FR-203-AC-23", "FR-203-AC-24")]
fn claim_ends(
    bound: &Bound,
    starts: &[crate::exact_probabilistic::ProbStateId],
    lower: &[crate::exact_probabilistic::Dyadic],
    upper: &[crate::exact_probabilistic::Dyadic],
    exec: &ItemExec<'_>,
) -> Result<Option<(Rational, Rational)>, ClaimEndsFailure> {
    let extremum = |ends: &[crate::exact_probabilistic::Dyadic]| {
        let mut selected: Option<Rational> = None;
        for start in starts {
            let Some(end) = ends.get(start.index()) else {
                return Ok(None);
            };
            let boxed = end.rational(exec).map_err(ClaimEndsFailure::Interval)?;
            let value =
                arithmetic::owned_copy(exec, &boxed).map_err(ClaimEndsFailure::Arithmetic)?;
            let replace = match selected.as_ref() {
                None => true,
                Some(previous) => {
                    let ordering = arithmetic::compare(exec, &value, previous)
                        .map_err(ClaimEndsFailure::Arithmetic)?;
                    match bound {
                        Bound::AtLeast(_) => ordering == std::cmp::Ordering::Less,
                        Bound::AtMost(_) => ordering == std::cmp::Ordering::Greater,
                    }
                }
            };
            if replace {
                selected = Some(value);
            }
        }
        Ok(selected)
    };
    Ok(Some((
        match extremum(lower)? {
            Some(value) => value,
            None => return Ok(None),
        },
        match extremum(upper)? {
            Some(value) => value,
            None => return Ok(None),
        },
    )))
}

fn claim_interval_ends(
    cx: &ProductCx<'_>,
    bound: &Bound,
    starts: &[crate::exact_probabilistic::ProbStateId],
    interval: &Interval,
) -> Step<(Rational, Rational)> {
    match claim_ends(bound, starts, &interval.lower, &interval.upper, cx.exec) {
        Ok(Some(ends)) => Ok(ends),
        Ok(None) | Err(ClaimEndsFailure::Arithmetic(Fail::Kernel(_))) => stop(broken()),
        Err(ClaimEndsFailure::Arithmetic(Fail::Stopped(record))) => stop(stopped(&record)),
        Err(ClaimEndsFailure::Interval(error)) => stop(bounded_solve_failure(
            error,
            &cx.limits,
            cx.subject(),
            cx.exec,
        )),
    }
}

/// The root the verdict is read at and whether the claim's bound holds there.
/// Past the rational budget (FR-1041) the exact fair values decide the verdict
/// and the rounded bounds only certify it.
#[implements("FR-203-AC-23", "FR-203-AC-24")]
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
    let limits = cx.limits;
    let values = &solution.values;
    let interval = &solution.interval;
    let starts = &prep.starts;
    let lower_product = &prep.lower_product;
    let mut start = prep.first_start;
    // A positive-infinite expectation fails a finite `<=` bound (FR-203-AC-15);
    // it is refuted only through a replayed finite lower certificate.
    let mut selected = None;
    for start_state in starts {
        let Some(value) = values.get(start_state.index()) else {
            return stop(broken());
        };
        let replace = match selected {
            None => true,
            Some((_, previous)) => {
                let ordering = match compare_ext_rational(value, previous, cx.exec) {
                    Ok(ordering) => ordering,
                    Err(Fail::Stopped(record)) => return stop(stopped(&record)),
                    Err(Fail::Kernel(_)) => return stop(broken()),
                };
                match bound {
                    Bound::AtLeast(_) => ordering == std::cmp::Ordering::Less,
                    Bound::AtMost(_) => ordering == std::cmp::Ordering::Greater,
                }
            }
        };
        if replace {
            selected = Some((*start_state, value));
        }
    }
    let Some((start_value, aggregate)) = selected else {
        return stop(broken());
    };
    start = start_value;
    let holds = match (aggregate, bound) {
        _ if interval.is_some() => {
            let Some(interval) = interval else {
                return stop(broken());
            };
            let (lower, upper) = claim_interval_ends(cx, bound, starts, interval)?;
            match bound {
                Bound::AtLeast(threshold) => {
                    match arithmetic::compare(cx.exec, &lower, threshold) {
                        Ok(ordering) => ordering != std::cmp::Ordering::Less,
                        Err(Fail::Stopped(record)) => return stop(stopped(&record)),
                        Err(Fail::Kernel(_)) => return stop(broken()),
                    }
                }
                Bound::AtMost(threshold) => match arithmetic::compare(cx.exec, &upper, threshold) {
                    Ok(ordering) => ordering != std::cmp::Ordering::Greater,
                    Err(Fail::Stopped(record)) => return stop(stopped(&record)),
                    Err(Fail::Kernel(_)) => return stop(broken()),
                },
            }
        }
        (ExtRational::Finite(value), Bound::AtLeast(threshold)) => {
            match arithmetic::compare(cx.exec, value, threshold) {
                Ok(ordering) => ordering != std::cmp::Ordering::Less,
                Err(Fail::Stopped(record)) => return stop(stopped(&record)),
                Err(Fail::Kernel(_)) => return stop(broken()),
            }
        }
        (ExtRational::Finite(value), Bound::AtMost(threshold)) => {
            match arithmetic::compare(cx.exec, value, threshold) {
                Ok(ordering) => ordering != std::cmp::Ordering::Greater,
                Err(Fail::Stopped(record)) => return stop(stopped(&record)),
                Err(Fail::Kernel(_)) => return stop(broken()),
            }
        }
        (ExtRational::PlusInfinity, Bound::AtMost(_)) if expected_reward => false,
        (ExtRational::PlusInfinity, _) if expected_reward => {
            return stop(document_failure(
                ProbabilityDocumentError::MixedInfiniteCoverage,
                subject,
                cx.exec,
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
                (Some(ExtRational::Finite(value)), Bound::AtLeast(threshold)) => {
                    match arithmetic::compare(cx.exec, value, threshold) {
                        Ok(ordering) => ordering != std::cmp::Ordering::Less,
                        Err(Fail::Stopped(record)) => return stop(stopped(&record)),
                        Err(Fail::Kernel(_)) => return stop(broken()),
                    }
                }
                (Some(ExtRational::Finite(value)), Bound::AtMost(threshold)) => {
                    match arithmetic::compare(cx.exec, value, threshold) {
                        Ok(ordering) => ordering != std::cmp::Ordering::Greater,
                        Err(Fail::Stopped(record)) => return stop(stopped(&record)),
                        Err(Fail::Kernel(_)) => return stop(broken()),
                    }
                }
                _ => return stop(broken()),
            };
            if exact_holds {
                let (Some(lower), Some(upper)) = (
                    interval.lower.get(start.index()),
                    interval.upper.get(start.index()),
                ) else {
                    return stop(broken());
                };
                let lower = match lower.rational(cx.exec) {
                    Ok(value) => value,
                    Err(error) => {
                        return stop(bounded_solve_failure(error, &limits, subject, cx.exec))
                    }
                };
                let upper = match upper.rational(cx.exec) {
                    Ok(value) => value,
                    Err(error) => {
                        return stop(bounded_solve_failure(error, &limits, subject, cx.exec))
                    }
                };
                let lower = match arithmetic::owned_copy(cx.exec, &lower) {
                    Ok(value) => value,
                    Err(error) => {
                        return stop(document_failure(
                            candidate::arithmetic_error(error),
                            subject,
                            cx.exec,
                        ))
                    }
                };
                let upper = match arithmetic::owned_copy(cx.exec, &upper) {
                    Ok(value) => value,
                    Err(error) => {
                        return stop(document_failure(
                            candidate::arithmetic_error(error),
                            subject,
                            cx.exec,
                        ))
                    }
                };
                return stop(precision_budget(lower, upper, subject, cx.exec));
            }
        }
    }
    Ok((start, holds))
}

/// The qualified bounded monitor of a formula claim, over the monitor its
/// product kept (FR-1042), or the report of why the claim has none.
fn qualified_monitor(
    cx: &ProductCx<'_>,
    formula: &filament_checked::model::probabilistic::CheckedTemporalFormula,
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
                cx.exec,
            ))
        }
    };
    match fsl_eval::automaton::QualifiedBoundedMonitor::from_monitor(
        formula.formula(),
        &context,
        monitor,
        cx.limits.model.max_automaton_states,
    ) {
        Ok(monitor) => Ok(monitor),
        Err(error) => stop(bounded_monitor_failure(error, subject, claim, cx.exec)),
    }
}

/// The qualified monitor of a claim that may have no formula: none for a
/// claim without one, and an engine fault for a formula whose product kept
/// no monitor.
fn optional_monitor(
    cx: &ProductCx<'_>,
    formula: Option<&filament_checked::model::probabilistic::CheckedTemporalFormula>,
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
    item: fsl_package_base::ObligationIdentity,
    system: ModelSystem<'a>,
    checker: Option<ProbabilityCheckSubject<'a>>,
    bindings: Vec<fsl_replay::ClaimBinding>,
    binding: Option<fsl_replay::ClaimBinding>,
}

impl<'a> ClaimSystem<'a> {
    /// Admit the claim's item identity, system, checker and bindings, reusing
    /// the system the form already admitted.
    fn admit(
        cx: &ProductCx<'a>,
        system: Option<ModelSystem<'a>>,
        check: bool,
        exec: &ItemExec<'_>,
    ) -> Step<Self> {
        let claim = cx.claim;
        let limits = cx.limits;
        let cancel = cx.cancel;
        let simulation = &cx.simulation;
        let subject = cx.subject();
        let item = match crate::engine_kernel::claim_identity::claim_identity(claim) {
            Ok(item) => item,
            Err(error) => {
                return stop(graph_failure_at_claim(
                    error,
                    &limits,
                    subject,
                    Some(claim),
                    exec,
                ))
            }
        };
        let admitted = match system {
            Some(system) => Ok(system),
            None => ModelSystem::new(simulation.clone(), &mut *exec.ctx_mut()),
        };
        let checker = check.then(|| check_subject(simulation, exec)).flatten();
        if let Some(cause) = cancel.tripped() {
            return stop(settled(
                ExactProbBuildIssue::Cancelled(cause),
                subject,
                exec,
            ));
        }
        let Ok(system) = admitted else {
            return stop(broken());
        };
        let checker = match (check, checker) {
            (true, Some(Ok(checker))) => Some(checker),
            (false, None) => None,
            _ => return stop(broken()),
        };
        let bindings = match claim_subject::claim_bindings(&system, claim, exec) {
            Ok(bindings) => bindings,
            Err(error) => {
                return stop(document_failure_at_claim(
                    reward_admission::claim_subject_error(error),
                    subject,
                    claim,
                    exec,
                ))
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
#[implements("FR-203-AC-42")]
fn settle_fair_proved<'s, 'exec>(
    at: &'s Settling<'s, 'exec>,
    interval: Option<&Interval>,
    candidate_budget: &mut Option<candidate::CandidateBudget<'_, 'exec>>,
    exec: &'exec ItemExec<'exec>,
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
    let subject = cx.subject();
    let bound = shape.bound;
    let extremum = shape.extremum;
    let fair_eventual = shape.fair_eventual;
    let document_limits = shape.document_limits;
    let product = &prep.product;
    let lower_product = &prep.lower_product;
    let item = &sys.item;
    let system = &sys.system;
    let checker = sys.checker.as_ref()?;
    let bindings = &sys.bindings;
    if fair_eventual && holds && lower_product.is_none() {
        if let Some(interval) = interval {
            let Some(candidate_budget) = candidate_budget.as_mut() else {
                return Some(broken());
            };
            let mut make_document = |ends: &[crate::exact_probabilistic::Dyadic], side| {
                let evidence = super::AnalyzePhase::ExactEvidence.begin(cx.phases);
                let mut values = Vec::with_capacity(ends.len());
                for end in ends {
                    let value = match end.rational(exec) {
                        Ok(value) => value,
                        Err(FhError::Stopped(stop)) => {
                            return Err(ProbabilityDocumentError::Stopped(stop.0));
                        }
                        Err(FhError::RationalBits { bound, actual }) => {
                            return Err(ProbabilityDocumentError::Limit {
                                limit: fsl_replay::ProbabilityDocumentLimit::RationalBits,
                                bound,
                                actual,
                            });
                        }
                        Err(_) => return Err(ProbabilityDocumentError::Malformed),
                    };
                    values.push(ExtRational::Finite(value));
                }
                let certificate =
                    candidate::values(product, bindings, &values, candidate_budget, exec)?;
                let document = proof_document::probability_proof_document(
                    system,
                    claim,
                    item,
                    &certificate,
                    accounting::document(accounting, document_limits),
                    exec,
                )?;
                let bytes = fsl_replay::write_value_bounds_proof_document(
                    &document,
                    side,
                    bound_members::proof_members(&document, side)?,
                    accounting::document(accounting, document_limits),
                    cancel,
                    None,
                )?;
                drop(evidence);
                let checking = super::AnalyzePhase::IndependentChecking.begin(cx.phases);
                let check = checker.check_document_as(
                    claims,
                    item,
                    &bytes,
                    interval_role(side, bound),
                    accounting::document(accounting, document_limits),
                    cancel,
                );
                drop(checking);
                let check = check?;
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
                    system,
                    cancel,
                    exec,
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
        let evidence = super::AnalyzePhase::ExactEvidence.begin(cx.phases);
        let certificate = match candidate::values(product, bindings, values, candidate_budget, exec)
        {
            Ok(certificate) => certificate,
            Err(error) => return Some(document_failure_at_claim(error, subject, claim, exec)),
        };
        let checked = proof_document::probability_proof_document(
            system,
            claim,
            item,
            &certificate,
            accounting::document(accounting, document_limits),
            exec,
        )
        .and_then(|document| {
            write_probability_proof_document(
                &document,
                accounting::document(accounting, document_limits),
                cancel,
            )
        });
        drop(evidence);
        let checked = checked.and_then(|bytes| {
            let checking = super::AnalyzePhase::IndependentChecking.begin(cx.phases);
            let checked = checker.check_document_as(
                claims,
                item,
                &bytes,
                fsl_replay::CertificateRole::Claim,
                accounting::document(accounting, document_limits),
                cancel,
            );
            drop(checking);
            checked
        });
        return Some(proof_output(
            checked_report_at_claim(
                checked,
                certificate,
                sys.binding.clone(),
                extremum,
                subject,
                claim,
                exec,
            ),
            system,
            exec,
        ));
    }
    None
}

/// The proved settlement of a claim over a partial product (FSpec FR-411
/// "Evidence on a partial product"): a lower certificate for the bound of a
/// holding claim, and the state limit for every other.
fn copy_probability_values(
    exec: &ItemExec<'_>,
    values: &[ExactProbabilityValue],
) -> Result<Vec<ExactProbabilityValue>, ProbabilityDocumentError> {
    values
        .iter()
        .map(|row| {
            Ok(ExactProbabilityValue {
                state: row.state.clone(),
                value: arithmetic::owned_copy(exec, &row.value).map_err(|fail| match fail {
                    crate::exact_probabilistic::Fail::Stopped(record) => {
                        ProbabilityDocumentError::Stopped(record)
                    }
                    crate::exact_probabilistic::Fail::Kernel(stop) => {
                        ProbabilityDocumentError::Kernel(stop)
                    }
                })?,
            })
        })
        .collect()
}

#[implements("FR-1042-AC-11", "FSpec-FR-411-AC-8")]
#[implements("FR-203-AC-42")]
fn settle_partial_lower<'exec>(
    at: &Settling<'_, '_>,
    interval: Option<&Interval>,
    exec: &'exec ItemExec<'exec>,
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
    let subject = cx.subject();
    let bound = shape.bound;
    let extremum = shape.extremum;
    let expected_reward = shape.expected_reward;
    let document_limits = shape.document_limits;
    let product = &prep.product;
    let lower_product = &prep.lower_product;
    let item = &sys.item;
    let system = &sys.system;
    let checker = sys.checker.as_ref()?;
    let reference = sys.reference();
    let tamper = cx.tamper;
    if lower_product.is_some() {
        if !holds || !matches!(bound, Bound::AtLeast(_)) {
            return Some(max_states_limit(&limits, subject, exec));
        }
        let binding = sys.binding.clone();
        let io = fsl_replay::ProbabilityDocumentIoLimits {
            bytes: document_limits.bytes,
            storage_bytes: document_limits.storage_bytes,
        };
        let evidence = super::AnalyzePhase::ExactEvidence.begin(cx.phases);
        let bytes = (|| {
            let mut certificate = certificate_of(
                product,
                reference,
                values,
                accounting::io(accounting, io),
                cancel,
                exec,
            )?;
            if let Some(tamper) = tamper {
                tamper(&mut certificate);
            }
            let document = partial_document::partial_lower_proof_document(
                system,
                claim,
                item,
                &certificate,
                accounting::document(accounting, document_limits),
                exec,
            )?;
            certificate.values = copy_exact_probability_values(exec, &document.document().values)?;
            let bytes = fsl_replay::write_value_bounds_proof_document(
                &document,
                fsl_replay::SubsystemBoundKind::Lower,
                bound_members::proof_members(&document, fsl_replay::SubsystemBoundKind::Lower)?,
                accounting::document(accounting, document_limits),
                cancel,
                None,
            )?;
            Ok::<_, ProbabilityDocumentError>((certificate, bytes))
        })();
        drop(evidence);
        let checked = bytes.and_then(|(certificate, bytes)| {
            let checking = super::AnalyzePhase::IndependentChecking.begin(cx.phases);
            let checked = checker.check_document_as(
                claims,
                item,
                &bytes,
                fsl_replay::CertificateRole::Claim,
                accounting::document(accounting, document_limits),
                cancel,
            );
            drop(checking);
            checked.map(|check| (certificate, check))
        });
        let (certificate, check) = match checked {
            Ok(checked) => checked,
            Err(error) => return Some(document_failure_at_claim(error, subject, claim, exec)),
        };
        let ExactProbabilityCertificateCheck::Accepted(_) = &check else {
            return Some(proof_output(
                checked_report_at_claim(
                    Ok(check),
                    certificate,
                    binding,
                    extremum,
                    subject,
                    claim,
                    exec,
                ),
                system,
                exec,
            ));
        };
        let upper = if expected_reward {
            fsl_replay::ExactBound::Infinity
        } else {
            let one = match exec.one() {
                Ok(one) => one,
                Err(Fail::Stopped(record)) => return Some(stopped(&record)),
                Err(Fail::Kernel(_)) => return Some(broken()),
            };
            let one = match arithmetic::owned_copy(exec, &one) {
                Ok(one) => one,
                Err(Fail::Stopped(record)) => return Some(stopped(&record)),
                Err(Fail::Kernel(_)) => return Some(broken()),
            };
            let upper = match exec.kernel(fsl_replay::ExactRational::new(
                one,
                exec.bounds(),
                exec.storage(),
            )) {
                Ok(upper) => upper,
                Err(Fail::Stopped(record)) => return Some(stopped(&record)),
                Err(Fail::Kernel(_)) => return Some(broken()),
            };
            fsl_replay::ExactBound::Finite(upper)
        };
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
                certificate,
            })),
            system,
            exec,
        ));
    }
    None
}

/// The refutation of a claim whose bound does not hold: the fair witness, the
/// subsystem lower certificate, or the replayed path set, by the claim's form
/// and the subject's shape.
fn refute<'item, 'exec>(
    at: &Settling<'_, 'exec>,
    interval: Option<&Interval>,
    monitor: Option<PropertyMonitor>,
    candidate_budget: &mut Option<candidate::CandidateBudget<'item, 'exec>>,
    exec: &'item ItemExec<'exec>,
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
    let checker = sys.checker.as_ref();
    let reference = sys.reference();
    let tamper_witness = cx.tamper_witness;
    let witness_reference = sys.witness_reference(product, start);
    if interval.is_some() && !fair_eventual {
        return rational_bits_limit(&limits, subject, exec);
    }
    if bounded_fair {
        return not_yet(NOT_YET);
    }
    if let Some(fair_policy) = fair_policy {
        let bounded_monitor = match optional_monitor(cx, bounded_formula, monitor, reference) {
            Ok(monitor) => monitor,
            Err(report) => return *report,
        };
        // FR-200, FR-413: replay checks every bottom component of the
        // induced randomized chain, including cyclic subjects.
        return replay_fair_refutation(
            ReplayFairRefutation {
                system,
                checker,
                claim,
                product,
                policy: fair_policy,
                initial: start,
                values,
                target,
                bound,
                binding: reference,
                limits: &limits,
                cancel,
                subject,
                monitor: bounded_monitor.as_ref(),
                tamper: tamper_witness,
                accounting,
                phases: cx.phases,
            },
            exec,
        );
    }
    let mut own_budget =
        candidate::CandidateBudget::new(accounting::candidate(accounting, document_limits), exec);
    let mut subsystem_refutation = || {
        let budget = match candidate_budget.as_mut() {
            Some(budget) => budget,
            None => &mut own_budget,
        };
        subsystem::refute(
            system,
            checker,
            claim,
            product,
            policy,
            start,
            values,
            witness_reference,
            &limits,
            cancel,
            subject,
            budget,
            cx.exec,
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
    if let ProbForm::Reach { .. } = &claim.form() {
        match acyclic_subject(cx.simulation.clone(), cx.exec, &limits, cancel, subject) {
            Ok(true) => {}
            Ok(false) => return subsystem_refutation(),
            Err(report) => return *report,
        }
    }
    let bounded_monitor = match optional_monitor(cx, bounded_formula, monitor, reference) {
        Ok(monitor) => monitor,
        Err(report) => return *report,
    };
    replay_refutation(
        ReplayRefutation {
            system,
            checker,
            claim,
            product,
            policy,
            initial: start,
            target,
            binding: reference,
            monitor: bounded_monitor.as_ref(),
            limits: &limits,
            cancel,
            subject,
            tamper: tamper_witness,
            accounting,
            phases: cx.phases,
        },
        cx.exec,
    )
}

/// The proved settlement of a claim the solve ended in an interval for
/// (FR-1042): the interval's two documents, with precision raised until the
/// checker accepts them when the claim has a monitor.
fn settle_interval_claim<'exec>(
    at: &Settling<'_, 'exec>,
    interval: Interval,
    monitor: Option<PropertyMonitor>,
    exec: &'exec ItemExec<'exec>,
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
    let subject = cx.subject();
    let bound = shape.bound;
    let extremum = shape.extremum;
    let bounded_formula = shape.bounded_formula;
    let product = &prep.product;
    let item = &sys.item;
    let system = &sys.system;
    let Some(checker) = sys.checker.as_ref() else {
        return broken();
    };
    let binding = sys.binding.clone();
    let reference = sys.reference();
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
        request_limits: &limits,
    };
    if subject_of.monitor.is_some() {
        return raise_until_accepted(
            product,
            bound,
            &limits,
            cancel,
            exec,
            interval,
            |interval, accounting| {
                settle_interval(
                    &subject_of,
                    interval,
                    ProbabilityDocumentLimits::for_interval(&limits),
                    cancel,
                    tamper,
                    subject,
                    exec,
                    accounting,
                    cx.phases,
                )
            },
            accounting,
            cx.phases,
        );
    }
    match settle_interval(
        &subject_of,
        &interval,
        ProbabilityDocumentLimits::for_interval(&limits),
        cancel,
        tamper,
        subject,
        exec,
        accounting,
        cx.phases,
    ) {
        Ok(report) => report,
        Err(report) => *report,
    }
}

/// The proved settlement of a claim whose bound holds with exact values:
/// the certificate, its proof document, and the checker's acceptance.
#[implements("FR-203-AC-42")]
fn settle_certificate<'exec>(
    at: &Settling<'_, 'exec>,
    monitor: Option<PropertyMonitor>,
    candidate_budget: &mut Option<candidate::CandidateBudget<'_, 'exec>>,
    exec: &'exec ItemExec<'exec>,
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
    let subject = cx.subject();
    let extremum = shape.extremum;
    let bounded_formula = shape.bounded_formula;
    let expected_reward = shape.expected_reward;
    let state_predicate = shape.state_predicate;
    let document_limits = shape.document_limits;
    let product = &prep.product;
    let item = &sys.item;
    let system = &sys.system;
    let Some(checker) = sys.checker.as_ref() else {
        return broken();
    };
    let bindings = &sys.bindings;
    let binding = sys.binding.clone();
    let reference = sys.reference();
    let tamper = cx.tamper;
    let evidence = super::AnalyzePhase::ExactEvidence.begin(cx.phases);
    let qualified = match (bounded_formula, monitor) {
        (Some(formula), Some(monitor)) => {
            match qualified_monitor(cx, formula, monitor, reference) {
                Ok(monitor) => Some(monitor),
                Err(report) => return *report,
            }
        }
        _ => None,
    };
    let budget = candidate_budget.as_mut();
    let mut collected_positive_infinity_values = Vec::new();
    let certificate = match (bounded_formula, qualified.as_ref(), budget) {
        (Some(_), Some(monitor), budget) => bounded_certificate_of(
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
            budget,
            exec,
        ),
        (None, _, Some(budget)) => match candidate::values_and_infinite(
            product, bindings, values, budget, exec, true,
        ) {
            Ok((certificate, positive_infinity_values)) => {
                collected_positive_infinity_values = positive_infinity_values;
                Ok(certificate)
            }
            Err(error) => Err(error),
        },
        (None, _, None) => certificate_of(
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
            exec,
        ),
        (Some(_), None, _) => return broken(),
    };
    let mut certificate = match certificate {
        Ok(certificate) => certificate,
        Err(error) => return document_failure_at_claim(error, subject, claim, exec),
    };
    if let Some(tamper) = tamper {
        tamper(&mut certificate);
    }
    let positive_infinity_values = if expected_reward {
        if candidate_budget.is_none() {
            return broken();
        }
        collected_positive_infinity_values
    } else {
        Vec::new()
    };
    let bytes = (|| {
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
                exec,
            )?,
            None => {
                let mut cx = proof_document::Cx::new(document_limits, cx.exec);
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
        let document = document.with_positive_infinity_values(positive_infinity_values);
        certificate.values = copy_exact_probability_values(exec, &document.document().values)?;
        let bytes = write_probability_proof_document(
            &document,
            accounting::document(accounting, document_limits),
            cancel,
        )?;
        Ok::<_, ProbabilityDocumentError>(bytes)
    })();
    drop(evidence);
    let checked = bytes.and_then(|bytes| {
        let checking = super::AnalyzePhase::IndependentChecking.begin(cx.phases);
        let checked = checker.check_document_as(
            claims,
            item,
            &bytes,
            fsl_replay::CertificateRole::Claim,
            accounting::document(accounting, document_limits),
            cancel,
        );
        drop(checking);
        checked
    });
    proof_output(
        checked_report_at_claim(
            checked,
            certificate,
            binding,
            extremum,
            subject,
            claim,
            exec,
        ),
        system,
        exec,
    )
}

fn compare_ext_rational(
    left: &crate::exact_probabilistic::ExtRational,
    right: &crate::exact_probabilistic::ExtRational,
    exec: &ItemExec<'_>,
) -> Result<std::cmp::Ordering, crate::exact_probabilistic::Fail> {
    use crate::exact_probabilistic::ExtRational;
    Ok(match (left, right) {
        (ExtRational::Finite(left), ExtRational::Finite(right)) => {
            return arithmetic::compare(exec, left, right);
        }
        (ExtRational::Finite(_), ExtRational::PlusInfinity) => std::cmp::Ordering::Less,
        (ExtRational::PlusInfinity, ExtRational::Finite(_)) => std::cmp::Ordering::Greater,
        (ExtRational::PlusInfinity, ExtRational::PlusInfinity) => std::cmp::Ordering::Equal,
    })
}

/// The model state named by a product root, for source-bound witness replay.
pub(super) fn model_initial_state(
    system: &ModelSystem<'_>,
    product: &ProbProduct,
    start: crate::exact_probabilistic::ProbStateId,
    exec: &ItemExec<'_>,
) -> Result<
    Option<fsl_eval::simulation::model::ModelSimState>,
    fsl_eval::simulation::ExpansionFailure,
> {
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
    let initials = system.try_initial(&mut *exec.ctx_mut())?;
    Ok(initials.get(index).cloned())
}

/// Whether the subject's model graph is acyclic. The reading admits the model
/// and enumerates its graph under the item's execution context (FR-120,
/// FR-203).
fn acyclic_subject(
    simulation: ModelSimulationRequest<'_>,
    exec: &ItemExec<'_>,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    cancel: &Cancel,
    subject: SubjectLimits<'_>,
) -> Result<bool, Box<EngineReport>> {
    let system = admit_in_scope(simulation, exec, cancel)
        .map_err(|refusal| Box::new(build_refusal(refusal, subject, exec)))?;
    subject_shape::acyclic_model_graph(&system, limits, cancel, exec)
        .map_err(|error| Box::new(document_failure(error, subject, exec)))
}

/// Prepare a complete genuine basis while its original runtime and invocation
/// policy are still available. Native accepted-token construction stays shared
/// with final settlement; only the transport's typed reference slots change.
#[implements("FR-940-AC-61", "FR-277-AC-14")]
fn proof_output(
    mut report: EngineReport,
    system: &ModelSystem<'_>,
    item: &ItemExec<'_>,
) -> EngineReport {
    if system.input().reference_budget().is_none() {
        return report;
    }
    let EngineReport::Exact(exact) = &mut report else {
        return report;
    };
    let output_exec = fsl_foundation::exec::Exec::route_root(
        item.bounds(),
        fsl_foundation::exec::StorageOwner::new(
            item.storage().clone(),
            fsl_foundation::Setting::StorageBuilderBytes.name(),
        ),
    );
    let basis = match exact.as_ref() {
        ExactReport::Proved {
            check,
            extremum,
            binding,
            ..
        } => <fsl_replay::ProofBasis as ProofBasisSettlement>::from_exact_probability(
            check,
            *extremum,
            binding.clone(),
            &output_exec,
        ),
        ExactReport::ProvedBounds {
            claim,
            counterpart,
            method,
            extremum,
            binding,
            ..
        } => <fsl_replay::ProofBasis as ProofBasisSettlement>::from_probability_bounds(
            claim,
            counterpart,
            *method,
            *extremum,
            binding.clone(),
            &output_exec,
        ),
        ExactReport::ProvedPartialBounds {
            claim,
            upper,
            method,
            extremum,
            binding,
            ..
        } => {
            let upper = match upper {
                fsl_replay::ExactBound::Infinity => fsl_replay::ExactBound::Infinity,
                fsl_replay::ExactBound::Finite(value) => {
                    let value = match arithmetic::owned_copy(item, value.value()) {
                        Ok(value) => value,
                        Err(Fail::Stopped(record)) => return stopped(&record),
                        Err(Fail::Kernel(_)) => return broken(),
                    };
                    let value = match item.kernel(fsl_replay::ExactRational::new(
                        value,
                        item.bounds(),
                        item.storage(),
                    )) {
                        Ok(value) => value,
                        Err(Fail::Stopped(record)) => return stopped(&record),
                        Err(Fail::Kernel(_)) => return broken(),
                    };
                    fsl_replay::ExactBound::Finite(value)
                }
            };
            <fsl_replay::ProofBasis as ProofBasisSettlement>::from_partial_probability_bounds(
                claim,
                upper,
                *method,
                *extremum,
                binding.clone(),
                &output_exec,
            )
        }
        _ => return report,
    };
    let basis = match basis {
        Ok(Some(basis)) => basis,
        Ok(None) => return broken(),
        Err(stop) => match item.fail(stop) {
            crate::exact_probabilistic::Fail::Stopped(record) => return stopped(&record),
            crate::exact_probabilistic::Fail::Kernel(_) => return broken(),
        },
    };
    let output = match retain_proof_basis(&basis, system, item) {
        Ok(output) => output,
        Err(report) => return *report,
    };
    match exact.as_mut() {
        ExactReport::Proved { backend_basis, .. }
        | ExactReport::ProvedBounds { backend_basis, .. }
        | ExactReport::ProvedPartialBounds { backend_basis, .. } => *backend_basis = output,
        _ => unreachable!("a native proof basis was selected above"),
    }
    report
}

fn retain_proof_basis(
    basis: &fsl_replay::ProofBasis,
    system: &ModelSystem<'_>,
    item: &ItemExec<'_>,
) -> Step<Option<fsl_replay::ReferenceOutput>> {
    if system.input().reference_budget().is_none() {
        return Ok(None);
    }
    let wire = match serde_json::to_value(basis) {
        Ok(wire) => wire,
        Err(_) => return stop(broken()),
    };
    super::reference_output::with_system(system, item.bounds(), item.storage(), |scope| {
        scope.retain_output(&wire, fsl_replay::ReferenceOutputKind::ProofBasis)
    })
    .map_err(|cause| Box::new(EngineReport::Refused(Refusal::ReferenceOutput(Box::new(cause)))))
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
    exec: &ItemExec<'_>,
) -> EngineReport {
    proof_output(
        checked_report(checked, certificate, binding, extremum, subject, exec),
        system,
        exec,
    )
}

#[implements("FSpec-FR-331-AC-46", "FR-338-AC-12")]
fn checked_report(
    checked: Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError>,
    certificate: ExactProbabilityCertificate,
    binding: Option<fsl_replay::ClaimBinding>,
    extremum: Option<Extremum>,
    subject: SubjectLimits<'_>,
    exec: &ItemExec<'_>,
) -> EngineReport {
    checked_report_with_claim(checked, certificate, binding, extremum, subject, None, exec)
}

#[implements("FR-203-AC-18", "FR-203-AC-19", "FR-203-AC-21", "FR-203-AC-22")]
fn checked_report_at_claim(
    checked: Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError>,
    certificate: ExactProbabilityCertificate,
    binding: Option<fsl_replay::ClaimBinding>,
    extremum: Option<Extremum>,
    subject: SubjectLimits<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    exec: &ItemExec<'_>,
) -> EngineReport {
    checked_report_with_claim(
        checked,
        certificate,
        binding,
        extremum,
        subject,
        Some(claim),
        exec,
    )
}

#[implements("FR-203-AC-18", "FR-203-AC-19", "FR-203-AC-21", "FR-203-AC-22")]
fn checked_report_with_claim(
    checked: Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError>,
    certificate: ExactProbabilityCertificate,
    binding: Option<fsl_replay::ClaimBinding>,
    extremum: Option<Extremum>,
    subject: SubjectLimits<'_>,
    claim: Option<fsl_replay::ClaimRef<'_>>,
    exec: &ItemExec<'_>,
) -> EngineReport {
    match checked {
        Ok(check) => match &check {
            ExactProbabilityCertificateCheck::Accepted(_) => {
                let binding = binding.map(|bound| bound.reference);
                EngineReport::Exact(Box::new(ExactReport::Proved {
                    backend_basis: None,
                    check,
                    extremum,
                    binding,
                    certificate: Some(certificate),
                }))
            }
            ExactProbabilityCertificateCheck::AcceptedVacuous(_)
            | ExactProbabilityCertificateCheck::AcceptedInfinite(_) => {
                EngineReport::Exact(Box::new(ExactReport::Proved {
                    backend_basis: None,
                    check,
                    extremum: None,
                    binding: None,
                    certificate: None,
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
            Some(claim) => document_failure_at_claim(error, subject, claim, exec),
            None => document_failure(error, subject, exec),
        },
    }
}

#[implements("FR-203-AC-20")]
fn document_failure(
    error: ProbabilityDocumentError,
    subject: SubjectLimits<'_>,
    exec: &ItemExec<'_>,
) -> EngineReport {
    match error {
        ProbabilityDocumentError::Kernel(stop) => match exec.fail(*stop) {
            Fail::Stopped(record) => stopped_with_record(&record),
            Fail::Kernel(_) => broken(),
        },
        ProbabilityDocumentError::Subject(error) => {
            build_refusal(ProductRefusal::admission(*error), subject, exec)
        }
        ProbabilityDocumentError::Cancelled(cause) => {
            settled(ExactProbBuildIssue::Cancelled(cause), subject, exec)
        }
        ProbabilityDocumentError::Limit { limit, bound, .. } => settled(
            ExactProbBuildIssue::Limit {
                limit: limit.model_limit(),
                value: bound,
            },
            subject,
            exec,
        ),
        ProbabilityDocumentError::Stopped(record) => stopped_with_record(&record),
        ProbabilityDocumentError::IntegerText { bit_bound, .. } => settled(
            ExactProbBuildIssue::Limit {
                limit: ModelCheckLimit::ExactProbMaxRationalBits,
                value: bit_bound,
            },
            subject,
            exec,
        ),
        ProbabilityDocumentError::KeyEncoding(
            fsl_foundation::diagnostic::EncodingRefusal::Limit(limit),
        ) => settled(
            ExactProbBuildIssue::Limit {
                limit: ModelCheckLimit::IdentityInputBytes,
                value: limit.configured_bound(),
            },
            subject,
            exec,
        ),
        ProbabilityDocumentError::KeyEncoding(
            fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
        ) => EngineReport::Refused(Refusal::Allocation {
            requested,
            location: None,
        }),
        ProbabilityDocumentError::KeySizeOverflow => {
            EngineReport::Exact(Box::new(ExactReport::ResourceExhausted))
        }
        ProbabilityDocumentError::KeyEncoding(
            fsl_foundation::diagnostic::EncodingRefusal::NoEncoding(_),
        ) => EngineReport::Refused(Refusal::Declined(
            fsl_replay::ProofRefusalCause::InvalidInput,
            fsl_replay::DeclineCode::Fsl(fsl_foundation::diagnostic::Code::InvalidRuntimeInput),
            filament_semantic_value::catalog::CatalogCode::new(
                "invalid_runtime_input",
                "invalid-value",
            ),
        )),
        ProbabilityDocumentError::KeyDenied => broken(),
        ProbabilityDocumentError::Build(issue) => settled(*issue, subject, exec),
        ProbabilityDocumentError::BuildOutput { issue, transition } => {
            match fsl_replay::settle_exact_prob_build_issue(*issue, subject, exec.route()) {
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
        ProbabilityDocumentError::Unsupported => not_yet(NOT_YET),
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

/// Copy owned probability wire rows through the item's bounded arithmetic
/// context. The wire types intentionally do not implement `Clone`.
fn copy_exact_probability_values(
    exec: &ItemExec<'_>,
    values: &[ExactProbabilityValue],
) -> Result<Vec<ExactProbabilityValue>, ProbabilityDocumentError> {
    values
        .iter()
        .map(|row| {
            Ok(ExactProbabilityValue {
                state: row.state.clone(),
                value: arithmetic::owned_copy(exec, &row.value)
                    .map_err(candidate::arithmetic_error)?,
            })
        })
        .collect()
}

fn copy_values(
    exec: &ItemExec<'_>,
    values: &[filament_exact::Value],
) -> Result<Vec<filament_exact::Value>, Fail> {
    values
        .iter()
        .map(|value| exec.kernel(value.checked_copy(exec.bounds())))
        .collect()
}

fn copy_scheduled_identity(
    exec: &ItemExec<'_>,
    identity: &fsl_eval::simulation::model::ScheduledIdentity,
) -> Result<fsl_eval::simulation::model::ScheduledIdentity, ProbabilityDocumentError> {
    Ok(fsl_eval::simulation::model::ScheduledIdentity {
        operation: identity.operation.clone(),
        receiver: identity.receiver.clone(),
        arguments: copy_values(exec, &identity.arguments).map_err(candidate::arithmetic_error)?,
    })
}

fn copy_probability_witness_step(
    exec: &ItemExec<'_>,
    step: &fsl_replay::ProbabilityWitnessStep,
) -> Result<fsl_replay::ProbabilityWitnessStep, ProbabilityDocumentError> {
    Ok(fsl_replay::ProbabilityWitnessStep {
        choice: step.choice.clone(),
        action: step
            .action
            .as_ref()
            .map(|identity| copy_scheduled_identity(exec, identity))
            .transpose()?,
        transition: step.transition.clone(),
        draw: step
            .draw
            .as_ref()
            .map(|values| copy_values(exec, values).map_err(candidate::arithmetic_error))
            .transpose()?,
        post: step.post.clone(),
        post_key: step.post_key.clone(),
        resolved: step.resolved.clone(),
        elapsed: arithmetic::owned_copy(exec, &step.elapsed)
            .map_err(candidate::arithmetic_error)?,
    })
}

struct WitnessPrefix<T> {
    tail: Option<usize>,
    len: usize,
    marker: std::marker::PhantomData<fn() -> T>,
}

struct WitnessPrefixNode<T> {
    parent: Option<usize>,
    value: Option<T>,
}

impl<T> WitnessPrefix<T> {
    fn empty() -> Self {
        Self {
            tail: None,
            len: 0,
            marker: std::marker::PhantomData,
        }
    }

    fn len(&self) -> usize {
        self.len
    }

    fn push(&self, nodes: &mut Vec<WitnessPrefixNode<T>>, value: T) -> Result<Self, ()> {
        nodes.try_reserve(1).map_err(|_| ())?;
        let index = nodes.len();
        nodes.push(WitnessPrefixNode {
            parent: self.tail,
            value: Some(value),
        });
        Ok(Self {
            tail: Some(index),
            len: self.len.saturating_add(1),
            marker: std::marker::PhantomData,
        })
    }

    fn copy_or_move_ordered<E>(
        &self,
        nodes: &mut [WitnessPrefixNode<T>],
        uses: &[usize],
        limit: u64,
        mut copy: impl FnMut(&T) -> Result<E, ProbabilityDocumentError>,
        mut take: impl FnMut(T) -> Result<E, ProbabilityDocumentError>,
    ) -> Result<Vec<E>, ProbabilityDocumentError> {
        let mut reversed = Vec::new();
        reversed.try_reserve(self.len).map_err(|_| {
            ProbabilityDocumentError::Build(Box::new(ExactProbBuildIssue::Limit {
                limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                value: limit,
            }))
        })?;
        let mut node = self.tail;
        while let Some(index) = node {
            let Some(current) = nodes.get(index) else {
                return Err(ProbabilityDocumentError::Malformed);
            };
            reversed.push(index);
            node = current.parent;
        }
        if reversed.len() != self.len {
            return Err(ProbabilityDocumentError::Malformed);
        }
        let mut ordered = Vec::new();
        ordered.try_reserve(self.len).map_err(|_| {
            ProbabilityDocumentError::Build(Box::new(ExactProbBuildIssue::Limit {
                limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                value: limit,
            }))
        })?;
        for index in reversed.into_iter().rev() {
            if uses.get(index).copied().ok_or(ProbabilityDocumentError::Malformed)? == 1 {
                let value = nodes[index]
                    .value
                    .take()
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                ordered.push(take(value)?);
            } else {
                let value = nodes[index]
                    .value
                    .as_ref()
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                ordered.push(copy(value)?);
            }
        }
        Ok(ordered)
    }
}

#[cfg(test)]
mod witness_prefix_tests {
    use super::WitnessPrefix;
    use std::cell::Cell;

    fn single_chain_has_linear_append_and_materialization_counts(length: usize) {
        let mut prefix = WitnessPrefix::empty();
        let mut nodes = Vec::new();
        let mut appended = 0;
        for position in 0..length {
            prefix = prefix.push(&mut nodes, position).expect("append one step");
            appended += 1;
        }
        let copied = Cell::new(0);
        let taken = Cell::new(0);
        let uses = vec![1; nodes.len()];
        let materialized = prefix
            .copy_or_move_ordered(
                &mut nodes,
                &uses,
                1_000_000,
                |step| {
                    copied.set(copied.get() + 1);
                    Ok(*step)
                },
                |step| {
                    taken.set(taken.get() + 1);
                    Ok(step)
                },
            )
            .expect("materialize the selected witness");
        assert_eq!(appended, length);
        assert_eq!(taken.get(), length);
        assert_eq!(copied.get(), 0);
        assert_eq!(materialized, (0..length).collect::<Vec<_>>());
        eprintln!(
            "QSL-5142 witness-prefix L={length} nodes_appended={appended} steps_taken={} steps_copied={}",
            taken.get(),
            copied.get(),
        );
    }

    #[test]
    fn witness_prefix_copies_linearly_at_l_and_two_l() {
        single_chain_has_linear_append_and_materialization_counts(512);
        single_chain_has_linear_append_and_materialization_counts(1024);
    }

    #[test]
    fn ambiguous_witnesses_share_their_prefix_and_keep_branch_order() {
        let mut prefix = WitnessPrefix::empty();
        let mut nodes = Vec::new();
        for step in 0..256 {
            prefix = prefix.push(&mut nodes, step).unwrap();
        }
        let shared_prefix_nodes = prefix.len();
        let first = prefix.push(&mut nodes, 10_001).unwrap();
        let second = prefix.push(&mut nodes, 10_002).unwrap();
        let mut uses = vec![2; shared_prefix_nodes];
        uses.extend([1, 1]);
        let copied = Cell::new(0);
        let taken = Cell::new(0);
        let first = first
            .copy_or_move_ordered(
                &mut nodes,
                &uses,
                1_000_000,
                |step| {
                    copied.set(copied.get() + 1);
                    Ok(*step)
                },
                |step| {
                    taken.set(taken.get() + 1);
                    Ok(step)
                },
            )
            .unwrap();
        let second = second
            .copy_or_move_ordered(
                &mut nodes,
                &uses,
                1_000_000,
                |step| {
                    copied.set(copied.get() + 1);
                    Ok(*step)
                },
                |step| {
                    taken.set(taken.get() + 1);
                    Ok(step)
                },
            )
            .unwrap();
        let mut first_expected = (0..256).collect::<Vec<_>>();
        first_expected.push(10_001);
        let mut second_expected = (0..256).collect::<Vec<_>>();
        second_expected.push(10_002);
        assert_eq!(first, first_expected);
        assert_eq!(second, second_expected);
        assert_eq!(copied.get(), 2 * shared_prefix_nodes);
        assert_eq!(taken.get(), 2);
        eprintln!(
            "QSL-5142 witness-branches shared_prefix_nodes={shared_prefix_nodes} branch_nodes={} emitted_path_steps={} prefix_steps_copied={} branch_steps_taken={}",
            nodes.len() - shared_prefix_nodes,
            first.len() + second.len(),
            copied.get(),
            taken.get(),
        );
    }
}

/// Preserve the selected claim's typed refusal when a checker reports an
/// unsupported exact graph shape through the document error channel.
#[implements("FR-203-AC-18", "FR-203-AC-19", "FR-203-AC-21", "FR-203-AC-22")]
pub(super) fn document_failure_at_claim(
    error: ProbabilityDocumentError,
    subject: SubjectLimits<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    exec: &ItemExec<'_>,
) -> EngineReport {
    match error {
        ProbabilityDocumentError::Graph(error) => unsupported_graph_failure(&error, Some(claim))
            .unwrap_or_else(|| {
                document_failure(ProbabilityDocumentError::Graph(error), subject, exec)
            }),
        error => document_failure(error, subject, exec),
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
    exec: &ItemExec<'_>,
) -> Result<crate::exact_probabilistic::Dyadic, Fail> {
    let two = filament_exact::Integer::from(2_u64);
    let mut scale = filament_exact::Integer::one();
    for _ in 0..value.exponent {
        exec.visit().map_err(Fail::Stopped)?;
        scale =
            exec.integer_arithmetic(filament_exact::IntegerArithmetic::Multiply(&scale, &two))?;
    }
    let mantissa = exec.integer_arithmetic(filament_exact::IntegerArithmetic::Subtract(
        &scale,
        &value.mantissa,
    ))?;
    Ok(crate::exact_probabilistic::Dyadic {
        mantissa: exec.boxed(mantissa)?,
        exponent: value.exponent,
    })
}

/// What a bounded interval's two documents are written and checked over.
struct IntervalSubject<'a> {
    system: &'a ModelSystem<'a>,
    checker: &'a ProbabilityCheckSubject<'a>,
    claims: &'a [filament_checked::model::probabilistic::CheckedProbabilisticClaim],
    claim: fsl_replay::ClaimRef<'a>,
    item: &'a fsl_package_base::ObligationIdentity,
    product: &'a ProbProduct,
    reference: Option<&'a ObjectReference>,
    monitor: Option<&'a fsl_eval::automaton::QualifiedBoundedMonitor>,
    bound: &'a Bound,
    extremum: Option<Extremum>,
    binding: Option<&'a fsl_replay::ClaimBinding>,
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
    exec: &ItemExec<'_>,
    mut interval: Interval,
    mut settle: impl FnMut(
        &Interval,
        &mut accounting::Capture,
    ) -> Result<EngineReport, Box<EngineReport>>,
    accounting: &mut accounting::Capture,
    phases: Option<super::AnalyzePhaseObserver<'_>>,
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
        let mut solving = super::AnalyzePhase::ExactRationalSolve.begin(phases);
        let sparse_work = std::cell::Cell::new(std::time::Duration::ZERO);
        let observe_sparse_work = |elapsed: std::time::Duration| {
            sparse_work.set(sparse_work.get().saturating_add(elapsed));
        };
        let decided = crate::exact_probabilistic::decide_bounded_event_observing_sparse_work(
            product,
            bound,
            accounting::bounded_solver(accounting, &next),
            exec,
            phases.map(|_| &observe_sparse_work as &dyn Fn(std::time::Duration)),
        );
        if let Some(solving) = solving.as_mut() {
            solving.exclude(sparse_work.get());
        }
        drop(solving);
        if let (Some(observer), elapsed) = (phases, sparse_work.get()) {
            if !elapsed.is_zero() {
                observer(super::AnalyzePhaseObservation {
                    phase: super::AnalyzePhase::SparseRepeatedMatrix,
                    elapsed,
                    exact_product: None,
                });
            }
        }
        match decided {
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
#[implements("FR-621-AC-37", "FR-203-AC-42")]
fn settle_interval<'subject, 'item, 'exec>(
    subject_of: &'subject IntervalSubject<'item>,
    interval: &Interval,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    tamper: Option<&dyn Fn(&mut ExactProbabilityCertificate)>,
    subject: SubjectLimits<'_>,
    exec: &'exec ItemExec<'exec>,
    accounting: &mut accounting::Capture,
    phases: Option<super::AnalyzePhaseObserver<'_>>,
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
        let evidence = super::AnalyzePhase::ExactEvidence.begin(phases);
        let mut values = Vec::with_capacity(ends.len());
        for end in ends {
            let value = match end.rational(exec) {
                Ok(value) => value,
                Err(FhError::Stopped(stop)) => return Ok(stopped(&stop.0)),
                Err(FhError::RationalBits { bound, actual: _ }) => {
                    return Ok(settled(
                        ExactProbBuildIssue::Limit {
                            limit: ModelCheckLimit::ExactProbMaxRationalBits,
                            value: bound,
                        },
                        subject,
                        exec,
                    ));
                }
                Err(_) => return Ok(broken()),
            };
            values.push(ExtRational::Finite(value));
        }
        let bytes = (|| {
            let mut certificate = match subject_of.monitor {
                Some(monitor) => bounded_certificate_of(
                    subject_of.product,
                    subject_of.reference,
                    &values,
                    monitor,
                    io,
                    cancel,
                    None,
                    exec,
                )?,
                None => certificate_of(
                    subject_of.product,
                    subject_of.reference,
                    &values,
                    accounting::io(accounting, io),
                    cancel,
                    exec,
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
                    exec,
                )?,
                None => proof_document::probability_proof_document(
                    subject_of.system,
                    subject_of.claim,
                    subject_of.item,
                    &certificate,
                    limits,
                    exec,
                )?,
            };
            certificate.values = copy_probability_values(exec, &document.document().values)?;
            let bytes = fsl_replay::write_value_bounds_proof_document(
                &document,
                side,
                bound_members::proof_members(&document, side)?,
                limits,
                cancel,
                None,
            )?;
            Ok::<_, ProbabilityDocumentError>((certificate, bytes))
        })();
        drop(evidence);
        let checked = bytes.and_then(|(certificate, bytes)| {
            let checking = super::AnalyzePhase::IndependentChecking.begin(phases);
            let checked = subject_of.checker.check_document_as(
                subject_of.claims,
                subject_of.item,
                &bytes,
                interval_role(side, subject_of.bound),
                accounting::document(accounting, limits),
                cancel,
            );
            drop(checking);
            checked.map(|check| (certificate, check))
        });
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
        exec,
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

/// Project a scalar bit requirement onto the active interval precision bound,
/// preserving whether the raw requirement was exact or a lower bound.
/// Unrepresentable scalar requirements remain conservative lower bounds.
fn interval_scalar_needed(
    needed: filament_exact::Needed,
    bits_per_precision_bit: u64,
) -> filament_exact::Needed {
    match needed {
        filament_exact::Needed::Exact(bits) => {
            filament_exact::Needed::Exact(bits.div_ceil(bits_per_precision_bit))
        }
        filament_exact::Needed::AtLeast(bits) => {
            filament_exact::Needed::AtLeast(bits.div_ceil(bits_per_precision_bit))
        }
        filament_exact::Needed::Unrepresentable => {
            filament_exact::Needed::AtLeast(u64::MAX / bits_per_precision_bit + 1)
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
    exec: &ItemExec<'_>,
) -> EngineReport {
    match error {
        ProbabilityDocumentError::Stopped(mut record)
            if record.setting == Some("exact_prob.max_rational_bits") =>
        {
            let (limit, value, bits_per_precision_bit) =
                ProbabilityDocumentLimits::interval_scalar_setting_with_scale(limits);
            if limit == ModelCheckLimit::ExactProbMaxPrecisionBits {
                record.setting = Some(limit.setting());
                record.bound = Some(value);
                if let Some(needed) = &mut record.needed {
                    needed.amount = interval_scalar_needed(needed.amount, bits_per_precision_bit);
                }
            }
            stopped_with_record(&record)
        }
        error @ ProbabilityDocumentError::Limit {
            limit: fsl_replay::ProbabilityDocumentLimit::RationalBits,
            ..
        }
        | error @ ProbabilityDocumentError::IntegerText { .. } => {
            let (limit, value) = ProbabilityDocumentLimits::interval_scalar_setting(limits);
            settled(ExactProbBuildIssue::Limit { limit, value }, subject, exec)
        }
        error => document_failure(error, subject, exec),
    }
}

#[implements("FR-203-AC-18", "FR-203-AC-19", "FR-203-AC-21", "FR-203-AC-22")]
fn interval_failure_at_claim(
    error: ProbabilityDocumentError,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    subject: SubjectLimits<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    exec: &ItemExec<'_>,
) -> EngineReport {
    if matches!(
        &error,
        ProbabilityDocumentError::Limit {
            limit: fsl_replay::ProbabilityDocumentLimit::RationalBits,
            ..
        } | ProbabilityDocumentError::IntegerText { .. }
    ) || matches!(
        &error,
        ProbabilityDocumentError::Stopped(stop)
            if stop.setting.as_deref() == Some("exact_prob.max_rational_bits")
    ) {
        interval_failure(error, limits, subject, exec)
    } else {
        document_failure_at_claim(error, subject, claim, exec)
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
    claim: fsl_replay::ClaimRef<'a>,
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
    exec: &ItemExec<'_>,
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
                exec,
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
                exec,
            ))
        }
    };
    let accepted = |check: &ExactProbabilityCertificateCheck| {
        matches!(check, ExactProbabilityCertificateCheck::Accepted(_))
    };
    if !accepted(&claim_check) {
        return Err(Box::new(checked_report(
            Ok(claim_check),
            certificate,
            binding.cloned(),
            extremum,
            subject,
            exec,
        )));
    }
    if !accepted(&counterpart_check) {
        return Err(Box::new(checked_report(
            Ok(counterpart_check),
            certificate,
            binding.cloned(),
            extremum,
            subject,
            exec,
        )));
    }
    let ExactProbabilityCertificateCheck::Accepted(_) = &claim_check else {
        return Ok(broken());
    };
    let binding = binding.map(|bound| bound.reference.clone());
    Ok(proof_output(
        EngineReport::Exact(Box::new(ExactReport::ProvedBounds {
            backend_basis: None,
            claim: claim_check,
            counterpart: Box::new(counterpart_check),
            method,
            extremum,
            binding,
            certificate,
        })),
        system,
        exec,
    ))
}

fn bounded_certificate_of(
    product: &ProbProduct,
    binding: Option<&ObjectReference>,
    values: &[ExtRational],
    monitor: &fsl_eval::automaton::QualifiedBoundedMonitor,
    io: fsl_replay::ProbabilityDocumentIoLimits,
    cancel: &Cancel,
    mut budget: Option<&mut candidate::CandidateBudget<'_, '_>>,
    exec: &ItemExec<'_>,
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
        exec.poll().map_err(ProbabilityDocumentError::Stopped)?;
        if state.accumulator.is_some() || state.pending.is_some() {
            return Err(ExactProbabilityGraphError::UnsupportedDraw.into());
        }
        let ExtRational::Finite(value) = value else {
            return Err(ExactProbabilityGraphError::ExpansionRefused.into());
        };
        let key = match budget.as_mut() {
            Some(budget) => {
                let monitor_key = bounded_monitor_key(state, monitor)?;
                let context = exec.ctx();
                let key = keys::formula_state_key_with_budget(
                    binding,
                    &state.model,
                    &monitor_key,
                    budget.identity,
                    &context,
                )
                .map_err(|error| candidate::key_refusal(&context, error))?;
                // The key is retained in the certificate rows, so it counts
                // against the document's working storage.
                budget.reserve(key.as_bytes().len())?;
                key
            }
            None => bounded_product_key(state, binding, monitor, io, cancel)?,
        };
        if let Some(budget) = budget.as_mut() {
            budget.reserve(candidate::rational_bytes(value))?;
        }
        entries.push(ExactProbabilityValue {
            state: key,
            value: arithmetic::owned_copy(exec, value).map_err(candidate::arithmetic_error)?,
        });
    }
    candidate::sort(&mut entries, |row| &row.state, exec)?;
    for pair in entries.windows(2) {
        exec.poll().map_err(ProbabilityDocumentError::Stopped)?;
        if pair[0].state == pair[1].state {
            return Err(ExactProbabilityGraphError::ExpansionRefused.into());
        }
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

fn copy_witness_values(
    values: &[filament_exact::Value],
    exec: &ItemExec<'_>,
) -> Result<Vec<filament_exact::Value>, Fail> {
    let mut copied = Vec::with_capacity(values.len());
    for value in values {
        exec.poll().map_err(Fail::Stopped)?;
        copied.push(exec.kernel(value.checked_copy(exec.bounds()))?);
    }
    Ok(copied)
}

fn witness_copy_failure(failure: Fail) -> EngineReport {
    match failure {
        Fail::Stopped(record) => stopped(&record),
        Fail::Kernel(_) => broken(),
    }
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
fn build_refusal(
    refusal: ProductRefusal,
    subject: SubjectLimits<'_>,
    exec: &ItemExec<'_>,
) -> EngineReport {
    match settle_product_refusal(refusal, subject, exec) {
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
            } => EngineReport::Refused(Refusal::Incomplete(IncompleteCause::Stopped {
                stop: Box::new(limit.model_limit().stop_record(bound, None)),
            })),
            other => document_failure(other, subject, exec),
        },
        Err(ProductRefusal::Admission(failure)) => EngineReport::Refused(admission(&failure)),
        Err(ProductRefusal::NotSimulated(refusal))
            if matches!(
                *refusal,
                fsl_eval::simulation::NotSimulated::RequiresBound(_)
            ) =>
        {
            EngineReport::Refused(Refusal::RequiresBound)
        }
        Err(ProductRefusal::NotStochastic { .. }) => EngineReport::Refused(Refusal::Unsupported(
            CatalogCode::new("unsupported_construct", "not-stochastic"),
        )),
        Err(ProductRefusal::WorkloadFreeDelays(refusal)) => {
            EngineReport::Refused(Refusal::Unsupported(refusal.code()))
        }
        // A kernel stop keeps its record: it is never a broken invariant.
        Err(ProductRefusal::Stopped(ProductStop::Record(record))) => stopped_with_record(&record),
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
    exec: &ItemExec<'_>,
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
        exec.poll().map_err(ProbabilityDocumentError::Stopped)?;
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
        exec.poll().map_err(ProbabilityDocumentError::Stopped)?;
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
            value: arithmetic::owned_copy(exec, value).map_err(candidate::arithmetic_error)?,
        });
    }
    candidate::sort(&mut entries, |row| &row.state, exec)?;
    for pair in entries.windows(2) {
        exec.poll().map_err(ProbabilityDocumentError::Stopped)?;
        if pair[0].state == pair[1].state {
            return Err(ExactProbabilityGraphError::ExpansionRefused.into());
        }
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

fn reserve_witness_storage(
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
    Ok(())
}

struct ReplayRefutation<'a, 'model> {
    system: &'a ModelSystem<'model>,
    checker: Option<&'a ProbabilityCheckSubject<'model>>,
    claim: fsl_replay::ClaimRef<'a>,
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
    accounting: &'a mut accounting::Capture,
    phases: Option<super::AnalyzePhaseObserver<'a>>,
}

#[implements("FR-203-AC-31")]
#[implements("FR-621-AC-37")]
fn replay_refutation(request: ReplayRefutation<'_, '_>, exec: &ItemExec<'_>) -> EngineReport {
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
        accounting,
        phases,
    } = request;
    use crate::exact_probabilistic::{
        FormulaState, MonitorState, MonitorVerdict, ProductAction, WitnessScope,
    };
    let mut producer_storage = 0u64;
    // Classify direct state boundaries in one pass over the source-labelled
    // product. The replay core independently derives the same outcomes.
    let state_outcomes = match &claim.form() {
        ProbForm::Reach {
            target: target @ (ReachTarget::Until(..) | ReachTarget::Always(_)),
            ..
        } => {
            if let Err(issue) = reserve_witness_storage(
                &mut producer_storage,
                product.states.len().saturating_mul(
                    std::mem::size_of::<bool>() + std::mem::size_of::<Option<bool>>(),
                ),
                limits,
                cancel,
            ) {
                return settled(*issue, subject, exec);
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
                    exec,
                );
            }
            terminal.resize(product.states.len(), true);
            for edge in &product.edges {
                if let Err(issue) =
                    reserve_witness_storage(&mut producer_storage, 0, limits, cancel)
                {
                    return settled(*issue, subject, exec);
                }
                if !matches!(
                    edge.choice,
                    ProductAction::Identity(_) | ProductAction::TerminalStutter
                ) {
                    return not_yet(NOT_YET);
                }
                if !matches!(edge.choice, ProductAction::TerminalStutter) {
                    let Some(terminal) = terminal.get_mut(edge.from.index()) else {
                        return broken();
                    };
                    *terminal = false;
                }
            }
            for (index, labels) in product.labels.iter().enumerate() {
                if let Err(issue) =
                    reserve_witness_storage(&mut producer_storage, 0, limits, cancel)
                {
                    return settled(*issue, subject, exec);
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
    let (accepting, past) = match (&claim.form(), state_outcomes.as_deref()) {
        (ProbForm::Reach { bound, .. }, Some(outcomes)) => {
            let accepting = outcomes
                .iter()
                .map(|outcome| *outcome == Some(matches!(bound, Bound::AtMost(_))))
                .collect();
            let past = match bounded_past(exec, bound) {
                Ok(past) => past,
                Err(Fail::Stopped(record)) => return stopped(&record),
                Err(Fail::Kernel(_)) => return broken(),
            };
            (accepting, past)
        }
        (ProbForm::Probability { bound, .. }, _) if monitor.is_some() => {
            let accepting = product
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
                .collect();
            let past = match bounded_past(exec, bound) {
                Ok(past) => past,
                Err(Fail::Stopped(record)) => return stopped(&record),
                Err(Fail::Kernel(_)) => return broken(),
            };
            (accepting, past)
        }
        (ProbForm::Reach { bound, .. }, _) => match reach_accepting(product, bound, target, exec) {
            Ok(value) => value,
            Err(Fail::Stopped(record)) => return stopped(&record),
            Err(Fail::Kernel(_)) => return broken(),
        },
        _ => return not_yet(NOT_YET),
    };
    let scope = match claim.scheduler() {
        ProbScheduler::Every => WitnessScope::EveryScheduler,
        ProbScheduler::Workload(_) => WitnessScope::Workload,
    };
    let stopped = state_outcomes
        .as_ref()
        .map(|outcomes| outcomes.iter().map(Option::is_some).collect::<Vec<_>>());
    let mut produce = |policy: &[Option<usize>]| {
        let evidence = super::AnalyzePhase::ExactEvidence.begin(phases);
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
                exec,
            )
        } else {
            crate::exact_probabilistic::produce_witness_stopping(
                product, policy, scope, initial, &accepting, None, &past, limits, exec,
            )
        };
        drop(evidence);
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
            None => decide_reachability(product, &accepting, UnboundedObjective::Max, limits, exec),
            Some(stopped) => {
                let open = stopped.iter().map(|stopped| !stopped).collect::<Vec<_>>();
                decide_until(
                    product,
                    &open,
                    &accepting,
                    UnboundedObjective::Max,
                    limits,
                    exec,
                )
            }
        };
        match retried {
            Ok(result) => produced = produce(&result.policy),
            Err(error) => return unbounded_failure(error, limits, subject, exec),
        }
    }
    if cancel.poll() {
        if let Some(cause) = cancel.tripped() {
            return settled(ExactProbBuildIssue::Cancelled(cause), subject, exec);
        }
    }
    let produced = match produced {
        Ok(witness) => match require_witness(witness) {
            Ok(witness) => witness,
            Err(report) => return *report,
        },
        Err(crate::exact_probabilistic::WitnessError::Limit { limit, value }) => {
            return settled(ExactProbBuildIssue::Limit { limit, value }, subject, exec);
        }
        Err(_) => return broken(),
    };
    replay_produced_witness(
        ReplayProducedWitness {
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
            producer_storage,
            accounting,
            phases,
        },
        exec,
    )
}

/// The accepting states and the mass a refutation must pass for an unwindowed
/// `eventually` claim: the target against `<=`, the failing terminal states
/// against `>=` (FR-202).
fn reach_accepting(
    product: &ProbProduct,
    bound: &Bound,
    target: &[bool],
    exec: &ItemExec<'_>,
) -> Result<(Vec<bool>, Rational), Fail> {
    let accepting = match bound {
        Bound::AtMost(_) => target.to_vec(),
        Bound::AtLeast(threshold) => product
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
    };
    let past = bounded_past(exec, bound)?;
    Ok((accepting, past))
}

/// The mass threshold for the refuting event, bounded and copied through the
/// item's route context.
fn bounded_past(exec: &ItemExec<'_>, bound: &Bound) -> Result<Rational, Fail> {
    match bound {
        Bound::AtMost(threshold) => arithmetic::owned_copy(exec, threshold),
        Bound::AtLeast(threshold) => {
            let one = exec.one()?;
            let past = arithmetic::sub(exec, &one, threshold)?;
            arithmetic::owned_copy(exec, &past)
        }
    }
}

/// Refute an unbounded eventual claim under every scheduler with a fairness
/// set (FR-200, FR-413): a memoryless randomized fair witness over an acyclic
/// subject, replayed independently, including the fairness check (FS-9).
struct ReplayFairRefutation<'a, 'model> {
    system: &'a ModelSystem<'model>,
    checker: Option<&'a ProbabilityCheckSubject<'model>>,
    claim: fsl_replay::ClaimRef<'a>,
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
    accounting: &'a mut accounting::Capture,
    phases: Option<super::AnalyzePhaseObserver<'a>>,
}

#[implements("FR-203-AC-31")]
#[implements("FR-621-AC-37")]
#[implements("FR-203-AC-42")]
fn replay_fair_refutation(
    request: ReplayFairRefutation<'_, '_>,
    exec: &ItemExec<'_>,
) -> EngineReport {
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
        accounting,
        phases,
    } = request;
    let (accepting, past) = match reach_accepting(product, bound, target, exec) {
        Ok(value) => value,
        Err(Fail::Stopped(record)) => return stopped(&record),
        Err(Fail::Kernel(_)) => return broken(),
    };
    let produced = crate::exact_probabilistic::produce_randomized_witness(
        product, policy, initial, &accepting, &past, limits, exec,
    );
    if cancel.poll() {
        if let Some(cause) = cancel.tripped() {
            return settled(ExactProbBuildIssue::Cancelled(cause), subject, exec);
        }
    }
    let produced = match produced {
        Ok(Some(witness)) => witness,
        Ok(None) => {
            let mut deterministic = vec![None; product.states.len()];
            let one = match exec.one() {
                Ok(one) => one,
                Err(Fail::Stopped(record)) => return stopped(&record),
                Err(Fail::Kernel(_)) => return broken(),
            };
            for (state, choice) in policy.iter().enumerate() {
                match choice {
                    None => {}
                    Some(crate::exact_probabilistic::SchedulerChoice::Deterministic(
                        crate::exact_probabilistic::ActionChoice(index),
                    )) => deterministic[state] = Some(*index),
                    Some(crate::exact_probabilistic::SchedulerChoice::Randomized(rows))
                        if rows.len() == 1 =>
                    {
                        match arithmetic::compare(exec, &rows[0].1, &one) {
                            Ok(std::cmp::Ordering::Equal) => {
                                deterministic[state] = Some(rows[0].0 .0);
                            }
                            Ok(_) => return not_yet(NOT_YET),
                            Err(Fail::Stopped(record)) => return stopped(&record),
                            Err(Fail::Kernel(_)) => return broken(),
                        }
                    }
                    Some(crate::exact_probabilistic::SchedulerChoice::Randomized(_)) => {
                        return not_yet(NOT_YET);
                    }
                }
            }
            let mut budget = candidate::CandidateBudget::new(
                accounting::candidate(accounting, ProbabilityDocumentLimits::for_exact(limits)),
                exec,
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
                exec,
                tamper,
                accounting,
            );
        }
        Err(crate::exact_probabilistic::WitnessError::Limit { limit, value }) => {
            return settled(ExactProbBuildIssue::Limit { limit, value }, subject, exec);
        }
        Err(_) => return broken(),
    };
    replay_produced_witness(
        ReplayProducedWitness {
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
            producer_storage: 0,
            accounting,
            phases,
        },
        exec,
    )
}

struct ReplayProducedWitness<'a, 'model, Produced> {
    system: &'a ModelSystem<'model>,
    checker: Option<&'a ProbabilityCheckSubject<'model>>,
    claim: fsl_replay::ClaimRef<'a>,
    product: &'a ProbProduct,
    produced: Produced,
    initial: crate::exact_probabilistic::ProbStateId,
    binding: Option<&'a ObjectReference>,
    monitor: Option<&'a fsl_eval::automaton::QualifiedBoundedMonitor>,
    limits: &'a crate::exact_probabilistic::ExactProbLimits,
    cancel: &'a Cancel,
    subject: SubjectLimits<'model>,
    tamper: Option<&'a dyn Fn(&mut ProbabilisticCounterexample)>,
    producer_storage: u64,
    accounting: &'a mut accounting::Capture,
    phases: Option<super::AnalyzePhaseObserver<'a>>,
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
#[implements("FR-203-AC-42")]
fn replay_produced_witness<
    Produced: Into<crate::exact_probabilistic::ProducedRandomizedWitness>,
>(
    request: ReplayProducedWitness<'_, '_, Produced>,
    exec: &ItemExec<'_>,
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
        mut producer_storage,
        accounting,
        phases,
    } = request;
    let evidence = super::AnalyzePhase::ExactEvidence.begin(phases);
    let produced = produced.into();
    use crate::exact_probabilistic::ProductAction;
    let one = match exec.one() {
        Ok(one) => one,
        Err(Fail::Stopped(record)) => return stopped(&record),
        Err(Fail::Kernel(_)) => return broken(),
    };
    let measure = fsl_semantics::check::claim_bounded_measure(claim.claim());
    let item = match crate::engine_kernel::claim_identity::claim_identity(claim) {
        Ok(item) => item,
        Err(error) => return graph_failure_at_claim(error, limits, subject, Some(claim), exec),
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
    let replay_choice =
        |choice: &ProductAction| canonical_action(system, product, choice, exec, &key_of);
    let Some(initial_state) = product.states.get(initial.index()) else {
        return broken();
    };
    let initial_model = match model_initial_state(system, product, initial, exec) {
        Ok(Some(initial)) => initial,
        Ok(None) => return broken(),
        Err(stop) => return EngineReport::Refused(super::items::native_construction(stop)),
    };
    let initial_key = match key_of(initial_state) {
        Ok(key) => key,
        Err(error) => return document_failure_at_claim(error, subject, claim, exec),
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
            Err(error) => return document_failure_at_claim(error, subject, claim, exec),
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
                    spelled_scheduler.push((
                        state_key,
                        match copy_scheduled_identity(exec, identity) {
                            Ok(identity) => identity,
                            Err(error) => {
                                return document_failure_at_claim(error, subject, claim, exec)
                            }
                        },
                    ));
                }
                let action = match replay_choice(&action) {
                    Ok(action) => action,
                    Err(error) => return document_failure_at_claim(error, subject, claim, exec),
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
                        spelled_scheduler.push((
                            state_key.clone(),
                            match copy_scheduled_identity(exec, identity) {
                                Ok(identity) => identity,
                                Err(error) => {
                                    return document_failure_at_claim(error, subject, claim, exec)
                                }
                            },
                        ));
                    }
                    match replay_choice(&action) {
                        Ok(action) => match arithmetic::owned_copy(exec, &weight) {
                            Ok(weight) => distribution.push((action, weight)),
                            Err(failure) => return witness_copy_failure(failure),
                        },
                        Err(error) => {
                            return document_failure_at_claim(error, subject, claim, exec)
                        }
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
        let mut partials = vec![(initial_model.clone(), WitnessPrefix::empty())];
        let mut witness_nodes = Vec::new();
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
                let unit_probability = match arithmetic::compare(exec, &resolved.probability, &one)
                {
                    Ok(ordering) => ordering == std::cmp::Ordering::Equal,
                    Err(Fail::Stopped(record)) => return stopped(&record),
                    Err(Fail::Kernel(_)) => return broken(),
                };
                if !matches!(step.action, ProductAction::Identity(_))
                    || !matches!(resolved.action, ProductAction::PostState(_))
                    || !unit_probability
                {
                    return broken();
                }
                let Some(pending) = product.states.get(step.to.index()) else {
                    return broken();
                };
                let pending = match key_of(pending) {
                    Ok(key) => key,
                    Err(error) => return document_failure_at_claim(error, subject, claim, exec),
                };
                if let Err(issue) = reserve_witness_storage(
                    &mut producer_storage,
                    pending.as_bytes().len(),
                    limits,
                    cancel,
                ) {
                    return settled(*issue, subject, exec);
                }
                residual_used.insert(pending);
                step.to = resolved.to;
            }
            if cancel.poll() {
                if let Some(cause) = cancel.tripped() {
                    return settled(ExactProbBuildIssue::Cancelled(cause), subject, exec);
                }
            }
            if !measure && matches!(&step.action, ProductAction::TerminalStutter) {
                // Qualified replay derives false extension at an actual leaf;
                // closure consumes no model step or draw.
                continue;
            }
            let choice = match replay_choice(&step.action) {
                Ok(choice) => choice,
                Err(error) => return document_failure_at_claim(error, subject, claim, exec),
            };
            let Some(to) = product.states.get(step.to.index()) else {
                return broken();
            };
            let post_key = match key_of(to) {
                Ok(key) => key,
                Err(error) => return document_failure_at_claim(error, subject, claim, exec),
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
                        exec,
                    );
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
                        return not_yet(NOT_YET);
                    }
                    if let Err(issue) = reserve_witness_storage(
                        &mut producer_storage,
                        std::mem::size_of::<WitnessPrefixNode<ProbabilityWitnessStep>>()
                            .saturating_add(post_key.as_bytes().len()),
                        limits,
                        cancel,
                    ) {
                        return settled(*issue, subject, exec);
                    }
                    let extended = match steps.push(
                        &mut witness_nodes,
                        ProbabilityWitnessStep {
                            choice: choice.clone(),
                            action: None,
                            transition: None,
                            draw: None,
                            post: state.clone(),
                            post_key: post_key.clone(),
                            resolved: None,
                            elapsed: match arithmetic::owned_copy(exec, &step.elapsed) {
                                Ok(value) => value,
                                Err(error) => {
                                    return document_failure_at_claim(
                                        candidate::arithmetic_error(error),
                                        subject,
                                        claim,
                                        exec,
                                    )
                                }
                            },
                        },
                    ) {
                        Ok(extended) => extended,
                        Err(()) => {
                            return settled(
                                ExactProbBuildIssue::Limit {
                                    limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                                    value: limits.document.storage_bytes,
                                },
                                subject,
                                exec,
                            )
                        }
                    };
                    next.push((state, extended));
                    continue;
                };
                let result = system.actions(&state, &mut *exec.ctx_mut());
                if let Some(cause) = cancel.tripped() {
                    return settled(ExactProbBuildIssue::Cancelled(cause), subject, exec);
                }
                let actions = match result {
                    Ok(Ok(actions)) => actions,
                    Err(stop) => {
                        return settled(ExactProbBuildIssue::Expansion(stop), subject, exec)
                    }
                    Ok(Err(_)) => return broken(),
                };
                let mut candidates = Vec::new();
                for action in actions {
                    if &action.identity != identity.as_ref() {
                        continue;
                    }
                    for draw in action.draws {
                        if step.draw.as_ref().is_some_and(|expected| {
                            !fsl_eval::simulation::model::same_values(expected, &draw.random)
                        }) {
                            continue;
                        }
                        for (transition, post) in draw.successors {
                            // An unencodable successor matches no key; a
                            // stopped encoding ends the replay.
                            let post_model = match system.state_key(
                                &post,
                                filament_semantic_value::identity_limits::IdentityLimits::default(),
                                &mut *exec.ctx_mut(),
                            ) {
                                Ok(key) => Some(key.0),
                                Err(fsl_eval::simulation::StateKeyError::Stopped(stop)) => {
                                    return document_failure_at_claim(
                                        candidate::stop_error(&exec.ctx(), stop),
                                        subject,
                                        claim,
                                        exec,
                                    );
                                }
                                Err(fsl_eval::simulation::StateKeyError::NotAStop(stop)) => {
                                    return document_failure_at_claim(
                                        candidate::stop_error(&exec.ctx(), stop.0),
                                        subject,
                                        claim,
                                        exec,
                                    );
                                }
                                Err(fsl_eval::simulation::StateKeyError::Encoding(_)) => None,
                            };
                            if post_model.as_ref().is_some_and(|actual| {
                                replay_model_state_matches(to, actual.as_slice())
                            }) {
                                if let Err(issue) = reserve_witness_storage(
                                    &mut producer_storage,
                                    post_key.as_bytes().len().saturating_mul(2),
                                    limits,
                                    cancel,
                                ) {
                                    return settled(*issue, subject, exec);
                                }
                                if candidates.try_reserve(1).is_err() {
                                    return settled(
                                        ExactProbBuildIssue::Limit {
                                            limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                                            value: limits.document.storage_bytes,
                                        },
                                        subject,
                                        exec,
                                    );
                                }
                                let action = match exec.kernel(
                                    fsl_replay_base::product_action::copy_identity(
                                        identity,
                                        exec.bounds(),
                                        exec.storage(),
                                    ),
                                ) {
                                    Ok(action) => action,
                                    Err(failure) => return witness_copy_failure(failure),
                                };
                                let draw = match copy_witness_values(&draw.random, exec) {
                                    Ok(draw) => draw,
                                    Err(failure) => return witness_copy_failure(failure),
                                };
                                candidates.push(ProbabilityWitnessStep {
                                    choice: choice.clone(),
                                    action: Some(match copy_scheduled_identity(exec, identity) {
                                        Ok(identity) => identity,
                                        Err(error) => {
                                            return document_failure_at_claim(
                                                error, subject, claim, exec,
                                            )
                                        }
                                    }),
                                    transition: Some(transition),
                                    draw: Some(match copy_values(exec, &draw) {
                                        Ok(values) => values,
                                        Err(error) => {
                                            return document_failure_at_claim(
                                                candidate::arithmetic_error(error),
                                                subject,
                                                claim,
                                                exec,
                                            )
                                        }
                                    }),
                                    post,
                                    post_key: post_key.clone(),
                                    resolved: None,
                                    elapsed: match arithmetic::owned_copy(exec, &step.elapsed) {
                                        Ok(value) => value,
                                        Err(error) => {
                                            return document_failure_at_claim(
                                                candidate::arithmetic_error(error),
                                                subject,
                                                claim,
                                                exec,
                                            )
                                        }
                                    },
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
                            exec,
                        );
                    }
                    if let Err(issue) = reserve_witness_storage(
                        &mut producer_storage,
                        std::mem::size_of::<WitnessPrefixNode<ProbabilityWitnessStep>>()
                            .saturating_add(post_key.as_bytes().len()),
                        limits,
                        cancel,
                    ) {
                        return settled(*issue, subject, exec);
                    }
                    if next.try_reserve(1).is_err() {
                        return settled(
                            ExactProbBuildIssue::Limit {
                                limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                                value: limits.document.storage_bytes,
                            },
                            subject,
                            exec,
                        );
                    }
                    let post = candidate.post.clone();
                    let extended = match steps.push(&mut witness_nodes, candidate) {
                        Ok(extended) => extended,
                        Err(()) => {
                            return settled(
                                ExactProbBuildIssue::Limit {
                                    limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                                    value: limits.document.storage_bytes,
                                },
                                subject,
                                exec,
                            )
                        }
                    };
                    next.push((post, extended));
                }
            }
            partials = next;
        }
        let mut uses = Vec::new();
        let use_count_len = witness_nodes.len();
        let use_count_bytes = use_count_len.saturating_mul(std::mem::size_of::<usize>());
        if let Err(issue) = reserve_witness_storage(
            &mut producer_storage,
            use_count_bytes,
            limits,
            cancel,
        ) {
            return settled(*issue, subject, exec);
        }
        if uses.try_reserve_exact(use_count_len).is_err() {
            return settled(
                ExactProbBuildIssue::Limit {
                    limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                    value: limits.document.storage_bytes,
                },
                subject,
                exec,
            );
        }
        uses.resize(use_count_len, 0usize);
        for (_, steps) in &partials {
            let mut node = steps.tail;
            let mut traversed = 0usize;
            while let Some(index) = node {
                let Some(current) = witness_nodes.get(index) else {
                    return broken();
                };
                uses[index] = uses[index].saturating_add(1);
                traversed = traversed.saturating_add(1);
                if traversed > steps.len() {
                    return broken();
                }
                node = current.parent;
            }
            if traversed != steps.len() {
                return broken();
            }
        }
        for (_, steps) in partials {
            let mut copied_post_key_bytes = 0usize;
            let mut node = steps.tail;
            while let Some(index) = node {
                let Some(current) = witness_nodes.get(index) else {
                    return broken();
                };
                if uses[index] > 1 {
                    let Some(step) = current.value.as_ref() else {
                        return broken();
                    };
                    copied_post_key_bytes = copied_post_key_bytes
                        .saturating_add(step.post_key.as_bytes().len());
                }
                node = current.parent;
            }
            if let Err(issue) = reserve_witness_storage(
                &mut producer_storage,
                steps
                    .len()
                    .saturating_mul(
                        std::mem::size_of::<ProbabilityWitnessStep>()
                            .saturating_add(std::mem::size_of::<&ProbabilityWitnessStep>()),
                    )
                    .saturating_add(copied_post_key_bytes),
                limits,
                cancel,
            ) {
                return settled(*issue, subject, exec);
            }
            let copied = match steps.copy_or_move_ordered(
                &mut witness_nodes,
                &uses,
                limits.document.storage_bytes,
                |step| copy_probability_witness_step(exec, step),
                Ok,
            ) {
                Ok(steps) => steps,
                Err(error) => return document_failure_at_claim(error, subject, claim, exec),
            };
            paths.push(ProbabilityWitnessPath { steps: copied });
        }
    }
    if monitor.is_some() || measure {
        retain_represented_scheduler_choices(&initial_key, &paths, &residual_used, &mut scheduler);
    }
    let mut witness = ProbabilisticCounterexample {
        item: item.clone(),
        binding: binding.cloned(),
        instance: match activation_reference(system, claim, &product.states[initial.index()], exec)
        {
            Ok(instance) => instance,
            Err(error) => return document_failure(error, subject, exec),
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
    drop(evidence);
    let Some(checker) = checker else {
        return unchecked_probability_output(witness, claim, system, &spelled_scheduler, exec);
    };
    let checking = super::AnalyzePhase::IndependentChecking.begin(phases);
    let checked = checker.replay_witness(
        &item,
        &witness,
        accounting::replay(accounting, limits),
        cancel,
    );
    drop(checking);
    finish_replay(
        checked,
        claim,
        system,
        ReplayWitness {
            witness: &witness,
            scheduler: &spelled_scheduler,
        },
        limits,
        subject,
        cancel,
        exec,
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

/// The initial state when there is exactly one, for a producer route that
/// does not support several; each caller reports its own refusal.
fn single_initial<T>(initials: &[T]) -> Option<&T> {
    match initials {
        [only] => Some(only),
        _ => None,
    }
}

/// The checker's own subject over the package `simulation` is over
/// (FR-1051 "No producer objects"): the producer hands the checker the
/// package and the request's inputs, and the checker builds its own
/// `ModelSystem` from them. The source route builds from the checked package,
/// the package route from the admitted package's owner; `None` when the
/// request is over neither.
///
/// The build runs under the route context as the producer's own admission
/// does, and the caller settles its failure as it settles that admission's.
pub(super) fn check_subject<'p>(
    simulation: &ModelSimulationRequest<'p>,
    exec: &ItemExec<'_>,
) -> Option<Result<ProbabilityCheckSubject<'p>, AdmissionFailure>> {
    let input = ProbabilitySubjectInput {
        packages: simulation.packages,
        snapshots: simulation.snapshots,
        initial: simulation.initial.clone(),
        universes: simulation.universes.clone(),
        limits: simulation.limits,
    };
    let mut context = exec.ctx_mut();
    if let Some(package) = simulation.source_package() {
        return Some(
            ProbabilityCheckSubject::from_checked(package, input, &mut context)
                .map(|subject| subject.with_evidence_mode(exec.evidence_mode())),
        );
    }
    let owner = simulation.input.package_owner()?;
    Some(
        ProbabilityCheckSubject::from_package(owner, input, &mut context)
            .map(|subject| subject.with_evidence_mode(exec.evidence_mode())),
    )
}

fn optional_check_subject<'a>(
    simulation: &ModelSimulationRequest<'a>,
    exec: &ItemExec<'_>,
) -> Step<Option<ProbabilityCheckSubject<'a>>> {
    if !exec.evidence_mode().is_checked() {
        return Ok(None);
    }
    match check_subject(simulation, exec) {
        Some(Ok(checker)) => Ok(Some(checker)),
        Some(Err(error)) => stop(build_refusal(
            ProductRefusal::admission(error),
            SubjectLimits {
                expansion: simulation.limits.expansion,
                meter: exec.bounds().limits(),
            },
            exec,
        )),
        None => stop(broken()),
    }
}

/// The report a witness replay settles: refuted on a reproduction, otherwise
/// the typed reason it did not.
#[implements("FR-940-AC-61")]
fn refuted_output(
    token: Box<ReproducedProbabilityWitness>,
    wire: ProbabilityWire,
    system: &ModelSystem<'_>,
    cancel: &Cancel,
    exec: &ItemExec<'_>,
) -> EngineReport {
    let output = match &wire {
        Ok(wire) => match super::reference_output::with_system(
            system,
            exec.bounds(),
            exec.storage(),
            |scope| {
                scope.retain_output(wire, fsl_replay::ReferenceOutputKind::ProbabilisticWitness)
            },
        ) {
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

fn unchecked_probability_output(
    witness: NativeProbabilityWitness,
    claim: fsl_replay::ClaimRef<'_>,
    system: &ModelSystem<'_>,
    scheduler: &[(
        fsl_eval::simulation::StateKey,
        fsl_eval::simulation::model::ScheduledIdentity,
    )],
    exec: &ItemExec<'_>,
) -> EngineReport {
    let input = system.input();
    let bound = match fsl_replay::shared_wire::ProbabilisticBound::of_claim(
        claim.form(),
        exec.bounds(),
        exec.storage(),
    ) {
        Ok(Some(bound)) => bound,
        Ok(None) => return not_yet(NOT_YET),
        Err(stop) => {
            return match exec.fail(stop) {
                Fail::Stopped(record) => stopped(&record),
                Fail::Kernel(_) => broken(),
            }
        }
    };
    let state_key = |state: &fsl_eval::simulation::model::ModelSimState| {
        system
            .state_key(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &exec.ctx(),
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
        &witness,
        &bound,
        &value_schema,
        &state_key,
        scheduler,
    );
    native_witness_output(witness, wire, system, exec)
}

fn native_witness_output(
    witness: NativeProbabilityWitness,
    wire: ProbabilityWire,
    system: &ModelSystem<'_>,
    exec: &ItemExec<'_>,
) -> EngineReport {
    let output = match &wire {
        Ok(wire) => match super::reference_output::with_system(
            system,
            exec.bounds(),
            exec.storage(),
            |scope| {
                scope.retain_output(wire, fsl_replay::ReferenceOutputKind::ProbabilisticWitness)
            },
        ) {
            Ok(output) => output,
            Err(cause) => return EngineReport::Refused(Refusal::ReferenceOutput(Box::new(cause))),
        },
        Err(_) => None,
    };
    EngineReport::Exact(Box::new(ExactReport::NativeRefuted {
        witness: Box::new(witness),
        wire,
        output,
    }))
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
    claim: fsl_replay::ClaimRef<'_>,
    system: &ModelSystem<'_>,
    evidence: ReplayWitness<'_>,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    subject: SubjectLimits<'_>,
    cancel: &Cancel,
    exec: &ItemExec<'_>,
) -> EngineReport {
    let ReplayWitness {
        witness,
        scheduler: spelled_scheduler,
    } = evidence;
    match replayed {
        Ok(ProbabilityWitnessReplay::Reproduced(token)) => {
            let input = system.input();
            let bound = match fsl_replay::shared_wire::ProbabilisticBound::of_claim(
                claim.form(),
                exec.bounds(),
                exec.storage(),
            ) {
                Ok(Some(bound)) => bound,
                Ok(None) => return not_yet(NOT_YET),
                Err(stop) => {
                    return match exec.fail(stop) {
                        Fail::Stopped(record) => stopped(&record),
                        Fail::Kernel(_) => broken(),
                    }
                }
            };
            let state_key = |state: &fsl_eval::simulation::model::ModelSimState| {
                system
                    .state_key(
                        state,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        &exec.ctx(),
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
            refuted_output(token, wire, system, cancel, exec)
        }
        Ok(ProbabilityWitnessReplay::Parity) => {
            EngineReport::Exact(Box::new(ExactReport::ReplayParity))
        }
        Err(ProbabilityWitnessError::Subject(error)) => {
            build_refusal(ProductRefusal::admission(*error), subject, exec)
        }
        Err(ProbabilityWitnessError::Build(issue)) => settled(*issue, subject, exec),
        Err(ProbabilityWitnessError::CertificateRejected(rejection)) => checked_report(
            Ok(ExactProbabilityCertificateCheck::Rejected(rejection)),
            ExactProbabilityCertificate { values: Vec::new() },
            None,
            None,
            subject,
            exec,
        ),
        Err(ProbabilityWitnessError::Refused) => {
            EngineReport::Exact(Box::new(ExactReport::ReplayRefused))
        }
        Err(ProbabilityWitnessError::Limit { limit, value }) => {
            settled(ExactProbBuildIssue::Limit { limit, value }, subject, exec)
        }
        Err(ProbabilityWitnessError::Stopped(record)) => stopped(&record),
        Err(ProbabilityWitnessError::Kernel(stop)) => match exec.fail(*stop) {
            Fail::Stopped(record) => stopped(&record),
            Fail::Kernel(_) => broken(),
        },
        Err(ProbabilityWitnessError::Graph(error)) => {
            graph_failure_at_claim(error, limits, subject, Some(claim), exec)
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
    exec: &ItemExec<'_>,
    key_of: &impl Fn(
        &crate::exact_probabilistic::ProbKey,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError>,
) -> Result<fsl_replay::ProductAction, ProbabilityDocumentError> {
    canonical_action_with_keys(system, choice, &|target| {
        for state in &product.states {
            exec.poll().map_err(ProbabilityDocumentError::Stopped)?;
            if state == target {
                return key_of(state);
            }
        }
        Err(ProbabilityDocumentError::Malformed)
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
    value: ValueLimits,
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
                value,
                None,
                Some(&tamper),
                None,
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
    checker: Option<&ProbabilityCheckSubject<'_>>,
    claim: fsl_replay::ClaimRef<'_>,
    product: &ProbProduct,
    policy: &[Option<usize>],
    initial: crate::exact_probabilistic::ProbStateId,
    bound: &Bound,
    binding: Option<&ObjectReference>,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    cancel: &Cancel,
    subject: SubjectLimits<'_>,
    tamper: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
    exec: &ItemExec<'_>,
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
        Bound::AtMost(threshold) => match arithmetic::owned_copy(exec, threshold) {
            Ok(value) => value,
            Err(Fail::Stopped(record)) => return stopped(&record),
            Err(Fail::Kernel(_)) => return broken(),
        },
        Bound::AtLeast(threshold) => {
            let one = match exec.one() {
                Ok(one) => one,
                Err(Fail::Stopped(record)) => return stopped(&record),
                Err(Fail::Kernel(_)) => return broken(),
            };
            let value = match arithmetic::sub(exec, &one, threshold) {
                Ok(value) => value,
                Err(Fail::Stopped(record)) => return stopped(&record),
                Err(Fail::Kernel(_)) => return broken(),
            };
            match arithmetic::owned_copy(exec, &value) {
                Ok(value) => value,
                Err(Fail::Stopped(record)) => return stopped(&record),
                Err(Fail::Kernel(_)) => return broken(),
            }
        }
    };
    let scope = match claim.scheduler() {
        ProbScheduler::Every => WitnessScope::EveryScheduler,
        ProbScheduler::Workload(_) => WitnessScope::Workload,
    };
    let produced = produce_witness_stopping(
        product, policy, scope, initial, &accepting, None, &past, limits, exec,
    );
    let produced = match produced {
        Ok(produced) => produced,
        Err(crate::exact_probabilistic::WitnessError::Limit { limit, value }) => {
            return settled(ExactProbBuildIssue::Limit { limit, value }, subject, exec);
        }
        Err(_) => return broken(),
    };
    let produced = match require_witness(produced) {
        Ok(produced) => produced,
        Err(report) => return *report,
    };
    replay_timed_paths(
        system, checker, claim, product, produced, initial, binding, limits, cancel, subject,
        tamper, exec, accounting,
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
    checker: Option<&ProbabilityCheckSubject<'_>>,
    claim: fsl_replay::ClaimRef<'_>,
    product: &ProbProduct,
    produced: crate::exact_probabilistic::ProducedWitness,
    initial: crate::exact_probabilistic::ProbStateId,
    binding: Option<&ObjectReference>,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    cancel: &Cancel,
    subject: SubjectLimits<'_>,
    tamper: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
    exec: &ItemExec<'_>,
    accounting: &mut accounting::Capture,
) -> EngineReport {
    use crate::exact_probabilistic::ProductAction;
    let item = match crate::engine_kernel::claim_identity::claim_identity(claim) {
        Ok(item) => item,
        Err(error) => return graph_failure_at_claim(error, limits, subject, Some(claim), exec),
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
    let initial_model = match model_initial_state(system, product, initial, exec) {
        Ok(Some(initial)) => initial,
        Ok(None) => return broken(),
        Err(stop) => return EngineReport::Refused(super::items::native_construction(stop)),
    };
    let initial_key = match key_of(initial_state) {
        Ok(key) => key,
        Err(error) => return document_failure_at_claim(error, subject, claim, exec),
    };
    let region = region_walk::is_region_key(&initial_key);
    let mut paths: Vec<ProbabilityWitnessPath> = Vec::with_capacity(produced.paths.len());
    // The search for the operations of a tied instant is bounded by the item's
    // storage and polls its cancellation.
    let mut search_storage = 0u64;
    let mut reserve_storage = |bytes: usize| {
        reserve_witness_storage(&mut search_storage, bytes, limits, cancel)
            .map_err(TimedStepFailure::Issue)
    };
    for path in produced.paths {
        let mut previous_key = initial_key.clone();
        let mut state = initial_model.clone();
        let mut walk = if region {
            match initial_walk(system, claim, &initial_key, &initial_model, exec) {
                Ok(Some(walk)) => Some(walk),
                Ok(None) => return not_yet(NOT_YET),
                Err(failure) => return region_walk_failure(failure, subject, claim, exec),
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
                    return settled(ExactProbBuildIssue::Cancelled(cause), subject, exec);
                }
            }
            let Some(to) = product.states.get(step.to.index()) else {
                return broken();
            };
            let post_key = match key_of(to) {
                Ok(key) => key,
                Err(error) => return document_failure_at_claim(error, subject, claim, exec),
            };
            // A region delay edge has no fixed delay: the realiser gives it the
            // exact delay that puts the threaded valuation in the target region.
            if let Some(walk) = walk.as_ref() {
                match walk.elapsed_of(
                    system,
                    claim,
                    &state,
                    realised_action,
                    &post_key,
                    &step.elapsed,
                    exec,
                ) {
                    Ok(Some(elapsed)) => {
                        step.elapsed = match exec.q(elapsed) {
                            Err(failure) => return witness_copy_failure(failure),
                            Ok(elapsed) => elapsed,
                        };
                    }
                    Ok(None) => return not_yet(NOT_YET),
                    Err(failure) => return region_walk_failure(failure, subject, claim, exec),
                }
            }
            let mut stepped = None;
            let choice = match canonical_action(system, product, &step.action, exec, &key_of) {
                Ok(choice) => choice,
                Err(error) => return document_failure_at_claim(error, subject, claim, exec),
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
                            let result = system.actions(&state, &mut *exec.ctx_mut());
                            if let Some(cause) = cancel.tripped() {
                                return settled(
                                    ExactProbBuildIssue::Cancelled(cause),
                                    subject,
                                    exec,
                                );
                            }
                            let actions = match result {
                                Ok(Ok(actions)) => actions,
                                Err(stop) => {
                                    return settled(
                                        ExactProbBuildIssue::Expansion(stop),
                                        subject,
                                        exec,
                                    );
                                }
                                Ok(Err(_)) => return broken(),
                            };
                            let draws = actions
                                .into_iter()
                                .filter(|action| action.identity.eq(ran))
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
                                    // An unencodable successor is not the wanted
                                    // state; a stopped encoding ends the replay.
                                    let reaches = found.is_none()
                                        && match system.state_key(
                                            &post,
                                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                                            &mut *exec.ctx_mut(),
                                        ) {
                                            Ok(key) => serde_json::from_slice(&key.0)
                                                .ok()
                                                .is_some_and(|discrete: serde_json::Value| {
                                                    Some(&discrete) == wanted.as_ref()
                                                }),
                                            Err(fsl_eval::simulation::StateKeyError::Stopped(
                                                stop,
                                            )) => {
                                                return document_failure_at_claim(
            candidate::stop_error(&exec.ctx(), stop),
                                                    subject,
                                                    claim,
                                                    exec,
                                                );
                                            }
                                            Err(fsl_eval::simulation::StateKeyError::NotAStop(
                                                stop,
                                            )) => {
                                                return document_failure_at_claim(
                                                    candidate::stop_error(&exec.ctx(), stop.0),
                                                    subject,
                                                    claim,
                                                    exec,
                                                );
                                            }
                                            Err(fsl_eval::simulation::StateKeyError::Encoding(
                                                _,
                                            )) => false,
                                        };
                                    if reaches {
                                        let random = match copy_witness_values(&draw.random, exec) {
                                            Ok(random) => random,
                                            Err(failure) => return witness_copy_failure(failure),
                                        };
                                        found = Some((transition.clone(), random, post));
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
                            (runs, Some(transition), Some(random), post, resume)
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
                                &mut reserve_storage,
                                exec,
                                &mut *exec.ctx_mut(),
                            ) {
                                Ok(found) => found,
                                Err(failure) => {
                                    return timed_step_failure(failure, cancel, subject, exec);
                                }
                            };
                            stepped = Some(clocks);
                            if records {
                                let draw = match step.draw.as_ref() {
                                    Some(values) => match copy_witness_values(values, exec) {
                                        Ok(values) => Some(values),
                                        Err(failure) => return witness_copy_failure(failure),
                                    },
                                    None => None,
                                };
                                (runs, transition, draw, post, resume)
                            } else {
                                (None, None, None, post, resume)
                            }
                        }
                    }
                }
                _ => (None, None, None, state.clone(), state.clone()),
            };
            if let Some(walk) = walk.as_mut() {
                match walk.advance(system, claim, &step.elapsed, stepped, &post_key, exec) {
                    Ok(Some(())) => {}
                    Ok(None) => return not_yet(NOT_YET),
                    Err(failure) => return region_walk_failure(failure, subject, claim, exec),
                }
            }
            let next_key = post_key.clone();
            let action = match action
                .map(|identity| {
                    exec.kernel(fsl_replay_base::product_action::copy_identity(
                        identity,
                        exec.bounds(),
                        exec.storage(),
                    ))
                })
                .transpose()
            {
                Ok(action) => action,
                Err(failure) => return witness_copy_failure(failure),
            };
            steps.push(ProbabilityWitnessStep {
                choice,
                action,
                transition,
                draw,
                post: post.clone(),
                post_key,
                resolved: None,
                elapsed: match arithmetic::owned_copy(exec, &step.elapsed) {
                    Ok(elapsed) => elapsed,
                    Err(failure) => return witness_copy_failure(failure),
                },
            });
            state = resume;
            previous_key = next_key;
        }
        // Different given delays can reach the same saturated terminal key.
        // Extraction has already counted their full kernel mass; replay prices
        // that kernel independently and needs one concrete run per key walk.
        // Workload orders can remain distinct runs with the same keys.
        if !matches!(claim.scheduler(), ProbScheduler::Workload(_)) {
            let mut duplicate = false;
            for previous in &paths {
                if let Err(failure) = reserve_storage(0) {
                    return timed_step_failure(failure, cancel, subject, exec);
                }
                if previous.steps.len() != steps.len() {
                    continue;
                }
                let mut same = true;
                for (left, right) in previous.steps.iter().zip(&steps) {
                    if let Err(failure) = reserve_storage(0) {
                        return timed_step_failure(failure, cancel, subject, exec);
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
            Err(error) => return document_failure_at_claim(error, subject, claim, exec),
        };
        let action = match canonical_action(system, product, &entry, exec, &key_of) {
            Ok(action) => action,
            Err(error) => return document_failure_at_claim(error, subject, claim, exec),
        };
        scheduler.push((
            key,
            fsl_replay::ProbabilisticSchedulerChoice::Deterministic(action),
        ));
    }
    scheduler.sort_by(|left, right| left.0.cmp(&right.0));
    let mut witness = ProbabilisticCounterexample {
        item: item.clone(),
        binding: binding.cloned(),
        instance: match activation_reference(system, claim, initial_state, exec) {
            Ok(instance) => instance,
            Err(error) => return document_failure(error, subject, exec),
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
    let Some(checker) = checker else {
        return unchecked_probability_output(witness, claim, system, &[], exec);
    };
    finish_replay(
        checker.replay_witness(
            &item,
            &witness,
            accounting::replay(accounting, limits),
            cancel,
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
        exec,
    )
}

fn region_walk_failure(
    failure: region_walk::WalkFailure,
    subject: SubjectLimits<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    exec: &ItemExec<'_>,
) -> EngineReport {
    match failure {
        region_walk::WalkFailure::Expansion(stop) => {
            EngineReport::Refused(super::items::native_construction(stop))
        }
        region_walk::WalkFailure::Product(refusal) => build_refusal(refusal, subject, exec),
        region_walk::WalkFailure::Arithmetic(Fail::Stopped(record)) => document_failure_at_claim(
            ProbabilityDocumentError::Stopped(record),
            subject,
            claim,
            exec,
        ),
        region_walk::WalkFailure::Arithmetic(Fail::Kernel(stop)) => {
            document_failure(candidate::stop_error(&exec.ctx(), *stop), subject, exec)
        }
    }
}

/// Recover the `on each` object named by the product root for its witness.
#[implements("FR-875-AC-11")]
fn activation_reference(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    state: &crate::exact_probabilistic::ProbKey,
    exec: &ItemExec<'_>,
) -> Result<Option<ObjectReference>, ProbabilityDocumentError> {
    let Some(instance) = state.activation_binding.as_ref() else {
        return Ok(None);
    };
    let Some(value_type) = claim.activation().value_type() else {
        return Err(ProbabilityDocumentError::Malformed);
    };
    let filament_exact::ValueType::Reference(object) = value_type else {
        return Err(ProbabilityDocumentError::Malformed);
    };
    let reference = system
        .written_reference(object.clone(), instance, exec.bounds(), exec.storage())
        .map_err(|record| ProbabilityDocumentError::Stopped(Box::new(record)))?;
    reference
        .map(Some)
        .map_err(|_| ProbabilityDocumentError::Malformed)
}

/// The operation the product edge behind a produced step runs, if it runs one.
/// A race's choice names a representative identity and its edge may only pass
/// time (a drawn delay, a tie's delay), so the edge's own operation is read,
/// never the choice's. The step names its edge: the orders of a workload tie
/// that meet in one state with one weight differ in nothing else.
#[implements("FR-204-AC-38")]
fn step_runs<'a>(
    product: &'a ProbProduct,
    from: crate::exact_probabilistic::ProbStateId,
    step: &crate::exact_probabilistic::ProducedStep,
) -> Option<&'a fsl_eval::simulation::model::ScheduledIdentity> {
    product.outgoing(from).get(step.edge)?.action.as_deref()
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
/// The chains of a tie grow with the subsets of its operations. The storage
/// and cancellation check runs at each expansion, successor and comparison.
#[implements("FR-204-AC-21", "FR-204-AC-38")]
#[allow(clippy::too_many_arguments)]
fn timed_step_for(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    state: &fsl_eval::simulation::model::ModelSimState,
    previous: &ProbabilityProductKey,
    threaded: Option<&fsl_eval::simulation::model::ClockValuation>,
    runs: Option<&[filament_semantic_value::model_transition::ModelTransition]>,
    elapsed: &Rational,
    wanted: Option<&serde_json::Value>,
    reserve_storage: &mut dyn FnMut(usize) -> Result<(), TimedStepFailure>,
    item: &ItemExec<'_>,
    context: &mut EvalContext<'_>,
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
        None => {
            match crate::exact_probabilistic::digital_clock_valuation_with_context(
                system, claim, previous, item, context,
            ) {
                Ok(Some(valuation)) => valuation,
                Ok(None) => return Err(TimedStepFailure::Unbuilt),
                Err(Fail::Stopped(record)) => {
                    return Err(TimedStepFailure::Key(ProbabilityDocumentError::Stopped(
                        record,
                    )))
                }
                Err(Fail::Kernel(stop)) => {
                    return Err(TimedStepFailure::Key(candidate::stop_error(context, *stop)))
                }
            }
        }
    };
    let timed = TimedSystem::for_subject(system, claim.subject(), context)
        .map_err(TimedStepFailure::Subject)?;
    let delayed = valuation
        .delayed(elapsed, item.bounds(), item.storage())
        .map_err(|stop| TimedStepFailure::Key(candidate::stop_error(context, stop)))?;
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
                            context,
                        )
                        .map_err(|error| TimedStepFailure::Key(state_key_failure(context, error)))?
                        .0;
                    let discrete: serde_json::Value =
                        serde_json::from_slice(&key).map_err(|_| TimedStepFailure::Fault)?;
                    if Some(&discrete) == wanted {
                        let state = at.discrete().clone();
                        return Ok(Ok((None, state.clone(), state, at.clocks().clone())));
                    }
                }
                reserve_storage(0)?;
                let steps = timed
                    .steps(&at, context)
                    .map_err(TimedStepFailure::Stopped)?;
                for (step, post) in steps {
                    reserve_storage(0)?;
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
                            context,
                        )
                        .map_err(|error| TimedStepFailure::Key(state_key_failure(context, error)))?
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
                        reserve_storage(0)?;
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
                        reserve_storage(key.len())?;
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
    for clocks in [delayed, valuation] {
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

/// A model state key that did not encode: an encoding refusal keeps its
/// cause, a kernel stop its stop record.
fn state_key_failure(
    exec: &EvalContext<'_>,
    error: fsl_eval::simulation::StateKeyError,
) -> ProbabilityDocumentError {
    match error {
        fsl_eval::simulation::StateKeyError::Encoding(refusal) => {
            ProbabilityDocumentError::KeyEncoding(refusal)
        }
        fsl_eval::simulation::StateKeyError::Stopped(stop) => candidate::stop_error(exec, stop),
        fsl_eval::simulation::StateKeyError::NotAStop(stop) => candidate::stop_error(exec, stop.0),
    }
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
    exec: &ItemExec<'_>,
) -> EngineReport {
    use fsl_eval::simulation::model::TimedStop;
    if let Some(cause) = cancel.tripped() {
        return settled(ExactProbBuildIssue::Cancelled(cause), subject, exec);
    }
    match failure {
        TimedStepFailure::Unbuilt => not_yet(NOT_YET),
        TimedStepFailure::Subject(refusal) => EngineReport::Refused(subject_refusal(&refusal)),
        TimedStepFailure::Stopped(TimedStop::MaxClocks { max_clocks }) => settled(
            ExactProbBuildIssue::Limit {
                limit: ModelCheckLimit::MaxClocks,
                value: max_clocks,
            },
            subject,
            exec,
        ),
        TimedStepFailure::Stopped(TimedStop::Expansion(stop)) => {
            settled(ExactProbBuildIssue::Expansion(stop), subject, exec)
        }
        TimedStepFailure::Stopped(_) => {
            settled(ExactProbBuildIssue::UndecidedSuccessor, subject, exec)
        }
        TimedStepFailure::Key(error) => document_failure(error, subject, exec),
        TimedStepFailure::Issue(issue) => settled(*issue, subject, exec),
        TimedStepFailure::Fault => broken(),
    }
}
include!("exact_threshold_tests.rs");

#[cfg(test)]
mod interval_scalar_tests {
    use super::{interval_scalar_needed, ProbabilityDocumentLimits};

    #[test]
    fn interval_scalar_needed_preserves_exactness_and_conservative_lower_bounds() {
        let (_, _, scale) = ProbabilityDocumentLimits::interval_scalar_setting_with_scale(
            &fsl_replay::ExactProbLimits::default(),
        );
        assert_eq!(
            interval_scalar_needed(filament_exact::Needed::Exact(33), scale),
            filament_exact::Needed::Exact(3)
        );
        assert_eq!(
            interval_scalar_needed(filament_exact::Needed::AtLeast(33), scale),
            filament_exact::Needed::AtLeast(3)
        );
        assert_eq!(
            interval_scalar_needed(filament_exact::Needed::Unrepresentable, scale),
            filament_exact::Needed::AtLeast(u64::MAX / 16 + 1)
        );
    }
}

#[cfg(test)]
mod stop_tests {
    use super::*;
    use crate::test_context::TestRoot;
    use filament_exact::CancelCause;

    fn polled(cause: CancelCause) -> EngineReport {
        let cancel = Cancel::new();
        cancel.cancel(cause);
        let root = TestRoot::with_cancel(&cancel);
        let exec = root.exec();
        let record = exec.poll().expect_err("a cancelled context stops");
        stopped(&record)
    }

    /// A cancelled context settles incomplete, never as a verdict.
    #[test]
    fn a_cancelled_context_settles_cancelled() {
        assert!(matches!(
            polled(CancelCause::Requested),
            EngineReport::Refused(Refusal::Incomplete(IncompleteCause::Stopped { stop })) if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
        ));
    }

    /// An expired deadline settles timed out, never as a verdict.
    #[test]
    fn an_expired_deadline_settles_timed_out() {
        assert!(matches!(
            polled(CancelCause::Deadline),
            EngineReport::Refused(Refusal::Incomplete(IncompleteCause::Stopped { stop })) if stop.cause == fsl_foundation::stop_record::StopCause::Deadline
        ));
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

#[implements(
    "FR-203-AC-18",
    "FR-203-AC-19",
    "FR-203-AC-21",
    "FR-203-AC-22",
    "FR-203-AC-32"
)]
/// A finite-horizon policy only needs entries for represented choices. The
/// unbounded producer retains its continuation policy contract.
fn retain_represented_scheduler_choices(
    initial_key: &ProbabilityProductKey,
    paths: &[ProbabilityWitnessPath],
    residual_used: &BTreeSet<ProbabilityProductKey>,
    scheduler: &mut Vec<(
        ProbabilityProductKey,
        fsl_replay::ProbabilisticSchedulerChoice,
    )>,
) {
    let mut used = BTreeSet::new();
    for path in paths {
        let mut key = initial_key;
        for step in &path.steps {
            used.insert(key.clone());
            key = &step.post_key;
        }
    }
    scheduler.retain(|(key, _)| used.contains(key) || residual_used.contains(key));
}
