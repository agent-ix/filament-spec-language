// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-250 (ADR-026 HY-1 to HY-3): a hybrid solver result settles as an FR-331
//! terminal value. A result settles `proved` only where its method kind makes
//! it sound for its outcome, and that proof is `uncertified` until FR-751's
//! core check accepts the provider's certificate ([`SolverResult::settle_certified`]),
//! which makes the record `certified`. Every other result is
//! `inconclusive` or `incomplete`. A solver result settles `refuted` only
//! through FR-450's exact replay of the trace it reports
//! ([`SolverResult::settle`]), and a provider's own claim about its
//! soundness is never read: [`SolverMethod`] has no such field.

pub(crate) use crate::proof_result::bound_dimension::BoundDimension;
#[cfg(test)]
pub(crate) use crate::proof_result::solver_basis::SolverHorizon;
pub(crate) use crate::proof_result::solver_basis::{
    ClaimHorizon, SolverCoverage, SolverMethod, SolverOutcome, SolverStop,
};
use filament_exact::{Integer, Rational};
use ix_trace_rs::implements;
#[cfg(test)]
use std::collections::BTreeSet;

use crate::certificate::exact_ops::Route as _;
use crate::certificate::{CertificateLocus, CertificateRule};
use crate::hybrid_replay::{
    check_certificate_for, exact_replay_for, static_replay_for, wire_ratio, Acceptance,
    CertificateOutcome, Decisive, ExactReal, ExactRecord, ExactReplay, HybridBounds,
    HybridCertificate, HybridCertificateRule, HybridCheck, HybridCounterexample,
    HybridCounterexampleKind, HybridInput, HybridReplayBounds, HybridReplayRefusal, HybridTrace,
    ProofCoverage, ReplayRecord,
};
use crate::proof_result::{
    Certification, InconclusiveCause, PluginResultRefusal, ProofBasis, SettlementBasis,
    SharedCertificateLocus, TerminalRecord, TerminalValue, UnavailabilityCause,
};
use crate::result::{DisagreementCause, HybridTraceDisagreement};
use fsl_foundation::stop_record::StopRecord;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay_base::result::terminal_data::{IncompleteCause, ModelCheckLimit};
use fsl_semantics::check::CheckedHybridClaim;
use fsl_semantics::check::SourceCheckedGraph;

mod locus;
mod process_request;
mod provider;
pub use crate::hybrid_replay::UnsupportedConstruct;
pub use locus::{hybrid_locus_site, hybrid_locus_wire, hybrid_term_home};
pub use process_request::{
    AdmittedHybridProcessItem, AdmittedHybridProcessRequest, HybridProcessDependency,
    HybridProcessDependencyPackage, HybridProcessItem, HybridProcessPackageContext,
    HybridProcessRequest, HybridProcessRequestRefusal, HybridProcessStage,
};
pub use provider::{
    check_exact_hybrid_plan_certificate, CertificateRead, HybridAnswer, HybridEntryRefusal,
    HybridPlanAnswer, HybridPlanCertificate, HybridPlanSchedule, HybridPlanSolveRequest,
    HybridPlanVerdict, HybridProvider, HybridSolveRequest, HybridVerdict, OptionRefusal,
    PlanCertificateCheck,
};

/// FSpec FR-193's table: whether the method, outcome and coverage form a sound
/// proof triple. The decision stays with the checker (ADR-039).
pub(crate) fn is_sound_for(
    method: SolverMethod,
    outcome: &SolverOutcome,
    coverage: &SolverCoverage,
) -> bool {
    matches!(
        (method, outcome, coverage),
        (
            SolverMethod::DeltaComplete,
            SolverOutcome::Unsat,
            SolverCoverage::Bounded { .. }
        ) | (
            SolverMethod::FlowpipeOutwardRounded,
            SolverOutcome::EnclosureDisjoint,
            SolverCoverage::Bounded { .. }
        ) | (
            SolverMethod::InductiveEnclosure,
            SolverOutcome::EnclosureDisjoint,
            SolverCoverage::Inductive
        )
    )
}

/// Whether `coverage` includes every state a claim can read (FR-250-AC-7).
pub(crate) fn covers(
    coverage: &SolverCoverage,
    claim: &ClaimHorizon,
    meter: &HybridCheck<'_>,
) -> Result<bool, HybridReplayRefusal> {
    Ok(match (coverage, claim) {
        (SolverCoverage::Inductive, _) => true,
        (
            SolverCoverage::Bounded {
                horizon,
                exhaustive,
                ..
            },
            ClaimHorizon::ModelTime(Some(required)),
        ) => {
            meter.compare(horizon.seconds(), required.seconds())? != std::cmp::Ordering::Less
                && exhaustive.contains(&BoundDimension::Time)
        }
        (
            SolverCoverage::Bounded {
                jumps, exhaustive, ..
            },
            ClaimHorizon::ModelSteps(Some(required)),
        ) => *jumps >= *required && (*required == 0 || exhaustive.contains(&BoundDimension::Jumps)),
        (
            SolverCoverage::Bounded { .. },
            ClaimHorizon::ModelTime(None) | ClaimHorizon::ModelSteps(None),
        ) => false,
    })
}

/// A copy of `horizon` under the check's bounds and storage.
fn copy_horizon(
    horizon: &crate::proof_result::solver_basis::SolverHorizon,
    meter: &HybridCheck<'_>,
) -> Result<crate::proof_result::solver_basis::SolverHorizon, HybridReplayRefusal> {
    meter.kernel(|bounds, storage| horizon.checked_copy(bounds, storage))
}

/// A copy of `trace` under the check's bounds and storage.
fn copy_trace(
    trace: &HybridTrace,
    meter: &HybridCheck<'_>,
) -> Result<HybridTrace, HybridReplayRefusal> {
    meter.kernel(|bounds, storage| trace.checked_copy(bounds, storage))
}

/// The clock and horizon of `claim`, copied under the check's bounds.
fn claim_horizon(
    claim: &CheckedHybridClaim,
    meter: &HybridCheck<'_>,
) -> Result<ClaimHorizon, HybridReplayRefusal> {
    meter.kernel(|bounds, storage| ClaimHorizon::of(claim, bounds, storage))
}

/// A coverage decision with the original request and provider.
#[derive(Debug)]
pub struct HybridProofRecord {
    index: RequestIndex,
    plugin: BackendId,
    value: TerminalValue,
}

impl HybridProofRecord {
    /// Consume the decision at settlement.
    pub fn into_parts(self) -> (RequestIndex, BackendId, TerminalValue) {
        (self.index, self.plugin, self.value)
    }

    #[cfg(test)]
    pub(crate) fn value(&self) -> &TerminalValue {
        &self.value
    }

    #[cfg(test)]
    pub(crate) fn backend(&self) -> Option<&BackendId> {
        Some(&self.plugin)
    }
}

/// A trusted plugin proof over a hybrid claim. A bounded solver basis
/// settles `proved` only if it covers every state the claim reads;
/// otherwise its bounds settle `insufficient-horizon` (FR-250-AC-7).
/// Other admitted plugin bases retain their FR-290 settlement.
///
/// # Errors
/// The outer error is the stop of the coverage decision under `bounds`;
/// the inner one refuses the plugin's basis.
#[implements("FR-250-AC-7")]
pub fn hybrid_plugin_proof_record(
    request_index: RequestIndex,
    plugin: BackendId,
    basis: ProofBasis,
    claim: &CheckedHybridClaim,
    bounds: &HybridReplayBounds,
) -> Result<Result<HybridProofRecord, PluginResultRefusal>, HybridReplayRefusal> {
    let meter = HybridCheck::replay(bounds);
    let claim = claim_horizon(claim, &meter)?;
    if let ProofBasis::BoundedSolver {
        horizon,
        jumps,
        exhaustive,
        ..
    } = &basis
    {
        let coverage = SolverCoverage::Bounded {
            horizon: copy_horizon(horizon, &meter)?,
            jumps: *jumps,
            exhaustive: exhaustive.clone(),
        };
        if !covers(&coverage, &claim, &meter)? {
            // The core derives this cause from coverage; the plugin did not claim it.
            let SolverCoverage::Bounded { horizon, .. } = coverage else {
                unreachable!("the coverage was built bounded")
            };
            return Ok(Ok(HybridProofRecord {
                index: request_index,
                plugin,
                value: TerminalValue::Inconclusive(InconclusiveCause::InsufficientHorizon {
                    horizon,
                    jumps: *jumps,
                    exhaustive: exhaustive.clone(),
                }),
            }));
        }
    }
    let value = if matches!(basis, ProofBasis::BoundedSolver { .. }) {
        TerminalValue::Proved {
            basis,
            certification: Certification::Trusted,
        }
    } else {
        match TerminalRecord::from_plugin_proof(request_index, plugin.clone(), basis) {
            Ok(record) => record.into_value(),
            Err(refusal) => return Ok(Err(refusal)),
        }
    };
    Ok(Ok(HybridProofRecord {
        index: request_index,
        plugin,
        value,
    }))
}

/// A provider's result (FR-250 Inputs).
#[derive(Debug, Eq, PartialEq)]
pub struct SolverResult {
    /// The kind of method that produced the outcome.
    pub method: SolverMethod,
    /// The outcome.
    pub outcome: SolverOutcome,
    /// The behavior range established by the solver.
    pub coverage: SolverCoverage,
}

impl SolverResult {
    test_support_public!(pub(self),
    /// FR-250's method and coverage map for a checked claim, before any
    /// replay. A sound proof settles `proved` only when its coverage includes
    /// the claim; a sound bounded result that falls short names its actual
    /// bounds. A reported trace is kept unreplayed, so this is private:
    /// [`Self::settle`] admits and replays it first. No provider assertion of
    /// soundness is read.
    fn terminal_value(
        &self,
        claim: &ClaimHorizon,
        meter: &HybridCheck<'_>,
    ) -> Result<TerminalValue, HybridReplayRefusal> {
        Ok(match &self.outcome {
            SolverOutcome::Stopped(SolverStop::Time) => {
                TerminalValue::Incomplete(IncompleteCause::TimedOut)
            }
            SolverOutcome::Stopped(SolverStop::Steps(value)) => {
                TerminalValue::Incomplete(IncompleteCause::Stopped {
                    stop: Box::new(ModelCheckLimit::SolverSteps.stop_record(*value, None)),
                })
            }
            SolverOutcome::NoInitialState => {
                TerminalValue::Inconclusive(InconclusiveCause::NoInitialState)
            }
            outcome if is_sound_for(self.method, outcome, &self.coverage) => match &self.coverage {
                SolverCoverage::Bounded {
                    horizon,
                    jumps,
                    exhaustive,
                } if !covers(&self.coverage, claim, meter)? => {
                    TerminalValue::Inconclusive(InconclusiveCause::InsufficientHorizon {
                        horizon: copy_horizon(horizon, meter)?,
                        jumps: *jumps,
                        exhaustive: exhaustive.clone(),
                    })
                }
                SolverCoverage::Bounded {
                    horizon,
                    jumps,
                    exhaustive,
                } => TerminalValue::Proved {
                    basis: ProofBasis::BoundedSolver {
                        method: self.method,
                        horizon: copy_horizon(horizon, meter)?,
                        jumps: *jumps,
                        exhaustive: exhaustive.clone(),
                    },
                    certification: Certification::Uncertified,
                },
                SolverCoverage::Inductive => TerminalValue::Proved {
                    basis: ProofBasis::InductiveSolver {
                        method: self.method,
                    },
                    certification: Certification::Uncertified,
                },
            },
            outcome => TerminalValue::Inconclusive(InconclusiveCause::SolverInconclusive {
                trace: match outcome.trace() {
                    Some(trace) => Some(Box::new(copy_trace(trace, meter)?)),
                    None => None,
                },
                replay: None,
            }),
        })
    }
    );

    /// FR-250 with FR-450: the map of `Self::terminal_value`, and for a
    /// reported trace its replay against the claim's model in `graph`. The
    /// trace is admitted first (FSpec FR-193 "Hybrid trace"); static replay
    /// keeps its outcome with the trace on the `inconclusive` record, and a
    /// trace exact replay reproduces settles `refuted` with its
    /// counterexample, the only path to `refuted`. A replay that exhausts the
    /// caller's bounds, deadline or cancellation settles `incomplete` with the stop record, with no verdict or
    /// counterexample.
    ///
    /// # Errors
    ///
    /// [`HybridReplayRefusal`] when the trace breaks the correspondence
    /// rules, or the claim's model or a called function cannot be read.
    pub fn settle(
        &self,
        graph: &SourceCheckedGraph,
        claim: &CheckedHybridClaim,
        bounds: HybridBounds<'_>,
    ) -> Result<HybridSettlement, HybridReplayRefusal> {
        self.settle_certified(graph, claim, None, bounds)
    }

    /// [`Self::settle`] with the provider's FSpec FR-652 `certificate`
    /// (FR-751): a proof whose certificate the core accepts settles
    /// `certified`, and a trace exact replay cannot decide refutes through an
    /// accepted `validated-witness`.
    ///
    /// # Errors
    ///
    /// As [`Self::settle`], and a fault of the checked model.
    pub fn settle_certified(
        &self,
        graph: &SourceCheckedGraph,
        claim: &CheckedHybridClaim,
        certificate: Option<&HybridCertificate>,
        bounds: HybridBounds<'_>,
    ) -> Result<HybridSettlement, HybridReplayRefusal> {
        self.settle_certified_for(HybridInput::source(graph, claim)?, certificate, bounds)
    }

    /// Settle the solver result through the original checkers over a selected input.
    #[implements("FR-447-AC-20", "FR-751-AC-1", "FR-751-AC-8")]
    pub fn settle_certified_for(
        &self,
        input: HybridInput<'_>,
        certificate: Option<&HybridCertificate>,
        bounds: HybridBounds<'_>,
    ) -> Result<HybridSettlement, HybridReplayRefusal> {
        self.settle_certified_for_with_record(input, certificate, bounds, true)
    }

    /// [`Self::settle_certified_for`] without retaining a portable certificate
    /// record. Certificate parsing and every check needed to establish the
    /// result still run; only `CertificateRecord` construction is omitted.
    #[implements("FR-750-AC-26", "FR-751-AC-11")]
    pub fn settle_certified_for_with_record(
        &self,
        input: HybridInput<'_>,
        certificate: Option<&HybridCertificate>,
        bounds: HybridBounds<'_>,
        retain_certificate_record: bool,
    ) -> Result<HybridSettlement, HybridReplayRefusal> {
        let meter = HybridCheck::replay(bounds.replay);
        let value = match claim_horizon(input.claim(), &meter)
            .and_then(|claim| self.terminal_value(&claim, &meter))
        {
            Ok(value) => value,
            Err(HybridReplayRefusal::Stopped { stop }) => {
                return Ok(HybridSettlement::without_counterexample(stopped_value(
                    stop,
                )));
            }
            Err(refusal) => return Err(refusal),
        };
        let Some(trace) = self.outcome.trace() else {
            let mut settled = HybridSettlement::without_counterexample(value);
            if let Some(certificate) = certificate {
                self.certify_proof(
                    input,
                    certificate,
                    &mut settled,
                    bounds,
                    retain_certificate_record,
                )?;
            }
            return Ok(settled);
        };
        if !matches!(
            value,
            TerminalValue::Inconclusive(InconclusiveCause::SolverInconclusive { .. })
        ) {
            let mut settled = HybridSettlement::without_counterexample(value);
            if retain_certificate_record {
                settled.certificate = certificate.map(CertificateRecord::unchecked);
            }
            return Ok(settled);
        }
        let exhausted =
            |stop: Box<StopRecord>| HybridSettlement::without_counterexample(stopped_value(stop));
        let static_outcome = match static_replay_for(input, trace, bounds.replay) {
            Ok(outcome) => outcome,
            Err(HybridReplayRefusal::Stopped { stop }) => return Ok(exhausted(stop)),
            Err(refusal) => return Err(refusal),
        };
        let exact = match exact_replay_for(input, trace, bounds.replay) {
            Ok(ExactReplay::Reproduced(counterexample)) => {
                return Ok(HybridSettlement {
                    value: TerminalValue::Refuted,
                    counterexample: Some(*counterexample),
                    certificate: retain_certificate_record
                        .then(|| certificate.map(CertificateRecord::unchecked))
                        .flatten(),
                });
            }
            Ok(ExactReplay::NotReproduced { at, check }) => {
                Some(ExactRecord::NotReproduced { at, check })
            }
            Ok(ExactReplay::NotExact) => Some(ExactRecord::NotExact),
            Err(HybridReplayRefusal::Stopped { stop }) => return Ok(exhausted(stop)),
            Err(refusal) => return Err(refusal),
        };
        let mut record = retain_certificate_record
            .then(|| certificate.map(CertificateRecord::unchecked))
            .flatten();
        if matches!(exact, Some(ExactRecord::NotExact)) {
            match run_witness(input, certificate, trace, bounds)? {
                Witnessed::Absent => {}
                Witnessed::Accepted(decisive) => {
                    return Ok(HybridSettlement {
                        value: TerminalValue::Refuted,
                        counterexample: Some(HybridCounterexample {
                            kind: decisive.kind,
                            trace: copy_trace(trace, &meter)?,
                        }),
                        certificate: retain_certificate_record
                            .then(|| certificate.map(CertificateRecord::accepted))
                            .flatten(),
                    });
                }
                Witnessed::Rejected(at, rule) => {
                    record = if retain_certificate_record {
                        certificate
                            .map(|certificate| {
                                RejectedCertificatePointer::admit(rule, at, bounds)
                                    .map(|at| CertificateRecord::rejected(certificate, rule, at))
                            })
                            .transpose()?
                    } else {
                        None
                    };
                }
                Witnessed::Stopped(stop) => {
                    let mut settled = exhausted(stop);
                    settled.certificate = record;
                    return Ok(settled);
                }
            }
        }
        let mut settled = HybridSettlement::without_counterexample(TerminalValue::Inconclusive(
            InconclusiveCause::SolverInconclusive {
                trace: Some(Box::new(copy_trace(trace, &meter)?)),
                replay: Some(Box::new(ReplayRecord {
                    static_outcome,
                    exact,
                })),
            },
        ));
        settled.certificate = record;
        Ok(settled)
    }

    /// Check the certificate of a proof that settled `proved` (FR-750
    /// "Dispatch"): accepted, the item is `certified`; rejected, it settles
    /// `inconclusive`, `certificate-rejected`, and a check a bound, the deadline or a cancellation
    /// stops settles `incomplete`, whoever proved it. An item settled any
    /// other way records its certificate unchecked.
    #[implements("FR-751-AC-1", "FR-751-AC-2", "FR-751-AC-8")]
    fn certify_proof(
        &self,
        input: HybridInput<'_>,
        certificate: &HybridCertificate,
        settled: &mut HybridSettlement,
        bounds: HybridBounds<'_>,
        retain_certificate_record: bool,
    ) -> Result<(), HybridReplayRefusal> {
        if retain_certificate_record {
            settled.certificate = Some(CertificateRecord::unchecked(certificate));
        }
        let TerminalValue::Proved { certification, .. } = &mut settled.value else {
            return Ok(());
        };
        let coverage = match &self.coverage {
            SolverCoverage::Bounded {
                horizon,
                jumps,
                exhaustive,
            } => Some(ProofCoverage {
                horizon: HybridCheck::certificate(bounds.check).copy(horizon.seconds())?,
                jumps: *jumps,
                exhaustive: exhaustive.clone(),
            }),
            SolverCoverage::Inductive => None,
        };
        let outcome = match check_certificate_for(
            input,
            certificate,
            coverage.as_ref(),
            None,
            bounds.check,
        ) {
            Ok(outcome) => outcome,
            Err(HybridReplayRefusal::Stopped { stop }) => {
                settled.value = stopped_value(stop);
                return Ok(());
            }
            Err(refusal) => return Err(refusal),
        };
        match outcome {
            CertificateOutcome::Accepted(_) => {
                *certification = Certification::Certified;
                if retain_certificate_record {
                    settled.certificate = Some(CertificateRecord::accepted(certificate));
                }
            }
            CertificateOutcome::Rejected(rejection) => {
                let rule = rejection.rule;
                let at = RejectedCertificatePointer::admit(rule, rejection.at, bounds)?;
                settled.value =
                    TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
                        rule: CertificateRule::Hybrid(rule),
                        at: at.0.clone(),
                    });
                if retain_certificate_record {
                    settled.certificate = Some(CertificateRecord::rejected(certificate, rule, at));
                }
            }
        }
        Ok(())
    }

    /// The FSpec FR-243 basis the result settles with: `closed-scope` for a
    /// proof within its horizon and jump bound, `unsettled` for an
    /// inconclusive result, `unavailable` for a stopped solver.
    ///
    /// # Errors
    /// The stop of copying the claim's horizon or of the coverage decision
    /// under `bounds`.
    pub fn settlement_basis(
        &self,
        claim: &CheckedHybridClaim,
        bounds: &HybridReplayBounds,
    ) -> Result<SettlementBasis, HybridReplayRefusal> {
        let meter = HybridCheck::replay(bounds);
        self.basis(&claim_horizon(claim, &meter)?, &meter)
    }

    test_support_public!(pub(self),
    /// Project the settlement basis for a fixture claim horizon.
    fn basis(
        &self,
        claim: &ClaimHorizon,
        meter: &HybridCheck<'_>,
    ) -> Result<SettlementBasis, HybridReplayRefusal> {
        Ok(match &self.outcome {
            SolverOutcome::Stopped(_) => SettlementBasis::Unavailable,
            outcome
                if is_sound_for(self.method, outcome, &self.coverage)
                    && covers(&self.coverage, claim, meter)? =>
            {
                SettlementBasis::ClosedScope
            }
            _ => SettlementBasis::Unsettled,
        })
    }
    );
}

/// FR-250: a hybrid item (its FR-331 `requirements` member holds
/// `hybrid-dynamics`) whose negotiated candidate set (FR-075, with
/// `candidate_count` backends) is empty settles `unsupported`,
/// `unsupported-requested-capability`. `None` for an item without the
/// requirement, or when a candidate exists and the item is the provider's to
/// settle. Negotiation itself is the caller's (FR-057); this is the map from
/// its empty set to the item's terminal value.
pub fn settle_hybrid_candidates(
    requirements: &[&str],
    candidate_count: usize,
) -> Option<TerminalValue> {
    (requirements.contains(&"hybrid-dynamics") && candidate_count == 0).then_some(
        TerminalValue::Unsupported(UnavailabilityCause::HybridProviderAbsent),
    )
}

/// What settling a provider's result produced: the terminal value and, when
/// FR-450's exact replay reproduced the reported trace, the item's
/// counterexample (one `counterexamples` entry).
///
/// ```compile_fail,E0616
/// use fsl_replay_certificate_check::hybrid::HybridSettlement;
/// use fsl_replay_base::proof_result::TerminalValue;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn replace(mut result: HybridSettlement) { result.value = TerminalValue::Refuted; }
/// ```
///
/// ```compile_fail,E0451
/// use fsl_replay_certificate_check::hybrid::HybridSettlement;
/// use fsl_replay_base::proof_result::TerminalValue;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn supplied() -> HybridSettlement {
///     HybridSettlement { value: TerminalValue::Refuted, counterexample: None, certificate: None }
/// }
/// ```
///
/// ```
/// use fsl_replay_certificate_check::hybrid::HybridSettlement;
/// use fsl_replay_base::proof_result::TerminalValue;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn observe(result: &HybridSettlement) -> &TerminalValue { result.value() }
/// ```
#[derive(Debug)]
pub struct HybridSettlement {
    /// The terminal value.
    pub(crate) value: TerminalValue,
    /// The reproduced trace; `Some` exactly when `value` is `Refuted`.
    pub(crate) counterexample: Option<HybridCounterexample>,
    /// The provider's certificate and what the core did with it (FR-621).
    pub(crate) certificate: Option<CertificateRecord>,
}

/// The FR-621 `certificate.checker` spelling of FR-751's hybrid certificate
/// checker.
pub const HYBRID_CERTIFICATE_CHECKER: &str = "hybrid-interval-certificate";

/// What the core did with a provider's certificate (FSpec FR-652
/// "Settlement"): the certificate as returned, and its outcome.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CertificateRecord {
    /// The certificate exactly as the provider returned it.
    pub form: serde_json::Value,
    /// The certificate's `type`.
    pub kind: &'static str,
    /// The check's outcome.
    pub outcome: CertificateStatus,
}

/// The outcome of FR-751's check of a certificate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CertificateStatus {
    /// The settlement does not rest on the certificate, so it was not checked.
    Unchecked,
    /// Every rule of its form passed.
    Accepted,
    /// The first failing rule and its pointer.
    Rejected {
        /// The rule.
        rule: HybridCertificateRule,
        /// The pointer, rooted at `/certificate`.
        at: RejectedCertificatePointer,
    },
}

impl CertificateRecord {
    fn with(certificate: &HybridCertificate, outcome: CertificateStatus) -> Self {
        Self {
            form: certificate.raw().clone(),
            kind: certificate.form(),
            outcome,
        }
    }

    fn unchecked(certificate: &HybridCertificate) -> Self {
        Self::with(certificate, CertificateStatus::Unchecked)
    }

    fn accepted(certificate: &HybridCertificate) -> Self {
        Self::with(certificate, CertificateStatus::Accepted)
    }

    fn rejected(
        certificate: &HybridCertificate,
        rule: HybridCertificateRule,
        at: RejectedCertificatePointer,
    ) -> Self {
        Self::with(certificate, CertificateStatus::Rejected { rule, at })
    }
}

/// One original hybrid certificate pointer shared by the record and result.
#[derive(Debug)]
pub struct RejectedCertificatePointer(SharedCertificateLocus);

impl Clone for RejectedCertificatePointer {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl PartialEq for RejectedCertificatePointer {
    fn eq(&self, other: &Self) -> bool {
        self.as_str() == other.as_str()
    }
}

impl Eq for RejectedCertificatePointer {}

impl RejectedCertificatePointer {
    fn admit(
        rule: HybridCertificateRule,
        at: String,
        bounds: HybridBounds<'_>,
    ) -> Result<Self, HybridReplayRefusal> {
        let check = HybridCheck::certificate(bounds.check);
        SharedCertificateLocus::try_new(
            CertificateLocus::CertificatePointer(at),
            check.bounds(),
            check.storage(),
        )
        .map(Self)
        .map_err(|(locus, failure)| {
            let CertificateLocus::CertificatePointer(at) = locus else {
                unreachable!("retention returns the original certificate pointer");
            };
            HybridReplayRefusal::CertificateRetention {
                rejection: crate::hybrid_replay::Rejection { rule, at },
                failure,
            }
        })
    }

    /// The original pointer rooted at `/certificate`.
    pub fn as_str(&self) -> &str {
        let CertificateLocus::CertificatePointer(at) = self.0.as_locus() else {
            unreachable!("only certificate pointers construct this view");
        };
        at
    }
}

/// What checking a witness decided.
enum Witnessed {
    /// No witness to check.
    Absent,
    Accepted(Box<Decisive>),
    Rejected(String, HybridCertificateRule),
    /// A bound, the deadline or a cancellation stopped the check.
    Stopped(Box<StopRecord>),
}

#[ix_trace_rs::string_edge]
fn run_witness(
    input: HybridInput<'_>,
    certificate: Option<&HybridCertificate>,
    trace: &HybridTrace,
    bounds: HybridBounds<'_>,
) -> Result<Witnessed, HybridReplayRefusal> {
    let Some(certificate) = certificate else {
        return Ok(Witnessed::Absent);
    };
    if certificate.form() != "validated-witness" {
        return Ok(Witnessed::Absent);
    }
    let outcome = match check_certificate_for(input, certificate, None, Some(trace), bounds.check) {
        Ok(outcome) => outcome,
        Err(HybridReplayRefusal::Stopped { stop }) => return Ok(Witnessed::Stopped(stop)),
        Err(refusal) => return Err(refusal),
    };
    Ok(match outcome {
        CertificateOutcome::Accepted(Acceptance::Witness(decisive)) => {
            Witnessed::Accepted(decisive)
        }
        CertificateOutcome::Accepted(Acceptance::Proof) => Witnessed::Absent,
        CertificateOutcome::Rejected(rejection) => {
            Witnessed::Rejected(rejection.at, rejection.rule)
        }
    })
}

/// The value of an item a bound, the deadline or a cancellation stopped: it
/// settles `incomplete` with the stop record and never a verdict.
fn stopped_value(stop: Box<StopRecord>) -> TerminalValue {
    TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
}

impl HybridSettlement {
    /// The unchanged native settlement observation.
    #[implements("FR-289-AC-3")]
    pub fn value(&self) -> &TerminalValue {
        &self.value
    }

    /// The counterexample established by the native replay or witness check.
    #[implements("FR-289-AC-3")]
    pub fn counterexample(&self) -> Option<&HybridCounterexample> {
        self.counterexample.as_ref()
    }

    /// The original provider certificate and native check outcome.
    #[implements("FR-289-AC-3")]
    pub fn certificate(&self) -> Option<&CertificateRecord> {
        self.certificate.as_ref()
    }

    /// Give up the closed result as observations. These parts cannot mint a
    /// terminal record; native issuance accepts only the original request.
    #[implements("FR-289-AC-3")]
    pub fn into_observations(
        self,
    ) -> (
        TerminalValue,
        Option<HybridCounterexample>,
        Option<CertificateRecord>,
    ) {
        (self.value, self.counterexample, self.certificate)
    }

    /// Apply the existing registered-provider trust phase before retention.
    /// A shared uncertified proof returns the SAME result unchanged.
    #[implements("FR-290-AC-22")]
    pub fn for_provider_party(
        mut self,
        party: fsl_route::ProviderParty,
    ) -> Result<Self, Box<Self>> {
        if party == fsl_route::ProviderParty::ThirdParty {
            if matches!(&self.value, TerminalValue::Shared(_))
                && matches!(
                    self.value.native_value(),
                    TerminalValue::Proved {
                        certification: Certification::Uncertified,
                        ..
                    }
                )
            {
                return Err(Box::new(self));
            }
            if let TerminalValue::Proved {
                certification: certification @ Certification::Uncertified,
                ..
            } = &mut self.value
            {
                *certification = Certification::Trusted;
            }
        }
        Ok(self)
    }

    fn without_counterexample(value: TerminalValue) -> Self {
        Self {
            value,
            counterexample: None,
            certificate: None,
        }
    }

    /// FR-450: exact-replay a process provider's `refuted` hybrid counterexample.
    /// The provider payload is retained for a replay-parity disagreement.
    pub fn from_provider_counterexample(
        graph: &SourceCheckedGraph,
        claim: &CheckedHybridClaim,
        counterexample: HybridCounterexample,
        bounds: HybridBounds<'_>,
    ) -> Result<Self, HybridReplayRefusal> {
        Self::from_provider_certified_inner(
            HybridInput::source(graph, claim)?,
            counterexample,
            None,
            bounds,
            true,
        )
    }

    /// [`Self::from_provider_counterexample`] with the entry's
    /// `validated-witness`: a trace exact replay cannot decide settles
    /// `refuted` only when FR-751 accepts the witness and the claimed kind
    /// agrees with the kind the witness gives.
    ///
    /// # Errors
    ///
    /// [`HybridReplayRefusal`] when the trace breaks the correspondence
    /// rules, or the claim's model or a called function cannot be read.
    pub fn from_provider_certified(
        graph: &SourceCheckedGraph,
        claim: &CheckedHybridClaim,
        counterexample: HybridCounterexample,
        certificate: Option<&HybridCertificate>,
        bounds: HybridBounds<'_>,
    ) -> Result<Self, HybridReplayRefusal> {
        Self::from_provider_certified_for(
            HybridInput::source(graph, claim)?,
            counterexample,
            certificate,
            bounds,
        )
    }

    /// Reproduce the submitted counterexample and check its certificate over
    /// the selected input independently of the provider.
    #[implements("FR-447-AC-20", "FR-751-AC-1")]
    pub fn from_provider_certified_for(
        input: HybridInput<'_>,
        counterexample: HybridCounterexample,
        certificate: Option<&HybridCertificate>,
        bounds: HybridBounds<'_>,
    ) -> Result<Self, HybridReplayRefusal> {
        Self::from_provider_certified_for_with_record(
            input,
            counterexample,
            certificate,
            bounds,
            true,
        )
    }

    /// [`Self::from_provider_certified_for`] without retaining a portable
    /// certificate record. Exact replay and any witness check that determines
    /// the result remain active.
    #[implements("FR-750-AC-26", "FR-751-AC-11")]
    pub fn from_provider_certified_for_with_record(
        input: HybridInput<'_>,
        counterexample: HybridCounterexample,
        certificate: Option<&HybridCertificate>,
        bounds: HybridBounds<'_>,
        retain_certificate_record: bool,
    ) -> Result<Self, HybridReplayRefusal> {
        Self::from_provider_certified_inner(
            input,
            counterexample,
            certificate,
            bounds,
            retain_certificate_record,
        )
    }

    fn from_provider_certified_inner(
        input: HybridInput<'_>,
        counterexample: HybridCounterexample,
        certificate: Option<&HybridCertificate>,
        bounds: HybridBounds<'_>,
        retain_certificate_record: bool,
    ) -> Result<Self, HybridReplayRefusal> {
        let exhausted = |stop: Box<StopRecord>| Self::without_counterexample(stopped_value(stop));
        let unchecked = retain_certificate_record
            .then(|| certificate.map(CertificateRecord::unchecked))
            .flatten();
        let settle = |value, certificate| Self {
            value,
            counterexample: None,
            certificate,
        };
        let not_reproduced = |counterexample: HybridCounterexample| {
            TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(
                DisagreementCause::HybridTrace(HybridTraceDisagreement::NotReproduced {
                    counterexample: Box::new(counterexample),
                }),
            ))
        };
        match exact_replay_for(input, &counterexample.trace, bounds.replay) {
            Ok(ExactReplay::Reproduced(replayed)) => {
                let agreed = match agrees(&counterexample.kind, &replayed.kind, bounds.replay) {
                    Ok(agreed) => agreed,
                    Err(HybridReplayRefusal::Stopped { stop }) => {
                        let mut settled = exhausted(stop);
                        settled.certificate = unchecked;
                        return Ok(settled);
                    }
                    Err(refusal) => return Err(refusal),
                };
                if agreed {
                    Ok(Self {
                        value: TerminalValue::Refuted,
                        counterexample: Some(counterexample),
                        certificate: unchecked,
                    })
                } else {
                    Ok(settle(not_reproduced(counterexample), unchecked))
                }
            }
            Ok(ExactReplay::NotReproduced { .. }) => {
                Ok(settle(not_reproduced(counterexample), unchecked))
            }
            Ok(ExactReplay::NotExact) => {
                let not_exact = |counterexample: HybridCounterexample| {
                    TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(
                        DisagreementCause::HybridTrace(HybridTraceDisagreement::NotExact {
                            counterexample: Box::new(counterexample),
                        }),
                    ))
                };
                match run_witness(input, certificate, &counterexample.trace, bounds)? {
                    Witnessed::Absent => Ok(settle(not_exact(counterexample), unchecked)),
                    Witnessed::Accepted(decisive) => {
                        let record = retain_certificate_record
                            .then(|| certificate.map(CertificateRecord::accepted))
                            .flatten();
                        let agreed =
                            match witness_agrees(&counterexample.kind, &decisive, bounds.replay) {
                                Ok(agreed) => agreed,
                                Err(HybridReplayRefusal::Stopped { stop }) => {
                                    let mut settled = exhausted(stop);
                                    settled.certificate = record;
                                    return Ok(settled);
                                }
                                Err(refusal) => return Err(refusal),
                            };
                        if agreed {
                            Ok(Self {
                                value: TerminalValue::Refuted,
                                counterexample: Some(HybridCounterexample {
                                    kind: decisive.kind,
                                    trace: counterexample.trace,
                                }),
                                certificate: record,
                            })
                        } else {
                            Ok(settle(not_exact(counterexample), record))
                        }
                    }
                    Witnessed::Rejected(at, rule) => {
                        let record = if retain_certificate_record {
                            certificate
                                .map(|certificate| {
                                    RejectedCertificatePointer::admit(rule, at, bounds).map(|at| {
                                        CertificateRecord::rejected(certificate, rule, at)
                                    })
                                })
                                .transpose()?
                        } else {
                            None
                        };
                        Ok(settle(not_exact(counterexample), record))
                    }
                    Witnessed::Stopped(stop) => {
                        let mut settled = exhausted(stop);
                        settled.certificate = unchecked;
                        Ok(settled)
                    }
                }
            }
            Err(HybridReplayRefusal::Stopped { stop }) => {
                let mut settled = exhausted(stop);
                settled.certificate = unchecked;
                Ok(settled)
            }
            Err(refusal) => Err(refusal),
        }
    }
}

/// FSpec FR-652 "Settlement": a provider's claimed kind agrees with the kind
/// its accepted witness gives when both are `formula`, or both are
/// `undefined-evaluation` with equal position, locus and cause and a claimed
/// time interval that contains the decisive reading's instants.
#[doc(hidden)]
pub fn witness_agrees(
    claimed: &HybridCounterexampleKind,
    decisive: &Decisive,
    bounds: &HybridReplayBounds,
) -> Result<bool, HybridReplayRefusal> {
    let meter = HybridCheck::replay(bounds);
    Ok(match (claimed, &decisive.kind) {
        (HybridCounterexampleKind::Formula, HybridCounterexampleKind::Formula) => true,
        (
            HybridCounterexampleKind::UndefinedEvaluation {
                at: claim,
                cause: claim_cause,
            },
            HybridCounterexampleKind::UndefinedEvaluation {
                at: found,
                cause: found_cause,
            },
        ) => {
            let (lower, upper) = if let Some(interval) = &claim.time_interval {
                (&interval.lower, &interval.upper)
            } else {
                match &claim.time {
                    ExactReal::Rational(point) => (point, point),
                    ExactReal::Root(root) => (root.lower(), root.upper()),
                }
            };
            claim.state == found.state
                && claim.locus == found.locus
                && claim_cause == found_cause
                && meter.compare(lower, &decisive.time.lower)? != std::cmp::Ordering::Greater
                && meter.compare(&decisive.time.upper, upper)? != std::cmp::Ordering::Greater
        }
        _ => false,
    })
}

/// FR-750 "Replay refusals": a provider's claimed counterexample kind agrees
/// with the reproduced one when both are `formula`, or both are
/// `undefined-evaluation` with equal position, locus and cause and a claimed
/// time interval that contains the reproduced instant (FSpec FR-364 step 6).
fn agrees(
    claimed: &HybridCounterexampleKind,
    replayed: &HybridCounterexampleKind,
    bounds: &HybridReplayBounds,
) -> Result<bool, HybridReplayRefusal> {
    match (claimed, replayed) {
        (HybridCounterexampleKind::Formula, HybridCounterexampleKind::Formula) => Ok(true),
        (
            HybridCounterexampleKind::UndefinedEvaluation {
                at: claim,
                cause: claim_cause,
            },
            HybridCounterexampleKind::UndefinedEvaluation {
                at: found,
                cause: found_cause,
            },
        ) => {
            let (lower, upper) = if let Some(interval) = &claim.time_interval {
                (&interval.lower, &interval.upper)
            } else {
                match &claim.time {
                    ExactReal::Rational(point) => (point, point),
                    ExactReal::Root(root) => (root.lower(), root.upper()),
                }
            };
            if claim.state != found.state
                || claim.locus != found.locus
                || claim_cause != found_cause
            {
                return Ok(false);
            }
            let meter = HybridCheck::replay(bounds);
            Ok(ExactReal::Rational(meter.copy(lower)?)
                .compare(&found.time, &meter)?
                .is_le()
                && found
                    .time
                    .compare(&ExactReal::Rational(meter.copy(upper)?), &meter)?
                    .is_le())
        }
        _ => Ok(false),
    }
}

/// A request's hybrid solver budget (FR-250, FSpec FR-331 `hybrid.limits`).
///
/// `max_solver_time` is a whole number of seconds: a request value is
/// rounded up, so 1.5 s is 2 s and 0.2 s is 1 s. Each member is positive. A
/// member the request does not set is omitted, and the provider applies the
/// bound its descriptor publishes ([`SolverBudget::resolved`]).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct SolverBudget {
    time_seconds: Option<u64>,
    steps: Option<u64>,
}

/// Why a hybrid budget is refused before any solver consumes it
/// (`invalid_runtime_input`/`invalid-value`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BudgetRefusal {
    /// A budget member that is zero or negative.
    NotPositive(&'static str),
    /// A wire member that is not a whole number.
    NotAWholeNumber(&'static str),
    /// A whole count above the `PositiveCount` maximum, 2^53 - 1.
    OutOfDomain(&'static str),
    /// A member of `hybrid` or `hybrid.limits` the contract does not define.
    UnknownMember(String),
    /// `hybrid`, or its `limits`, is empty or not an object.
    EmptyOrMalformed(&'static str),
    /// Reading the time member stopped under the fixed wire limits.
    Stopped(filament_exact::Stop),
}

/// The largest count a budget member holds (FR-331 `PositiveCount`).
const MAX_COUNT: u64 = (1 << 53) - 1;
const TIME_MEMBER: &str = "max_solver_time";
const STEPS_MEMBER: &str = "max_solver_steps";

impl SolverBudget {
    /// The budget a request sets: `time` in seconds (rounded up to whole
    /// seconds) and `steps`; `None` leaves a member unset.
    pub fn from_request(
        time: Option<&Rational>,
        steps: Option<u64>,
    ) -> Result<Self, BudgetRefusal> {
        let time_seconds = time.map(Self::round_up_seconds).transpose()?;
        if let Some(count) = steps {
            Self::admit_count(count, STEPS_MEMBER)?;
        }
        Ok(Self {
            time_seconds,
            steps,
        })
    }

    fn round_up_seconds(time: &Rational) -> Result<u64, BudgetRefusal> {
        if time.numerator().is_negative() || time.is_zero() {
            return Err(BudgetRefusal::NotPositive(TIME_MEMBER));
        }
        let out_of_domain = BudgetRefusal::OutOfDomain(TIME_MEMBER);
        let whole = |count: u64| match wire_ratio(&Integer::from(count), &Integer::one()) {
            Ok(Some(value)) => Ok(value),
            Ok(None) => Err(out_of_domain.clone()),
            Err(stop) => Err(BudgetRefusal::Stopped(stop)),
        };
        // A request reader has no route context: the order is read under the
        // fixed wire limits.
        let at_least = |a: &Rational, b: &Rational| {
            let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
            match filament_exact::order_numbers(
                filament_exact::OrderingOperator::GreaterOrEqual,
                filament_exact::OrderedOperands::Rationals(a, b),
                bounds,
                storage,
            ) {
                filament_exact::Outcome::Completed(order) => Ok(order),
                filament_exact::Outcome::Stopped(stop) => Err(BudgetRefusal::Stopped(stop)),
            }
        };
        let limit = whole(MAX_COUNT)?;
        if !at_least(&limit, time)? {
            return Err(out_of_domain);
        }
        // The least whole number of seconds at or above `time`.
        let (mut low, mut high) = (1_u64, MAX_COUNT);
        while low < high {
            let middle = low + (high - low) / 2;
            let candidate = whole(middle)?;
            if at_least(&candidate, time)? {
                high = middle;
            } else {
                low = middle + 1;
            }
        }
        Ok(low)
    }

    /// `count`, when it is a `PositiveCount` the member `member` can carry.
    fn admit_count(count: u64, member: &'static str) -> Result<u64, BudgetRefusal> {
        match count {
            0 => Err(BudgetRefusal::NotPositive(member)),
            count if count > MAX_COUNT => Err(BudgetRefusal::OutOfDomain(member)),
            count => Ok(count),
        }
    }

    /// The budget with each member the request leaves unset taking the
    /// caller's bound.
    ///
    /// # Errors
    ///
    /// [`BudgetRefusal`] naming the member whose caller bound is 0 or above
    /// the `PositiveCount` maximum; no bound is changed to fit.
    #[implements("FR-255-AC-49")]
    pub fn under_caller(
        self,
        time_seconds: Option<u64>,
        steps: Option<u64>,
    ) -> Result<Self, BudgetRefusal> {
        let time_seconds = time_seconds
            .map(|bound| Self::admit_count(bound, TIME_MEMBER))
            .transpose()?;
        let steps = steps
            .map(|bound| Self::admit_count(bound, STEPS_MEMBER))
            .transpose()?;
        Ok(Self {
            time_seconds: self.time_seconds.or(time_seconds),
            steps: self.steps.or(steps),
        })
    }

    /// The step budget the request sets.
    pub fn steps(&self) -> Option<u64> {
        self.steps
    }

    /// The whole-second time budget the request sets.
    pub fn time_seconds(&self) -> Option<u64> {
        self.time_seconds
    }

    /// The budget a solver runs under: each unset member takes the bound the
    /// provider's descriptor publishes, as `(seconds, steps)`.
    pub fn resolved(&self, published_seconds: u64, published_steps: u64) -> (u64, u64) {
        (
            self.time_seconds.unwrap_or(published_seconds),
            self.steps.unwrap_or(published_steps),
        )
    }

    /// The budget with each unset member set to the bound the provider's
    /// descriptor publishes: what a solver runs under.
    pub fn resolved_budget(&self, published_seconds: u64, published_steps: u64) -> Self {
        let (seconds, steps) = self.resolved(published_seconds, published_steps);
        Self {
            time_seconds: Some(seconds),
            steps: Some(steps),
        }
    }

    /// The request's `hybrid` member, or `None` when the request sets no
    /// budget (both members are then omitted).
    pub fn hybrid_member(&self) -> Option<serde_json::Value> {
        let mut limits = serde_json::Map::new();
        if let Some(seconds) = self.time_seconds {
            limits.insert(TIME_MEMBER.to_owned(), seconds.into());
        }
        if let Some(steps) = self.steps {
            limits.insert(STEPS_MEMBER.to_owned(), steps.into());
        }
        (!limits.is_empty()).then(|| serde_json::json!({ "limits": limits }))
    }

    /// The bytes the budget contributes to a request's canonical key. The
    /// step budget is part of the request identity and the wall-clock budget
    /// is not, so two requests that differ only in `max_solver_time` have
    /// equal bytes.
    pub fn key_bytes(&self) -> Vec<u8> {
        let keyed = Self {
            time_seconds: None,
            steps: self.steps,
        };
        keyed
            .hybrid_member()
            .map(|member| member.to_string().into_bytes())
            .unwrap_or_default()
    }

    /// Read a request's `hybrid` member, refusing a malformed one before any
    /// solver consumes it. The member names are the wire's, so this reader
    /// is a string edge.
    #[ix_trace_rs::string_edge]
    pub fn read_hybrid(hybrid: &serde_json::Value) -> Result<Self, BudgetRefusal> {
        let object = hybrid
            .as_object()
            .filter(|object| !object.is_empty())
            .ok_or(BudgetRefusal::EmptyOrMalformed("hybrid"))?;
        if let Some(unknown) = object.keys().find(|key| key.as_str() != "limits") {
            return Err(BudgetRefusal::UnknownMember(unknown.clone()));
        }
        let limits = object
            .get("limits")
            .and_then(serde_json::Value::as_object)
            .filter(|limits| !limits.is_empty())
            .ok_or(BudgetRefusal::EmptyOrMalformed("hybrid.limits"))?;
        if let Some(unknown) = limits
            .keys()
            .find(|key| ![TIME_MEMBER, STEPS_MEMBER].contains(&key.as_str()))
        {
            return Err(BudgetRefusal::UnknownMember(unknown.clone()));
        }
        let member = |name: &'static str| -> Result<Option<u64>, BudgetRefusal> {
            limits
                .get(name)
                .map(|value| Self::wire_count(name, value))
                .transpose()
        };
        Ok(Self {
            time_seconds: member(TIME_MEMBER)?,
            steps: member(STEPS_MEMBER)?,
        })
    }

    fn wire_count(name: &'static str, value: &serde_json::Value) -> Result<u64, BudgetRefusal> {
        let number = value
            .as_number()
            .ok_or(BudgetRefusal::NotAWholeNumber(name))?;
        if let Some(count) = number.as_u64() {
            return match count {
                0 => Err(BudgetRefusal::NotPositive(name)),
                count if count > MAX_COUNT => Err(BudgetRefusal::OutOfDomain(name)),
                count => Ok(count),
            };
        }
        if number.as_i64().is_some() {
            return Err(BudgetRefusal::NotPositive(name));
        }
        // A literal past 64 bits reads as a float.
        match number.as_f64() {
            Some(float) if float.is_finite() && float.fract() == 0.0 => {
                if float <= 0.0 {
                    Err(BudgetRefusal::NotPositive(name))
                } else if float > MAX_COUNT as f64 {
                    Err(BudgetRefusal::OutOfDomain(name))
                } else {
                    Err(BudgetRefusal::NotAWholeNumber(name))
                }
            }
            _ => Err(BudgetRefusal::NotAWholeNumber(name)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-290-AC-18", "FR-290-AC-22")]
    fn registered_party_preserves_native_hybrid_trust_and_original_shared_phase() {
        use fsl_route::ProviderParty::{FirstParty, ThirdParty};
        let proof = |certification| TerminalValue::Proved {
            basis: ProofBasis::InductiveSolver {
                method: SolverMethod::InductiveEnclosure,
            },
            certification,
        };
        let result = |value| HybridSettlement::without_counterexample(value);
        let first = result(proof(Certification::Uncertified))
            .for_provider_party(FirstParty)
            .unwrap();
        assert_eq!(
            first.value().certification(),
            Some(Certification::Uncertified)
        );
        let third = result(proof(Certification::Uncertified))
            .for_provider_party(ThirdParty)
            .unwrap();
        assert_eq!(third.value().certification(), Some(Certification::Trusted));
        assert!(matches!(
            third.value(),
            TerminalValue::Proved {
                certification: Certification::Trusted,
                basis: ProofBasis::InductiveSolver {
                    method: SolverMethod::InductiveEnclosure
                }
            }
        ));
        let certified = result(proof(Certification::Certified))
            .for_provider_party(ThirdParty)
            .unwrap();
        assert_eq!(
            certified.value().certification(),
            Some(Certification::Certified)
        );
        assert!(matches!(
            result(TerminalValue::Refuted)
                .for_provider_party(ThirdParty)
                .unwrap()
                .value(),
            TerminalValue::Refuted
        ));
        let root = crate::exec_fixture::Root::new();
        let exec = root.exec();
        let original = fsl_replay_base::proof_result::RetainedOutput::admit(
            proof(Certification::Uncertified),
            exec.bounds(),
            exec.storage().budget(),
        )
        .expect("the shared fixture value fits the bounded route");
        let returned = result(TerminalValue::Shared(std::sync::Arc::clone(&original)))
            .for_provider_party(ThirdParty)
            .expect_err("the original phase precedes shared retention");
        let TerminalValue::Shared(source) = returned.value() else {
            panic!("original source retained")
        };
        assert!(std::sync::Arc::ptr_eq(source, &original));
        assert_eq!(source.certification(), Some(Certification::Uncertified));
        assert!(matches!(
            source.native_value(),
            TerminalValue::Proved {
                certification: Certification::Uncertified,
                basis: ProofBasis::InductiveSolver {
                    method: SolverMethod::InductiveEnclosure
                }
            }
        ));
    }

    fn horizon(seconds: u64) -> SolverHorizon {
        let seconds = i64::try_from(seconds).expect("a test horizon fits");
        let root = crate::exec_fixture::Root::new();
        let ctx = root.ctx();
        SolverHorizon::new(
            crate::hybrid_replay::q(seconds),
            ctx.bounds(),
            ctx.builder(),
        )
        .expect("non-negative")
    }

    #[trace("TC-705", "FR-250-AC-7", "FR-250-AC-6")]
    #[test]
    fn bounded_coverage_requires_the_claims_dimension_and_full_extent() {
        let bounds = HybridReplayBounds::unlimited();
        let meter = HybridCheck::replay(&bounds);
        let time = SolverCoverage::Bounded {
            horizon: horizon(10),
            jumps: 1,
            exhaustive: BTreeSet::from([BoundDimension::Time]),
        };
        assert!(covers(&time, &ClaimHorizon::ModelTime(Some(horizon(10))), &meter).unwrap());
        assert!(!covers(&time, &ClaimHorizon::ModelTime(Some(horizon(11))), &meter).unwrap());
        assert!(!covers(&time, &ClaimHorizon::ModelSteps(Some(1)), &meter).unwrap());
        assert!(!covers(&time, &ClaimHorizon::ModelTime(None), &meter).unwrap());

        let jumps = SolverCoverage::Bounded {
            horizon: horizon(20),
            jumps: 1,
            exhaustive: BTreeSet::from([BoundDimension::Jumps]),
        };
        assert!(covers(&jumps, &ClaimHorizon::ModelSteps(Some(1)), &meter).unwrap());
        assert!(!covers(&jumps, &ClaimHorizon::ModelSteps(Some(2)), &meter).unwrap());
        assert!(!covers(&jumps, &ClaimHorizon::ModelTime(Some(horizon(1))), &meter).unwrap());

        let zero = SolverCoverage::Bounded {
            horizon: horizon(1),
            jumps: 0,
            exhaustive: BTreeSet::new(),
        };
        assert!(covers(&zero, &ClaimHorizon::ModelSteps(Some(0)), &meter).unwrap());
        assert!(!covers(&zero, &ClaimHorizon::ModelSteps(Some(1)), &meter).unwrap());
        assert!(!covers(&zero, &ClaimHorizon::ModelSteps(None), &meter).unwrap());
        assert!(covers(
            &SolverCoverage::Inductive,
            &ClaimHorizon::ModelTime(None),
            &meter,
        )
        .unwrap());
        assert!(covers(
            &SolverCoverage::Inductive,
            &ClaimHorizon::ModelSteps(None),
            &meter,
        )
        .unwrap());
    }

    #[trace("TC-705", "FR-250-AC-7", "FR-250-AC-6")]
    #[test]
    fn sound_bounded_result_that_misses_a_claim_is_inconclusive() {
        let bounds = HybridReplayBounds::unlimited();
        let meter = HybridCheck::replay(&bounds);
        let result = SolverResult {
            method: SolverMethod::DeltaComplete,
            outcome: SolverOutcome::Unsat,
            coverage: SolverCoverage::Bounded {
                horizon: horizon(1),
                jumps: 1,
                exhaustive: BTreeSet::from([BoundDimension::Time]),
            },
        };
        assert!(matches!(
            result.terminal_value(&ClaimHorizon::ModelTime(Some(horizon(10))), &meter).unwrap(),
            TerminalValue::Inconclusive(InconclusiveCause::InsufficientHorizon {
                horizon: actual,
                jumps: 1,
                exhaustive,
            }) if actual == horizon(1) && exhaustive == BTreeSet::from([BoundDimension::Time])
        ));
        assert_eq!(
            result
                .basis(&ClaimHorizon::ModelTime(Some(horizon(10))), &meter)
                .unwrap(),
            SettlementBasis::Unsettled
        );
    }

    #[trace("TC-705", "FR-250-AC-7", "FR-250-AC-6")]
    #[test]
    fn inductive_enclosure_proves_unbounded_claims_only_with_inductive_coverage() {
        let bounds = HybridReplayBounds::unlimited();
        let meter = HybridCheck::replay(&bounds);
        let result = SolverResult {
            method: SolverMethod::InductiveEnclosure,
            outcome: SolverOutcome::EnclosureDisjoint,
            coverage: SolverCoverage::Inductive,
        };
        assert!(matches!(
            result
                .terminal_value(&ClaimHorizon::ModelTime(None), &meter)
                .unwrap(),
            TerminalValue::Proved {
                basis: ProofBasis::InductiveSolver {
                    method: SolverMethod::InductiveEnclosure,
                },
                certification: Certification::Uncertified,
            }
        ));
        assert_eq!(
            result
                .basis(&ClaimHorizon::ModelTime(None), &meter)
                .unwrap(),
            SettlementBasis::ClosedScope
        );
    }

    #[trace("TC-705", "FR-250-AC-6")]
    #[test]
    fn an_empty_initial_set_never_proves_a_claim() {
        let bounds = HybridReplayBounds::unlimited();
        let meter = HybridCheck::replay(&bounds);
        let result = SolverResult {
            method: SolverMethod::DeltaComplete,
            outcome: SolverOutcome::NoInitialState,
            coverage: SolverCoverage::Inductive,
        };
        assert!(matches!(
            result
                .terminal_value(&ClaimHorizon::ModelTime(None), &meter)
                .unwrap(),
            TerminalValue::Inconclusive(InconclusiveCause::NoInitialState)
        ));
        assert_eq!(
            result
                .basis(&ClaimHorizon::ModelTime(None), &meter)
                .unwrap(),
            SettlementBasis::Unsettled
        );
    }

    #[trace("TC-705", "FR-250-AC-6")]
    #[test]
    fn only_the_three_classified_method_outcome_coverage_triples_are_sound() {
        let bounded = SolverCoverage::Bounded {
            horizon: horizon(10),
            jumps: 1,
            exhaustive: BTreeSet::from([BoundDimension::Time]),
        };
        let inductive = SolverCoverage::Inductive;
        let methods = [
            SolverMethod::DeltaComplete,
            SolverMethod::FlowpipeOutwardRounded,
            SolverMethod::FlowpipeUnrounded,
            SolverMethod::InductiveEnclosure,
            SolverMethod::Unclassified,
        ];
        let outcomes = [SolverOutcome::Unsat, SolverOutcome::EnclosureDisjoint];
        for method in methods {
            for outcome in &outcomes {
                for coverage in [&bounded, &inductive] {
                    let expected = matches!(
                        (method, outcome, coverage),
                        (
                            SolverMethod::DeltaComplete,
                            &SolverOutcome::Unsat,
                            SolverCoverage::Bounded { .. }
                        ) | (
                            SolverMethod::FlowpipeOutwardRounded,
                            &SolverOutcome::EnclosureDisjoint,
                            SolverCoverage::Bounded { .. }
                        ) | (
                            SolverMethod::InductiveEnclosure,
                            &SolverOutcome::EnclosureDisjoint,
                            SolverCoverage::Inductive
                        )
                    );
                    assert_eq!(
                        is_sound_for(method, outcome, coverage),
                        expected,
                        "{method:?} {outcome:?} {coverage:?}"
                    );
                }
            }
        }
    }
}
