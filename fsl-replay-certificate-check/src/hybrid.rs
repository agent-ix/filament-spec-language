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
use filament_exact::{Integer, NonZeroInteger, Rational};
use ix_trace_rs::implements;
#[cfg(test)]
use std::collections::BTreeSet;

use crate::certificate::{CertificateLocus, CertificateRule};
use crate::hybrid_replay::{
    check_certificate_for, exact_replay_for, static_replay_for, Acceptance, CertificateOutcome,
    Decisive, ExactReal, ExactRecord, ExactReplay, HybridCertificate, HybridCertificateRule,
    HybridCounterexample, HybridCounterexampleKind, HybridInput, HybridReplayMeter,
    HybridReplayRefusal, HybridTrace, ProofCoverage, ReplayRecord,
};
use crate::proof_result::{
    Certification, InconclusiveCause, PluginResultRefusal, ProofBasis, SettlementBasis,
    SharedCertificateLocus, TerminalRecord, TerminalValue, UnavailabilityCause,
};
use crate::result::{DisagreementCause, HybridTraceDisagreement};
use filament_exact::LimitKind;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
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
    check_exact_hybrid_plan_certificate, HybridAnswer, HybridEntryRefusal, HybridPlanAnswer,
    HybridPlanCertificate, HybridPlanSchedule, HybridPlanSolveRequest, HybridPlanVerdict,
    HybridProvider, HybridSolveRequest, HybridVerdict, OptionRefusal,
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
pub(crate) fn covers(coverage: &SolverCoverage, claim: &ClaimHorizon) -> bool {
    match (coverage, claim) {
        (SolverCoverage::Inductive, _) => true,
        (
            SolverCoverage::Bounded {
                horizon,
                exhaustive,
                ..
            },
            ClaimHorizon::ModelTime(Some(required)),
        ) => horizon.seconds() >= required.seconds() && exhaustive.contains(&BoundDimension::Time),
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
    }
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
#[implements("FR-250-AC-7")]
pub fn hybrid_plugin_proof_record(
    request_index: RequestIndex,
    plugin: BackendId,
    basis: ProofBasis,
    claim: &CheckedHybridClaim,
) -> Result<HybridProofRecord, PluginResultRefusal> {
    let claim = ClaimHorizon::of(claim);
    if let ProofBasis::BoundedSolver {
        horizon,
        jumps,
        exhaustive,
        ..
    } = &basis
    {
        let coverage = SolverCoverage::Bounded {
            horizon: horizon.clone(),
            jumps: *jumps,
            exhaustive: exhaustive.clone(),
        };
        if !covers(&coverage, &claim) {
            // The core derives this cause from coverage; the plugin did not claim it.
            return Ok(HybridProofRecord {
                index: request_index,
                plugin,
                value: TerminalValue::Inconclusive(InconclusiveCause::InsufficientHorizon {
                    horizon: horizon.clone(),
                    jumps: *jumps,
                    exhaustive: exhaustive.clone(),
                }),
            });
        }
    }
    let value = if matches!(basis, ProofBasis::BoundedSolver { .. }) {
        TerminalValue::Proved {
            basis,
            certification: Certification::Trusted,
        }
    } else {
        TerminalRecord::from_plugin_proof(request_index, plugin.clone(), basis)?.into_value()
    };
    Ok(HybridProofRecord {
        index: request_index,
        plugin,
        value,
    })
}

/// A provider's result (FR-250 Inputs).
#[derive(Clone, Debug, Eq, PartialEq)]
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
    fn terminal_value(&self, claim: &ClaimHorizon) -> TerminalValue {
        match &self.outcome {
            SolverOutcome::Stopped(SolverStop::Time) => {
                TerminalValue::Incomplete(IncompleteCause::TimedOut)
            }
            SolverOutcome::Stopped(SolverStop::Steps(value)) => {
                TerminalValue::Incomplete(IncompleteCause::LimitReached {
                    limit: ModelCheckLimit::SolverSteps,
                    value: *value,
                    required: None,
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
                } if !covers(&self.coverage, claim) => {
                    TerminalValue::Inconclusive(InconclusiveCause::InsufficientHorizon {
                        horizon: horizon.clone(),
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
                        horizon: horizon.clone(),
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
                trace: outcome.trace().cloned().map(Box::new),
                replay: None,
            }),
        }
    }
    );

    /// FR-250 with FR-450: the map of `Self::terminal_value`, and for a
    /// reported trace its replay against the claim's model in `graph`. The
    /// trace is admitted first (FSpec FR-193 "Hybrid trace"); static replay
    /// keeps its outcome with the trace on the `inconclusive` record, and a
    /// trace exact replay reproduces settles `refuted` with its
    /// counterexample, the only path to `refuted`. A replay that exhausts the
    /// caller's `work_units` meter settles `incomplete`, with no verdict or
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
        meter: &mut HybridReplayMeter,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<HybridSettlement, HybridReplayRefusal> {
        self.settle_certified(graph, claim, None, meter, output_owner)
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
        meter: &mut HybridReplayMeter,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<HybridSettlement, HybridReplayRefusal> {
        self.settle_certified_for(
            HybridInput::source(graph, claim)?,
            certificate,
            meter,
            output_owner,
        )
    }

    /// Settle the solver result through the original checkers over a selected input.
    #[implements("FR-447-AC-20", "FR-751-AC-1", "FR-751-AC-8")]
    pub fn settle_certified_for(
        &self,
        input: HybridInput<'_>,
        certificate: Option<&HybridCertificate>,
        meter: &mut HybridReplayMeter,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<HybridSettlement, HybridReplayRefusal> {
        let value = self.terminal_value(&ClaimHorizon::of(input.claim()));
        let Some(trace) = self.outcome.trace() else {
            let mut settled = HybridSettlement::without_counterexample(value);
            if let Some(certificate) = certificate {
                self.certify_proof(input, certificate, &mut settled, output_owner, meter)?;
            }
            return Ok(settled);
        };
        if !matches!(
            value,
            TerminalValue::Inconclusive(InconclusiveCause::SolverInconclusive { .. })
        ) {
            let mut settled = HybridSettlement::without_counterexample(value);
            settled.certificate = certificate.map(CertificateRecord::unchecked);
            return Ok(settled);
        }
        let exhausted =
            |meter: &HybridReplayMeter| HybridSettlement::without_counterexample(work_stop(meter));
        let static_outcome = match static_replay_for(input, trace, meter) {
            Ok(outcome) => outcome,
            Err(HybridReplayRefusal::ResourceExhausted { .. }) => return Ok(exhausted(meter)),
            Err(refusal) => return Err(refusal),
        };
        let exact = match exact_replay_for(input, trace, meter) {
            Ok(ExactReplay::Reproduced(counterexample)) => {
                return Ok(HybridSettlement {
                    value: TerminalValue::Refuted,
                    counterexample: Some(*counterexample),
                    certificate: certificate.map(CertificateRecord::unchecked),
                });
            }
            Ok(ExactReplay::NotReproduced { at, check }) => {
                Some(ExactRecord::NotReproduced { at, check })
            }
            Ok(ExactReplay::NotExact) => Some(ExactRecord::NotExact),
            Err(HybridReplayRefusal::ResourceExhausted { .. }) => return Ok(exhausted(meter)),
            Err(refusal) => return Err(refusal),
        };
        let mut record = certificate.map(CertificateRecord::unchecked);
        if matches!(exact, Some(ExactRecord::NotExact)) {
            match run_witness(input, certificate, trace, meter)? {
                Witnessed::Absent => {}
                Witnessed::Accepted(decisive) => {
                    return Ok(HybridSettlement {
                        value: TerminalValue::Refuted,
                        counterexample: Some(HybridCounterexample {
                            kind: decisive.kind,
                            trace: trace.clone(),
                        }),
                        certificate: certificate.map(CertificateRecord::accepted),
                    });
                }
                Witnessed::Rejected(at, rule) => {
                    record = certificate.map(|c| CertificateRecord::rejected(c, rule, at));
                }
                Witnessed::WorkLimit(at) => {
                    let mut settled = exhausted(meter);
                    settled.certificate = certificate.map(|c| {
                        CertificateRecord::rejected(c, HybridCertificateRule::WorkLimit, at)
                    });
                    return Ok(settled);
                }
            }
        }
        let mut settled = HybridSettlement::without_counterexample(TerminalValue::Inconclusive(
            InconclusiveCause::SolverInconclusive {
                trace: Some(Box::new(trace.clone())),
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
    /// `inconclusive`, `certificate-rejected`, and a check the work meter
    /// stops settles `incomplete`, whoever proved it. An item settled any
    /// other way records its certificate unchecked.
    #[implements("FR-751-AC-1", "FR-751-AC-2", "FR-751-AC-8")]
    fn certify_proof(
        &self,
        input: HybridInput<'_>,
        certificate: &HybridCertificate,
        settled: &mut HybridSettlement,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
        meter: &mut HybridReplayMeter,
    ) -> Result<(), HybridReplayRefusal> {
        settled.certificate = Some(CertificateRecord::unchecked(certificate));
        let TerminalValue::Proved { certification, .. } = &mut settled.value else {
            return Ok(());
        };
        let coverage = match &self.coverage {
            SolverCoverage::Bounded {
                horizon,
                jumps,
                exhaustive,
            } => Some(ProofCoverage {
                horizon: horizon.seconds().clone(),
                jumps: *jumps,
                exhaustive: exhaustive.clone(),
            }),
            SolverCoverage::Inductive => None,
        };
        match check_certificate_for(input, certificate, coverage.as_ref(), None, meter)? {
            CertificateOutcome::Accepted(_) => {
                *certification = Certification::Certified;
                settled.certificate = Some(CertificateRecord::accepted(certificate));
            }
            CertificateOutcome::Rejected(rejection) => {
                let rule = rejection.rule;
                let (value, record_at) = if rule == HybridCertificateRule::WorkLimit {
                    let at = rejection.at;
                    if let Err(failure) = output_owner.admit_output_materialization(at.len()) {
                        return Err(HybridReplayRefusal::CertificateRetention {
                            rejection: crate::hybrid_replay::Rejection { rule, at },
                            failure,
                        });
                    }
                    (work_stop(meter), at)
                } else {
                    let at = rejection.at;
                    if let Err(failure) = output_owner.admit_output_materialization(at.len()) {
                        return Err(HybridReplayRefusal::CertificateRetention {
                            rejection: crate::hybrid_replay::Rejection { rule, at },
                            failure,
                        });
                    }
                    let record_at = at.clone();
                    let locus = CertificateLocus::CertificatePointer(at);
                    let at = match SharedCertificateLocus::try_new(locus, output_owner) {
                        Ok(at) => at,
                        Err((locus, failure)) => {
                            let CertificateLocus::CertificatePointer(at) = locus else {
                                unreachable!(
                                    "the rejected locus was built as a certificate pointer"
                                )
                            };
                            return Err(HybridReplayRefusal::CertificateRetention {
                                rejection: crate::hybrid_replay::Rejection { rule, at },
                                failure,
                            });
                        }
                    };
                    (
                        TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
                            rule: CertificateRule::Hybrid(rule),
                            at,
                        }),
                        record_at,
                    )
                };
                settled.value = value;
                settled.certificate =
                    Some(CertificateRecord::rejected(certificate, rule, record_at));
            }
        }
        Ok(())
    }

    /// The FSpec FR-243 basis the result settles with: `closed-scope` for a
    /// proof within its horizon and jump bound, `unsettled` for an
    /// inconclusive result, `unavailable` for a stopped solver.
    pub fn settlement_basis(&self, claim: &CheckedHybridClaim) -> SettlementBasis {
        self.basis(&ClaimHorizon::of(claim))
    }

    test_support_public!(pub(self),
    /// Project the settlement basis for a fixture claim horizon.
    fn basis(&self, claim: &ClaimHorizon) -> SettlementBasis {
        match &self.outcome {
            SolverOutcome::Stopped(_) => SettlementBasis::Unavailable,
            outcome
                if is_sound_for(self.method, outcome, &self.coverage)
                    && covers(&self.coverage, claim) =>
            {
                SettlementBasis::ClosedScope
            }
            _ => SettlementBasis::Unsettled,
        }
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
        at: String,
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

    fn rejected(certificate: &HybridCertificate, rule: HybridCertificateRule, at: String) -> Self {
        Self::with(certificate, CertificateStatus::Rejected { rule, at })
    }
}

/// What checking a witness decided.
enum Witnessed {
    /// No witness to check.
    Absent,
    Accepted(Box<Decisive>),
    Rejected(String, HybridCertificateRule),
    /// The work meter stopped the check, at this pointer.
    WorkLimit(String),
}

#[ix_trace_rs::string_edge]
fn run_witness(
    input: HybridInput<'_>,
    certificate: Option<&HybridCertificate>,
    trace: &HybridTrace,
    meter: &mut HybridReplayMeter,
) -> Result<Witnessed, HybridReplayRefusal> {
    let Some(certificate) = certificate else {
        return Ok(Witnessed::Absent);
    };
    if certificate.form() != "validated-witness" {
        return Ok(Witnessed::Absent);
    }
    Ok(
        match check_certificate_for(input, certificate, None, Some(trace), meter)? {
            CertificateOutcome::Accepted(Acceptance::Witness(decisive)) => {
                Witnessed::Accepted(decisive)
            }
            CertificateOutcome::Accepted(Acceptance::Proof) => Witnessed::Absent,
            CertificateOutcome::Rejected(rejection)
                if rejection.rule == HybridCertificateRule::WorkLimit =>
            {
                Witnessed::WorkLimit(rejection.at)
            }
            CertificateOutcome::Rejected(rejection) => {
                Witnessed::Rejected(rejection.at, rejection.rule)
            }
        },
    )
}

/// The value of an item whose work meter stopped a replay or a certificate
/// check.
fn work_stop(meter: &HybridReplayMeter) -> TerminalValue {
    TerminalValue::Incomplete(IncompleteCause::LimitReached {
        limit: ModelCheckLimit::EvaluationMeter {
            counter: LimitKind::WorkUnits,
        },
        value: meter.work_units,
        required: None,
    })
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
    pub fn for_provider_party(mut self, party: fsl_route::ProviderParty) -> Result<Self, Self> {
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
                return Err(self);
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
        meter: &mut HybridReplayMeter,
    ) -> Result<Self, HybridReplayRefusal> {
        Self::from_provider_certified_inner(
            HybridInput::source(graph, claim)?,
            counterexample,
            None,
            meter,
            None,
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
        meter: &mut HybridReplayMeter,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Self, HybridReplayRefusal> {
        Self::from_provider_certified_for(
            HybridInput::source(graph, claim)?,
            counterexample,
            certificate,
            meter,
            output_owner,
        )
    }

    /// Reproduce the submitted counterexample and check its certificate over
    /// the selected input independently of the provider.
    #[implements("FR-447-AC-20", "FR-751-AC-1")]
    pub fn from_provider_certified_for(
        input: HybridInput<'_>,
        counterexample: HybridCounterexample,
        certificate: Option<&HybridCertificate>,
        meter: &mut HybridReplayMeter,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Self, HybridReplayRefusal> {
        Self::from_provider_certified_inner(
            input,
            counterexample,
            certificate,
            meter,
            Some(output_owner),
        )
    }

    fn from_provider_certified_inner(
        input: HybridInput<'_>,
        counterexample: HybridCounterexample,
        certificate: Option<&HybridCertificate>,
        meter: &mut HybridReplayMeter,
        output_owner: Option<&mut fsl_foundation::budget::OutputAdmission>,
    ) -> Result<Self, HybridReplayRefusal> {
        let exhausted = |meter: &HybridReplayMeter| Self::without_counterexample(work_stop(meter));
        let unchecked = certificate.map(CertificateRecord::unchecked);
        let settle = |value, certificate| Self {
            value,
            counterexample: None,
            certificate,
        };
        match exact_replay_for(input, &counterexample.trace, meter) {
            Ok(ExactReplay::Reproduced(replayed))
                if agrees(&counterexample.kind, &replayed.kind) =>
            {
                Ok(Self {
                    value: TerminalValue::Refuted,
                    counterexample: Some(counterexample),
                    certificate: unchecked,
                })
            }
            Ok(ExactReplay::Reproduced(_)) | Ok(ExactReplay::NotReproduced { .. }) => Ok(settle(
                TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(
                    DisagreementCause::HybridTrace(HybridTraceDisagreement::NotReproduced {
                        counterexample: Box::new(counterexample),
                    }),
                )),
                unchecked,
            )),
            Ok(ExactReplay::NotExact) => {
                let not_exact = |counterexample: HybridCounterexample| {
                    TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(
                        DisagreementCause::HybridTrace(HybridTraceDisagreement::NotExact {
                            counterexample: Box::new(counterexample),
                        }),
                    ))
                };
                match run_witness(input, certificate, &counterexample.trace, meter)? {
                    Witnessed::Absent => Ok(settle(not_exact(counterexample), unchecked)),
                    Witnessed::Accepted(decisive) => {
                        let record = certificate.map(CertificateRecord::accepted);
                        if witness_agrees(&counterexample.kind, &decisive) {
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
                        let record = certificate
                            .map(|certificate| {
                                rejected_certificate_record(
                                    certificate,
                                    rule,
                                    at,
                                    output_owner.expect(
                                        "a certificate record retains through its request owner",
                                    ),
                                )
                            })
                            .transpose()?;
                        Ok(settle(not_exact(counterexample), record))
                    }
                    Witnessed::WorkLimit(at) => {
                        let mut settled = exhausted(meter);
                        settled.certificate = certificate
                            .map(|certificate| {
                                rejected_certificate_record(
                                    certificate,
                                    HybridCertificateRule::WorkLimit,
                                    at,
                                    output_owner.expect(
                                        "a certificate record retains through its request owner",
                                    ),
                                )
                            })
                            .transpose()?;
                        Ok(settled)
                    }
                }
            }
            Err(HybridReplayRefusal::ResourceExhausted { .. }) => {
                let mut settled = exhausted(meter);
                settled.certificate = unchecked;
                Ok(settled)
            }
            Err(refusal) => Err(refusal),
        }
    }
}

/// Retain a rejected certificate pointer through the request's admitted locus.
fn rejected_certificate_record(
    certificate: &HybridCertificate,
    rule: HybridCertificateRule,
    at: String,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<CertificateRecord, HybridReplayRefusal> {
    if let Err(failure) = output_owner.admit_output_materialization(at.len()) {
        return Err(HybridReplayRefusal::CertificateRetention {
            rejection: crate::hybrid_replay::Rejection { rule, at },
            failure,
        });
    }
    Ok(CertificateRecord::rejected(certificate, rule, at))
}

/// FSpec FR-652 "Settlement": a provider's claimed kind agrees with the kind
/// its accepted witness gives when both are `formula`, or both are
/// `undefined-evaluation` with equal position, locus and cause and a claimed
/// time interval that contains the decisive reading's instants.
#[doc(hidden)]
pub fn witness_agrees(claimed: &HybridCounterexampleKind, decisive: &Decisive) -> bool {
    match (claimed, &decisive.kind) {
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
                && *lower <= decisive.time.lower
                && decisive.time.upper <= *upper
        }
        _ => false,
    }
}

/// FR-750 "Replay refusals": a provider's claimed counterexample kind agrees
/// with the reproduced one when both are `formula`, or both are
/// `undefined-evaluation` with equal position, locus and cause and a claimed
/// time interval that contains the reproduced instant (FSpec FR-364 step 6).
fn agrees(claimed: &HybridCounterexampleKind, replayed: &HybridCounterexampleKind) -> bool {
    match (claimed, replayed) {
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
                && ExactReal::Rational(lower.clone()) <= found.time
                && found.time <= ExactReal::Rational(upper.clone())
        }
        _ => false,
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
        let divisor = NonZeroInteger::try_from(time.denominator())
            .map_err(|_| BudgetRefusal::NotAWholeNumber(TIME_MEMBER))?;
        let (floor, remainder) = time.numerator().div_mod_floor(divisor);
        let ceiling = if remainder.is_zero() {
            floor
        } else {
            floor.add(&Integer::one())
        };
        ceiling
            .to_u64()
            .filter(|seconds| *seconds <= MAX_COUNT)
            .ok_or(BudgetRefusal::OutOfDomain(TIME_MEMBER))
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
    use filament_exact::Integer;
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
        let original = std::sync::Arc::new(proof(Certification::Uncertified));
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
        SolverHorizon::new(Rational::from_integer(Integer::from(seconds))).expect("non-negative")
    }

    #[trace("TC-705", "FR-250-AC-7", "FR-250-AC-6")]
    #[test]
    fn bounded_coverage_requires_the_claims_dimension_and_full_extent() {
        let time = SolverCoverage::Bounded {
            horizon: horizon(10),
            jumps: 1,
            exhaustive: BTreeSet::from([BoundDimension::Time]),
        };
        assert!(covers(&time, &ClaimHorizon::ModelTime(Some(horizon(10)))));
        assert!(!covers(&time, &ClaimHorizon::ModelTime(Some(horizon(11)))));
        assert!(!covers(&time, &ClaimHorizon::ModelSteps(Some(1))));
        assert!(!covers(&time, &ClaimHorizon::ModelTime(None)));

        let jumps = SolverCoverage::Bounded {
            horizon: horizon(20),
            jumps: 1,
            exhaustive: BTreeSet::from([BoundDimension::Jumps]),
        };
        assert!(covers(&jumps, &ClaimHorizon::ModelSteps(Some(1))));
        assert!(!covers(&jumps, &ClaimHorizon::ModelSteps(Some(2))));
        assert!(!covers(&jumps, &ClaimHorizon::ModelTime(Some(horizon(1)))));

        let zero = SolverCoverage::Bounded {
            horizon: horizon(1),
            jumps: 0,
            exhaustive: BTreeSet::new(),
        };
        assert!(covers(&zero, &ClaimHorizon::ModelSteps(Some(0))));
        assert!(!covers(&zero, &ClaimHorizon::ModelSteps(Some(1))));
        assert!(!covers(&zero, &ClaimHorizon::ModelSteps(None)));
        assert!(covers(
            &SolverCoverage::Inductive,
            &ClaimHorizon::ModelTime(None)
        ));
        assert!(covers(
            &SolverCoverage::Inductive,
            &ClaimHorizon::ModelSteps(None)
        ));
    }

    #[trace("TC-705", "FR-250-AC-7", "FR-250-AC-6")]
    #[test]
    fn sound_bounded_result_that_misses_a_claim_is_inconclusive() {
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
            result.terminal_value(&ClaimHorizon::ModelTime(Some(horizon(10)))),
            TerminalValue::Inconclusive(InconclusiveCause::InsufficientHorizon {
                horizon: actual,
                jumps: 1,
                exhaustive,
            }) if actual == horizon(1) && exhaustive == BTreeSet::from([BoundDimension::Time])
        ));
        assert_eq!(
            result.basis(&ClaimHorizon::ModelTime(Some(horizon(10)))),
            SettlementBasis::Unsettled
        );
    }

    #[trace("TC-705", "FR-250-AC-7", "FR-250-AC-6")]
    #[test]
    fn inductive_enclosure_proves_unbounded_claims_only_with_inductive_coverage() {
        let result = SolverResult {
            method: SolverMethod::InductiveEnclosure,
            outcome: SolverOutcome::EnclosureDisjoint,
            coverage: SolverCoverage::Inductive,
        };
        assert!(matches!(
            result.terminal_value(&ClaimHorizon::ModelTime(None)),
            TerminalValue::Proved {
                basis: ProofBasis::InductiveSolver {
                    method: SolverMethod::InductiveEnclosure,
                },
                certification: Certification::Uncertified,
            }
        ));
        assert_eq!(
            result.basis(&ClaimHorizon::ModelTime(None)),
            SettlementBasis::ClosedScope
        );
    }

    #[trace("TC-705", "FR-250-AC-6")]
    #[test]
    fn an_empty_initial_set_never_proves_a_claim() {
        let result = SolverResult {
            method: SolverMethod::DeltaComplete,
            outcome: SolverOutcome::NoInitialState,
            coverage: SolverCoverage::Inductive,
        };
        assert!(matches!(
            result.terminal_value(&ClaimHorizon::ModelTime(None)),
            TerminalValue::Inconclusive(InconclusiveCause::NoInitialState)
        ));
        assert_eq!(
            result.basis(&ClaimHorizon::ModelTime(None)),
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
            for outcome in outcomes.clone() {
                for coverage in [&bounded, &inductive] {
                    let expected = matches!(
                        (method, outcome.clone(), coverage),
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
                    );
                    assert_eq!(
                        is_sound_for(method, &outcome, coverage),
                        expected,
                        "{method:?} {outcome:?} {coverage:?}"
                    );
                }
            }
        }
    }
}
