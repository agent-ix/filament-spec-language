// SPDX-License-Identifier: AGPL-3.0-or-later
//! Join engine reports to the replay-owned settlement maps.

pub(crate) mod accounting;

use crate::contract_check::ContractReport;
use crate::exact_probabilistic::{ProductRefusal, ProductStop};
use crate::extent_failure::{classify_extent_failure, ExtentFailureDisposition};
use crate::value_check::{ValueCounterexample, ValueReport};
use filament_semantic_value::catalog::CatalogCode;
use fsl_eval::simulation::NotSimulated;
use fsl_replay::contract_check::ContractCounterexample;
use fsl_replay::outcome::engine::ContractWire;
use fsl_replay::outcome::engine::{ContractOutcome, ValueOutcome};
use fsl_replay::settle::{settle_contract_outcome, settle_value_outcome};
use fsl_replay::statistical::SubjectLimits;
use fsl_replay::{
    settle_exact_prob_build_issue, ExactProbBuildIssue, ExactProbBuildRecord, NotStochasticState,
    UnavailabilityCause,
};
use ix_trace_rs::implements;

test_support_public!(pub(crate), mod zone_check;);

/// Settle a product build refusal. A request refusal has no terminal record;
/// every run stop or settled build failure has an FR-331 result.
#[implements("FR-203-AC-2", "FR-203-AC-16", "FR-203-AC-17")]
#[implements("FR-204-AC-59")]
pub(crate) fn settle_product_refusal(
    refusal: ProductRefusal,
    subject: SubjectLimits<'_>,
) -> Result<ExactProbBuildRecord, ProductRefusal> {
    let issue = match refusal {
        ProductRefusal::NotMarkovOutput(cause, output) => {
            return Ok(settle_exact_prob_build_issue(
                ExactProbBuildIssue::NotMarkov(cause),
                subject,
            )
            .map_err(|issue| ProductRefusal::BuildIssue(Box::new(issue)))?
            .with_backend_transition(*output));
        }
        request @ ProductRefusal::ReferenceOutput(_) => return Err(request),
        request @ ProductRefusal::BuildIssue(_) => return Err(request),
        request @ ProductRefusal::Admission(_) => return Err(request),
        request @ ProductRefusal::NotSimulated(
            NotSimulated::RequiresBound(_)
            | NotSimulated::UnboundCapacity(_)
            | NotSimulated::ConflictingIdentity(_)
            | NotSimulated::ProtocolInitial(_),
        ) => return Err(request),
        // FR-204's digital product exposes these recognized unsupported
        // forms as typed EN-5 terminal causes.
        ProductRefusal::StrictClockConstraint { span } => {
            ExactProbBuildIssue::Unsupported(UnavailabilityCause::StrictClockConstraint { span })
        }
        ProductRefusal::DelayDistribution { operation } => {
            ExactProbBuildIssue::Unsupported(UnavailabilityCause::DelayDistribution { operation })
        }
        ProductRefusal::ZeroDelayCycle { states } => {
            let states = states
                .iter()
                .map(crate::exact_probabilistic::ProbKey::digital_cycle_identity)
                .collect();
            ExactProbBuildIssue::Unsupported(UnavailabilityCause::ZeroDelayCycle { states })
        }
        ProductRefusal::TimedFormShape {
            span,
            claim,
            member,
        } => ExactProbBuildIssue::Unsupported(UnavailabilityCause::TimedFormShape {
            span,
            claim,
            member,
        }),
        ProductRefusal::NotStochastic { state, identity } => {
            // FR-331's existing state locus is an opaque canonical byte key.
            // For EN-5 this is the complete digital product key, not only its
            // underlying model-state key.
            ExactProbBuildIssue::Unsupported(UnavailabilityCause::NotStochastic {
                state: NotStochasticState::Product(state),
                identity: *identity,
            })
        }
        request @ ProductRefusal::ZeroWeightWindow { .. } => return Err(request),
        request @ ProductRefusal::WorkloadFreeDelays(_) => return Err(request),
        request @ ProductRefusal::Document(_) => return Err(request),
        ProductRefusal::NotSimulated(NotSimulated::Extent(failure)) => {
            match classify_extent_failure(&failure) {
                ExtentFailureDisposition::ResourceExhausted => {
                    ExactProbBuildIssue::ResourceExhausted
                }
                ExtentFailureDisposition::Failed(code) => ExactProbBuildIssue::Failed(code),
            }
        }
        ProductRefusal::NotSimulated(
            refusal @ (NotSimulated::GeneratorMismatch { .. }
            | NotSimulated::EmptyInitial
            | NotSimulated::KeyEncoding(_)),
        ) => ExactProbBuildIssue::Failed(refusal.catalog_code().unwrap_or(CatalogCode::new(
            "runtime_invariant",
            "established-invariant-broken",
        ))),
        ProductRefusal::Expansion(stop) => ExactProbBuildIssue::Expansion(stop),
        ProductRefusal::NotMarkov(cause) => ExactProbBuildIssue::NotMarkov(cause),
        ProductRefusal::UndecidedSuccessor(_) => ExactProbBuildIssue::UndecidedSuccessor,
        ProductRefusal::PredicateRefused(outcome) => ExactProbBuildIssue::Predicate(*outcome),
        ProductRefusal::PredicateShared(outcome) => ExactProbBuildIssue::PredicateShared(outcome),
        ProductRefusal::Translation(_) | ProductRefusal::Internal(_) => {
            ExactProbBuildIssue::BrokenInvariant
        }
        ProductRefusal::Stopped(ProductStop::NativeConstruction(stop)) => {
            ExactProbBuildIssue::Expansion(stop)
        }
        ProductRefusal::Stopped(ProductStop::Limit { limit, value }) => {
            ExactProbBuildIssue::Limit { limit, value }
        }
        ProductRefusal::Stopped(ProductStop::Cancelled(source)) => {
            ExactProbBuildIssue::Cancelled(source)
        }
    };
    settle_exact_prob_build_issue(issue, subject)
        .map_err(|issue| ProductRefusal::BuildIssue(Box::new(issue)))
}

/// Settle a value arm report and retain its reproduced counterexample.
pub(crate) fn value(
    report: ValueReport,
    index: fsl_foundation::RequestIndex,
    backend: fsl_foundation::BackendId,
) -> (fsl_replay::TerminalRecord, Option<ValueCounterexample>) {
    match report {
        ValueReport::Unsupported(form, reason) => (
            settle_value_outcome(index, backend, ValueOutcome::Unsupported { form, reason }).0,
            None,
        ),
        ValueReport::Found(outcome, parameters, claim) => {
            let (record, reproduced) = settle_value_outcome(index, backend, outcome);
            let counterexample = reproduced.map(|reproduced| ValueCounterexample {
                claim,
                parameters,
                reproduced,
            });
            (record, counterexample)
        }
    }
}

/// Settle a contract arm report and retain its reproduced counterexample.
pub(crate) fn contract(
    report: ContractReport,
    index: fsl_foundation::RequestIndex,
    backend: fsl_foundation::BackendId,
) -> (
    fsl_replay::TerminalRecord,
    Option<(ContractCounterexample, ContractWire)>,
) {
    match report {
        ContractReport::Unsupported(form, reason) => (
            settle_contract_outcome(
                index,
                backend,
                ContractOutcome::Unsupported { form, reason },
            )
            .0,
            None,
        ),
        ContractReport::CrossModelState(form, models) => (
            settle_contract_outcome(
                index,
                backend,
                ContractOutcome::CrossModelState { form, models },
            )
            .0,
            None,
        ),
        ContractReport::Found(outcome) => settle_contract_outcome(index, backend, outcome),
    }
}
