// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-203's map from FR-196 product-build refusals.

use filament_semantic_value::catalog::CatalogCode;
use fsl_eval::simulation::NotSimulated;
use fsl_replay::statistical::SubjectLimits;
use fsl_replay::{
    settle_exact_prob_build_issue, ExactProbBuildIssue, ExactProbBuildRecord, NotStochasticState,
    UnavailabilityCause,
};
use ix_trace_rs::implements;

use super::{ProductRefusal, ProductStop};
use crate::extent_failure::{classify_extent_failure, ExtentFailureDisposition};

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
                .map(super::ProbKey::digital_cycle_identity)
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

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::ScalarLimits;
    use filament_semantic_value::catalog::CatalogCode;
    use fsl_eval::simulation::model::ExpansionLimits;
    use fsl_replay::{IncompleteCause, ModelCheckLimit, TerminalValue, UnavailabilityCause};
    use ix_trace_rs::trace;

    #[trace("TC-1166", "FR-203-AC-7")]
    #[test]
    fn product_stops_settle_exact_limits_and_expansion_limits() {
        let meter = ScalarLimits {
            integer_bits: 64,
            decimal_digits: 64,
            scale_expansion: 64,
            text_input_bytes: 64,
            text_scalars: 64,
            normalized_scalars: 64,
            unit_edges: 64,
            value_occurrences: 64,
            work_units: 4_096,
            result_units: 64,
            projection_bytes: 64,
        };
        let subject = SubjectLimits {
            expansion: ExpansionLimits { max_candidates: 2 },
            meter: &meter,
        };
        let product_limit = settle_product_refusal(
            ProductRefusal::Stopped(ProductStop::Limit {
                limit: ModelCheckLimit::ExactProbMaxStates,
                value: 1_000,
            }),
            subject,
        )
        .expect("a reached budget settles");
        assert!(matches!(
            product_limit.value(),
            TerminalValue::Incomplete(IncompleteCause::LimitReached {
                limit: ModelCheckLimit::ExactProbMaxStates,
                value: 1_000,
                required: None,
            })
        ));

        let expansion = settle_product_refusal(
            ProductRefusal::Expansion(fsl_eval::simulation::ExpansionStop {
                allocation_requested: None,
                cause: CatalogCode::new("resource_exhausted", "insufficient-next-charge"),
                limit: Some(fsl_eval::simulation::ExpansionLimit::MaxCandidates),
            }),
            subject,
        )
        .expect("a named expansion budget settles");
        assert!(matches!(
            expansion.value(),
            TerminalValue::Incomplete(IncompleteCause::LimitReached {
                limit: ModelCheckLimit::MaxCandidates,
                value: 2,
                required: None,
            })
        ));
    }

    #[trace("TC-638", "FR-203-AC-2")]
    #[test]
    fn product_extent_limit_settles_as_resource_exhausted() {
        let meter = ScalarLimits {
            integer_bits: 64,
            decimal_digits: 64,
            scale_expansion: 64,
            text_input_bytes: 64,
            text_scalars: 64,
            normalized_scalars: 64,
            unit_edges: 64,
            value_occurrences: 64,
            work_units: 4_096,
            result_units: 64,
            projection_bytes: 64,
        };
        let subject = SubjectLimits {
            expansion: ExpansionLimits { max_candidates: 2 },
            meter: &meter,
        };
        let record = settle_product_refusal(
            ProductRefusal::NotSimulated(NotSimulated::Extent(
                fsl_semantics::family::ClassifyFailure::Limit(
                    fsl_foundation::diagnostic::LimitExceeded::new(
                        fsl_foundation::setting::Setting::S3Nodes,
                        1,
                        2,
                    ),
                ),
            )),
            subject,
        )
        .expect("an extent limit settles as a terminal record");

        assert!(matches!(
            record.value(),
            TerminalValue::Incomplete(IncompleteCause::ResourceExhausted)
        ));
        assert_eq!(record.diagnostic(), None);
    }

    #[trace("TC-639", "FR-204-AC-2", "FR-204-AC-4")]
    #[test]
    fn digital_product_refusals_settle_as_typed_unsupported_causes() {
        let meter = ScalarLimits {
            integer_bits: 64,
            decimal_digits: 64,
            scale_expansion: 64,
            text_input_bytes: 64,
            text_scalars: 64,
            normalized_scalars: 64,
            unit_edges: 64,
            value_occurrences: 64,
            work_units: 4_096,
            result_units: 64,
            projection_bytes: 64,
        };
        let subject = SubjectLimits {
            expansion: ExpansionLimits { max_candidates: 2 },
            meter: &meter,
        };
        let cases = [
            (
                ProductRefusal::StrictClockConstraint {
                    span: fsl_foundation::Span { start: 0, end: 1 },
                },
                UnavailabilityCause::StrictClockConstraint {
                    span: fsl_foundation::Span { start: 0, end: 1 },
                },
            ),
            (
                ProductRefusal::DelayDistribution {
                    operation: "M::Call::send".to_owned(),
                },
                UnavailabilityCause::DelayDistribution {
                    operation: "M::Call::send".to_owned(),
                },
            ),
            (
                ProductRefusal::TimedFormShape {
                    span: fsl_foundation::Span { start: 0, end: 1 },
                    claim: None,
                    member: None,
                },
                UnavailabilityCause::TimedFormShape {
                    span: fsl_foundation::Span { start: 0, end: 1 },
                    claim: None,
                    member: None,
                },
            ),
        ];

        for (refusal, cause) in cases {
            let settled = settle_product_refusal(refusal, subject)
                .expect("a recognized digital refusal settles");
            let TerminalValue::Unsupported(actual) = settled.value() else {
                panic!("the original refusal must retain its typed unsupported cause");
            };
            assert_eq!(actual, &cause);
            assert_eq!(settled.diagnostic(), None);
        }
    }

    /// FR-203-AC-16: a reachable zero-delay cycle is an unsupported timed
    /// product with the ordered canonical identities of its product states.
    #[trace("FR-203-AC-16")]
    #[test]
    fn zero_delay_cycle_settles_with_its_product_state_identities() {
        let meter = ScalarLimits {
            integer_bits: 64,
            decimal_digits: 64,
            scale_expansion: 64,
            text_input_bytes: 64,
            text_scalars: 64,
            normalized_scalars: 64,
            unit_edges: 64,
            value_occurrences: 64,
            work_units: 4_096,
            result_units: 64,
            projection_bytes: 64,
        };
        let subject = SubjectLimits {
            expansion: ExpansionLimits { max_candidates: 2 },
            meter: &meter,
        };
        let first = super::super::ProbKey {
            binding: None,
            model: vec![0x02],
            monitor: None,
            accumulator: None,
            pending: None,
            certificate_state: None,
            activation_binding: None,
        };
        let second = super::super::ProbKey {
            binding: None,
            model: vec![0x01],
            monitor: None,
            accumulator: None,
            pending: None,
            certificate_state: None,
            activation_binding: None,
        };
        let identities = vec![
            first.digital_cycle_identity(),
            second.digital_cycle_identity(),
        ];
        assert!(
            identities[0] > identities[1],
            "the input order is non-sorted"
        );

        let record = settle_product_refusal(
            ProductRefusal::ZeroDelayCycle {
                states: vec![first, second],
            },
            subject,
        )
        .expect("a recognized zero-delay cycle settles");

        let TerminalValue::Unsupported(UnavailabilityCause::ZeroDelayCycle { states }) =
            record.value()
        else {
            panic!("the original zero-delay cycle identities must remain typed");
        };
        assert_eq!(states, &identities);
        assert_eq!(record.diagnostic(), None);
    }
}
