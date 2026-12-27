// SPDX-License-Identifier: AGPL-3.0-or-later
//! Join engine reports to the replay-owned settlement maps.

pub(crate) mod accounting;

use crate::exact_probabilistic::ItemExec;
use crate::exact_probabilistic::{ProductRefusal, ProductStop};
use crate::extent_failure::{classify_extent_failure, ExtentFailureDisposition};
use crate::value_check::{ValueCounterexample, ValueOutcome, ValueReport};
use filament_semantic_value::catalog::{CatalogCode, InternalFault};
use fsl_eval::simulation::NotSimulated;
use fsl_replay::settle::settle_value_outcome;
use fsl_replay::settle::zone_check::ZoneSettleRefusal;
use fsl_replay::statistical::SubjectLimits;
use fsl_replay::{
    settle_exact_prob_build_issue, ExactProbBuildIssue, ExactProbBuildRecord, NotStochasticState,
    UnavailabilityCause,
};
use ix_trace_rs::implements;

use super::{AnalyzeRefusal, Refusal};

/// The FR-281 "Engine refusals" row of an EN-6 settlement refusal.
pub(super) fn zone_settle_refusal(refusal: ZoneSettleRefusal) -> Result<Refusal, AnalyzeRefusal> {
    match refusal {
        ZoneSettleRefusal::ReplayMaterialization(original) => {
            Err(AnalyzeRefusal::ReplayMaterialization(original))
        }
        ZoneSettleRefusal::CertificateRetention { rejection, failure } => {
            Err(AnalyzeRefusal::CertificateRetention { rejection, failure })
        }
        ZoneSettleRefusal::Check(refusal) => super::items::zone_refusal(refusal),
    }
}

/// Settle a product build refusal. A request refusal has no terminal record;
/// every run stop or settled build failure has an FR-331 result.
#[implements("FR-203-AC-2", "FR-203-AC-16", "FR-203-AC-17")]
#[implements("FR-204-AC-59")]
pub(crate) fn settle_product_refusal(
    refusal: ProductRefusal,
    subject: SubjectLimits<'_>,
    item: &ItemExec<'_>,
) -> Result<ExactProbBuildRecord, ProductRefusal> {
    let issue = match refusal {
        ProductRefusal::NotMarkovOutput(cause, output) => {
            return Ok(settle_exact_prob_build_issue(
                ExactProbBuildIssue::NotMarkov(cause),
                subject,
                item.route(),
            )
            .map_err(|issue| ProductRefusal::BuildIssue(Box::new(issue)))?
            .with_backend_transition(*output));
        }
        request @ ProductRefusal::ReferenceOutput(_) => return Err(request),
        request @ ProductRefusal::BuildIssue(_) => return Err(request),
        request @ ProductRefusal::Admission(_) => return Err(request),
        ProductRefusal::NotSimulated(refusal) => match *refusal {
            request @ (NotSimulated::RequiresBound(_)
            | NotSimulated::UnboundCapacity(_)
            | NotSimulated::ConflictingIdentity(_)
            | NotSimulated::ProtocolInitial(_)
            | NotSimulated::KernelFailure(_)) => {
                return Err(ProductRefusal::not_simulated(request))
            }
            NotSimulated::Stopped(stop) => {
                return Err(ProductRefusal::Stopped(ProductStop::Record(Box::new(stop))));
            }
            NotSimulated::Extent(failure) => match classify_extent_failure(&failure) {
                ExtentFailureDisposition::ResourceExhausted => {
                    ExactProbBuildIssue::ResourceExhausted
                }
                ExtentFailureDisposition::Failed(code) => ExactProbBuildIssue::Failed(code),
                ExtentFailureDisposition::Stopped(stop) => {
                    return match item.stop_record(stop) {
                        Ok(record) => Err(ProductRefusal::Stopped(ProductStop::Record(record))),
                        Err(_) => Err(ProductRefusal::Internal(InternalFault::new(
                            "exact-probability",
                            "extent-stop-record-is-not-a-stop",
                        ))),
                    };
                }
            },
            refusal @ (NotSimulated::GeneratorMismatch { .. }
            | NotSimulated::EmptyInitial
            | NotSimulated::Workers
            | NotSimulated::ParallelWorkspace { .. }
            | NotSimulated::KeyEncoding(_)) => {
                ExactProbBuildIssue::Failed(refusal.catalog_code().unwrap_or(CatalogCode::new(
                    "runtime_invariant",
                    "established-invariant-broken",
                )))
            }
        },
        // FR-204's digital product exposes these recognized unsupported
        // forms as typed EN-5 terminal causes.
        ProductRefusal::StrictClockConstraint { span } => {
            ExactProbBuildIssue::Unsupported(UnavailabilityCause::StrictClockConstraint { span })
        }
        ProductRefusal::DelayDistribution { operation } => {
            ExactProbBuildIssue::Unsupported(UnavailabilityCause::DelayDistribution { operation })
        }
        ProductRefusal::ZeroDelayCycle { states } => {
            let mut identities = Vec::with_capacity(states.len());
            for key in &states {
                match key.digital_cycle_identity(item) {
                    Ok(identity) => identities.push(identity),
                    Err(crate::exact_probabilistic::Fail::Stopped(record)) => {
                        return Err(ProductRefusal::Stopped(ProductStop::Record(record)));
                    }
                    Err(crate::exact_probabilistic::Fail::Kernel(_)) => {
                        return Err(ProductRefusal::Internal(InternalFault::new(
                            "exact-probability",
                            "digital-cycle-identity-kernel-failure",
                        )));
                    }
                }
            }
            ExactProbBuildIssue::Unsupported(UnavailabilityCause::ZeroDelayCycle {
                states: identities,
            })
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
        ProductRefusal::Expansion(stop) => ExactProbBuildIssue::Expansion(*stop),
        ProductRefusal::NotMarkov(cause) => ExactProbBuildIssue::NotMarkov(cause),
        ProductRefusal::UndecidedSuccessor(_) => ExactProbBuildIssue::UndecidedSuccessor,
        ProductRefusal::PredicateRefused(outcome) => ExactProbBuildIssue::Predicate(*outcome),
        ProductRefusal::PredicateShared(outcome) => ExactProbBuildIssue::PredicateShared(outcome),
        ProductRefusal::Translation(_) | ProductRefusal::Internal(_) => {
            ExactProbBuildIssue::BrokenInvariant
        }
        ProductRefusal::Stopped(ProductStop::NativeConstruction(stop)) => {
            ExactProbBuildIssue::Expansion(*stop)
        }
        ProductRefusal::Stopped(ProductStop::Limit { limit, value }) => {
            ExactProbBuildIssue::Limit { limit, value }
        }
        ProductRefusal::Stopped(ProductStop::Cancelled(source)) => {
            ExactProbBuildIssue::Cancelled(source)
        }
        request @ ProductRefusal::Stopped(ProductStop::Record(_)) => return Err(request),
    };
    settle_exact_prob_build_issue(issue, subject, item.route())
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value_check::{ValueOutcome, ValueReport};
    use filament_semantic_value::catalog::CatalogCode;
    use fsl_eval::simulation::model::ExpansionLimits;
    use fsl_replay::{IncompleteCause, ModelCheckLimit, TerminalValue, UnavailabilityCause};
    use ix_trace_rs::trace;

    #[trace("TC-638", "FR-203-AC-3", "FR-203-AC-6")]
    #[test]
    fn value_undecided_and_parity_settle_inconclusive_without_a_counterexample() {
        use filament_semantic_value::catalog::Category;

        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        let claim = filament_exact::Origin::construct(
            filament_exact::Role::construct("claim".to_owned(), exec.bounds(), exec.builder())
                .expect("the claim role"),
            0,
            exec.bounds(),
            exec.builder(),
        )
        .expect("the claim origin");
        let settle_one = |outcome| {
            let report = ValueReport::Found(
                outcome,
                Vec::new(),
                fsl_replay::OccurrenceKey::new(crate::test_ids::node_key([1]), claim.clone()),
            );
            value(
                report,
                fsl_foundation::RequestIndex::new(0),
                fsl_foundation::BackendId::new("value-checker"),
            )
        };

        let (undecided, none) = settle_one(ValueOutcome::Undecided);
        assert!(none.is_none());
        assert_eq!(undecided.value().category(), Category::Inconclusive);

        let (parity, none) = settle_one(ValueOutcome::ReplayParity);
        assert!(none.is_none());
        assert_eq!(parity.value().category(), Category::Inconclusive);
    }

    #[trace("TC-1166", "FR-203-AC-7")]
    #[test]
    fn product_stops_settle_exact_limits_and_expansion_limits() {
        let root = crate::test_context::TestRoot::new();
        let item = ItemExec::new(root.exec(), u64::MAX);
        let subject = SubjectLimits {
            expansion: ExpansionLimits { max_candidates: 2 },
            meter: item.bounds().limits(),
        };
        let product_limit = settle_product_refusal(
            ProductRefusal::Stopped(ProductStop::Limit {
                limit: ModelCheckLimit::ExactProbMaxStates,
                value: 1_000,
            }),
            subject,
            &item,
        )
        .expect("a reached budget settles");
        assert!(matches!(
            product_limit.value(),
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                if stop.setting == Some(ModelCheckLimit::ExactProbMaxStates.setting())
                    && stop.bound == Some(1_000)
        ));

        let expansion = settle_product_refusal(
            ProductRefusal::expansion(fsl_eval::simulation::ExpansionFailure::Stopped(
                fsl_foundation::stop_record::StopRecord {
                    cause: fsl_foundation::stop_record::StopCause::SearchLimit,
                    setting: Some(ModelCheckLimit::MaxCandidates.setting()),
                    bound: Some(2),
                    needed: None,
                    location: None,
                    call_stack: Vec::new(),
                    position: None,
                    steps: None,
                },
            )),
            subject,
            &item,
        )
        .expect("a named expansion budget settles");
        assert!(matches!(
            expansion.value(),
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                if stop.setting == Some(ModelCheckLimit::MaxCandidates.setting())
                    && stop.bound == Some(2)
        ));
    }

    #[trace("TC-638", "FR-203-AC-2")]
    #[test]
    fn product_extent_limit_settles_as_resource_exhausted() {
        let root = crate::test_context::TestRoot::new();
        let item = ItemExec::new(root.exec(), u64::MAX);
        let subject = SubjectLimits {
            expansion: ExpansionLimits { max_candidates: 2 },
            meter: item.bounds().limits(),
        };
        let record = settle_product_refusal(
            ProductRefusal::not_simulated(NotSimulated::Extent(
                fsl_semantics::family::ClassifyFailure::Limit(
                    fsl_foundation::diagnostic::LimitExceeded::new(
                        fsl_foundation::setting::Setting::S3Nodes,
                        1,
                        2,
                    ),
                ),
            )),
            subject,
            &item,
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
        let root = crate::test_context::TestRoot::new();
        let item = ItemExec::new(root.exec(), u64::MAX);
        let subject = SubjectLimits {
            expansion: ExpansionLimits { max_candidates: 2 },
            meter: item.bounds().limits(),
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
            let settled = settle_product_refusal(refusal, subject, &item)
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
        let root = crate::test_context::TestRoot::new();
        let item = ItemExec::new(root.exec(), u64::MAX);
        let subject = SubjectLimits {
            expansion: ExpansionLimits { max_candidates: 2 },
            meter: item.bounds().limits(),
        };
        let first = crate::exact_probabilistic::ProbKey {
            binding: None,
            model: vec![0x02],
            monitor: None,
            accumulator: None,
            pending: None,
            certificate_state: None,
            activation_binding: None,
        };
        let second = crate::exact_probabilistic::ProbKey {
            binding: None,
            model: vec![0x01],
            monitor: None,
            accumulator: None,
            pending: None,
            certificate_state: None,
            activation_binding: None,
        };
        let identities = vec![
            first.digital_cycle_identity(&item).expect("identity fits"),
            second.digital_cycle_identity(&item).expect("identity fits"),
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
            &item,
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

#[cfg(test)]
mod zone_document_tests {
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-128-AC-20")]
    fn replay_materialization_denial_keeps_the_analyzer_document() {
        let cancel = filament_exact::Cancel::new();
        let bounds =
            fsl_replay_spine::route::route_bounds(crate::test_context::value_limits(), &cancel);
        let exec = fsl_replay_spine::route::route_ctx(
            &bounds,
            filament_eval::StorageLimits {
                pending_bytes: 0,
                builder_bytes: 0,
            },
        );
        let original = crate::analyze::copy_replay_documents([b"x".as_slice()], &exec)
            .expect_err("the route's builder bound denies replay document storage");
        assert!(matches!(
            &original,
            fsl_replay::ReplayRefusal::ValueMaterialization(stop)
                if matches!(
                    stop,
                    filament_exact::Stop::Physical(
                        filament_exact::PhysicalStop::WorkspaceLimit { .. }
                    )
                )
        ));
        let error = crate::analyze::AnalyzeRefusal::ReplayMaterialization(Box::new(original));
        let document: serde_json::Value = serde_json::from_slice(
            &fsl_command::outcome_format::outcome_document_bytes(
                &error.document_for(fsl_replay::Operation::Analyze),
            )
            .expect("the replay denial writes through the canonical analyzer writer"),
        )
        .expect("the replay denial serializes through the canonical analyzer writer");
        assert_eq!(document["last_stage"], "S6c");
        assert_eq!(document["diagnostics"][0]["code"], "resource_exhausted");
        assert_eq!(
            document["diagnostics"][0]["cause"],
            "insufficient-next-charge"
        );
    }

    #[test]
    #[trace("FR-286-AC-43")]
    fn zone_source_key_refusal_keeps_its_analyzer_document() {
        use filament_semantic_value::semantic_node::IdentityRefusal;
        use fsl_eval::simulation::model::ModelKeyError;
        use fsl_foundation::diagnostic::Code;

        let cases = [
            (
                ModelKeyError::Stopped(
                    fsl_foundation::stop_record::StopRecord::from_kernel(
                        filament_exact::Stop::ValueLimit {
                            limit: filament_exact::LimitKind::ValueOccurrences,
                            bound: 1,
                            needed: filament_exact::Needed::AtLeast(2),
                        },
                        "identity.input_bytes",
                    )
                    .expect("value limit is a canonical stop"),
                ),
                Code::ResourceExhausted,
            ),
            (ModelKeyError::SizeOverflow, Code::ResourceExhausted),
            (
                ModelKeyError::Unsupported("retained-type"),
                Code::UnknownRequiredFeature,
            ),
            (
                ModelKeyError::TransitionIdentity(IdentityRefusal::NonCanonical),
                Code::InvalidRuntimeInput,
            ),
            (
                ModelKeyError::TransitionIdentity(IdentityRefusal::InputBytes {
                    bound: 17,
                    required: 29,
                }),
                Code::StageLimitExceeded,
            ),
            (
                ModelKeyError::TransitionIdentity(IdentityRefusal::Allocation { requested: 43 }),
                Code::ResourceExhausted,
            ),
        ];
        for (original, expected_code) in cases {
            let allocation = matches!(
                &original,
                ModelKeyError::TransitionIdentity(IdentityRefusal::Allocation { .. })
            );
            let error = crate::analyze::AnalyzeRefusal::ZoneSourceKey {
                original,
                code: expected_code,
            };
            let document: serde_json::Value = serde_json::from_slice(
                &fsl_command::outcome_format::outcome_document_bytes(
                    &error.document_for(fsl_replay::Operation::Analyze),
                )
                .expect("the source-key refusal writes through the canonical analyzer writer"),
            )
            .expect("the source-key refusal serializes through the canonical analyzer writer");
            assert_eq!(document["diagnostics"][0]["code"], expected_code.as_str());
            let message = document["diagnostics"][0]["message"]
                .as_str()
                .expect("the source-key diagnostic has text");
            if allocation {
                assert!(message.contains("native allocation failed"), "{message}");
            } else {
                assert!(message.contains(expected_code.as_str()), "{message}");
            }
            assert!(!message.contains("ModelKeyError"), "{message}");
            assert!(!message.contains("Unsupported"), "{message}");
            assert!(
                !message.contains('{') && !message.contains('}'),
                "{message}"
            );
            if allocation {
                assert_eq!(document["diagnostics"][0]["cause"], "allocation-failed");
                assert_eq!(
                    document["diagnostics"][0]["details"],
                    serde_json::json!({"requested": "43"})
                );
            }
        }
    }
}
