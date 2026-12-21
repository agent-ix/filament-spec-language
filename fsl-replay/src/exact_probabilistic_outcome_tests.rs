// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whole exact-probability settlement and outcome assertions at their common facade.

use super::*;
use filament_semantic_value::catalog::CatalogCode;
use fsl_eval::simulation::model::ClauseOutcome;
use fsl_eval::simulation::ExpansionLimit;
use fsl_replay_base::exact_probabilistic::ExactProbBuildIssue;
use fsl_replay_base::statistical::settle::vocabulary::SubjectLimits;
use fsl_replay_settle::settle::exact_probabilistic::{
    settle_exact_prob_build_issue, ExactProbBuildRecord,
};
use std::sync::Arc;

// The unchanged failure code supplied to these original negative fixtures.
const BROKEN: CatalogCode = CatalogCode::new("runtime_invariant", "established-invariant-broken");
use filament_exact::{CancelCause, Integer, IntegerInterval, ValueLimits};

/// Settle `issue` under a never-cancelled route context.
fn settle(
    issue: ExactProbBuildIssue,
    subject: SubjectLimits<'_>,
) -> Result<ExactProbBuildRecord, ExactProbBuildIssue> {
    let bounds = fsl_replay_spine::route::test_bounds();
    settle_exact_prob_build_issue(
        issue,
        subject,
        &fsl_replay_spine::route::route_exec(&bounds),
    )
}

/// Value limits of 64 in every dimension.
const fn limits_64() -> ValueLimits {
    ValueLimits {
        integer_bits: 64,
        decimal_digits: 64,
        scale_expansion: 64,
        text_input_bytes: 64,
        text_scalars: 64,
        normalized_scalars: 64,
        unit_edges: 64,
        value_occurrences: 64,
    }
}
use fsl_eval::simulation::model::ExpansionLimits;
use fsl_eval::simulation::ExpansionStop;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
use fsl_replay_settle::TerminalRecord;
use ix_trace_rs::trace;

#[trace("FR-090-AC-27", "FR-203-AC-2")]
#[test]
fn shared_predicate_settlement_retains_the_original_semantic_cause() {
    let source = Arc::new(ClauseOutcome::FamilyIncomplete(Box::new(
        fsl_foundation::semantic_incomplete::SemanticIncomplete {
            code: "unavailable_observation".to_owned(),
            cause: "missing-required-valuation".to_owned(),
            fields: fsl_foundation::semantic_incomplete::IncompleteFields::Projected(None),
            occurrence_index: Some(3),
            value_path: None,
            source: None,
        },
    )));
    let ClauseOutcome::FamilyIncomplete(original) = source.as_ref() else {
        unreachable!("the fixture retains the actual incomplete variant")
    };
    let meter = crate::limits::default_value_limits();
    let settled = settle(
        ExactProbBuildIssue::PredicateShared(Arc::clone(&source)),
        SubjectLimits {
            expansion: ExpansionLimits { max_candidates: 2 },
            meter: &meter,
        },
    )
    .expect("retaining the existing source does not construct a native value");
    let TerminalValue::Incomplete(IncompleteCause::RetainedFamilySemanticIncomplete(retained)) =
        settled.value()
    else {
        panic!("the original shared family incomplete remains typed")
    };
    assert!(std::ptr::eq(retained.cause(), original.as_ref()));
    assert_eq!(retained.cause().occurrence_index, Some(3));
    assert_eq!(retained.cause().code, "unavailable_observation");
    assert_eq!(retained.cause().cause, "missing-required-valuation");
    assert_eq!(settled.diagnostic(), None);
}

#[trace("FSpec-FR-331-AC-74", "FR-203-AC-2")]
#[test]
fn allocation_settlement_returns_the_original_owned_or_shared_build_issue() {
    use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
    let meter = crate::limits::default_value_limits();
    let subject = SubjectLimits {
        expansion: ExpansionLimits { max_candidates: 2 },
        meter: &meter,
    };
    let source = Arc::new(ClauseOutcome::Allocation {
        requested: 37,
        location: Some(ExpressionLocation::at(ExpressionOwner::Expression, &[2, 4])),
    });
    let original = match source.as_ref() {
        ClauseOutcome::Allocation { location, .. } => {
            location.as_ref().expect("the original point")
        }
        _ => unreachable!("the fixture is an allocation failure"),
    };
    let issue = settle(
        ExactProbBuildIssue::PredicateShared(Arc::clone(&source)),
        subject,
    )
    .expect_err("a physical allocation failure has no terminal value");
    let (requested, location) = issue.allocation().expect("the original physical request");
    assert_eq!(requested, 37);
    assert!(std::ptr::eq(
        location.expect("the point is retained"),
        original
    ));
    assert!(
        matches!(issue, ExactProbBuildIssue::PredicateShared(actual) if Arc::ptr_eq(&actual, &source))
    );

    let issue = settle(
        ExactProbBuildIssue::Predicate(ClauseOutcome::Allocation {
            requested: 41,
            location: Some(ExpressionLocation::at(ExpressionOwner::Expression, &[5])),
        }),
        subject,
    )
    .expect_err("the owned physical failure also stays an issue");
    assert!(
        matches!(issue, ExactProbBuildIssue::Predicate(ClauseOutcome::Allocation { requested: 41, location: Some(location) }) if location == ExpressionLocation::at(ExpressionOwner::Expression, &[5]))
    );

    let issue = settle(
        ExactProbBuildIssue::Expansion(ExpansionStop::allocation(43)),
        subject,
    )
    .expect_err("the original expansion carrier is retained");
    assert!(
        matches!(issue, ExactProbBuildIssue::Expansion(stop) if stop.allocation_requested == Some(43) && stop.limit.is_none())
    );
}

fn not_markov() -> fsl_eval::simulation::model::NotMarkov {
    let transition = fsl_eval::simulation::model::ScheduledIdentity {
        operation: r#""tick""#.to_owned(),
        receiver: crate::test_support::fixture_object_reference(
            crate::fixture_universe(1),
            crate::fixture_effective(2),
            "n",
        ),
        arguments: Vec::new(),
    };
    let drawn_transition = filament_semantic_value::model_transition::ModelTransition::new(
        transition.operation.clone(),
        Some(
            fsl_eval::simulation::model::reference_canonical_text(&transition.receiver)
                .expect("a receiver"),
        ),
        Vec::new(),
        filament_canonical::Limits::new(u64::MAX),
    )
    .expect("a transition");
    fsl_eval::simulation::model::NotMarkov {
        state: fsl_eval::simulation::StateKey::from_canonical_bytes(b"\"healthy\"".to_vec()),
        transition,
        drawn_transition,
        random: Vec::new(),
        post_states: 0,
        post_state_examples: Vec::new(),
    }
}

/// Invalid count/evidence combinations cannot become a terminal cause,
/// whether built directly, settled by EN-5, or used by the planner writer.
#[trace("TC-622", "FR-187-AC-3", "TC-638", "FR-203-AC-7")]
#[test]
fn malformed_not_markov_evidence_fails_before_terminal_serialization() {
    use crate::outcome::OutcomeItem;
    use fsl_eval::simulation::StateKey;

    let key = |bytes: &[u8]| StateKey::from_canonical_bytes(bytes.to_vec());
    let a = key(b"1");
    let b = key(b"2");
    let c = key(b"3");
    let cases = [
        (1, Vec::new()),
        (0, vec![a.clone(), b.clone()]),
        (2, Vec::new()),
        (2, vec![a.clone()]),
        (2, vec![a.clone(), a.clone()]),
        (2, vec![b.clone(), a.clone()]),
        (4, vec![a, b, c]),
    ];
    let meter = crate::limits::default_value_limits();
    for (count, examples) in cases {
        let cause = || {
            let mut cause = not_markov();
            cause.post_states = count;
            cause.post_state_examples = examples.clone();
            cause
        };
        let unsupported = || UnavailabilityCause::NotMarkov(Box::new(cause()));
        let settled = settle(
            ExactProbBuildIssue::NotMarkov(Box::new(cause())),
            SubjectLimits {
                expansion: ExpansionLimits { max_candidates: 64 },
                meter: &meter,
            },
        )
        .expect("the fixture native construction succeeds")
        .into_terminal(RequestIndex::new(0), BackendId::new("en-5"));
        let direct = TerminalRecord::unsupported(
            RequestIndex::new(0),
            BackendId::new("en-5"),
            unsupported(),
        );
        let planner = fsl_replay_base::proof_result::TerminalRecord::from_value(
            RequestIndex::new(0),
            TerminalValue::Unsupported(unsupported()),
        );
        fn assert_failed<A>(
            mut record: fsl_replay_base::proof_result::TerminalStorage<A>,
            count: u64,
        ) {
            assert!(
                matches!(record.value(), TerminalValue::Failed),
                "count {count}"
            );
            assert_eq!(record.diagnostic(), Some(BROKEN));
            let wire = serde_json::to_value(OutcomeItem::from_terminal(&mut record)).unwrap();
            assert_eq!(wire["result"], "failed");
            assert_eq!(wire["cause"]["kind"], "established-invariant-broken");
            assert!(wire["cause"].get("post_state_count").is_none(), "{wire}");
        }
        assert_failed(settled, count);
        assert_failed(direct, count);
        assert_failed(planner, count);
    }
}

#[trace("TC-638", "FR-203-AC-6", "FR-203-AC-7")]
#[test]
fn build_stops_and_refusals_have_the_fr203_terminal_map() {
    use crate::test_support::{fixture_bounds, fixture_rational, fixture_storage};
    use fsl_foundation::stop_record::StopCause;
    let integer_bits = filament_exact::Stop::ValueLimit {
        limit: filament_exact::LimitKind::IntegerBits,
        bound: 64,
        needed: filament_exact::Needed::Exact(65),
    };
    let exact = |numerator, denominator| {
        fsl_replay_base::result::terminal_data::ExactRational::new(
            fixture_rational(numerator, denominator),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("a fixture terminal rational")
    };
    let meter = limits_64();
    let subject = SubjectLimits {
        expansion: ExpansionLimits { max_candidates: 2 },
        meter: &meter,
    };
    let cases = [
        (
            ExactProbBuildIssue::Limit {
                limit: ModelCheckLimit::ExactProbMaxStates,
                value: 1_000,
            },
            TerminalValue::Incomplete(IncompleteCause::LimitReached {
                limit: ModelCheckLimit::ExactProbMaxStates,
                value: 1_000,
                required: None,
            }),
            None,
        ),
        (
            ExactProbBuildIssue::NotMarkov(Box::new(not_markov())),
            TerminalValue::Unsupported(UnavailabilityCause::NotMarkov(Box::new(not_markov()))),
            None,
        ),
        (
            ExactProbBuildIssue::UndecidedSuccessor,
            TerminalValue::Inconclusive(InconclusiveCause::UndecidedSuccessor),
            None,
        ),
        (
            ExactProbBuildIssue::Expansion(ExpansionStop {
                allocation_requested: None,
                cause: CatalogCode::new("resource_exhausted", "insufficient-next-charge"),
                limit: Some(ExpansionLimit::MaxCandidates),
                kernel: None,
            }),
            TerminalValue::Incomplete(IncompleteCause::LimitReached {
                limit: ModelCheckLimit::MaxCandidates,
                value: 2,
                required: None,
            }),
            None,
        ),
        (
            ExactProbBuildIssue::Expansion(ExpansionStop {
                allocation_requested: None,
                cause: CatalogCode::new("resource_exhausted", "insufficient-next-charge"),
                limit: None,
                kernel: None,
            }),
            TerminalValue::Failed,
            Some(CatalogCode::new(
                "resource_exhausted",
                "insufficient-next-charge",
            )),
        ),
        (
            ExactProbBuildIssue::BrokenInvariant,
            TerminalValue::Failed,
            Some(BROKEN),
        ),
        (
            ExactProbBuildIssue::Cancelled(CancelCause::Requested),
            TerminalValue::Incomplete(IncompleteCause::Cancelled {
                source: CancelCause::Requested,
            }),
            None,
        ),
        (
            ExactProbBuildIssue::PrecisionBudget {
                lower: fixture_rational(1, 3),
                upper: fixture_rational(2, 3),
            },
            TerminalValue::Incomplete(IncompleteCause::PrecisionBudget {
                lower: Box::new(exact(1, 3)),
                upper: Box::new(exact(2, 3)),
            }),
            None,
        ),
        (
            // An expansion stopped by a kernel value limit keeps that stop.
            ExactProbBuildIssue::Expansion(ExpansionStop::from(integer_bits.clone())),
            TerminalValue::Incomplete(IncompleteCause::Stopped {
                stop: fsl_replay_spine::route::route_exec(fixture_bounds())
                    .stop_record(integer_bits.clone())
                    .expect("a value limit is a stop"),
            }),
            None,
        ),
        (
            // A value limit with no kernel stop beside it names no configured
            // budget.
            ExactProbBuildIssue::Expansion(ExpansionStop {
                allocation_requested: None,
                cause: CatalogCode::new("resource_exhausted", "insufficient-next-charge"),
                limit: Some(ExpansionLimit::ValueLimit(
                    filament_exact::LimitKind::IntegerBits,
                )),
                kernel: None,
            }),
            TerminalValue::Incomplete(IncompleteCause::ResourceExhausted),
            None,
        ),
        (
            ExactProbBuildIssue::Predicate(ClauseOutcome::KernelRefused(
                filament_exact::Refusal::IntegerOutOfDomain {
                    target: filament_exact::StorageBox::admitted(
                        IntegerInterval::construct(
                            Integer::from(0_i64),
                            Integer::from(1_i64),
                            fixture_bounds(),
                            fixture_storage(),
                        )
                        .expect("fixture interval"),
                        fixture_bounds(),
                        fixture_storage(),
                    )
                    .expect("admitted interval"),
                },
            )),
            TerminalValue::Failed,
            Some(CatalogCode::new("integer_out_of_domain", "outside-domain")),
        ),
        (
            ExactProbBuildIssue::Predicate(ClauseOutcome::KernelRefused(
                filament_exact::Refusal::CheckedInvariant {
                    cause: filament_exact::CheckedInvariantCause::NativeIntegerCapacityBreach,
                },
            )),
            TerminalValue::Failed,
            Some(BROKEN),
        ),
        (
            ExactProbBuildIssue::Predicate(ClauseOutcome::NotBoolean),
            TerminalValue::Failed,
            Some(BROKEN),
        ),
        (
            ExactProbBuildIssue::Failed(CatalogCode::new("invalid_runtime_input", "invalid-value")),
            TerminalValue::Failed,
            Some(CatalogCode::new("invalid_runtime_input", "invalid-value")),
        ),
        (
            ExactProbBuildIssue::Predicate(ClauseOutcome::KernelStopped(integer_bits.clone())),
            TerminalValue::Incomplete(IncompleteCause::Stopped {
                stop: fsl_replay_spine::route::route_exec(fixture_bounds())
                    .stop_record(integer_bits.clone())
                    .expect("a value limit is a stop"),
            }),
            None,
        ),
    ];

    for (issue, expected, diagnostic) in cases {
        let record = settle(issue, subject).expect("the fixture native construction succeeds");
        match (record.value(), expected) {
            (TerminalValue::Failed, TerminalValue::Failed)
            | (
                TerminalValue::Inconclusive(InconclusiveCause::UndecidedSuccessor),
                TerminalValue::Inconclusive(InconclusiveCause::UndecidedSuccessor),
            ) => {}
            (TerminalValue::Unsupported(actual), TerminalValue::Unsupported(expected)) => {
                assert_eq!(actual, &expected)
            }
            (
                TerminalValue::Incomplete(IncompleteCause::LimitReached {
                    limit,
                    value,
                    required,
                }),
                TerminalValue::Incomplete(IncompleteCause::LimitReached {
                    limit: expected_limit,
                    value: expected_value,
                    required: expected_required,
                }),
            ) => {
                assert_eq!(*limit, expected_limit);
                assert_eq!(*value, expected_value);
                assert_eq!(required, &expected_required);
            }
            (
                TerminalValue::Incomplete(IncompleteCause::Cancelled { source }),
                TerminalValue::Incomplete(IncompleteCause::Cancelled { source: expected }),
            ) => assert_eq!(*source, expected),
            (
                TerminalValue::Incomplete(IncompleteCause::Stopped { stop }),
                TerminalValue::Incomplete(IncompleteCause::Stopped { stop: expected }),
            ) => {
                assert_eq!(stop.cause, StopCause::ValueLimit);
                assert_eq!(stop, &expected);
            }
            (
                TerminalValue::Incomplete(IncompleteCause::ResourceExhausted),
                TerminalValue::Incomplete(IncompleteCause::ResourceExhausted),
            ) => {}
            (
                TerminalValue::Incomplete(IncompleteCause::PrecisionBudget { lower, upper }),
                TerminalValue::Incomplete(IncompleteCause::PrecisionBudget {
                    lower: expected_lower,
                    upper: expected_upper,
                }),
            ) => {
                assert_eq!(lower, &expected_lower);
                assert_eq!(upper, &expected_upper);
            }
            (actual, expected) => {
                panic!("the original terminal map differs: {actual:?}, expected {expected:?}")
            }
        }
        assert_eq!(record.diagnostic(), diagnostic);
        assert_ne!(
            record.value().category(),
            filament_semantic_value::catalog::Category::Success
        );
    }
}

#[trace("TC-639", "FR-204-AC-2", "FR-204-AC-4")]
#[test]
fn digital_product_unsupported_causes_keep_their_wire_identities() {
    let meter = limits_64();
    let subject = SubjectLimits {
        expansion: ExpansionLimits { max_candidates: 2 },
        meter: &meter,
    };
    let cases: [(fn() -> UnavailabilityCause, &str); 4] = [
        (
            || UnavailabilityCause::StrictClockConstraint {
                span: fsl_foundation::Span { start: 0, end: 1 },
            },
            "strict-clock-constraint",
        ),
        (
            || UnavailabilityCause::DelayDistribution {
                operation: "M::Call::send".to_owned(),
            },
            "delay-distribution",
        ),
        (
            || UnavailabilityCause::ZeroDelayCycle {
                states: vec!["state-1".to_owned()],
            },
            "zero-delay-cycle",
        ),
        (
            || UnavailabilityCause::TimedFormShape {
                span: fsl_foundation::Span { start: 0, end: 1 },
                claim: None,
                member: None,
            },
            "timed-form-shape",
        ),
    ];

    for (cause, wire_name) in cases {
        let record = settle(ExactProbBuildIssue::Unsupported(cause()), subject)
            .expect("the fixture native construction succeeds");
        let TerminalValue::Unsupported(settled) = record.value() else {
            unreachable!("an unsupported build issue stays unsupported")
        };
        assert_eq!(settled, &cause());
        assert_eq!(settled.as_str(), wire_name);
    }
}
