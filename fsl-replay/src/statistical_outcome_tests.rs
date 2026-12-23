// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whole statistical settlement and outcome assertions at their common facade.

use filament_semantic_value::catalog::CatalogCode;
use fsl_eval::simulation::model::ClauseOutcome;
use fsl_eval::simulation::{ExpansionFailure, ExpansionLimit};
use fsl_replay_base::statistical::vocabulary::{
    StatisticalOutcome, StatisticalRefusal, StatisticalStop, StatisticalUnsupported,
};
use fsl_replay_settle::statistical::settle::{
    settle_statistical, statistical_terminal_record, StatisticalRecord, SubjectLimits,
};

// The unchanged failure code supplied to these original negative fixtures.
const BROKEN: CatalogCode = CatalogCode::new("runtime_invariant", "established-invariant-broken");

use filament_exact::{CancelCause, Integer, Rational, ValueLimits};
use filament_semantic_value::catalog::Category;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::selection::DefinitionRef;
use fsl_eval::simulation::model::ExpansionLimits;
use fsl_foundation::stop_record::{StopCause, StopRecord, StopUnit};
use fsl_replay_base::model_check::bound::verdict::Decision;
use fsl_replay_base::statistical::settle::vocabulary::UnsettledRefusal;
use ix_trace_rs::trace;

use super::*;
use crate::outcome::{Operation, OutcomeDocument, OutcomeItem};
use crate::statistical::{
    ClaimForm, Coverage, StatisticalBasis, StatisticalConfidence, StatisticalLimit,
    StatisticalMethod, StatisticalProvenance, StatisticalVerdict, TestResult, UndecidedCause,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
fn ratio(numerator: u64, denominator: u64) -> Rational {
    crate::test_support::fixture_rational(numerator, denominator)
}

fn basis() -> StatisticalBasis {
    let hundredth = ratio(1, 100);
    StatisticalBasis {
        method: StatisticalMethod::Okamoto,
        delay_grid_bits: None,
        confidence: StatisticalConfidence::new(
            hundredth.fixture_copy(),
            hundredth.fixture_copy(),
            hundredth.fixture_copy(),
        )
        .expect("confidence"),
        samples: 23_026,
        draws: 23_026,
        tests: 1,
        alpha_per_test: hundredth.fixture_copy(),
        beta_per_test: hundredth,
        coverage: Coverage::FiniteSample,
    }
}

/// A `tick` with no argument and no post-state.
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
    let drawn_transition = ModelTransition::new(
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

fn provenance() -> StatisticalProvenance {
    StatisticalProvenance {
        seed: 7,
        sampler: DefinitionRef::new("agent-ix", "filament.simulation.sampler/v1").expect("sampler"),
        timed_horizon: None,
        delay_grid_bits: None,
        max_sample_steps: None,
        tests: Vec::new(),
    }
}

fn completed(decision: Decision) -> StatisticalOutcome {
    StatisticalOutcome::Completed(Box::new(StatisticalVerdict {
        decision,
        bound: crate::statistical::VerdictBound {
            form: crate::statistical::ClaimForm::Probability,
            comparison: crate::statistical::BoundComparison::GreaterOrEqual,
            threshold: ratio(99, 100),
            level: None,
        },
        estimate: Some(ratio(97, 100)),
        interval: Some((ratio(96, 100), ratio(98, 100))),
        quantile: None,
        basis: basis(),
        provenance: provenance(),
        tests: Vec::new(),
        witnesses: Vec::new(),
        witnesses_found: 0,
    }))
}

#[trace("FR-192-AC-1", "FSpec-FR-331-AC-87")]
#[test]
fn shared_measured_value_keeps_its_decision_and_terminal_storage() {
    use std::sync::Arc;
    let fixture = FixtureContext::new();
    let storage =
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Retained, 65_536);
    let record = settle(completed(Decision::Rejected));
    let TerminalValue::Measured(verdict) = record.value() else {
        panic!("the fixture must settle the measured verdict");
    };
    let measured = std::ptr::from_ref(verdict.as_ref());
    assert_eq!(record.measured(), Some(Decision::Rejected));
    assert_eq!(record.category(), Category::Violation);
    let terminal =
        statistical_terminal_record(record, RequestIndex::new(0), BackendId::new("en-4"));
    let (terminal, original) = terminal
        .try_share_value(fixture.bounds(), &storage)
        .expect("the measured terminal value admits its shared retention");
    let prefix = storage.live();
    assert!(prefix > 0);
    let TerminalValue::Measured(verdict) = terminal.value() else {
        panic!("the shared terminal retains the measured verdict");
    };
    assert_eq!(std::ptr::from_ref(verdict.as_ref()), measured);
    assert_eq!(verdict.decision, Decision::Rejected);
    let (terminal, repeated) = terminal
        .try_share_value(fixture.bounds(), &storage)
        .expect("an existing retained source is shared again");
    assert!(Arc::ptr_eq(&original, &repeated));
    assert!(std::ptr::eq(terminal.value(), original.native_value()));
    let TerminalValue::Shared(actual) = terminal.into_value() else {
        panic!("terminal conversion must keep the original retained source");
    };
    assert!(Arc::ptr_eq(&actual, &original));
    assert_eq!(storage.live(), prefix);
}

fn stopped(stop: StatisticalStop) -> StatisticalOutcome {
    StatisticalOutcome::Stopped {
        stop,
        partial: Box::new(basis()),
        provenance: provenance(),
    }
}

fn meter() -> ValueLimits {
    ValueLimits {
        integer_bits: 64,
        decimal_digits: 64,
        scale_expansion: 64,
        text_input_bytes: 64,
        text_scalars: 64,
        normalized_scalars: 64,
        unit_edges: 64,
        value_occurrences: 7,
    }
}

fn settle(outcome: StatisticalOutcome) -> StatisticalRecord {
    let bounds = fsl_replay_spine::route::test_bounds();
    settle_statistical(
        outcome,
        SubjectLimits {
            expansion: ExpansionLimits { max_candidates: 2 },
            meter: &meter(),
        },
        &fsl_replay_spine::route::route_exec(&bounds),
    )
    .expect("the fixture native construction succeeds")
}

/// `record`'s outcome item, as the wire writes it.
fn wire(record: StatisticalRecord) -> serde_json::Value {
    let mut terminal =
        statistical_terminal_record(record, RequestIndex::new(0), BackendId::new("en-4"));
    serde_json::to_value(OutcomeItem::from_terminal(&mut terminal)).expect("an item")
}

fn assert_limit(actual: &TerminalValue, limit: ModelCheckLimit, value: u64) {
    let TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) = actual.native_value() else {
        panic!("expected a limit-reached terminal, got {actual:?}");
    };
    assert_eq!(stop.setting, Some(limit.setting()));
    assert_eq!(stop.bound, Some(value));
}

fn search_stop(setting: &'static str, bound: u64, needed: Option<u64>) -> StopRecord {
    StopRecord {
        cause: StopCause::SearchLimit,
        setting: Some(setting),
        bound: Some(bound),
        needed: needed.map(|amount| fsl_foundation::stop_record::StopNeeded {
            amount: filament_exact::Needed::Exact(amount),
            unit: StopUnit::Count,
        }),
        location: None,
        call_stack: Vec::new(),
        position: None,
        steps: None,
    }
}

fn kernel_stop(stop: filament_exact::Stop) -> StopRecord {
    StopRecord::from_kernel(stop, StatisticalLimit::MaxSamples.setting())
        .expect("the kernel stop maps to the canonical stop record")
}

/// EN-4 preserves terminal validation's diagnostic when its raw payload
/// claims one successor or omits the required actual post-state evidence.
#[trace("TC-622", "FR-187-AC-3", "TC-1166", "FR-192-AC-1")]
#[test]
fn malformed_not_markov_keeps_the_terminal_invariant_diagnostic() {
    for count in [1, 2, 4] {
        let mut cause = not_markov();
        cause.post_states = count;
        let record = settle(StatisticalOutcome::Unsupported {
            cause: StatisticalUnsupported::NotMarkov(Box::new(cause)),
            provenance: provenance(),
        });
        let wire = wire(record);
        assert_eq!(wire["result"], "failed", "{wire}");
        assert_eq!(wire["cause"]["kind"], "established-invariant-broken");
        assert!(wire["cause"].get("post_state_count").is_none(), "{wire}");
    }
}

/// FR-192's map from `StatisticalOutcome`: a completed run settles
/// `measured` with its decision, accepted as success, rejected as a
/// violation and undecided as inconclusive; a budget, an expansion that
/// names a limit and a cancellation settle `incomplete` (the budget
/// naming `statistical.<member>`, the expansion its configured bound);
/// an expansion naming no limit settles `failed` with
/// `runtime_invariant`/`established-invariant-broken` when internal and
/// its own cause otherwise; an unsupported run settles `unsupported`
/// with its cause.
/// FR-409: a test whose first sample reaches an undecided successor
/// counted nothing and has no estimate, and still settles `measured`
/// `undecided` with cause `undecided-successor`, never `incomplete`.
#[trace("TC-627", "FR-192-AC-1")]
#[test]
fn an_undecided_successor_without_an_estimate_settles_measured_undecided() {
    let undecided = Decision::Undecided(UndecidedCause::UndecidedSuccessor);
    let StatisticalOutcome::Completed(mut verdict) = completed(undecided) else {
        unreachable!("a completed outcome")
    };
    verdict.estimate = None;
    verdict.interval = None;
    verdict.tests = vec![TestResult {
        index: 0,
        initial: 0,
        binding: None,
        reference: None,
        decision: undecided,
        estimate: None,
        interval: None,
        quantile: None,
        samples: 0,
        draws: 0,
        undefined: None,
    }];
    let record = settle(StatisticalOutcome::Completed(verdict));
    assert_eq!(record.measured(), Some(undecided));
    let json = wire(record);
    assert_eq!(json["result"], "measured", "{json}");
    assert_eq!(json["measured"], "undecided", "{json}");
    assert_eq!(json["cause"]["kind"], "undecided-successor", "{json}");
    assert!(json["verdict"].is_object(), "{json}");
    assert!(json["verdict"].get("estimate").is_none(), "{json}");
}

#[trace("TC-627", "FR-192-AC-1")]
#[test]
fn each_outcome_row_settles_as_the_map_states() {
    for (decision, category) in [
        (Decision::Accepted, Category::Success),
        (Decision::Rejected, Category::Violation),
        (
            Decision::Undecided(UndecidedCause::IndifferenceRegion),
            Category::Inconclusive,
        ),
    ] {
        let outcome = completed(decision);
        let StatisticalOutcome::Completed(verdict) = &outcome else {
            unreachable!("a completed outcome")
        };
        let original = std::ptr::from_ref(verdict.as_ref());
        let record = settle(outcome);
        let TerminalValue::Measured(actual) = record.value() else {
            panic!("a completed run must remain measured");
        };
        assert_eq!(std::ptr::from_ref(actual.as_ref()), original);
        assert_eq!(record.measured(), Some(decision));
        assert_eq!(record.category(), category);
        assert_eq!(record.diagnostic(), None);
        let json = wire(record);
        assert_eq!(json["result"], "measured");
        assert!(json.get("basis").is_none() && json.get("certification").is_none());
    }

    let budget = settle(stopped(StatisticalStop::Stopped(search_stop(
        StatisticalLimit::MaxSamples.setting(),
        5,
        None,
    ))));
    let max_samples = ModelCheckLimit::Statistical(StatisticalLimit::MaxSamples);
    assert_limit(budget.value(), max_samples, 5);
    assert_eq!(max_samples.setting(), "statistical.max_samples");
    assert_eq!(max_samples.as_str(), "max_samples");
    assert_eq!(budget.category(), Category::Incomplete);
    assert_eq!(budget.measured(), None);
    let json = wire(budget);
    assert_eq!(json["cause"]["setting"], "statistical.max_samples");
    assert!(json.get("basis").is_none());

    let expansion = |limit, cause| {
        let failure = match limit {
            Some(ExpansionLimit::MaxCandidates) => {
                ExpansionFailure::Stopped(ModelCheckLimit::MaxCandidates.stop_record(2, None))
            }
            Some(ExpansionLimit::ValueLimit(_)) => ExpansionFailure::Stopped(unlocated_record(
                fsl_foundation::stop_record::StopCause::ValueLimit,
            )),
            Some(ExpansionLimit::Storage(_)) => ExpansionFailure::Stopped(unlocated_record(
                fsl_foundation::stop_record::StopCause::StorageLimit,
            )),
            None => ExpansionFailure::fault(cause),
        };
        settle(stopped(StatisticalStop::Expansion(failure)))
    };
    let exhausted = CatalogCode::new("resource_exhausted", "insufficient-next-charge");
    // An expansion stopped by a kernel value limit keeps that stop, naming the
    // value setting and the configured bound.
    let kernel_stopped = |limit, bound| {
        settle(stopped(StatisticalStop::Expansion(ExpansionFailure::from(
            filament_exact::Stop::ValueLimit {
                limit,
                bound,
                needed: filament_exact::Needed::Exact(bound + 1),
            },
        ))))
    };
    for (limit, bound, setting) in [
        (
            filament_exact::LimitKind::IntegerBits,
            64,
            "value.integer_bits",
        ),
        (
            filament_exact::LimitKind::ValueOccurrences,
            7,
            "value.value_occurrences",
        ),
    ] {
        let record = kernel_stopped(limit, bound);
        let TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) =
            record.value().native_value()
        else {
            panic!(
                "a kernel value limit stays a stop, got {:?}",
                record.value()
            );
        };
        assert_eq!(
            stop.cause,
            fsl_foundation::stop_record::StopCause::ValueLimit
        );
        assert_eq!(stop.setting, Some(setting));
        assert_eq!(stop.bound, Some(bound));
        assert_eq!(record.category(), Category::Incomplete);
        assert_eq!(record.measured(), None);
        let json = wire(record);
        assert_eq!(json["result"], "incomplete");
    }
    // A value limit with no kernel stop beside it names no configured budget.
    assert!(matches!(
        expansion(
            Some(ExpansionLimit::ValueLimit(
                filament_exact::LimitKind::IntegerBits
            )),
            exhausted,
        )
        .value()
        .native_value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.cause == StopCause::ValueLimit
                && stop.setting.is_none()
                && stop.bound.is_none()
    ));
    assert_limit(
        expansion(Some(ExpansionLimit::MaxCandidates), exhausted).value(),
        ModelCheckLimit::MaxCandidates,
        2,
    );
    let candidates = wire(expansion(Some(ExpansionLimit::MaxCandidates), exhausted));
    assert_eq!(candidates["cause"]["limit"], "max_candidates");
    assert_eq!(candidates["cause"]["value"], 2);
    assert_eq!(candidates["cause"]["setting"], "expansion.max_candidates");
    let internal = expansion(None, BROKEN);
    assert!(matches!(internal.value(), TerminalValue::Failed));
    assert_eq!(internal.diagnostic(), Some(BROKEN));
    assert_eq!(internal.category(), Category::InternalFailure);
    let refused = CatalogCode::new("unsupported_construct", "not-yet-implemented");
    assert!(!ExpansionFailure::fault(refused).is_internal_failure());
    let own = expansion(None, refused);
    assert!(matches!(own.value(), TerminalValue::Failed));
    assert_eq!(own.diagnostic(), Some(refused));

    assert_limit(
        settle(stopped(StatisticalStop::Stopped(search_stop(
            ModelCheckLimit::MaxAutomatonStates.setting(),
            1 << 20,
            None,
        ))))
        .value(),
        ModelCheckLimit::MaxAutomatonStates,
        1 << 20,
    );
    assert!(matches!(
        settle(stopped(StatisticalStop::Stopped(StopRecord::interruption(
            CancelCause::Requested,
        ))))
        .value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
    ));

    let not_markov = Box::new(not_markov());
    let original = std::ptr::from_ref(not_markov.as_ref());
    let not_markov_record = settle(StatisticalOutcome::Unsupported {
        cause: StatisticalUnsupported::NotMarkov(not_markov),
        provenance: provenance(),
    });
    let TerminalValue::Unsupported(UnavailabilityCause::NotMarkov(actual)) =
        not_markov_record.value()
    else {
        panic!("the not-Markov cause must be retained");
    };
    assert_eq!(std::ptr::from_ref(actual.as_ref()), original);
    assert_eq!(not_markov_record.category(), Category::Unsupported);
    assert!(wire(not_markov_record).get("basis").is_none());
    let total = Integer::from(7_i64);
    let range = settle(StatisticalOutcome::Unsupported {
        cause: StatisticalUnsupported::TotalAboveDrawRange {
            total: total.fixture_copy(),
        },
        provenance: provenance(),
    });
    let TerminalValue::Unsupported(cause) = range.value() else {
        panic!("unsupported: {range:?}")
    };
    assert_eq!(cause, &UnavailabilityCause::TotalAboveDrawRange { total });
    assert_eq!(cause.as_str(), "total-above-draw-range");
    assert_eq!(cause.code(), None);
    assert_eq!(wire(range)["cause"]["total"], "7");
}

/// FR-254-AC-3/4 (TC-709): race and local time-lock refusals preserve
/// their typed timed-state identity through EN-4 settlement.
#[trace("TC-709", "FR-254-AC-3", "FR-254-AC-4")]
#[test]
fn timed_refusals_settle_with_the_named_timed_state() {
    let state = fsl_eval::simulation::StateKey::from_canonical_bytes(b"[0,[]]".to_vec());
    let identity = ModelTransition::new(
        r#"{"name":"timeout"}"#.to_owned(),
        None,
        Vec::new(),
        filament_canonical::Limits::new(u64::MAX),
    )
    .expect("canonical typed operation");
    let race = settle(StatisticalOutcome::Unsupported {
        cause: StatisticalUnsupported::NotStochastic {
            state: state.clone(),
            identity,
        },
        provenance: provenance(),
    });
    assert_eq!(race.category(), Category::Unsupported);
    let race = wire(race);
    assert_eq!(race["result"], "unsupported");
    assert_eq!(race["cause"]["kind"], "not-stochastic");
    assert_eq!(race["cause"]["state"]["key"], "WzAsW11d");
    assert_eq!(race["cause"]["identity"]["type"], "transition");
    assert_eq!(
        race["cause"]["identity"]["operation"],
        r#"{"name":"timeout"}"#
    );
}

/// FR-192's refusal rows: `NoTest` settles `inconclusive`,
/// `no-initial-state`; `ConfidenceBeyondPrecision` settles `unsupported`,
/// `confidence-beyond-precision`; a request EN-4 cannot run as asked
/// settles `unsupported_projection`/`unsupported-requested-capability`
/// naming the refusal; `Internal` settles `failed` with
/// `runtime_invariant`/`established-invariant-broken`; `NotStatistical`
/// settles no record, with `invalid_capability`/`not-statistical`.
#[trace("TC-627", "FR-192-AC-1")]
#[trace("TC-630", "FR-195-AC-5")]
#[test]
fn each_refusal_row_settles_as_the_map_states() {
    let settled = |refusal: StatisticalRefusal| {
        settle_statistical_refusal(refusal).expect("a terminal record")
    };
    assert!(matches!(
        settle_statistical_refusal(StatisticalRefusal::Workers),
        Err(UnsettledRefusal::Workers)
    ));
    assert!(matches!(
        settled(StatisticalRefusal::NoTest).value(),
        TerminalValue::Inconclusive(InconclusiveCause::NoInitialState)
    ));
    assert!(matches!(
        settled(StatisticalRefusal::NoInstance).value(),
        TerminalValue::Inconclusive(InconclusiveCause::NoInstance)
    ));
    let precision = settled(StatisticalRefusal::ConfidenceBeyondPrecision);
    let TerminalValue::Unsupported(cause) = precision.value() else {
        panic!("unsupported: {precision:?}")
    };
    assert_eq!(cause.as_str(), "confidence-beyond-precision");

    let sampler = DefinitionRef::new("agent-ix", "filament.simulation.other/v1").expect("sampler");
    for (refusal, named) in [
        (
            StatisticalRefusal::GeneratorMismatch { supplied: sampler },
            StatisticalRequestRefusal::GeneratorMismatch,
        ),
        (
            StatisticalRefusal::TooManyTests { count: 1 << 33 },
            StatisticalRequestRefusal::TooManyTests,
        ),
        (
            StatisticalRefusal::TraceIndexRange {
                max_draws: u64::MAX,
                tests: 2,
            },
            StatisticalRequestRefusal::TraceIndexRange,
        ),
        (
            StatisticalRefusal::FractionForEvent,
            StatisticalRequestRefusal::FractionForEvent,
        ),
        (
            StatisticalRefusal::EveryScheduler,
            StatisticalRequestRefusal::EveryScheduler,
        ),
        (
            StatisticalRefusal::ExactOnlyForm,
            StatisticalRequestRefusal::ExactOnlyForm,
        ),
        (
            StatisticalRefusal::MissingConfidence,
            StatisticalRequestRefusal::MissingConfidence,
        ),
    ] {
        let record = settled(refusal);
        let TerminalValue::Unsupported(cause) = record.value() else {
            panic!("unsupported: {record:?}")
        };
        assert_eq!(cause, &UnavailabilityCause::StatisticalRequest(named));
        assert_eq!(cause.code(), Some("unsupported_projection"));
        assert_eq!(cause.as_str(), "unsupported-requested-capability");
        let json = wire(record);
        assert_eq!(json["cause"]["refusal"], named.as_str());
        if let Some(literal) = match named {
            StatisticalRequestRefusal::EveryScheduler => Some("every-scheduler"),
            StatisticalRequestRefusal::ExactOnlyForm => Some("exact-only-form"),
            StatisticalRequestRefusal::MissingConfidence => Some("missing-confidence"),
            _ => None,
        } {
            // FR-192's spellings, not the function under test's.
            assert_eq!(json["cause"]["refusal"], literal);
        }
        assert_eq!(json["cause"]["code"], "unsupported_projection");
    }

    let internal = settled(StatisticalRefusal::Internal(InternalFault::new(
        "statistical",
        "x",
    )));
    assert!(matches!(internal.value(), TerminalValue::Failed));
    assert_eq!(internal.diagnostic(), Some(BROKEN));
    let mut terminal =
        statistical_terminal_record(internal, RequestIndex::new(0), BackendId::new("en-4"));
    assert_eq!(terminal.diagnostic(), Some(BROKEN));
    let json = serde_json::to_value(OutcomeItem::from_terminal(&mut terminal)).unwrap();
    assert_eq!(json["result"], "failed");
    assert_eq!(json["cause"]["kind"], "established-invariant-broken");
    assert_eq!(json["cause"]["code"], "runtime_invariant");

    let negotiation = settle_statistical_refusal(StatisticalRefusal::NotStatistical {
        method: StatisticalMethod::Sprt,
        form: ClaimForm::MeanOfFraction,
    })
    .expect_err("no terminal record");
    let UnsettledRefusal::NotStatistical(negotiation) = negotiation else {
        panic!("a negotiation outcome: {negotiation:?}")
    };
    assert_eq!(
        negotiation.diagnostic(),
        CatalogCode::new("invalid_capability", "not-statistical")
    );
    let refused = StatisticalRefusal::Admission(Box::new(
        fsl_semantics::model::observation::AdmissionFailure::Fault(InternalFault::new(
            "statistical",
            "admits",
        )),
    ));
    assert!(matches!(
        settle_statistical_refusal(refused),
        Err(UnsettledRefusal::Admission)
    ));
}

#[trace("FR-192-AC-7", "FSpec-FR-331-AC-87")]
#[test]
fn shared_family_stop_settles_with_the_original_arc() {
    use std::sync::Arc;
    let source = fsl_foundation::semantic_incomplete::RetainedSemanticIncomplete::admit(
        Box::new(fsl_foundation::semantic_incomplete::SemanticIncomplete {
            code: "unavailable_observation".into(),
            cause: "missing-required-valuation".into(),
            fields: fsl_foundation::semantic_incomplete::IncompleteFields::Projected(None),
            occurrence_index: Some(3),
            value_path: None,
            source: None,
        }),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("retain the fixture family cause");
    let record = settle(stopped(StatisticalStop::FamilyIncompleteShared(
        Arc::clone(&source),
    )));
    let TerminalValue::Incomplete(IncompleteCause::SharedFamilySemanticIncomplete(actual)) =
        record.value()
    else {
        panic!("a shared family stop must keep its native incomplete cause");
    };
    assert!(Arc::ptr_eq(actual, &source));
    assert_eq!(record.category(), Category::Incomplete);
    assert_eq!(record.diagnostic(), None);
}

fn predicate(outcome: ClauseOutcome) -> StatisticalRecord {
    settle_statistical_refusal(StatisticalRefusal::PredicateRefused(outcome))
        .expect("a refused predicate read settles a record")
}

#[trace("FR-192-AC-7", "FR-090-AC-27", "FSpec-FR-331-AC-87")]
#[test]
fn shared_predicate_settlement_retains_the_original_family_cause() {
    use std::sync::Arc;
    let source = Arc::new(ClauseOutcome::FamilyIncomplete(Box::new(
        fsl_foundation::semantic_incomplete::SemanticIncomplete {
            code: "unavailable_observation".into(),
            cause: "missing-required-valuation".into(),
            fields: fsl_foundation::semantic_incomplete::IncompleteFields::Projected(None),
            occurrence_index: Some(3),
            value_path: None,
            source: None,
        },
    )));
    let ClauseOutcome::FamilyIncomplete(original) = source.as_ref() else {
        unreachable!("the fixture carries a family incomplete cause");
    };
    let record =
        settle_statistical_refusal(StatisticalRefusal::PredicateShared(Arc::clone(&source)))
            .unwrap();
    let TerminalValue::Incomplete(IncompleteCause::RetainedFamilySemanticIncomplete(retained)) =
        record.value()
    else {
        panic!("a shared family cause must remain a typed incomplete result");
    };
    assert!(std::ptr::eq(retained.cause(), original.as_ref()));
    assert_eq!(retained.cause().code, "unavailable_observation");
    assert_eq!(retained.cause().cause, "missing-required-valuation");
    assert_eq!(retained.cause().occurrence_index, Some(3));
    assert_eq!(record.diagnostic(), None);
}

#[trace("FR-192-AC-7", "FSpec-FR-331-AC-74")]
#[test]
fn shared_predicate_allocation_returns_the_original_source_and_location() {
    use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
    use std::sync::Arc;
    let source = Arc::new(ClauseOutcome::Allocation {
        requested: 37,
        location: Some(ExpressionLocation::at(ExpressionOwner::Expression, &[2, 4])),
    });
    let refusal =
        settle_statistical_refusal(StatisticalRefusal::PredicateShared(Arc::clone(&source)))
            .expect_err("a physical allocation failure has no statistical verdict");
    let (requested, location) = refusal.allocation().expect("original allocation metadata");
    assert_eq!(requested, 37);
    let ClauseOutcome::Allocation {
        location: original, ..
    } = source.as_ref()
    else {
        unreachable!("the fixture retains an allocation source");
    };
    assert!(std::ptr::eq(location.unwrap(), original.as_ref().unwrap()));
    let UnsettledRefusal::PredicateShared(actual) = refusal else {
        panic!("the original shared allocation source must be returned");
    };
    assert!(Arc::ptr_eq(&actual, &source));
    let ClauseOutcome::Allocation {
        requested,
        location,
    } = actual.as_ref()
    else {
        unreachable!("the original source was retained");
    };
    assert_eq!(*requested, 37);
    let ClauseOutcome::Allocation {
        location: original, ..
    } = source.as_ref()
    else {
        unreachable!("the fixture is an allocation source");
    };
    assert!(std::ptr::eq(
        location.as_ref().unwrap(),
        original.as_ref().unwrap()
    ));
}

#[trace("FR-192-AC-7", "FSpec-FR-331-AC-74")]
#[test]
fn allocation_accessor_borrows_owned_native_metadata_and_refuses_other_stops() {
    use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
    let location = ExpressionLocation::at(ExpressionOwner::Expression, &[5, 2]);
    let original_chain = location.chain_address();
    let refusal = settle_statistical_refusal(StatisticalRefusal::PredicateRefused(
        ClauseOutcome::Allocation {
            requested: 41,
            location: Some(location),
        },
    ))
    .expect_err("an owned physical allocation also has no statistical verdict");
    let (requested, location) = refusal.allocation().unwrap();
    assert_eq!(requested, 41);
    let location = location.unwrap();
    assert_eq!(location.chain_address(), original_chain);
    assert_eq!(location.origin, ExpressionOwner::Expression);
    assert_eq!(location.depth(), 2);
    assert_eq!(location.last_index(), Some(2));
    assert!(matches!(refusal, UnsettledRefusal::PredicateRefused(_)));

    let native = UnsettledRefusal::NativeConstruction(ExpansionFailure::allocation(43));
    let (requested, location) = native.allocation().unwrap();
    assert_eq!(requested, 43);
    assert!(location.is_none());
    for refusal in [
        UnsettledRefusal::Workers,
        UnsettledRefusal::NativeConstruction(ExpansionFailure::fault(BROKEN)),
        UnsettledRefusal::PredicateRefused(ClauseOutcome::NotBoolean),
        UnsettledRefusal::PredicateShared(std::sync::Arc::new(ClauseOutcome::NotBoolean)),
    ] {
        assert!(refusal.allocation().is_none());
    }
}

#[trace("FR-192-AC-7")]
#[test]
fn shared_predicate_scalar_outcomes_use_the_owned_classification() {
    let cases: [fn() -> ClauseOutcome; 4] = [
        || ClauseOutcome::NotBoolean,
        || ClauseOutcome::KernelUndefined(filament_exact::Undefined::DivisionByZero),
        || ClauseOutcome::FamilyRefused(CatalogCode::new("invalid_runtime_input", "invalid-value")),
        || ClauseOutcome::Stopped(BROKEN),
    ];
    for source in cases {
        let owned = predicate(source());
        let shared = settle_statistical_refusal(StatisticalRefusal::PredicateShared(
            std::sync::Arc::new(source()),
        ))
        .unwrap();
        assert!(matches!(owned.value(), TerminalValue::Failed));
        assert!(matches!(shared.value(), TerminalValue::Failed));
        assert_eq!(shared.diagnostic(), owned.diagnostic());
    }
    let record = refusal_record(StatisticalRefusal::PredicateShared(std::sync::Arc::new(
        ClauseOutcome::KernelStopped(text_bytes_stop()),
    )));
    assert_stopped(record.value(), "value.text_input_bytes", 9);
    assert_eq!(record.diagnostic(), None);
}

/// A predicate's kernel stop at the text-input-bytes bound 9.
fn text_bytes_stop() -> StopRecord {
    kernel_stop(filament_exact::Stop::ValueLimit {
        limit: filament_exact::LimitKind::TextInputBytes,
        bound: 9,
        needed: filament_exact::Needed::Exact(10),
    })
}

/// Settle a statistical refusal under a never-cancelled route context.
fn settle_statistical_refusal(
    refusal: StatisticalRefusal,
) -> Result<StatisticalRecord, UnsettledRefusal> {
    let bounds = fsl_replay_spine::route::test_bounds();
    fsl_replay_settle::statistical::settle::settle_statistical_refusal(
        refusal,
        &fsl_replay_spine::route::route_exec(&bounds),
    )
}

fn refusal_record(refusal: StatisticalRefusal) -> StatisticalRecord {
    settle_statistical_refusal(refusal).unwrap()
}

/// `actual` is a stop record at the value bound `bound` that `setting` raises.
fn assert_stopped(actual: &TerminalValue, setting: &str, bound: u64) {
    let TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) = actual.native_value() else {
        panic!("expected a stopped terminal, got {actual:?}");
    };
    assert_eq!(
        stop.cause,
        fsl_foundation::stop_record::StopCause::ValueLimit
    );
    assert_eq!(stop.setting, Some(setting));
    assert_eq!(stop.bound, Some(bound));
}

/// FR-192-AC-7 (TC-1166): a refused predicate read settles as EN-5
/// settles it. A kernel refusal other than `CheckedInvariant` is `failed`
/// with its own code and cause; an exhausted counter is `incomplete`
/// naming the counter and its bound; every other outcome is a broken
/// invariant.
#[trace("TC-1166", "FR-192-AC-7")]
#[test]
fn a_refused_predicate_read_settles_as_en5_does() {
    use filament_exact::{IntegerInterval, LimitKind, Refusal};

    let refused = predicate(ClauseOutcome::KernelRefused(Refusal::IntegerOutOfDomain {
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
    }));
    assert!(matches!(refused.value(), TerminalValue::Failed));
    assert_eq!(
        refused.diagnostic(),
        Some(CatalogCode::new("integer_out_of_domain", "outside-domain"))
    );

    let family = CatalogCode::new("invalid_runtime_input", "invalid-value");
    assert_eq!(
        predicate(ClauseOutcome::FamilyRefused(family)).diagnostic(),
        Some(family)
    );

    let exhausted = |limit| {
        predicate(ClauseOutcome::KernelStopped(kernel_stop(
            filament_exact::Stop::ValueLimit {
                limit,
                bound: 9,
                needed: filament_exact::Needed::Exact(10),
            },
        )))
    };
    let exhausted_text = exhausted(LimitKind::TextInputBytes);
    assert_stopped(exhausted_text.value(), "value.text_input_bytes", 9);
    assert_eq!(exhausted_text.diagnostic(), None);
    assert_eq!(wire(exhausted_text)["result"], "incomplete");
    let exhausted_bits = exhausted(LimitKind::IntegerBits);
    assert_stopped(exhausted_bits.value(), "value.integer_bits", 9);

    for broken in [
        ClauseOutcome::NotBoolean,
        ClauseOutcome::KernelRefused(Refusal::CheckedInvariant {
            cause: filament_exact::CheckedInvariantCause::NativeIntegerCapacityBreach,
        }),
    ] {
        let record = predicate(broken);
        assert!(matches!(record.value(), TerminalValue::Failed));
        assert_eq!(record.diagnostic(), Some(BROKEN));
    }
}

/// FR-192: a `measured` item writes its result `measured`, its decision
/// on the `measured` axis and no basis or certification; a rejected
/// measurement makes the document's category a violation, and an
/// accepted one success.
#[trace("TC-627")]
#[test]
fn a_measured_item_writes_its_decision_and_no_basis() {
    let item = |decision| {
        let mut record = statistical_terminal_record(
            settle(completed(decision)),
            RequestIndex::new(0),
            BackendId::new("en-4"),
        );
        OutcomeItem::from_terminal(&mut record)
    };
    let rejected = item(Decision::Rejected);
    let json = serde_json::to_value(&rejected).expect("an item");
    assert_eq!(json["result"], "measured");
    assert_eq!(json["measured"], "rejected");
    assert_eq!(json["category"], "violation");
    assert!(json.get("basis").is_none() && json.get("certification").is_none());

    let failing = OutcomeDocument::settled(Operation::Analyze, None, vec![rejected]);
    assert_eq!(failing.category(), Category::Violation);
    let passing =
        OutcomeDocument::settled(Operation::Analyze, None, vec![item(Decision::Accepted)]);
    assert_eq!(passing.category(), Category::Success);
}

/// A record of `cause` that names no budget, position or location.
fn unlocated_record(
    cause: fsl_foundation::stop_record::StopCause,
) -> fsl_foundation::stop_record::StopRecord {
    fsl_foundation::stop_record::StopRecord {
        cause,
        setting: None,
        bound: None,
        needed: None,
        location: None,
        call_stack: Vec::new(),
        position: None,
        steps: None,
    }
}
