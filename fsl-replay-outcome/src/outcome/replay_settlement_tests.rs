// SPDX-License-Identifier: AGPL-3.0-or-later

use filament_exact::{Needed, PhysicalStop, Stop, StorageBudget, StorageClass};
use filament_semantic_value::catalog::Category::{self, Inconclusive, Success, Violation};
use fsl_eval::temporal::{TemporalOutcome, TemporalPosition};
use fsl_foundation::exec::{Exec, StorageOwner};
use fsl_foundation::stop_record::{StopCause, StopRecord};
use fsl_replay_base::hybrid_replay::counterexample::{
    HybridCounterexample, HybridCounterexampleKind,
};
use fsl_replay_base::hybrid_replay::{
    ExactInterval, ExactRecord, HybridTrace, ReplayRecord, StaticReplay, TraceState,
};
use fsl_replay_base::model_check::counterexample::ObservedTemporalKind;
use fsl_replay_base::result::replay_values::{
    GraphReplayResult, GraphReplaySettlement, ProtocolReplayResult, ProtocolReplaySettlement,
    WalkDisagreement,
};
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use fsl_replay_base::result::{
    hybrid_result, DisagreementCause, EvaluatedValue, HybridReplayRecord, HybridReplaySettlement,
    HybridTraceDisagreement, InputArmResult, ObservedTemporalResult, ReplayResult,
    ReplayResultVerdict, WitnessArmResult, WitnessCheck,
};
use fsl_replay_settle::settle::replay_result_function_json;
use fsl_semantics::check::ModeIndex;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::{Operation, OutcomeDocument, OutcomeStage};

/// A deterministic bound stop: one builder byte, already reached.
fn bound_stop() -> StopRecord {
    StopRecord {
        cause: StopCause::StorageLimit,
        setting: Some("storage.builder_bytes"),
        bound: Some(1),
        needed: None,
        location: None,
        call_stack: Vec::new(),
        position: None,
        steps: None,
    }
}

fn physical_storage_stop() -> StopRecord {
    let bounds = fsl_replay_base::test_support::fixture_bounds();
    let storage = StorageBudget::new(StorageClass::Builder, 1);
    let exec = Exec::route_root(&bounds, StorageOwner::new(storage, "storage.builder_bytes"));
    *exec
        .stop_record(Stop::Physical(PhysicalStop::WorkspaceLimit {
            class: StorageClass::Builder,
            bound: 1,
            requested: Needed::Exact(2),
        }))
        .expect("a physical workspace bound becomes an incomplete stop record")
}

#[test]
#[trace("FR-276-AC-5", "FR-285-AC-3")]
fn raw_kernel_stop_is_incomplete_and_keeps_its_catalog_cause() {
    let stop = Stop::Physical(PhysicalStop::Allocation {
        requested_bytes: 37,
    });
    let document = OutcomeDocument::from_stopped(
        Operation::Check,
        fsl_foundation::diagnostic::Stopped::Kernel(stop),
    );

    assert_eq!(document.category(), Category::Incomplete);
    assert_eq!(document.last_stage(), None);
    assert_eq!(document.diagnostics().len(), 1);
    assert_eq!(document.diagnostics()[0].code(), "resource_exhausted");
    assert_eq!(document.diagnostics()[0].cause(), Some("allocation-failed"));
}

const REPRODUCED: &str = "reproduced-with-evaluated-witness";
const DISAGREED: &str = "inconclusive";

fn encoded_row(result: &ReplayResult) -> Value {
    let row = replay_result_function_json(
        result,
        None,
        &fsl_foundation::identity_text::WireLimits::new(
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        ),
    )
    .unwrap_or_else(|stop| std::panic::panic_any(stop));
    serde_json::from_str(&row).expect("encoded replay row is JSON")
}

fn assert_documents(result: ReplayResult, row: &Value, category: Category, exit: u8) {
    let supplied = OutcomeDocument::from_replay_with_row(&result, row.clone());
    let encoded = OutcomeDocument::from_replay(&Ok(result));
    let expected_result = json!({"kind": "replayed", "results": [row]});
    let case = format!("{} {}", row["arm"], row["settlement"]);
    for (constructor, document) in [("from_replay", encoded), ("from_replay_with_row", supplied)] {
        assert_eq!(
            document.operation(),
            Operation::Replay,
            "{constructor} {case}"
        );
        assert_eq!(
            document.last_stage(),
            Some(OutcomeStage::S8),
            "{constructor} {case}"
        );
        assert_eq!(document.category(), category, "{constructor} {case}");
        assert_eq!(
            document.category().exit_code(),
            exit,
            "{constructor} {case}"
        );
        assert_eq!(
            serde_json::to_value(document.result_data()).expect("outcome result encodes"),
            expected_result,
            "{constructor} {case}"
        );
    }
}

#[test]
#[trace("FR-862-AC-16")]
fn reproduced_input_counterexample_keeps_its_violation_row_in_a_success_document() {
    let violation = ReplayResultVerdict::from_category(Violation);
    let counterexample = ReplayResult::Input(InputArmResult::settle(
        violation,
        violation,
        Violation,
        Some(EvaluatedValue::Boolean(false)),
        WitnessCheck::Agrees(None),
        Vec::new(),
    ));
    let row = encoded_row(&counterexample);
    assert_eq!(row["arm"], "input");
    assert_eq!(row["settlement"], "reproduced-without-witness");
    assert_eq!(row["category"], "violation");
    assert_eq!(row["value"], false);
    assert_eq!(row.get("record"), Some(&Value::Null));
    assert_documents(counterexample, &row, Success, 0);
}

#[test]
#[trace("FR-862-AC-16")]
fn other_replay_settlements_keep_their_categories_and_exits() {
    let violation = ReplayResultVerdict::from_category(Violation);
    let success = ReplayResultVerdict::from_category(Success);
    let witness = |proved, category| {
        ReplayResult::Witness(WitnessArmResult::settle(
            proved,
            violation,
            category,
            Some(EvaluatedValue::Boolean(false)),
            WitnessCheck::Agrees(None),
            Vec::new(),
        ))
    };
    let input_disagreement = ReplayResult::Input(InputArmResult::settle(
        success,
        violation,
        Inconclusive,
        Some(EvaluatedValue::Boolean(false)),
        WitnessCheck::Agrees(None),
        Vec::new(),
    ));

    let position = TemporalPosition::new(0);
    let observed = |outcome| {
        ReplayResult::ObservedTemporal(ObservedTemporalResult::settle(
            ObservedTemporalKind::Formula,
            position,
            outcome,
            None,
        ))
    };
    let temporal_stop = TemporalOutcome::Incomplete(Box::new(bound_stop()));
    let graph = |settlement| {
        ReplayResult::ModelGraph(GraphReplayResult {
            settlement,
            evaluated_predicates: Vec::new(),
            closure_nodes: None,
            first_target: None,
            unique_path: false,
        })
    };
    let protocol = |settlement| ReplayResult::ProtocolAnalysis(ProtocolReplayResult { settlement });
    let hybrid = |settlement| ReplayResult::Hybrid(hybrid_result(settlement, None));
    let (hybrid_reproduced, hybrid_validated, hybrid_disagreed) = hybrid_settlements();

    let cases = [
        (
            witness(violation, Violation),
            "witness",
            REPRODUCED,
            Violation,
            10,
        ),
        (
            witness(success, Inconclusive),
            "witness",
            DISAGREED,
            Inconclusive,
            22,
        ),
        (input_disagreement, "input", DISAGREED, Inconclusive, 22),
        (
            observed(TemporalOutcome::Violated { at: position }),
            "observed-temporal",
            REPRODUCED,
            Violation,
            10,
        ),
        (
            observed(TemporalOutcome::Holds),
            "observed-temporal",
            DISAGREED,
            Success,
            0,
        ),
        (
            observed(temporal_stop),
            "observed-temporal",
            DISAGREED,
            Category::Incomplete,
            22,
        ),
        (
            graph(GraphReplaySettlement::Reproduced),
            "model-graph",
            REPRODUCED,
            Success,
            0,
        ),
        (
            graph(GraphReplaySettlement::Inconclusive(
                DisagreementCause::Verdicts {
                    proved: violation,
                    replayed: success,
                },
            )),
            "model-graph",
            DISAGREED,
            Inconclusive,
            22,
        ),
        (
            graph(GraphReplaySettlement::Stopped(
                ModelCheckLimit::MaxStates.stop_record(
                    1,
                    Some(fsl_foundation::stop_record::StopNeeded {
                        amount: filament_exact::Needed::Exact(2),
                        unit: fsl_foundation::stop_record::StopUnit::Count,
                    }),
                ),
            )),
            "model-graph",
            "incomplete",
            Category::Incomplete,
            22,
        ),
        (
            protocol(ProtocolReplaySettlement::Reproduced),
            "protocol-analysis",
            REPRODUCED,
            Success,
            0,
        ),
        (
            protocol(ProtocolReplaySettlement::Inconclusive(
                WalkDisagreement::Cut,
            )),
            "protocol-analysis",
            DISAGREED,
            Inconclusive,
            22,
        ),
        (hybrid(hybrid_reproduced), "hybrid", REPRODUCED, Success, 0),
        (
            hybrid(hybrid_validated),
            "hybrid",
            "reproduced-with-validated-witness",
            Success,
            0,
        ),
        (
            hybrid(hybrid_disagreed),
            "hybrid",
            DISAGREED,
            Inconclusive,
            22,
        ),
        (
            hybrid(HybridReplaySettlement::Incomplete { stop: bound_stop() }),
            "hybrid",
            "incomplete",
            Category::Incomplete,
            22,
        ),
    ];
    for (result, arm, settlement, category, exit) in cases {
        let row = encoded_row(&result);
        assert_eq!(row["arm"], arm);
        assert_eq!(row["settlement"], settlement, "{arm}");
        assert_eq!(row["category"], category.as_str(), "{arm} {settlement}");
        assert_documents(result, &row, category, exit);
    }
}

#[test]
#[trace("FR-862-AC-16")]
fn physical_storage_stop_settles_as_incomplete_without_a_limit_verdict() {
    let stop = physical_storage_stop();
    assert_eq!(stop.cause, StopCause::StorageLimit);
    assert_eq!(stop.setting, Some("storage.builder_bytes"));
    assert_eq!(stop.bound, Some(1));

    let result = ReplayResult::Hybrid(hybrid_result(
        HybridReplaySettlement::Incomplete { stop },
        None,
    ));
    let row = encoded_row(&result);
    assert_eq!(row["settlement"], "incomplete");
    assert_eq!(row["category"], Category::Incomplete.as_str());
    assert_ne!(row["settlement"], "limit-reached");
    assert_documents(result, &row, Category::Incomplete, 22);
}

fn hybrid_settlements() -> (
    HybridReplaySettlement,
    HybridReplaySettlement,
    HybridReplaySettlement,
) {
    use fsl_replay_base::test_support::{fixture_bounds, fixture_rational, fixture_storage};
    let counterexample = || {
        Box::new(HybridCounterexample {
            kind: HybridCounterexampleKind::Formula,
            trace: HybridTrace {
                start: TraceState {
                    mode: ModeIndex::new(0),
                    time: ExactInterval::point(
                        fixture_rational(0, 1),
                        fixture_bounds(),
                        fixture_storage(),
                    )
                    .expect("zero is a point under the fixture bounds"),
                    enclosure: Vec::new(),
                },
                jumps: Vec::new(),
                delta: None,
                loop_to: None,
                end: None,
            },
        })
    };
    let not_exact = ReplayRecord {
        static_outcome: StaticReplay::Consistent,
        exact: Some(ExactRecord::NotExact),
    };
    (
        HybridReplaySettlement::Reproduced {
            replay: HybridReplayRecord {
                static_outcome: StaticReplay::Consistent,
                exact_reproduced: true,
            },
            counterexample: counterexample(),
        },
        HybridReplaySettlement::ReproducedWithValidatedWitness {
            replay: not_exact.clone(),
        },
        HybridReplaySettlement::Inconclusive {
            replay: not_exact,
            disagreement: HybridTraceDisagreement::NotExact {
                counterexample: counterexample(),
            },
        },
    )
}
