// SPDX-License-Identifier: AGPL-3.0-or-later

use filament_exact::{ChargePoint, Incomplete, Integer, LimitKind, Rational};
use filament_semantic_value::catalog::Category::{self, Inconclusive, Success, Violation};
use fsl_eval::temporal::{TemporalOutcome, TemporalPosition};
use fsl_foundation::budget::AccountingPolicy;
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
use fsl_replay_base::result::terminal_data::{ModelCheckLimit, ReachedLimit};
use fsl_replay_base::result::{
    hybrid_result, DisagreementCause, EvaluatedValue, HybridReplayRecord, HybridReplaySettlement,
    HybridTraceDisagreement, InputArmResult, ObservedTemporalResult, ReplayResult,
    ReplayResultVerdict, WitnessArmResult, WitnessCheck,
};
use fsl_replay_base::test_support::scalar_limits;
use fsl_replay_settle::result::wire::replay::ReplayReportV2;
use fsl_replay_settle::settle::replay_result_function_json;
use fsl_semantics::check::ModeIndex;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::{Operation, OutcomeDocument, OutcomeStage};

const REPRODUCED: &str = "reproduced-with-evaluated-witness";
const DISAGREED: &str = "inconclusive";

#[test]
#[trace("FR-862-AC-16")]
fn accounting_policy_outcome_keeps_the_complete_v2_replay_report() {
    let violation = ReplayResultVerdict::from_category(Violation);
    let counterexample = ReplayResult::Input(InputArmResult::settle(
        violation,
        violation,
        Violation,
        Some(EvaluatedValue::Boolean(false)),
        WitnessCheck::Agrees(None),
        Vec::new(),
        scalar_limits(),
    ));
    let observation = json!({
        "arm": "input",
        "settlement": "reproduced-without-witness",
        "category": "violation",
        "value": false
    });
    let report = ReplayReportV2::from_v2_rows(vec![
        observation.as_object().expect("fixture row").clone(),
    ]);
    let document = OutcomeDocument::from_successor_replay_report(&counterexample, report);
    assert_eq!(document.accounting_policy(), AccountingPolicy::V2);
    assert_eq!(document.category(), Success);
    assert_eq!(document.category().exit_code(), 0);
    assert_eq!(
        serde_json::to_value(document.result_data()).expect("outcome result encodes"),
        json!({
            "format": "native-replay-report/2",
            "accounting_policy": "filament.value.accounting/v2",
            "results": [observation]
        })
    );
    let legacy = OutcomeDocument::from_replay_with_row(&counterexample, observation.clone());
    assert_eq!(legacy.accounting_policy(), AccountingPolicy::V1);
    assert_eq!(
        serde_json::to_value(legacy.result_data()).expect("legacy outcome result encodes"),
        json!({"kind": "replayed", "results": [observation]})
    );
}

fn encoded_row(result: &ReplayResult) -> Value {
    let row = replay_result_function_json(result, None).expect("replay result encodes");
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
        scalar_limits(),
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
            scalar_limits(),
        ))
    };
    let input_disagreement = ReplayResult::Input(InputArmResult::settle(
        success,
        violation,
        Inconclusive,
        Some(EvaluatedValue::Boolean(false)),
        WitnessCheck::Agrees(None),
        Vec::new(),
        scalar_limits(),
    ));

    let position = TemporalPosition::new(0);
    let observed = |outcome| {
        ReplayResult::ObservedTemporal(ObservedTemporalResult::settle(
            ObservedTemporalKind::Formula,
            position,
            outcome,
            None,
            scalar_limits(),
        ))
    };
    let temporal_stop = TemporalOutcome::Incomplete(Incomplete {
        limit_kind: LimitKind::WorkUnits,
        limit: 1,
        consumed: 1,
        next_charge: Integer::from(1_u64),
        charge_point: ChargePoint::TemporalVisit,
    });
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
            graph(GraphReplaySettlement::Stopped(ReachedLimit {
                limit: ModelCheckLimit::MaxStates,
                value: 1,
            })),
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
            hybrid(HybridReplaySettlement::Incomplete { work_units: 1 }),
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

fn hybrid_settlements() -> (
    HybridReplaySettlement,
    HybridReplaySettlement,
    HybridReplaySettlement,
) {
    let counterexample = Box::new(HybridCounterexample {
        kind: HybridCounterexampleKind::Formula,
        trace: HybridTrace {
            start: TraceState {
                mode: ModeIndex::new(0),
                time: ExactInterval::point(Rational::from_integer(Integer::from(0_u64))),
                enclosure: Vec::new(),
            },
            jumps: Vec::new(),
            delta: None,
            loop_to: None,
            end: None,
        },
    });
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
            counterexample: counterexample.clone(),
        },
        HybridReplaySettlement::ReproducedWithValidatedWitness {
            replay: not_exact.clone(),
        },
        HybridReplaySettlement::Inconclusive {
            replay: not_exact,
            disagreement: HybridTraceDisagreement::NotExact { counterexample },
        },
    )
}
