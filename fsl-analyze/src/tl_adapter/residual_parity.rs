// SPDX-License-Identifier: AGPL-3.0-or-later
use super::{
    lower_valuation, AtomMapping, CrossEvaluationHost, TlLoweringRecord, TlTarget, TraceForm,
};
use filament_exact::Cancel;
use fsl_foundation::SourceIdentity;
use fsl_replay::spine::{
    run_temporal_valuation, ClauseDisposition, ClauseRunRequest, ClauseRunSource,
};
use fsl_replay_base::test_support::{fixture_bounds, scalar_limits};
use fsl_replay_spine::spine::{sample_position, ClauseRunSelection, RequestClocks, TraceInput};
use ix_trace_rs::trace;
use std::cell::Cell;
use tl_mltl::discrete::{
    AdvanceInput, DiscreteEvaluationLimits, DiscreteEvaluationPossibilities,
    ExecutionBindingIdentity, ExecutionClosure, ExecutionEnd, ExecutionLimits, ExecutionStream,
    PreparedProperty, ResidualDetail, ResidualExecution, ResidualLimits, ResidualUndo,
};

pub(super) struct Control {
    detail: ResidualDetail,
    truth: bool,
    step: usize,
}

thread_local! {
    pub(super) static CONTROL: Cell<Option<Control>> = const { Cell::new(None) };
}

const SOURCE: &str = r#"
language "ix:native" edition "1-draft";
profile t = "filament.temporal.event-position.false-extension/v1";
record Reading { level: Int[0, 9]; }
temporal Reach using t over (r: Reading) clock "steps" on origin {
    eventually[0,2] holds(r.level = 2)
}
"#;
const SEQUENCE: &str = "residual-parity-sequence";

pub(super) fn evaluate(
    property: PreparedProperty<'_, '_>,
    stream: ExecutionStream,
    anchors: &[u64],
    control: Control,
    host: &mut CrossEvaluationHost<'_, '_, '_>,
) -> Vec<bool> {
    let Control {
        detail,
        truth,
        step,
    } = control;
    assert_eq!(anchors, [0]);
    let program = property
        .residual_program()
        .expect("the checked open origin is eligible");
    let mut execution = program
        .start(
            ExecutionBindingIdentity::new(1),
            stream,
            ExecutionLimits {
                max_carried_positions: 1,
                max_storage_bytes: host.context.builder().bound(),
            },
            anchors[0],
            ResidualLimits {
                detail,
                max_evidence_keys: if detail == ResidualDetail::OrderedSupport {
                    3
                } else {
                    0
                },
                max_undo_bytes: 4096,
            },
            host,
        )
        .expect("the original host admits the residual");
    let last = (host.values.len() - 1) as u64;
    let native_end = (step - 1) as u64;
    assert!(native_end <= last);
    for position in 0..=last {
        let input = AdvanceInput {
            cursor: position,
            position,
            progressed: true,
            counted_edge: true,
            active: true,
            closes_loop: false,
            loop_start: None,
        };
        let (_, undo) = execution.advance(input, host).expect("admitted sample");
        if truth && position == native_end {
            assert_eq!(host.values[position as usize], [true]);
            let mut undo = undo.expect("the tentative true observation has an undo");
            assert!(execution.execution().carried_position(1).is_none());
            assert_eq!(
                execution.execution().carried_position(0).unwrap().position,
                position
            );
            execution
                .rollback(&mut undo)
                .expect("restore the displaced row");
            assert_eq!(
                execution.execution().carried_position(0).unwrap().position,
                position - 1
            );

            // The rolled-back word is the same false prefix tested by the
            // native monitor. A stale folded true must fail this closure.
            let (prefix_truth, mut close_undo) =
                close_at(&mut execution, position - 1, detail, host);
            assert!(!prefix_truth, "rollback must remove the folded true");
            execution
                .rollback(&mut close_undo)
                .expect("undo the trial closure before retry");
            execution
                .advance(input, host)
                .expect("retry the original true observation");

            // Compare an explicit closure at the native report's terminal
            // position. This does not assert when TL can decide an open word.
            let (matched_truth, mut close_undo) =
                close_at(&mut execution, native_end, detail, host);
            assert_eq!(matched_truth, truth);
            execution
                .rollback(&mut close_undo)
                .expect("continue after the matched terminal comparison");
        }
    }
    assert_eq!(host.values.last().unwrap(), &[false]);
    assert!(execution.execution().carried_position(1).is_none());
    assert_eq!(
        execution.execution().carried_position(0).unwrap().position,
        last
    );
    if truth {
        assert!(last > native_end, "the decisive true is no longer carried");
    }
    let (actual, _) = close_at(&mut execution, last, detail, host);
    assert_eq!(actual, truth, "the true survives eviction");
    vec![actual]
}

fn close_at(
    execution: &mut ResidualExecution<'_, '_, u64>,
    last: u64,
    detail: ResidualDetail,
    host: &mut CrossEvaluationHost<'_, '_, '_>,
) -> (bool, ResidualUndo) {
    let (settlement, undo) = execution
        .close(
            ExecutionClosure {
                last: Some(ExecutionEnd {
                    cursor: last,
                    position: last,
                }),
            },
            DiscreteEvaluationLimits {
                max_diagnostic_polls: 1000,
                max_work: 1000,
                max_completions: 1,
                max_scratch_bytes: 64 * 1024,
            },
            host,
        )
        .expect("explicit closure settles the original origin");
    assert_eq!(settlement.detail, detail);
    assert!(settlement.stopped_at.is_none());
    let [result] = settlement.completed.as_slice() else {
        panic!("one settled origin")
    };
    assert_eq!(result.position, 0);
    assert_eq!(
        execution
            .execution()
            .closure()
            .unwrap()
            .last
            .unwrap()
            .position,
        last
    );
    let actual = match result.possibilities {
        DiscreteEvaluationPossibilities::True => true,
        DiscreteEvaluationPossibilities::False => false,
        other => panic!("expected a decisive result at closure: {other:?}"),
    };
    if detail == ResidualDetail::OutcomeOnly {
        assert!(
            result.support.is_empty(),
            "ordinary settlement omits detail"
        );
    } else {
        assert!(
            !result.support.is_empty(),
            "requested support uses the original observations"
        );
    }
    (actual, undo.expect("explicit closure is reversible"))
}

#[trace("FR-757-AC-2")]
#[test]
fn admitted_origin_residual_matches_native_monitor_after_eviction_and_retry() {
    for (levels, expected, expected_step) in [(&[0, 1][..], false, 2), (&[0, 1, 2, 1][..], true, 3)]
    {
        let samples = levels
            .iter()
            .map(|value| serde_json::json!({"level":{"integer": value.to_string()}}))
            .collect::<Vec<_>>();
        let (native_truth, native_step) = native_monitor(&samples);
        assert_eq!(native_truth, expected);
        assert_eq!(native_step, expected_step);
        let valuation = run_temporal_valuation(ClauseRunRequest {
            source: ClauseRunSource::Program {
                identity: SourceIdentity::new("test", "residual-parity"),
                path: "reading.native".into(),
                bytes: SOURCE.as_bytes().to_vec(),
            },
            package_name: "residual-parity".into(),
            packages: Default::default(),
            dependencies: Default::default(),
            snapshots: Default::default(),
            invocations: Default::default(),
            selection: ClauseRunSelection::SampledTemporal {
                name: "Reach".into(),
                trace: TraceInput::Finite(
                    samples
                        .iter()
                        .map(|sample| sample_position(&sample.to_string()))
                        .collect(),
                ),
                ledger: None,
            },
            limits: Default::default(),
            observation_limits: Default::default(),
            accounting: scalar_limits(),
            cancel: Cancel::new(),
            clocks: RequestClocks::new(
                [(
                    "steps".into(),
                    fsl_package::ClockConfiguration::EventPosition {
                        sequence_authority: SEQUENCE.into(),
                    },
                )]
                .into_iter()
                .collect(),
            )
            .expect("the original event clock is valid"),
        })
        .expect("the same source and samples admit for cross-evaluation");
        let ClauseDisposition::TemporalValuation(valuation) = &valuation.disposition else {
            panic!(
                "expected checked atom valuations: {:?}",
                valuation.disposition
            );
        };
        for detail in [ResidualDetail::OutcomeOnly, ResidualDetail::OrderedSupport] {
            CONTROL.set(Some(Control {
                detail,
                truth: native_truth,
                step: native_step,
            }));
            let mut context = fsl_replay_spine::route::route_ctx(
                fixture_bounds(),
                filament_eval::StorageLimits::default(),
            );
            let result = lower_valuation(
                valuation,
                Some(TlTarget::OnlinePrefix),
                &AtomMapping::default(),
                TraceForm::Finite,
                &mut context,
            );
            assert!(
                CONTROL.take().is_none(),
                "the prepared residual control ran"
            );
            let TlLoweringRecord::Supported(result) =
                result.expect("original formula lowers").record
            else {
                panic!("the origin is in the supported profile");
            };
            let comparison = result.cross_evaluation.expect("checked samples compare");
            assert!(comparison.agree, "{comparison:?}");
            assert_eq!(comparison.positions, 1);
        }
    }
}

fn native_monitor(samples: &[serde_json::Value]) -> (bool, usize) {
    use fsl_command::command;
    use serde_json::json;
    struct NativeOnly;
    impl fsl_analyze::analyze::document::Negotiate for NativeOnly {
        fn negotiate(
            &mut self,
            _: &fsl_analyze::analyze::ClaimItem,
            candidates: &fsl_route::CandidateOutcome,
            _: &filament_exact::Bounds,
            _: &filament_exact::StorageBudget,
            _: &Cancel,
        ) -> Result<
            (
                fsl_route::routing::RouteDisposition,
                Option<fsl_analyze::analyze::DispositionDiagnostic>,
            ),
            filament_exact::Stop,
        > {
            let fsl_route::CandidateOutcome::Candidates(set) = candidates else {
                panic!("the monitor has no external provider");
            };
            let [candidate] = set.candidates() else {
                panic!("the monitor must have one native candidate");
            };
            Ok((
                fsl_route::routing::RouteDisposition::Supported(candidate.clone()),
                None,
            ))
        }
    }

    let directory = tempfile::tempdir().unwrap();
    let path = directory.path();
    std::fs::write(path.join("reading.native"), SOURCE).unwrap();
    let lines = samples
        .iter()
        .map(|sample| format!("{}\n", json!({"observation":{"sample":sample}})))
        .collect::<String>();
    std::fs::write(path.join("records.jsonl"), lines).unwrap();
    let request = json!({"format":"native-monitor/1","request":{
        "program":{"source":{"file":"reading.native","authority":"test","identity":"residual-parity",
            "document":"ReadingMonitor","formal_revision":1}},
        "models":[],"clauses":[{"name":"Reach"}],
        "clocks":{"steps":{"kind":"event_position","sequence_authority":SEQUENCE}},
        "trace":{"kind":"finite"},"records":"records.jsonl"}});
    let file = path.join("monitor.json");
    std::fs::write(&file, serde_json::to_vec(&request).unwrap()).unwrap();
    let result = command::run(&mut command::RunRequest::new(&file, &mut NativeOnly))
        .expect("the ordinary monitor finishes");
    let clause = &result.value.as_value()["summary"]["clauses"][0];
    (
        clause["disposition"]["truth"]
            .as_bool()
            .expect("native decisive verdict"),
        clause["settlement"]["step"]
            .as_str()
            .expect("native settlement step")
            .parse()
            .unwrap(),
    )
}
