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
    AtomCell, DistanceMode, ExecutionStream, PreparedProperty, TemporalActivationMode,
    TemporalBindingContext, TemporalClosure, TemporalLimits, TemporalObservation,
    TemporalProgram, TemporalState,
};

pub(super) struct Control {
    truth: bool,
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
const SEQUENCE: &str = "temporal-program-parity-sequence";

pub(super) fn evaluate(
    property: PreparedProperty<'_, '_>,
    stream: ExecutionStream,
    anchors: &[u64],
    control: Control,
    host: &mut CrossEvaluationHost<'_, '_, '_>,
) -> Vec<bool> {
    let Control { truth } = control;
    assert_eq!(anchors, [0]);
    let program = TemporalProgram::compile(property).expect("the checked property compiles");
    let context = TemporalBindingContext {
        stream,
        distance: DistanceMode::Position,
        activation: TemporalActivationMode::Origin,
    };
    let limits = TemporalLimits {
        max_states: 64,
        max_marks: 64,
        max_work: 4096,
        max_past_positions: 8,
    };
    let first = host.values.first().expect("the trace has an initial observation");
    assert_eq!(first.len(), 1, "the prepared formula has one atom");
    let mut states: Vec<TemporalState> = program
        .initial(
            context,
            TemporalObservation {
                position: anchors[0],
                progressed: true,
                counted_edge: true,
                active: true,
                closure: if host.values.len() == 1 {
                    TemporalClosure::Finite
                } else {
                    TemporalClosure::Open
                },
                atoms: &[AtomCell::Known(first[0])],
            },
            limits,
        )
        .expect("the initial temporal observation is admitted")
        .into_iter()
        .map(|transition| transition.state)
        .collect();
    let last = (host.values.len() - 1) as u64;
    for position in 1..=last {
        let values = &host.values[usize::try_from(position).expect("position fits usize")];
        assert_eq!(values.len(), 1, "the prepared formula has one atom");
        let closure = if position == last {
            TemporalClosure::Finite
        } else {
            TemporalClosure::Open
        };
        let mut next = Vec::new();
        for state in states {
            let transitions = program
                .advance(
                    &state,
                    TemporalObservation {
                        position,
                        progressed: true,
                        counted_edge: true,
                        active: false,
                        closure,
                        atoms: &[AtomCell::Known(values[0])],
                    },
                    limits,
                )
                .expect("the temporal observation is admitted");
            next.extend(transitions.into_iter().map(|transition| transition.state));
        }
        states = next;
    }
    let actual = !states.is_empty();
    assert_eq!(actual, truth, "general temporal progression matches the native monitor");
    vec![actual]
}

#[trace("FR-757-AC-2")]
#[test]
fn admitted_origin_temporal_program_matches_native_monitor() {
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
                identity: SourceIdentity::new("test", "temporal-program-parity"),
                path: "reading.native".into(),
                bytes: SOURCE.as_bytes().to_vec(),
            },
            package_name: "temporal-program-parity".into(),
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
        CONTROL.set(Some(Control { truth: native_truth }));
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
        assert!(CONTROL.take().is_none(), "the general temporal control ran");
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
        "program":{"source":{"file":"reading.native","authority":"test","identity":"temporal-program-parity",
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
