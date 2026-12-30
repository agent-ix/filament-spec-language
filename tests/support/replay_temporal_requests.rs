// SPDX-License-Identifier: AGPL-3.0-or-later
// Original private temporal source and trace inputs shared by owner tests.
use crate::temporal_fixture::over;
use fsl_replay_clause::spine::clause::{ClauseDisposition, ClauseRun, ClauseRunReport};
use fsl_replay_spine::spine::{ClauseRunRequest, ClauseRunSelection, TemporalVerdict, TraceInput};
use fsl_semantics::model::observation::DocumentRef;
const BOUNDED_PROFILE: &str = "profile t = \"filament.temporal.event-position.false-extension/v1\";\n";
const BOUNDED_CLAUSES: &str = "temporal Bounded using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { eventually[0,1] holds(c.value = 2) }\n\
                 temporal Twin using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { eventually[0,1] holds(c.value = 2) }\n";

const INFINITE_PROFILE: &str = "profile t = \"filament.temporal.infinite-trace/v1\";\n";
const INFINITE_CLAUSES: &str = "temporal Reaches using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { eventually holds(c.value = 2) }\n\
                 temporal Fair using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { fair weak Counters::Counter::noop; \
                 always eventually holds(c.value = 2) }\n";

const TIMESTAMPED_PROFILE: &str = "profile t = \"filament.temporal.timestamped-event.finite-window/v1\";\n";
const TIMESTAMPED_CLAUSES: &str = "temporal Window using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { eventually[0,5] holds(c.value > 0) }\n";

/// The binding a trace of the `Window` clause asserts (FR-522): its profile,
/// clock name and clock parameters.
pub(crate) fn finite_window_binding() -> fsl_eval::temporal::evidence::TraceBinding {
    fsl_eval::temporal::evidence::TraceBinding {
        profile: "filament.temporal.timestamped-event.finite-window/v1".into(),
        clock_name: "model-steps".into(),
        parameters: fsl_package::ClockConfiguration::TimestampedEvent {
            timestamp_unit: "ms".into(),
        },
    }
}

/// `Window` over timestamped finite-window positions.
pub(crate) fn timestamped(
    stamps: &[u64],
    values: &[i64],
    watermark: u64,
    complete_through: Option<u64>,
) -> ClauseRunRequest {
    timestamped_with(
        Unit::Timestamped,
        stamps,
        values,
        watermark,
        complete_through,
    )
}

pub(crate) fn timestamped_with(
    unit: Unit,
    stamps: &[u64],
    values: &[i64],
    watermark: u64,
    complete_through: Option<u64>,
) -> ClauseRunRequest {
    timestamped_named(unit, "Window", stamps, values, watermark, complete_through)
}

pub(crate) fn timestamped_named(
    unit: Unit,
    name: &str,
    stamps: &[u64],
    values: &[i64],
    watermark: u64,
    complete_through: Option<u64>,
) -> ClauseRunRequest {
    assert_eq!(stamps.len(), values.len());
    request(
        unit,
        |labels| ClauseRunSelection::Temporal {
            name: name.to_owned(),
            trace: TraceInput::Timestamped {
                observations: labels
                    .iter()
                    .zip(stamps)
                    .map(
                        |(document, stamp)| fsl_replay_spine::spine::TimestampedObservation {
                            document: std::sync::Arc::new(document.clone()),
                            stamp: *stamp,
                            order_key: None,
                        },
                    )
                    .collect(),
                progress: fsl_foundation::progress::ProgressAssertion {
                    watermark,
                    completeness: complete_through.map_or(
                        fsl_foundation::progress::ProgressCompleteness::Incomplete,
                        |through| fsl_foundation::progress::ProgressCompleteness::Complete {
                            through,
                        },
                    ),
                    scope: fsl_foundation::progress::ProgressClosure::Closed,
                    execution: fsl_foundation::progress::ProgressClosure::Closed,
                },
                window: Box::new(fsl_replay_spine::spine::TimestampedWindow {
                    binding: Some(finite_window_binding()),
                    authoritative_origin: true,
                    cover: None,
                    missing_valuations: Vec::new(),
                    late: Default::default(),
                }),
            },
            over: over("c1"),
            ledger: None,
        },
        values,
    )
}
/// `name` over a finite trace of `values`.
pub(crate) fn finite(unit: Unit, name: &str, values: &[i64]) -> ClauseRunRequest {
    request(unit, |labels| finite_selection(name, labels), values)
}

pub(crate) fn finite_selection(name: &str, labels: &[DocumentRef]) -> ClauseRunSelection {
    ClauseRunSelection::Temporal {
        name: name.to_owned(),
        trace: TraceInput::Finite(labels.to_vec()),
        over: over("c1"),
        ledger: None,
    }
}

/// `Reaches` over `Finite` 0, 1, 2 with an `over` naming key `ghost`.
pub(crate) fn ghost() -> ClauseRunRequest {
    request(
        Unit::Infinite,
        |labels| ClauseRunSelection::Temporal {
            name: "Reaches".to_owned(),
            trace: TraceInput::Finite(labels.to_vec()),
            over: over("ghost"),
            ledger: None,
        },
        &[0, 1, 2],
    )
}
/// `name` over a lasso whose prefix is the first `prefix` of `values` and
/// whose loop is the rest.
pub(crate) fn lasso(unit: Unit, name: &str, prefix: usize, values: &[i64]) -> ClauseRunRequest {
    request(
        unit,
        |labels| ClauseRunSelection::Temporal {
            name: name.to_owned(),
            trace: TraceInput::Lasso {
                prefix: labels[..prefix].to_vec(),
                repeat: labels[prefix..].to_vec(),
            },
            over: over("c1"),
            ledger: None,
        },
        values,
    )
}

pub(crate) fn outcome(report: &ClauseRunReport) -> &TemporalVerdict {
    let ClauseDisposition::Temporal(outcome) = &report.disposition else {
        panic!("expected a temporal outcome, got {:?}", report.disposition);
    };
    outcome
}

pub(crate) fn report_with_selections(
    request: ClauseRunRequest,
    temporal_selections: &[fsl_package_base::TemporalClockSelection],
) -> ClauseRunReport {
    fsl_replay_clause::spine::clause::run_clause(ClauseRun {
        temporal_selections,
        ..ClauseRun::from(request)
    })
    .expect("a well-formed request always reports")
}
/// The decisive record of an atom no quantifier decides: element `false`,
/// no quantifier, no index and the empty path at the root of the observation
/// `identity`.
pub(crate) fn assert_undecided(report: &ClauseRunReport, identity: &str, position: u64) {
    let decisive = report.decisive.as_ref().expect("a decisive record");
    assert_eq!(decisive.position, Some(position));
    assert_eq!(decisive.quantifier, None);
    assert_eq!(decisive.index, None);
    assert!(matches!(
        decisive.element,
        filament_exact::Value::Boolean(false)
    ));
    assert_eq!(decisive.value_path.observation.identity, identity);
    assert!(matches!(
        decisive.value_path.subject,
        filament_semantic_value::value_path::ValuePathSubject::Object(_)
    ));
    assert!(decisive.value_path.steps.is_empty());
}
pub(crate) fn assert_temporal_metadata(actual: &TemporalVerdict, expected: &TemporalVerdict) {
    use TemporalVerdict::*;
    match (actual, expected) {
        (Inactive, Inactive) | (Holds, Holds) | (Pending, Pending) => {},
        (Violated { at: a }, Violated { at: b }) |
        (PendingNextEvent { at: a }, PendingNextEvent { at: b }) => assert_eq!(a, b),
        (PendingWindow { at: a, deadline: ad }, PendingWindow { at: b, deadline: bd }) => assert_eq!((a, ad), (b, bd)),
        (Indeterminate { at: a, reason: ar }, Indeterminate { at: b, reason: br }) => assert_eq!((a, ar), (b, br)),
        (Undefined { at: a, cause: ac }, Undefined { at: b, cause: bc }) => assert_eq!((a, ac), (b, bc)),
        (MissingFairnessPremise { constraint: a }, MissingFairnessPremise { constraint: b }) => assert_eq!(a, b),
        (ActivationIncomplete { at: a, guard: ag }, ActivationIncomplete { at: b, guard: bg }) => assert_eq!((a, ag), (b, bg)),
        (WindowLimitReached { limit: al, value: av, setting: as_ }, WindowLimitReached { limit: bl, value: bv, setting: bs }) => assert_eq!((al, av, as_), (bl, bv, bs)),
        (ProgressLimitReached(a), ProgressLimitReached(b)) => assert_eq!(a, b),
        (ExpansionLimitReached(a), ExpansionLimitReached(b)) => assert_eq!(a, b),
        (Incomplete(a), Incomplete(b)) => assert_eq!(a, b),
        (Cancelled(a), Cancelled(b)) => assert_eq!(a, b),
        (actual, expected) => panic!("metadata verdicts differ or require a funded native assertion: actual={actual:?}, expected={expected:?}"),
    }
}
