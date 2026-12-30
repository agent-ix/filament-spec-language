// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-283 (TC-765, TC-766): the `Samples` and `Typed` trace shapes, the
//! `sources` and `temporal_selections` inputs, and `max_window_values`,
//! over one compiled unit holding the `Counter` model, a `Reading` record
//! trace subject and their temporal clauses.

use crate::counter::CounterStarts as _;
use crate::shared_world::ModelDocuments;
use crate::{monitor, run_package_temporal};
use filament_exact::{Cancel, CancelCause, FieldValue, Value, ValueType};
use filament_semantic_value::catalog::Category;
use filament_semantic_value::checking::CheckMode;
use fsl_analyze::monitor::{
    MonitorClause, MonitorLimits, MonitorOutcome, MonitorRecord, MonitorRefusal, MonitorRequest,
    MonitorTrace, MonitorVerdict, TRACE_FORMAT,
};
use fsl_eval::temporal::evidence::TraceBinding;
use fsl_foundation::diagnostic::StageFailure;
use fsl_foundation::progress::{ProgressAssertion, ProgressClosure, ProgressCompleteness};
use fsl_foundation::{Source, SourceIdentity};
use fsl_package::{ClockConfiguration, TemporalClockSelection};
use fsl_replay::spine::{
    self, CallOutcome, CallRefusal, ClauseDisposition, DependencyInput, OverObject, ParseRequest,
    SpineLimits, StateClauseExecutionPoints, TemporalIndeterminateReason, TemporalVerdict,
    TimestampedMissingValuation, TimestampedObservation,
};
use fsl_replay::ItemLabel;
use fsl_replay_base::test_support::prelude::*;
use fsl_replay_spine::spine::{TimestampedWindow, TraceInput};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::{AdmissionFailure, DocumentRef, ObservationLimits};
use ix_trace_rs::trace;
use serde_json::json;

use crate::counter::document;

const PATH: &str = "monitor-inputs.native";

/// The header both units share: the `Counter` model and, as the only
/// temporal profile, `profile`.
fn header(profile: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile t = \"{profile}\";\n\
         model M = \"test/counter\";\n\
         record Reading {{ level: Int[0, 9]; }}\n\
         type Zero = Int[0, 0];\n\
         function ints using v(xs: Sequence<Integer>[0, 3]): Sequence<Integer>[0, 3] pure {{ xs }}\n"
    )
}

/// The event-position unit: a model clause, FR-327-AC-6's refusing clause
/// and the `Reading` trace-subject clauses.
fn event_unit() -> String {
    header("filament.temporal.event-position.false-extension/v1")
        + "function refusingCount using v(n: Integer): Zero pure { count<Zero>(m in ints(sequence[n]): m > 0) }\n\
           temporal Small using t over (c: M::Counter) clock \"model-steps\" on origin { always[0,2] holds(c.value < 2) }\n\
           temporal Refuse using t over (c: M::Counter) clock \"model-steps\" on origin { always[0,1] holds(refusingCount(c.value) = 0) }\n\
           temporal Gate using t over (r: Reading) clock \"events\" on origin { always[0,2] (count over past[0, 9] min_count 2 >= 1) }\n\
           temporal Dense using t over (r: Reading) clock \"events\" on origin { always[1,1] (count over past[0, 9] min_count 1 >= 1) }\n\
           temporal Wide using t over (r: Reading) clock \"events\" on origin { always[0,0] (count where holds(r.level > 9) over past[0, 0] min_count 0 >= 1) }\n\
           temporal Long using t over (r: Reading) clock \"events\" on origin { always[0,19999] (count where holds(r.level >= 0) over past[0, 0] min_count 0 >= 1) }\n"
}

/// The finite-window unit: FR-501-AC-4's clause.
fn window_unit() -> String {
    header("filament.temporal.timestamped-event.finite-window/v1")
        + "temporal Window using t over (c: M::Counter) clock \"model-steps\" on origin { eventually[0,5] holds(c.value > 0) }\n\
           temporal Window2 using t over (c: M::Counter) clock \"model-steps\" on origin { eventually[0,5] holds(c.value > 1) }\n"
}

/// FR-501-AC-7's `until` clause under the finite-window profile.
fn until_unit() -> String {
    header("filament.temporal.timestamped-event.finite-window/v1")
        + "temporal Until using t over (c: M::Counter) clock \"model-steps\" on origin { holds(c.value > 0) until[0,1] holds(c.value > 1) }\n"
}

fn timed_unit() -> String {
    header("filament.temporal.timed/v1")
        + "dimension Time;\nunit ms : Time = rational(1, 1);\n"
        + "temporal Ack using t over (r: Reading) clock \"plant\" on origin { always (holds(r.level > 0) implies eventually[0, 2] holds(r.level = 0)) }\n"
}

fn identity() -> SourceIdentity {
    SourceIdentity::new("agent-ix", "monitor-inputs")
}

/// The unit compiled: its package, its sources and the clock selections of
/// its clock-bearing temporal declarations.
struct Compiled {
    text: String,
    unit: spine::CheckedUnit,
    sources: Vec<Source>,
    selections: Vec<TemporalClockSelection>,
}

fn selections(parsed: &fsl_cst::ParsedSource) -> Vec<TemporalClockSelection> {
    use fsl_forms::DeclarationForm;
    let unit = fsl_forms::build_unit(parsed).expect("the unit forms");
    let profiles = &unit.selections().profiles;
    unit.forms()
        .iter()
        .filter_map(|form| {
            let DeclarationForm::Temporal(clause) = form.form() else {
                return None;
            };
            let selected = profiles
                .iter()
                .find(|profile| profile.selection.alias == clause.profile.alias)
                .expect("the temporal profile is selected");
            let clock = match selected.selection.identity.as_str() {
                "filament.temporal.event-position.false-extension/v1" => {
                    ClockConfiguration::EventPosition {
                        sequence_authority: "counter-event-sequence".into(),
                    }
                }
                "filament.temporal.timestamped-event.finite-window/v1" => {
                    ClockConfiguration::TimestampedEvent {
                        timestamp_unit: "ms".into(),
                    }
                }
                "filament.temporal.timed/v1" => ClockConfiguration::Timed { unit: "ms".into() },
                _ => return None,
            };
            Some(fsl_package::temporal_clock_selection(
                parsed.source().reference().clone(),
                form.span(),
                clock,
            ))
        })
        .collect()
}

fn compile(documents: &ModelDocuments, text: String) -> Compiled {
    compile_with(documents, text, &DependencyInput::default())
}

fn compile_with(
    documents: &ModelDocuments,
    text: String,
    dependencies: &DependencyInput,
) -> Compiled {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let limits = SpineLimits::default();
    let cancel = Cancel::new();
    let identity = identity();
    let parsed = spine::parse(
        &ParseRequest {
            source: &identity,
            path: PATH,
            bytes: text.as_bytes(),
        },
        limits.source,
        &cancel,
    )
    .expect("the unit parses")
    .into_value();
    let fixture = FixtureContext::new().with_cancel(cancel.clone());
    let models = spine::select(
        &parsed,
        &documents.packages,
        limits.model,
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the model selects")
    .into_value();
    let cst = fsl_cst::parse(
        &qsl3309_parser_context,
        identity,
        PATH,
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the unit parses");
    let selections = selections(&cst);
    let checked = spine::check(
        fsl_replay::spine::CheckSubject {
            parsed: &parsed,
            execution_points: Some(&StateClauseExecutionPoints::new()),
        },
        fsl_replay::spine::UnitCheckOptions {
            temporal_selections: &selections,
            check_mode: Some(CheckMode::Kernel),
            ..fsl_replay::spine::UnitCheckOptions::new(
                "fixture".to_owned(),
                &models,
                dependencies,
                limits,
                fixture.bounds(),
                fixture.storage(),
            )
        },
    )
    .expect("the unit checks")
    .into_value();
    let mut sources = vec![checked.source().clone()];
    sources.extend(checked.libraries().iter().cloned());
    Compiled {
        text,
        unit: checked,
        sources,
        selections,
    }
}

struct World {
    event: Compiled,
    window: Compiled,
    until: Compiled,
    documents: ModelDocuments,
}

fn world() -> World {
    let documents = ModelDocuments::new(document(false));
    World {
        event: compile(&documents, event_unit()),
        window: compile(&documents, window_unit()),
        until: compile(&documents, until_unit()),
        documents,
    }
}

fn over(key: &str) -> OverObject {
    OverObject {
        population: fsl_semantics::model::key::PopulationKey::decode(
            "ix://test/counter/counters".to_owned(),
        ),
        key: key.to_owned(),
    }
}

fn model_clause(name: &str) -> MonitorClause {
    MonitorClause {
        name: name.to_owned(),
        over: Some(over("c1")),
    }
}

fn record_clause(name: &str) -> MonitorClause {
    MonitorClause {
        name: name.to_owned(),
        over: None,
    }
}

fn limits(max_window_values: u64) -> MonitorLimits {
    MonitorLimits {
        clause: fsl_replay::spine::CarriedClauseLimits {
            observation: ObservationLimits::default(),
            model: ModelNormalizationLimits::default(),
            max_window_values,
            covered_positions: fsl_eval::temporal::DEFAULT_COVERED_POSITIONS,
        },
        retained_positions: fsl_analyze::monitor::DEFAULT_RETAINED_POSITIONS,
        retained_identities: fsl_analyze::monitor::DEFAULT_RETAINED_IDENTITIES,
        spine: fsl_replay::spine::SpineLimits::default(),
    }
}

impl World {
    fn run(
        &self,
        unit: &Compiled,
        clauses: Vec<MonitorClause>,
        trace: MonitorTrace<'_>,
        sources: &[Source],
        selections: &[TemporalClockSelection],
        limits: &MonitorLimits,
    ) -> Result<MonitorOutcome, StageFailure<MonitorRefusal>> {
        let request = MonitorRequest {
            clauses,
            trace,
            snapshots: &self.documents.snapshots,
            packages: &self.documents.packages,
            sources,
            temporal_selections: selections,
        };
        monitor(unit.unit.package(), &request, limits, &Cancel::new())
            .map(|staged| staged.into_value())
    }

    fn samples(
        &self,
        clauses: Vec<MonitorClause>,
        levels: &[i64],
        max: u64,
    ) -> Result<MonitorOutcome, StageFailure<MonitorRefusal>> {
        let subject = self.reading();
        let ValueType::Composite(key) = &subject else {
            panic!("Reading is a record");
        };
        let fixture = FixtureContext::new();
        let samples: Vec<Value> = levels
            .iter()
            .map(|level| {
                crate::expect_completed(filament_exact::from_admitted_slots(
                    key.clone(),
                    vec![FieldValue::Present(Value::Integer(
                        fsl_replay_base::test_support::fixture_integer_value(i128::from(*level)),
                    ))]
                    .into_boxed_slice(),
                    fixture.bounds(),
                    fixture.storage(),
                ))
            })
            .collect();
        self.run(
            &self.event,
            clauses,
            MonitorTrace::Samples {
                subject: subject
                    .checked_copy(fixture.bounds(), fixture.storage())
                    .expect("the fixture subject copies within bounds"),
                samples: &samples,
            },
            &self.event.sources,
            &[],
            &limits(max),
        )
    }

    fn reading(&self) -> ValueType {
        let types = self.event.unit.package().checked().scope().types();
        ValueType::Composite(
            types
                .composites()
                .find(|declaration| declaration.name() == "Reading")
                .expect("Reading is declared")
                .key(),
        )
    }

    fn refs(&mut self, tag: &str, values: &[i64]) -> Vec<DocumentRef> {
        values
            .iter()
            .enumerate()
            .map(|(index, value)| {
                self.documents
                    .start(&format!("{tag}-{index}"), &[("c1", *value)])
            })
            .collect()
    }

    fn document_trace(&mut self, tag: &str, values: &[i64]) -> Vec<u8> {
        let prefix: Vec<_> = self
            .refs(tag, values)
            .iter()
            .map(|reference| {
                json!({"identity": {"authority": reference.authority,
                    "identity": reference.identity}})
            })
            .collect();
        json!({"format": TRACE_FORMAT, "prefix": prefix})
            .to_string()
            .into_bytes()
    }
}

fn refused_clause(
    result: Result<MonitorOutcome, StageFailure<MonitorRefusal>>,
) -> (
    String,
    Box<fsl_semantics::model::observation::AdmissionRecord>,
) {
    let Err(StageFailure::Refused(MonitorRefusal::ClauseRefused { clause, failure })) = result
    else {
        panic!("a clause refusal, got {result:?}");
    };
    let AdmissionFailure::Refused(record) = *failure else {
        panic!("a refusal record");
    };
    (clause, record)
}

fn only(outcome: &MonitorOutcome) -> &MonitorRecord {
    let [record] = outcome.records.as_slice() else {
        panic!("one record, got {}", outcome.records.len());
    };
    record
}

/// FR-283-AC-11: over a `Samples` trace, a window aggregate short of data is
/// `InsufficientData` naming its atom by source text, and a violated
/// aggregate carries a `decisive` and no `counterexample`.
#[trace("TC-765", "FR-283-AC-11")]
#[test]
fn samples_report_insufficient_data_and_a_decisive_aggregate() {
    let world = world();
    let outcome = world
        .samples(vec![record_clause("Gate")], &[0, 1, 2], 1 << 20)
        .expect("the request completes");
    let record = only(&outcome);
    assert_eq!(record.verdict, MonitorVerdict::InsufficientData);
    assert_eq!(record.category, Category::Undefined);
    assert_eq!(record.report().disposition.exit_code(), 10);
    let ClauseDisposition::Temporal(TemporalVerdict::Undefined {
        at,
        cause:
            spine::TemporalUndefinedCause::InsufficientData {
                count, min_count, ..
            },
    }) = &record.report().disposition
    else {
        panic!("insufficient data, got {:?}", record.report().disposition);
    };
    assert_eq!((*at, *count, *min_count), (0, 1, 2));
    assert_eq!(
        record.atom(),
        Some("count over past[0, 9] min_count 2 >= 1"),
        "named by the source text of the aggregate"
    );
    assert_eq!(
        record.item(0).expect("an item").result(),
        ItemLabel::Undefined
    );

    let outcome = world
        .samples(vec![record_clause("Wide")], &[0, 1, 2], 1 << 20)
        .expect("the request completes");
    let record = only(&outcome);
    assert_eq!(record.verdict, MonitorVerdict::Violated);
    assert!(record.counterexample().is_none());
    assert!(record.report().witness.is_none());
    let decisive = record.report().decisive.as_ref().expect("a decisive");
    assert_eq!(decisive.position, Some(0));
    assert!(decisive.aggregate.is_some());
}

/// FR-283-AC-11: an `over` over `Samples`, and a model-subject clause over
/// `Samples`, refuse the whole request `invalid_runtime_input`/`invalid-value`.
#[trace("TC-765", "FR-283-AC-11")]
#[test]
fn samples_refuse_an_over_and_a_model_subject_clause() {
    let world = world();
    let with_over = MonitorClause {
        name: "Gate".to_owned(),
        over: Some(over("c1")),
    };
    let (clause, record) = refused_clause(world.samples(vec![with_over], &[0, 1, 2], 1 << 20));
    assert_eq!(clause, "Gate");
    assert_eq!(record.catalog.code(), "invalid_runtime_input");
    assert_eq!(record.catalog.cause(), "invalid-value");

    let (clause, record) = refused_clause(world.samples(
        vec![record_clause("Gate"), record_clause("Small")],
        &[0, 1, 2],
        1 << 20,
    ));
    assert_eq!(clause, "Small");
    assert_eq!(record.catalog.cause(), "invalid-value");
}

/// FR-283-AC-12: `max_window_values` is the caller's window limit.
#[trace("TC-766", "FR-283-AC-12")]
#[test]
fn max_window_values_is_the_callers_window_limit() {
    let world = world();
    let limited = world
        .samples(vec![record_clause("Dense")], &[0, 1, 2], 1)
        .expect("the request completes");
    let record = only(&limited);
    assert_eq!(record.verdict, MonitorVerdict::WindowLimitReached);
    assert_eq!(record.category, Category::Incomplete);
    assert_eq!(record.report().disposition.exit_code(), 22);
    let ClauseDisposition::Temporal(TemporalVerdict::WindowLimitReached {
        limit,
        value,
        setting,
    }) = &record.report().disposition
    else {
        panic!("a window limit, got {:?}", record.report().disposition);
    };
    assert_eq!(
        (*limit, *value, *setting),
        ("max_window_values", 1, "monitor.max_window_values")
    );

    let wide = world
        .samples(vec![record_clause("Dense")], &[0, 1, 2], 2)
        .expect("the request completes");
    assert_eq!(only(&wide).verdict, MonitorVerdict::Tested);
}

/// FR-283-AC-12: a refused `holds` condition renders its locus from
/// `sources`; no matching source, and a source too short for the span,
/// refuse the request with `SourceNotSupplied`.
#[trace("TC-766", "FR-283-AC-12")]
#[test]
fn a_refused_condition_needs_the_source_it_is_cited_at() {
    let mut world = world();
    let bytes = world.document_trace("r", &[0, 1]);
    let run = |world: &World, sources: &[Source]| {
        world.run(
            &world.event,
            vec![model_clause("Refuse")],
            MonitorTrace::Document(&bytes),
            sources,
            &[],
            &limits(1 << 20),
        )
    };

    let outcome = run(&world, &world.event.sources).expect("the request completes");
    let record = only(&outcome);
    assert_eq!(record.verdict, MonitorVerdict::ConditionRefused);
    assert_eq!(record.category, Category::Refusal);
    assert_eq!(record.report().disposition.exit_code(), 20);
    assert_eq!(record.report().refused_at, Some(1));
    let ClauseDisposition::Evaluate(CallOutcome::Refused(CallRefusal::Record {
        code,
        fields,
        locus,
        ..
    })) = &record.report().disposition
    else {
        panic!("a refused condition, got {:?}", record.report().disposition);
    };
    assert_eq!(
        (code.code(), code.cause()),
        ("integer_out_of_domain", "outside-domain")
    );
    assert_eq!(
        fields.get("expected").map(String::as_str),
        Some("Int[0, 0]")
    );
    let locus = locus.as_ref().expect("a locus");
    assert_eq!(locus.file, PATH);
    let condition = "count<Zero>(m in ints(sequence[n]): m > 0)";
    let start = world
        .event
        .text
        .find(condition)
        .expect("the condition is in the unit");
    assert_eq!(locus.span.start.byte, start);
    assert_eq!(locus.span.end.byte, start + condition.len());

    let Err(StageFailure::Refused(MonitorRefusal::SourceNotSupplied { clause, source })) =
        run(&world, &[])
    else {
        panic!("a source is not supplied");
    };
    assert_eq!(clause, "Refuse");
    assert_eq!(source, identity());

    let short = Source::read_typed(
        identity(),
        PATH,
        &world.event.text.as_bytes()[..40],
        1 << 20,
    )
    .unwrap_or_else(|_| panic!("a short source admits"));
    let Err(StageFailure::Refused(MonitorRefusal::SourceNotSupplied { clause, source })) =
        run(&world, &[short])
    else {
        panic!("a short source does not hold the span");
    };
    assert_eq!((clause.as_str(), source), ("Refuse", identity()));
}

/// FR-283-AC-8: a trace document is bounded by `observation.objects` and
/// `observation.values` as it is by `observation.input_bytes` (FND-005), and
/// its `identity` object is closed (FND-011).
#[trace("TC-766", "FR-283-AC-8")]
#[test]
fn a_trace_document_is_bounded_and_its_identity_object_is_closed() {
    let mut world = world();
    let bytes = world.document_trace("b", &[0, 1]);
    let run = |world: &World, bytes: &[u8], limits: &MonitorLimits| {
        world.run(
            &world.event,
            vec![model_clause("Small")],
            MonitorTrace::Document(bytes),
            &[],
            &[],
            limits,
        )
    };
    let document_defect = |result| {
        let Err(StageFailure::Refused(MonitorRefusal::TraceDocument { record, pointer })) = result
        else {
            panic!("a trace document defect, got {result:?}");
        };
        (record, pointer)
    };

    // The document is one root object, a `prefix` array, two reference
    // objects and their two identity objects: five objects and eleven
    // value forms (root, format, prefix, and per element: the element, its
    // identity object and two labels).
    let mut bounded = limits(1 << 20);
    bounded.clause.observation.objects_per_document = 4;
    let (record, pointer) = document_defect(run(&world, &bytes, &bounded));
    assert_eq!(record.catalog.code(), "stage_limit_exceeded");
    assert_eq!(record.catalog.cause(), "node-count-exceeded");
    assert_eq!(record.fields["setting"], "observation.objects");
    assert_eq!(record.fields["bound"], "4");
    assert_eq!(record.fields["actual"], "5");
    assert_eq!(pointer, "");

    let mut bounded = limits(1 << 20);
    bounded.clause.observation.values_per_document = 10;
    let (record, _) = document_defect(run(&world, &bytes, &bounded));
    assert_eq!(record.catalog.cause(), "node-count-exceeded");
    assert_eq!(record.fields["setting"], "observation.values");
    assert_eq!(record.fields["bound"], "10");
    assert_eq!(record.fields["actual"], "11");

    let mut exact = limits(1 << 20);
    exact.clause.observation.objects_per_document = 5;
    exact.clause.observation.values_per_document = 11;
    assert!(run(&world, &bytes, &exact).is_ok());

    let closed = json!({"format": TRACE_FORMAT, "prefix": [
        {"identity": {"authority": "test", "identity": "b-0", "extra": 1}}]})
    .to_string();
    let (record, pointer) = document_defect(run(&world, closed.as_bytes(), &limits(1 << 20)));
    assert_eq!(record.catalog.code(), "invalid_runtime_input");
    assert_eq!(record.catalog.cause(), "unknown-member");
    assert_eq!(record.fields["field"], "extra");
    assert_eq!(pointer, "/prefix/0/identity");
}

/// FR-276-AC-1: `monitor` over a handle already cancelled with `Requested`
/// returns `StageFailure::Cancelled(Requested)` and no output on every trace
/// shape.
#[trace("TC-757", "FR-276-AC-1")]
#[test]
fn a_handle_cancelled_before_the_call_returns_cancelled() {
    let mut world = world();
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let bytes = world.document_trace("k2", &[0, 1, 0]);
    let request = MonitorRequest {
        clauses: vec![model_clause("Small")],
        trace: MonitorTrace::Document(&bytes),
        snapshots: &world.documents.snapshots,
        packages: &world.documents.packages,
        sources: &world.event.sources,
        temporal_selections: &[],
    };
    assert!(matches!(
        monitor(
            world.event.unit.package(),
            &request,
            &limits(1 << 20),
            &cancel
        ),
        Err(StageFailure::Cancelled(CancelCause::Requested))
    ));

    let subject = world.reading();
    let ValueType::Composite(key) = &subject else {
        panic!("Reading is a record");
    };
    let fixture = FixtureContext::new();
    let samples = vec![reading_sample(key, 1, &fixture)];
    let request = MonitorRequest {
        clauses: vec![record_clause("Gate")],
        trace: MonitorTrace::Samples {
            subject: subject
                .checked_copy(fixture.bounds(), fixture.storage())
                .expect("the fixture subject copies within bounds"),
            samples: &samples,
        },
        snapshots: &world.documents.snapshots,
        packages: &world.documents.packages,
        sources: &world.event.sources,
        temporal_selections: &[],
    };
    assert!(matches!(
        monitor(
            world.event.unit.package(),
            &request,
            &limits(1 << 20),
            &cancel
        ),
        Err(StageFailure::Cancelled(CancelCause::Requested))
    ));
}

fn reading_sample(key: &filament_exact::NodeKey, level: i64, fixture: &FixtureContext) -> Value {
    crate::expect_completed(filament_exact::from_admitted_slots(
        key.clone(),
        vec![FieldValue::Present(Value::Integer(
            fsl_replay_base::test_support::fixture_integer_value(i128::from(level)),
        ))]
        .into_boxed_slice(),
        fixture.bounds(),
        fixture.storage(),
    ))
}

/// TC-757: a pre-cancelled handle stops a `Samples` evaluation with its
/// requested cancellation cause.
#[trace("TC-757")]
#[test]
fn a_pre_cancelled_samples_evaluation_stops_it() {
    let world = world();
    let subject = world.reading();
    let ValueType::Composite(key) = &subject else {
        panic!("Reading is a record");
    };
    let fixture = FixtureContext::new();
    let samples: Vec<Value> = (0..20_000)
        .map(|_| reading_sample(key, 1, &fixture))
        .collect();
    let run = |cancel: &Cancel| {
        let request = MonitorRequest {
            clauses: vec![record_clause("Long")],
            trace: MonitorTrace::Samples {
                subject: subject
                    .checked_copy(fixture.bounds(), fixture.storage())
                    .expect("the fixture subject copies within bounds"),
                samples: &samples,
            },
            snapshots: &world.documents.snapshots,
            packages: &world.documents.packages,
            sources: &world.event.sources,
            temporal_selections: &[],
        };
        monitor(
            world.event.unit.package(),
            &request,
            &limits(1 << 20),
            cancel,
        )
    };
    let completed = run(&Cancel::new())
        .expect("the uncounted request completes")
        .into_value();
    assert_eq!(only(&completed).verdict, MonitorVerdict::Tested);
    let fixture = FixtureContext::new().with_cancel({
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Requested);
        cancel
    });
    let result = run(fixture.bounds().cancel());
    assert!(
        matches!(result, Err(StageFailure::Cancelled(CancelCause::Requested))),
        "{result:?}"
    );
}

fn window(
    refs: Vec<DocumentRef>,
    stamps: &[u64],
    watermark: u64,
    binding: TraceBinding,
) -> TraceInput {
    TraceInput::Timestamped {
        observations: refs
            .into_iter()
            .zip(stamps)
            .map(|(document, stamp)| TimestampedObservation {
                document,
                stamp: *stamp,
                order_key: None,
            })
            .collect(),
        progress: ProgressAssertion {
            watermark,
            completeness: ProgressCompleteness::Complete { through: 5 },
            scope: ProgressClosure::Closed,
            execution: ProgressClosure::Closed,
        },
        window: Box::new(TimestampedWindow {
            binding: Some(binding),
            authoritative_origin: true,
            cover: None,
            missing_valuations: vec![TimestampedMissingValuation {
                position: 1,
                atom: 1,
            }],
            late: Default::default(),
        }),
    }
}

fn binding(clock_name: &str) -> TraceBinding {
    TraceBinding {
        profile: "filament.temporal.timestamped-event.finite-window/v1".into(),
        clock_name: clock_name.into(),
        parameters: ClockConfiguration::TimestampedEvent {
            timestamp_unit: "ms".into(),
        },
    }
}

#[test]
#[trace("FR-643-AC-11", "FR-820-AC-8")]
fn timed_snapshot_capture_releases_expired_documents_and_resumes() {
    use fsl_analyze::monitor_session::{
        MonitorObservation, MonitorOpen, MonitorPosition, MonitorStamp, MonitorTraceKind,
    };
    use fsl_replay::spine::ProgressLowerBoundary;

    let mut documents = ModelDocuments::new(document(false));
    let refs: Vec<_> = (0..16)
        .map(|at| {
            documents.start(
                &format!("capture-{at}"),
                &[("c1", if at == 12 { 2 } else { 0 })],
            )
        })
        .collect();
    let source = header("filament.temporal.timed/v1").replace(
        "model M =",
        "profile model_time = \"filament.temporal.complete/v1\";\nmodel M =",
    ) + "dimension Time; unit ms : Time = rational(1, 1); time M dense unit ms;\n\
          temporal Capture using t over (c: M::Counter) clock \"model-time\"\n\
          on each (q: M::Counter) when (q.value > 0) {\n\
            capture start: Integer = q.value;\n\
            eventually[0 ms, 2 ms] holds(c.value > start)\n\
          }";
    let compiled = compile(&documents, source);
    let cancel = Cancel::new();
    let limits = MonitorLimits {
        retained_identities: 4,
        retained_positions: 3,
        ..limits(fsl_eval::temporal::DEFAULT_MAX_WINDOW_VALUES)
    };
    let open = || MonitorOpen {
        clauses: vec![model_clause("Capture")],
        kind: MonitorTraceKind::Timed,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: None,
        cover: None,
        ledger: None,
        packages: &documents.packages,
        sources: &compiled.sources,
        temporal_selections: &[],
    };
    let mut session = crate::monitor_incremental::MonitorSession::open(
        compiled.unit.package(),
        open(),
        &limits,
        &cancel,
    )
    .unwrap();
    for (at, reference) in refs.iter().enumerate() {
        let step = session
            .step(
                MonitorObservation {
                    position: MonitorPosition::Snapshot(
                        documents.snapshots.get(reference).unwrap(),
                    ),
                    stamp: Some(MonitorStamp::Exact(
                        fsl_package::number::ExactRational::new(i64::try_from(at).unwrap(), 1)
                            .unwrap(),
                    )),
                    order_key: None,
                    missing: &[],
                },
                &cancel,
            )
            .unwrap_or_else(|failure| panic!("snapshot {at}: {failure:?}"));
        let status = &step.statuses[0].1;
        if at < 15 {
            assert!(!status.is_settled(), "{at}: {status:?}");
        } else {
            assert_eq!(status.record().category, Category::Violation, "{status:?}");
            assert_eq!(
                status
                    .settlement()
                    .unwrap()
                    .reading
                    .as_ref()
                    .unwrap()
                    .position,
                Some(12)
            );
        }
        if at == 12 {
            let saved = session.checkpoint().unwrap();
            let wire: serde_json::Value = serde_json::from_slice(saved.as_bytes()).unwrap();
            let carried: serde_json::Value =
                serde_json::from_str(wire["clauses"][0]["state"].as_str().unwrap()).unwrap();
            assert_eq!(carried["identity_window"]["base"], 9);
            assert_eq!(carried["positions"].as_array().unwrap().len(), 4);
            session = crate::monitor_incremental::MonitorSession::resume(
                compiled.unit.package(),
                &saved,
                open(),
                &limits,
                &cancel,
            )
            .unwrap();
            assert_eq!(session.checkpoint().unwrap().as_bytes(), saved.as_bytes());
        }
    }
}

#[test]
#[trace("FR-643-AC-29")]
fn timestamped_snapshot_late_origin_cancellation_and_resume_keep_object_binding() {
    use fsl_analyze::monitor_session::{
        MonitorObservation, MonitorOpen, MonitorPosition, MonitorStamp, MonitorTraceKind,
    };
    use fsl_replay::spine::ProgressLowerBoundary;

    let mut documents = ModelDocuments::new(document(false));
    let later = documents.start("snapshot-later-c1", &[("c1", 0), ("c2", 0)]);
    let middle = documents.start("snapshot-middle-c1", &[("c1", 0), ("c2", 0)]);
    let late_origin = documents.start("snapshot-late-origin-c1", &[("c1", 0), ("c2", 2)]);
    let foreign_origin = documents.start("snapshot-foreign-origin-c2", &[("c2", 3)]);
    let compiled = compile(&documents, window_unit());
    let cancel = Cancel::new();
    let open = || MonitorOpen {
        clauses: vec![
            model_clause("Window"),
            MonitorClause {
                name: "Window2".to_owned(),
                over: Some(over("c2")),
            },
        ],
        kind: MonitorTraceKind::Timestamped,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: Some(binding("model-steps")),
        cover: None,
        ledger: None,
        packages: &documents.packages,
        sources: &compiled.sources,
        temporal_selections: &compiled.selections,
    };
    let observation =
        |reference: &fsl_semantics::model::observation::DocumentRef, stamp| MonitorObservation {
            position: MonitorPosition::Snapshot(documents.snapshots.get(reference).unwrap()),
            stamp: Some(MonitorStamp::Tick(stamp)),
            order_key: Some(fsl_replay::spine::TimestampedOrderKey {
                authority: "fixture".to_owned(),
                key: 1,
            }),
            missing: &[],
        };
    let limits = limits(fsl_eval::temporal::DEFAULT_MAX_WINDOW_VALUES);
    let mut cancelled = crate::monitor_incremental::MonitorSession::open(
        compiled.unit.package(),
        open(),
        &limits,
        &cancel,
    )
    .unwrap();
    let mut uninterrupted = crate::monitor_incremental::MonitorSession::open(
        compiled.unit.package(),
        open(),
        &limits,
        &cancel,
    )
    .unwrap();
    for session in [&mut cancelled, &mut uninterrupted] {
        session.step(observation(&later, 10), &cancel).unwrap();
        session.step(observation(&middle, 10), &cancel).unwrap();
    }
    let before_late_origin = cancelled.checkpoint().unwrap();
    assert_eq!(
        before_late_origin.as_bytes(),
        uninterrupted.checkpoint().unwrap().as_bytes()
    );

    let interrupted = Cancel::new();
    assert!(matches!(
        cancelled.step_with_checkpoint(observation(&late_origin, 5), &interrupted, &|| interrupted
            .cancel(CancelCause::Deadline),),
        Err(StageFailure::Cancelled(CancelCause::Deadline))
    ));
    assert_eq!(
        cancelled.checkpoint().unwrap().as_bytes(),
        before_late_origin.as_bytes(),
        "outer cancellation restores timestamp order, tape, object slots, and checkpoint bytes"
    );

    let retry = cancelled
        .step(observation(&late_origin, 5), &Cancel::new())
        .unwrap();
    let control = uninterrupted
        .step(observation(&late_origin, 5), &Cancel::new())
        .unwrap();
    assert_eq!(
        retry.statuses[0].1.record().verdict,
        control.statuses[0].1.record().verdict
    );
    assert_eq!(
        retry.statuses[0].1.record().category,
        control.statuses[0].1.record().category
    );
    assert_eq!(
        retry.statuses[1].1.record().verdict,
        control.statuses[1].1.record().verdict
    );
    assert_eq!(
        retry.statuses[1].1.record().category,
        control.statuses[1].1.record().category
    );
    assert!(retry.statuses[0].1.record().report().witness.is_none());
    assert!(retry.statuses[0]
        .1
        .record()
        .report()
        .counterexample
        .is_none());
    assert_eq!(
        cancelled.checkpoint().unwrap().as_bytes(),
        uninterrupted.checkpoint().unwrap().as_bytes(),
        "late origin resolves its own distinct object environment"
    );

    let mut resumed = crate::monitor_incremental::MonitorSession::resume(
        compiled.unit.package(),
        &before_late_origin,
        open(),
        &limits,
        &Cancel::new(),
    )
    .unwrap();
    let resumed_step = resumed
        .step(observation(&late_origin, 5), &Cancel::new())
        .unwrap();
    assert_eq!(
        resumed_step.statuses[0].1.record().verdict,
        control.statuses[0].1.record().verdict
    );
    assert_eq!(
        resumed_step.statuses[0].1.record().category,
        control.statuses[0].1.record().category
    );
    assert_eq!(
        resumed_step.statuses[1].1.record().verdict,
        control.statuses[1].1.record().verdict
    );
    assert_eq!(
        resumed_step.statuses[1].1.record().category,
        control.statuses[1].1.record().category
    );
    assert_eq!(
        resumed.checkpoint().unwrap().as_bytes(),
        uninterrupted.checkpoint().unwrap().as_bytes()
    );

    let before_foreign_origin = cancelled.checkpoint().unwrap();
    let Err(StageFailure::Refused(MonitorRefusal::ClauseRefused { clause, failure })) =
        cancelled.step(observation(&foreign_origin, 4), &Cancel::new())
    else {
        panic!("the c2-only origin must be refused against the c1 clause");
    };
    assert_eq!(clause, "Window");
    let AdmissionFailure::Refused(record) = *failure else {
        panic!("the foreign origin must be refused by role mapping");
    };
    assert_eq!(record.catalog.cause(), "wrong-role-mapping");
    assert_eq!(
        cancelled.checkpoint().unwrap().as_bytes(),
        before_foreign_origin.as_bytes(),
        "a late origin with no c1 object leaves the timestamped state unchanged"
    );
}

#[cfg(feature = "test-support")]
#[test]
#[trace("FR-643-AC-29")]
fn later_snapshot_slot_reservation_failures_restore_all_clauses() {
    use fsl_analyze::monitor_session::{
        MonitorObservation, MonitorOpen, MonitorPosition, MonitorStamp, MonitorTraceKind,
    };
    use fsl_replay::spine::ProgressLowerBoundary;

    let mut documents = ModelDocuments::new(document(false));
    let initial = documents.start("allocation-initial", &[("c1", 0)]);
    let next = documents.start("allocation-next", &[("c1", 2)]);
    let source = header("filament.temporal.timestamped-event.finite-window/v1")
        + "temporal First using t over (c: M::Counter) clock \"model-steps\" on origin { eventually[0,5] holds(c.value > 0) }\n\
           temporal Second using t over (c: M::Counter) clock \"model-steps\" on origin { eventually[0,5] holds(c.value > 1) }";
    let compiled = compile(&documents, source);
    let names = ["First", "Second"];
    let cancel = Cancel::new();
    let limits = limits(fsl_eval::temporal::DEFAULT_MAX_WINDOW_VALUES);
    let open = || MonitorOpen {
        clauses: names.iter().map(|name| model_clause(name)).collect(),
        kind: MonitorTraceKind::Timestamped,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: Some(binding("model-steps")),
        cover: None,
        ledger: None,
        packages: &documents.packages,
        sources: &compiled.sources,
        temporal_selections: &compiled.selections,
    };
    let observation =
        |reference: &fsl_semantics::model::observation::DocumentRef, stamp| MonitorObservation {
            position: MonitorPosition::Snapshot(documents.snapshots.get(reference).unwrap()),
            stamp: Some(MonitorStamp::Tick(stamp)),
            order_key: None,
            missing: &[],
        };
    let mut failed = crate::monitor_incremental::MonitorSession::open(
        compiled.unit.package(),
        open(),
        &limits,
        &cancel,
    )
    .unwrap();
    let mut control = crate::monitor_incremental::MonitorSession::open(
        compiled.unit.package(),
        open(),
        &limits,
        &cancel,
    )
    .unwrap();
    for session in [&mut failed, &mut control] {
        session.step(observation(&initial, 0), &cancel).unwrap();
    }
    let before = failed.checkpoint().unwrap();
    assert_eq!(before.as_bytes(), control.checkpoint().unwrap().as_bytes());
    let Err(StageFailure::Refused(MonitorRefusal::NativeConstruction(
        fsl_replay::spine::NativeConstructionFailure::Allocation {
            requested,
            location,
        },
    ))) = failed.step_with_slot_allocation_failure(observation(&next, 1), &cancel, 1)
    else {
        panic!("slot 1 must report its environment row reservation failure");
    };
    assert_eq!(
        requested,
        2 * std::mem::size_of::<(
            u64,
            fsl_semantics::model::object_environment::ObjectEnvironment,
        )>()
    );
    assert!(location.is_none());
    assert_eq!(
        failed.checkpoint().unwrap().as_bytes(),
        before.as_bytes(),
        "later-slot preflight refusal leaves earlier clause, tape, and ledger unchanged"
    );
    let retried = failed.step(observation(&next, 1), &Cancel::new()).unwrap();
    let expected = control.step(observation(&next, 1), &Cancel::new()).unwrap();
    assert_eq!(
        retried
            .statuses
            .iter()
            .map(|(name, status)| (name, status.record().verdict))
            .collect::<Vec<_>>(),
        expected
            .statuses
            .iter()
            .map(|(name, status)| (name, status.record().verdict))
            .collect::<Vec<_>>()
    );
    assert!(expected.statuses[0].1.is_settled());
    assert_eq!(
        failed.checkpoint().unwrap().as_bytes(),
        control.checkpoint().unwrap().as_bytes()
    );

    let mut phase_failed = crate::monitor_incremental::MonitorSession::open(
        compiled.unit.package(),
        open(),
        &limits,
        &cancel,
    )
    .unwrap();
    let mut phase_control = crate::monitor_incremental::MonitorSession::open(
        compiled.unit.package(),
        open(),
        &limits,
        &cancel,
    )
    .unwrap();
    for session in [&mut phase_failed, &mut phase_control] {
        session.step(observation(&initial, 0), &cancel).unwrap();
    }
    let before_phase_failure = phase_failed.checkpoint().unwrap();
    assert_eq!(
        before_phase_failure.as_bytes(),
        phase_control.checkpoint().unwrap().as_bytes()
    );
    let Err(StageFailure::Refused(MonitorRefusal::NativeConstruction(
        fsl_replay::spine::NativeConstructionFailure::Allocation {
            requested: tape_bytes,
            location,
        },
    ))) = phase_failed.step_with_test_later_slot_tape_allocation_failure(
        observation(&next, 1),
        &cancel,
        1,
    )
    else {
        panic!("slot 1 must fail its phase-two tape append reservation");
    };
    assert_eq!(
        tape_bytes,
        2 * std::mem::size_of::<fsl_eval::temporal::TapeEntry>()
    );
    assert!(location.is_none());
    assert_eq!(
        phase_failed.checkpoint().unwrap().as_bytes(),
        before_phase_failure.as_bytes(),
        "slot 0's already-mutated state is restored when slot 1's reservation fails"
    );
    let phase_retry = phase_failed
        .step(observation(&next, 1), &Cancel::new())
        .unwrap();
    let phase_expected = phase_control
        .step(observation(&next, 1), &Cancel::new())
        .unwrap();
    assert_eq!(
        phase_retry
            .statuses
            .iter()
            .map(|(name, status)| (name, status.record().verdict))
            .collect::<Vec<_>>(),
        phase_expected
            .statuses
            .iter()
            .map(|(name, status)| (name, status.record().verdict))
            .collect::<Vec<_>>()
    );
    assert_eq!(
        phase_failed.checkpoint().unwrap().as_bytes(),
        phase_control.checkpoint().unwrap().as_bytes()
    );
}

#[test]
#[trace("FR-643-AC-22", "FSpec-FR-114-AC-6")]
fn admitted_model_snapshot_readings_report_every_breach() {
    use fsl_analyze::monitor_session::{
        MonitorObservation, MonitorOpen, MonitorPosition, MonitorStamp, MonitorTraceKind,
    };
    use fsl_replay::spine::ProgressLowerBoundary;

    let mut documents = ModelDocuments::new(document(false));
    let refs: Vec<_> = [0, 0, 2, 0, 0, 2, 2, 0, 0, 0]
        .into_iter()
        .enumerate()
        .map(|(index, value)| documents.start(&format!("breach-{index}"), &[("c1", value)]))
        .collect();
    let cancel = Cancel::new();
    let window = "[0,20]";
    let event_profile = "filament.temporal.event-position.false-extension/v1";
    let timestamped_binding = binding("model-steps");
    for (profile, kind, bindings) in [
        (
            "filament.temporal.infinite-trace/v1",
            MonitorTraceKind::Finite,
            None,
        ),
        (
            event_profile,
            MonitorTraceKind::Progressed,
            Some(TraceBinding {
                profile: event_profile.into(),
                clock_name: "model-steps".into(),
                parameters: ClockConfiguration::EventPosition {
                    sequence_authority: "counter-event-sequence".into(),
                },
            }),
        ),
        (
            timestamped_binding.profile.as_ref(),
            MonitorTraceKind::Timestamped,
            Some(timestamped_binding.clone()),
        ),
        ("filament.temporal.timed/v1", MonitorTraceKind::Timed, None),
    ] {
        let unit = if kind == MonitorTraceKind::Timed {
            header(profile).replace(
                "model M =",
                "profile model_time = \"filament.temporal.complete/v1\";\nmodel M =",
            ) + "dimension Time; unit ms : Time = rational(1, 1); time M dense unit ms;\n"
                + "temporal All using t over (c: M::Counter) clock \"model-time\" on origin { always holds(c.value < 2) }\n"
        } else if kind == MonitorTraceKind::Finite {
            header(profile)
                + "temporal All using t over (c: M::Counter) clock \"model-steps\" on origin { always holds(c.value < 2) }\n"
        } else {
            header(profile)
                + &format!("temporal All using t over (c: M::Counter) clock \"model-steps\" on origin {{ always{window} holds(c.value < 2) }}\n")
        };
        let compiled = compile(&documents, unit);
        let open = || MonitorOpen {
            clauses: vec![model_clause("All")],
            kind,
            lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
            binding: bindings.clone(),
            cover: None,
            ledger: None,
            sources: &compiled.sources,
            packages: &documents.packages,
            temporal_selections: if kind == MonitorTraceKind::Timed {
                &[]
            } else {
                &compiled.selections
            },
        };
        let mut limit = limits(fsl_eval::temporal::DEFAULT_MAX_WINDOW_VALUES);
        limit.retained_identities = 4;
        let mut session = crate::monitor_incremental::MonitorSession::open(
            compiled.unit.package(),
            open(),
            &limit,
            &cancel,
        )
        .unwrap_or_else(|failure| panic!("{kind:?} open: {failure:?}"));
        let mut breaches = Vec::new();
        for (at, reference) in refs.iter().enumerate() {
            let stamp = match kind {
                MonitorTraceKind::Timed => Some(MonitorStamp::Exact(
                    fsl_package::number::ExactRational::new(i64::try_from(at).unwrap(), 1).unwrap(),
                )),
                MonitorTraceKind::Timestamped => Some(MonitorStamp::Tick(at as u64)),
                _ => None,
            };
            let observation = session
                .step(
                    MonitorObservation {
                        position: MonitorPosition::Snapshot(
                            documents.snapshots.get(reference).unwrap(),
                        ),
                        stamp,
                        order_key: None,
                        missing: &[],
                    },
                    &cancel,
                )
                .unwrap_or_else(|failure| panic!("{kind:?} observation {at}: {failure:?}"));
            let asserted = matches!(
                kind,
                MonitorTraceKind::Progressed | MonitorTraceKind::Timestamped
            )
            .then(|| {
                session
                    .assert_progress(
                        ProgressAssertion {
                            watermark: at as u64,
                            completeness: ProgressCompleteness::Complete { through: at as u64 },
                            scope: ProgressClosure::Open,
                            execution: ProgressClosure::Open,
                        },
                        &cancel,
                    )
                    .unwrap_or_else(|failure| panic!("{kind:?} assertion {at}: {failure:?}"))
            });
            for step in std::iter::once(observation).chain(asserted) {
                for (name, status) in step.statuses {
                    if step.changed.contains(&name)
                        && status.record().category == Category::Violation
                    {
                        if let Some(settlement) = status.settlement() {
                            breaches.push(settlement.reading.as_ref().unwrap().position.unwrap());
                        }
                    }
                }
            }
            if at == 3 || at == 7 {
                let saved = session.checkpoint().unwrap();
                if at == 7 {
                    let doc: serde_json::Value = serde_json::from_slice(saved.as_bytes()).unwrap();
                    let live: serde_json::Value =
                        serde_json::from_str(doc["clauses"][0]["state"].as_str().unwrap()).unwrap();
                    assert!(
                        live["identity_window"]["base"].as_u64().unwrap() > 0,
                        "{kind:?}"
                    );
                    assert!(live["snapshot_over"].is_string(), "{kind:?}");
                }
                session = crate::monitor_incremental::MonitorSession::resume(
                    compiled.unit.package(),
                    &saved,
                    open(),
                    &limit,
                    &cancel,
                )
                .unwrap_or_else(|failure| panic!("{kind:?} resume: {failure:?}"));
                assert_eq!(
                    session.checkpoint().unwrap().as_bytes(),
                    saved.as_bytes(),
                    "{kind:?}"
                );
            }
        }
        assert_eq!(breaches, [2, 5, 6], "{kind:?}");
        assert_eq!(
            session.finish(&cancel).unwrap().records[0].category,
            Category::Violation
        );
    }
}

#[test]
#[trace("FR-643-AC-11", "FSpec-FR-364-AC-30")]
fn a_late_finite_snapshot_decision_cites_the_retained_prefix_and_actual_atom() {
    use fsl_analyze::monitor_session::{
        MonitorObservation, MonitorOpen, MonitorPosition, MonitorTraceKind,
    };
    use fsl_replay::spine::ProgressLowerBoundary;

    let mut documents = ModelDocuments::new(document(false));
    let references: Vec<_> = (0..8)
        .map(|position| {
            documents.start(
                &format!("late-{position}"),
                &[("c1", if position == 6 { 2 } else { 0 })],
            )
        })
        .collect();
    let unit = compile(
        &documents,
        header("filament.temporal.infinite-trace/v1")
            + "temporal All using t over (c: M::Counter) clock \"model-steps\" on origin { always holds(c.value < 2) }\n",
    );
    let request = || MonitorOpen {
        clauses: vec![model_clause("All")],
        kind: MonitorTraceKind::Finite,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: None,
        cover: None,
        ledger: None,
        packages: &documents.packages,
        sources: &unit.sources,
        temporal_selections: &[],
    };
    let cancel = Cancel::new();
    let mut limits = limits(fsl_eval::temporal::DEFAULT_MAX_WINDOW_VALUES);
    limits.retained_identities = 4;
    let mut session = crate::monitor_incremental::MonitorSession::open(
        unit.unit.package(),
        request(),
        &limits,
        &cancel,
    )
    .unwrap();
    let mut first = None;
    for (at, reference) in references.iter().enumerate() {
        let step = session
            .step(
                MonitorObservation {
                    position: MonitorPosition::Snapshot(
                        documents.snapshots.get(reference).unwrap(),
                    ),
                    stamp: None,
                    order_key: None,
                    missing: &[],
                },
                &cancel,
            )
            .unwrap();
        if at == 6 {
            let status = &step.statuses[0].1;
            let reported = status.record().report();
            assert_eq!(
                status
                    .settlement()
                    .unwrap()
                    .reading
                    .as_ref()
                    .unwrap()
                    .position,
                Some(6)
            );
            assert!(reported.decisive.is_some());
            let wire = fsl_replay::spine::write_clause_run_result(reported).unwrap();
            let wire: serde_json::Value = serde_json::from_slice(&wire).unwrap();
            let evidence = &wire["disposition"]["temporal"]["counterexample"];
            assert_eq!(evidence["omitted_prefix"], "3", "{wire}");
            assert_eq!(
                evidence["prefix"][0]["document"]["identity"], "late-3",
                "{wire}"
            );
            first = Some(wire["disposition"].clone());
        }
        if at == 5 || at == 6 {
            let saved = session.checkpoint().unwrap();
            let doc: serde_json::Value = serde_json::from_slice(saved.as_bytes()).unwrap();
            let live: serde_json::Value =
                serde_json::from_str(doc["clauses"][0]["state"].as_str().unwrap()).unwrap();
            assert!(live["identity_window"]["base"].as_u64().unwrap() > 0);
            session = crate::monitor_incremental::MonitorSession::resume(
                unit.unit.package(),
                &saved,
                request(),
                &limits,
                &cancel,
            )
            .unwrap();
            assert!(session.checkpoint().unwrap().as_bytes() == saved.as_bytes());
        }
    }
    let outcome = session.finish(&cancel).unwrap();
    let wire = fsl_replay::spine::write_clause_run_result(outcome.records[0].report()).unwrap();
    let wire: serde_json::Value = serde_json::from_slice(&wire).unwrap();
    assert_eq!(Some(wire["disposition"].clone()), first);
}

/// FR-283-AC-15: a `Typed` `Timestamped` trace is authenticated against the
/// emission of `temporal_selections`; its unresolved atom reads
/// `Indeterminate` naming the atom by source text, needs `sources`, and a
/// closed window of 3 is `Pending`.
#[trace("TC-765", "FR-283-AC-15")]
#[test]
fn a_timestamped_trace_is_authenticated_and_reads_indeterminate() {
    let mut world = world();
    let refs = world.refs("t", &[0, 2, 0]);
    let trace = window(refs.clone(), &[0, 2, 5], 5, binding("model-steps"));
    let run = |trace: &TraceInput, sources: &[Source], selections: &[TemporalClockSelection]| {
        world.run(
            &world.window,
            vec![model_clause("Window")],
            MonitorTrace::Typed(trace),
            sources,
            selections,
            &limits(1 << 20),
        )
    };

    let outcome = run(&trace, &world.window.sources, &world.window.selections)
        .expect("the request completes");
    let record = only(&outcome);
    assert_eq!(record.verdict, MonitorVerdict::Indeterminate);
    assert_eq!(record.category, Category::Indeterminate);
    assert_eq!(record.report().disposition.exit_code(), 11);
    let ClauseDisposition::Temporal(TemporalVerdict::Indeterminate { at, reason }) =
        &record.report().disposition
    else {
        panic!("indeterminate, got {:?}", record.report().disposition);
    };
    assert_eq!(*at, 0);
    assert_eq!(
        *reason,
        TemporalIndeterminateReason::MissingValuation {
            position: 1,
            atom: "holds(c.value > 0)".to_owned(),
            instance: None,
            also_held_by: Vec::new(),
        }
    );
    assert_eq!(record.atom(), Some("holds(c.value > 0)"));

    let Err(StageFailure::Refused(MonitorRefusal::SourceNotSupplied { clause, .. })) =
        run(&trace, &[], &world.window.selections)
    else {
        panic!("the atom needs its source");
    };
    assert_eq!(clause, "Window");

    let early = window(refs.clone(), &[0, 2, 5], 3, binding("model-steps"));
    let pending = run(&early, &world.window.sources, &world.window.selections)
        .expect("the request completes");
    assert_eq!(only(&pending).verdict, MonitorVerdict::Pending);
    assert_eq!(only(&pending).report().disposition.exit_code(), 0);
}

/// FR-642-AC-1, AC-2 (TC-1664): timed samples use the selected `timed` clock
/// row and `through` closes a bounded future window.
#[trace("TC-1664", "FR-642-AC-1", "FR-642-AC-2")]
#[test]
fn timed_trace_uses_its_authenticated_clock_and_through_boundary() {
    let world = world();
    let timed = compile(&world.documents, timed_unit());
    let integer = |value| fixture_rational(value, 1_i128);
    let sample = |level| spine::sample_position(&format!(r#"{{"level":{{"integer":"{level}"}}}}"#));
    let pending = TraceInput::Timed {
        prefix: vec![spine::TimedObservation {
            document: sample(1),
            stamp: integer(0_i64),
        }],
        repeat: Vec::new(),
        period: None,
        through: None,
        binding: None,
    };
    let outcome = world
        .run(
            &timed,
            vec![record_clause("Ack")],
            MonitorTrace::Typed(&pending),
            &timed.sources,
            &timed.selections,
            &limits(1 << 20),
        )
        .expect("the timed prefix evaluates");
    assert_eq!(only(&outcome).verdict, MonitorVerdict::Pending);

    let wrong_binding = TraceInput::Timed {
        prefix: vec![spine::TimedObservation {
            document: sample(1),
            stamp: integer(0_i64),
        }],
        repeat: Vec::new(),
        period: None,
        through: None,
        binding: Some(Box::new(TraceBinding {
            profile: "filament.temporal.timed/v1".into(),
            clock_name: "plant".into(),
            parameters: ClockConfiguration::Timed { unit: "s".into() },
        })),
    };
    assert!(matches!(
        world.run(
            &timed,
            vec![record_clause("Ack")],
            MonitorTrace::Typed(&wrong_binding),
            &timed.sources,
            &timed.selections,
            &limits(1 << 20),
        ),
        Err(StageFailure::Refused(MonitorRefusal::ClauseRefused { .. }))
    ));
    assert!(matches!(
        world.run(
            &timed,
            vec![record_clause("Ack")],
            MonitorTrace::Typed(&pending),
            &timed.sources,
            &[],
            &limits(1 << 20),
        ),
        Err(StageFailure::Refused(MonitorRefusal::ClauseRefused { .. }))
    ));

    let complete = TraceInput::Timed {
        prefix: vec![
            spine::TimedObservation {
                document: sample(1),
                stamp: integer(0_i64),
            },
            spine::TimedObservation {
                document: sample(0),
                stamp: integer(3_i64),
            },
        ],
        repeat: Vec::new(),
        period: None,
        through: Some(integer(3_i64)),
        binding: None,
    };
    let outcome = world
        .run(
            &timed,
            vec![record_clause("Ack")],
            MonitorTrace::Typed(&complete),
            &timed.sources,
            &timed.selections,
            &limits(1 << 20),
        )
        .expect("the complete timed window evaluates");
    assert_eq!(only(&outcome).verdict, MonitorVerdict::Violated);
}

/// FR-283-AC-15: a binding that asserts another clock refuses the whole
/// request with `ClauseRefused` before any position is admitted; a missing
/// clock selection is `missing_declaration`/`missing-selection`; the clause
/// over a `Finite` trace is `invalid-value`.
#[trace("TC-765", "FR-283-AC-15")]
#[test]
fn a_binding_is_authenticated_before_any_position_is_admitted() {
    let mut world = world();
    let mut refs = world.refs("a", &[0, 2, 0]);
    refs[1] = DocumentRef {
        authority: "test".to_owned(),
        identity: "never-provisioned".to_owned(),
    };
    let wrong = window(refs.clone(), &[0, 2, 5], 5, binding("us"));
    let (clause, record) = refused_clause(world.run(
        &world.window,
        vec![model_clause("Window")],
        MonitorTrace::Typed(&wrong),
        &world.window.sources,
        &world.window.selections,
        &limits(1 << 20),
    ));
    assert_eq!(clause, "Window");
    assert_eq!(record.catalog.code(), "invalid_runtime_input");
    assert_eq!(record.catalog.cause(), "invalid-value");
    assert_eq!(record.fields["mismatched_dimension"], "Clock");

    // The agreeing binding reaches admission, which names position 1.
    let agreeing = window(refs, &[0, 2, 5], 5, binding("model-steps"));
    let result = world.run(
        &world.window,
        vec![model_clause("Window")],
        MonitorTrace::Typed(&agreeing),
        &world.window.sources,
        &world.window.selections,
        &limits(1 << 20),
    );
    assert!(
        matches!(
            result,
            Err(StageFailure::Refused(MonitorRefusal::Admission {
                position: 1,
                ..
            }))
        ),
        "{result:?}"
    );

    let (clause, record) = refused_clause(world.run(
        &world.window,
        vec![model_clause("Window")],
        MonitorTrace::Typed(&agreeing),
        &world.window.sources,
        &[],
        &limits(1 << 20),
    ));
    assert_eq!(clause, "Window");
    assert_eq!(record.catalog.code(), "missing_declaration");
    assert_eq!(record.catalog.cause(), "missing-selection");

    let finite = world.document_trace("f", &[0, 2, 0]);
    let (clause, record) = refused_clause(world.run(
        &world.window,
        vec![model_clause("Window")],
        MonitorTrace::Document(&finite),
        &world.window.sources,
        &[],
        &limits(1 << 20),
    ));
    assert_eq!(clause, "Window");
    assert_eq!(record.catalog.cause(), "invalid-value");
}

/// FR-283-AC-13: a record-trace-subject clause over a `Document` trace, and a
/// model-subject clause with no `over`, are refused before FR-330 admits them.
#[trace("TC-766", "FR-283-AC-13")]
#[test]
fn a_clause_that_does_not_fit_the_trace_shape_is_refused() {
    let mut world = world();
    let bytes = world.document_trace("s", &[0, 1]);
    let (clause, record) = refused_clause(world.run(
        &world.event,
        vec![record_clause("Gate")],
        MonitorTrace::Document(&bytes),
        &world.event.sources,
        &[],
        &limits(1 << 20),
    ));
    assert_eq!(clause, "Gate");
    assert_eq!(record.catalog.cause(), "invalid-value");

    let (clause, record) = refused_clause(world.run(
        &world.event,
        vec![record_clause("Small")],
        MonitorTrace::Document(&bytes),
        &world.event.sources,
        &[],
        &limits(1 << 20),
    ));
    assert_eq!(clause, "Small");
    assert_eq!(record.catalog.cause(), "wrong-role-mapping");

    let result = world.run(
        &world.event,
        vec![model_clause("Absent")],
        MonitorTrace::Document(&bytes),
        &world.event.sources,
        &[],
        &limits(1 << 20),
    );
    assert!(
        matches!(&result, Err(StageFailure::Refused(MonitorRefusal::UnknownClause { name })) if name == "Absent"),
        "{result:?}"
    );
}

/// The refusal record a request defect is reported as, with its clause.
fn request_defect(
    result: Result<MonitorOutcome, StageFailure<MonitorRefusal>>,
) -> (
    String,
    String,
    String,
    std::collections::BTreeMap<&'static str, String>,
) {
    let (clause, record) = refused_clause(result);
    (
        clause,
        record.catalog.code().to_owned(),
        record.catalog.cause().to_owned(),
        record
            .fields
            .iter()
            .map(|(name, value)| (name, value.clone()))
            .collect(),
    )
}

fn window_run(
    world: &World,
    trace: &TraceInput,
    selections: &[TemporalClockSelection],
    packages: &fsl_semantics::model::intake::ModelPackageInput,
) -> Result<MonitorOutcome, StageFailure<MonitorRefusal>> {
    let request = MonitorRequest {
        clauses: vec![model_clause("Window")],
        trace: MonitorTrace::Typed(trace),
        snapshots: &world.documents.snapshots,
        packages,
        sources: &world.window.sources,
        temporal_selections: selections,
    };
    monitor(
        world.window.unit.package(),
        &request,
        &limits(1 << 20),
        &Cancel::new(),
    )
    .map(|staged| staged.into_value())
}

/// FR-283 Behavior (FND-001): the defects of the request's
/// `temporal_selections` are `ClauseRefused` request refusals (exit class
/// 20), never `StageFailure::Fault`.
#[trace("TC-765", "FR-283-AC-15")]
#[test]
fn defective_clock_selections_are_request_refusals() {
    let mut world = world();
    let refs = world.refs("s", &[0, 2, 0]);
    let trace = window(refs, &[0, 2, 5], 5, binding("model-steps"));
    let all = world.window.selections.clone();
    let packages = world.documents.packages.clone();
    let fields = |member: &str| std::collections::BTreeMap::from([("member", member.to_owned())]);

    // A declaration no selected clause owns has no selection.
    let missing = window_run(&world, &trace, &all[..1], &packages);
    assert_eq!(
        request_defect(missing),
        (
            "Window".to_owned(),
            "missing_declaration".to_owned(),
            "missing-selection".to_owned(),
            fields("temporal_selections")
        )
    );

    // A repeated selection.
    let mut twice = all.clone();
    twice.push(all[0].clone());
    // A selection at a span no declaration holds.
    let mut surplus = all.clone();
    surplus.push(fsl_package::temporal_clock_selection(
        all[0].source.clone(),
        fsl_foundation::Span { start: 0, end: 1 },
        ClockConfiguration::TimestampedEvent {
            timestamp_unit: "ms".into(),
        },
    ));
    // A configuration of another profile.
    let mut mismatched = all.clone();
    mismatched[0] = fsl_package::temporal_clock_selection(
        all[0].source.clone(),
        all[0].declaration_span,
        ClockConfiguration::EventPosition {
            sequence_authority: "counter-event-sequence".into(),
        },
    );
    // A timestamp unit other than the one the trace asserts.
    let mut wrong_unit = all.clone();
    wrong_unit[0] = fsl_package::temporal_clock_selection(
        all[0].source.clone(),
        all[0].declaration_span,
        ClockConfiguration::TimestampedEvent {
            timestamp_unit: "us".into(),
        },
    );
    for (name, selections) in [
        ("duplicate", twice),
        ("surplus", surplus),
        ("mismatched", mismatched),
    ] {
        assert_eq!(
            request_defect(window_run(&world, &trace, &selections, &packages)),
            (
                "Window".to_owned(),
                "invalid_runtime_input".to_owned(),
                "invalid-value".to_owned(),
                fields("temporal_selections")
            ),
            "{name}"
        );
    }
    assert_eq!(
        request_defect(window_run(&world, &trace, &wrong_unit, &packages)),
        (
            "Window".to_owned(),
            "invalid_runtime_input".to_owned(),
            "invalid-value".to_owned(),
            std::collections::BTreeMap::from([
                ("asserted", "ms".to_owned()),
                ("expected", "us".to_owned()),
                ("mismatched_dimension", "TimestampUnit".to_owned()),
            ])
        )
    );
}

/// FR-283 Behavior (FND-001): domain package documents the strict read does
/// not admit are a `ClauseRefused` request refusal, never a `Fault`.
#[trace("TC-765", "FR-283-AC-15")]
#[test]
fn domain_packages_the_strict_read_refuses_are_request_refusals() {
    let mut world = world();
    let package = world.window.unit.package();
    assert!(
        package
            .checker_record()
            .model_roots()
            .any(|(selection, _)| selection.identity == "test/counter"),
        "the strict-read refusal control must select the real counter model root"
    );
    let cancel = Cancel::new();
    let mut owner =
        fsl_package::UseEmissionBudget::new(SpineLimits::default().package.emit(), &cancel);
    let emission = fsl_package::source_emission_operation(&package, &mut owner)
        .expect("the prepared source owns its emission")
        .emit(&fsl_package::EmitRequest {
            temporal_selections: Some(&world.window.selections),
            cancel: Some(&cancel),
            ..fsl_package::EmitRequest::new(SpineLimits::default().package.emit())
        })
        .expect("the selected model emits before testing invalid registries");
    let wire: serde_json::Value =
        serde_json::from_slice(emission.package().bytes()).expect("emitted package JSON");
    assert!(
        wire["semantic_graph"]["nodes"]
            .as_array()
            .expect("emitted nodes")
            .iter()
            .any(|node| node["semantic_form"] == "model_root"
                && node["owner"]["identity"] == "test/counter"),
        "the authentication emission must retain the selected counter model root"
    );
    assert!(
        matches!(
            filament_contract_model::CheckedPackageV2::read(
                emission.package().bytes(),
                filament_contract_model::CheckedPackageReadLimits::bounded(),
                emission.evidence(),
            ),
            filament_contract_model::CheckedPackageV2ReadResult::Refused(_)
        ),
        "the emitted model root must refuse direct strict admission without its domain document"
    );
    let refs = world.refs("p", &[0, 2, 0]);
    let trace = window(refs, &[0, 2, 5], 5, binding("model-steps"));
    let selections = world.window.selections.clone();
    let identity = world
        .documents
        .packages
        .keys()
        .next()
        .expect("one package")
        .clone();

    // Each supplied-document defect of a unit with no library dependency
    // reaches the strict read: the closure of a package with no
    // `dependency_selections` is empty, so `Closure` has no input here.
    let missing = fsl_semantics::model::intake::ModelPackageInput::default();
    let mut truncated = fsl_semantics::model::intake::ModelPackageInput::new();
    let original = world
        .documents
        .packages
        .get(&identity)
        .expect("the package is supplied")
        .clone();
    let mut invalid_value = original.tree().clone();
    invalid_value
        .as_object_mut()
        .expect("the authentic domain document is an object")
        .remove("types")
        .expect("the authentic domain document has required types");
    let incomplete_document =
        fsl_semantics::model::intake::ModelPackageDocument::from_value(invalid_value);
    let incomplete_bytes = u64::try_from(incomplete_document.to_json_bytes().len())
        .expect("the fixture document byte count fits u64");
    truncated
        .insert(identity.clone(), incomplete_document, incomplete_bytes)
        .expect("identity is unique");
    let mut another = fsl_semantics::model::intake::ModelPackageInput::new();
    let other_bytes = crate::litmus::document();
    let fixture = FixtureContext::new();
    let other_document = fsl_model_intake::parse_document(
        &other_bytes,
        fsl_model_intake::IntakeLimits::default(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the other model is a valid domain document");
    assert_ne!(other_document.tree()["package"]["identity"], identity);
    another
        .insert(
            identity,
            other_document,
            u64::try_from(other_bytes.len()).expect("the other document byte count fits u64"),
        )
        .expect("identity is unique");
    for (name, packages) in [
        ("missing", missing),
        ("truncated", truncated),
        ("another document", another),
    ] {
        let result = window_run(&world, &trace, &selections, &packages);
        assert!(
            matches!(
                &result,
                Err(StageFailure::Refused(MonitorRefusal::ClauseRefused { .. }))
            ),
            "{name} must refuse before observation: {result:?}"
        );
        assert_eq!(
            request_defect(result),
            (
                "Window".to_owned(),
                "invalid_runtime_input".to_owned(),
                "invalid-value".to_owned(),
                std::collections::BTreeMap::from([
                    ("member", "packages".to_owned()),
                    ("stage", "strict-read".to_owned()),
                ])
            ),
            "{name}"
        );
    }
}

/// FR-522 (FND-003): a forged profile, clock parameters or timestamp unit is
/// refused with its mismatched dimension before any position is admitted,
/// though the trace names an unprovisioned snapshot.
#[trace("TC-765", "FR-283-AC-15")]
#[test]
fn a_forged_binding_dimension_is_refused_before_admission() {
    let mut world = world();
    let mut refs = world.refs("d", &[0, 2, 0]);
    refs[1] = DocumentRef {
        authority: "test".to_owned(),
        identity: "never-provisioned".to_owned(),
    };
    let selections = world.window.selections.clone();
    let packages = world.documents.packages.clone();
    let forged = |change: &dyn Fn(&mut TraceBinding)| {
        let mut forged = binding("model-steps");
        change(&mut forged);
        window(refs.clone(), &[0, 2, 5], 5, forged)
    };
    let cases: Vec<(&str, TraceInput, &str)> = vec![
        (
            "profile",
            forged(&|binding| {
                binding.profile = "filament.temporal.event-position.false-extension/v1".into();
            }),
            "Profile",
        ),
        (
            "parameters",
            forged(&|binding| {
                binding.parameters = ClockConfiguration::EventPosition {
                    sequence_authority: "ms".into(),
                };
            }),
            "ClockParameters",
        ),
        (
            "unit",
            forged(&|binding| {
                binding.parameters = ClockConfiguration::TimestampedEvent {
                    timestamp_unit: "us".into(),
                };
            }),
            "TimestampUnit",
        ),
    ];
    for (name, trace, dimension) in cases {
        let (clause, code, cause, fields) =
            request_defect(window_run(&world, &trace, &selections, &packages));
        assert_eq!(
            (clause.as_str(), code.as_str(), cause.as_str()),
            ("Window", "invalid_runtime_input", "invalid-value"),
            "{name}"
        );
        assert_eq!(fields["mismatched_dimension"], dimension, "{name}");
    }
}

/// FR-283 Behavior: a `Progressed` trace goes through `monitor`, its binding
/// authenticated against the emission before any position is admitted.
#[trace("TC-765", "FR-283-AC-15")]
#[test]
fn a_progressed_trace_is_authenticated_through_monitor() {
    let mut world = world();
    let refs = world.refs("g", &[0, 1, 0]);
    let progressed = |refs: Vec<DocumentRef>, clock: &str| TraceInput::Progressed {
        trace: refs,
        progress: ProgressAssertion {
            watermark: 2,
            completeness: ProgressCompleteness::Complete { through: 2 },
            scope: ProgressClosure::Closed,
            execution: ProgressClosure::Closed,
        },
        lower_boundary: spine::ProgressLowerBoundary::AuthoritativeOrigin,
        binding: TraceBinding {
            profile: "filament.temporal.event-position.false-extension/v1".into(),
            clock_name: clock.into(),
            parameters: ClockConfiguration::EventPosition {
                sequence_authority: "counter-event-sequence".into(),
            },
        },
    };
    let run = |trace: &TraceInput| {
        world.run(
            &world.event,
            vec![model_clause("Small")],
            MonitorTrace::Typed(trace),
            &world.event.sources,
            &world.event.selections,
            &limits(1 << 20),
        )
    };
    let outcome = run(&progressed(refs.clone(), "model-steps")).expect("the request completes");
    let record = only(&outcome);
    assert!(
        record.report().authenticated_temporal_selection.is_some(),
        "the binding was authenticated"
    );

    let mut unprovisioned = refs;
    unprovisioned[1] = DocumentRef {
        authority: "test".to_owned(),
        identity: "never-provisioned".to_owned(),
    };
    let (clause, code, cause, fields) = request_defect(run(&progressed(unprovisioned, "other")));
    assert_eq!(
        (clause.as_str(), code.as_str(), cause.as_str()),
        ("Small", "invalid_runtime_input", "invalid-value")
    );
    assert_eq!(fields["mismatched_dimension"], "Clock");
}

/// FND-004: an atom is a `holds` or aggregate node; a formula node of
/// another kind, or none, is never named by its node index.
#[trace("TC-765", "FR-283-AC-15")]
#[test]
fn only_a_holds_or_aggregate_atom_is_named() {
    let world = world();
    let package = world.window.unit.package();
    let sources = &world.window.sources;
    assert_eq!(
        spine::name_clause_atom(package, sources, "Window", 1).expect("the holds atom"),
        "holds(c.value > 0)"
    );
    for (index, expected) in [
        (0, ("temporal", "named-atom-is-a-holds-or-aggregate-node")),
        (99, ("monitor", "named-atom-is-a-formula-node")),
    ] {
        let Err(refusal) = spine::name_clause_atom(package, sources, "Window", index) else {
            panic!("node {index} is no atom");
        };
        let spine::RunRefusal::Fault(fault) = *refusal else {
            panic!("an internal failure for node {index}");
        };
        assert_eq!((fault.stage(), fault.invariant()), expected, "node {index}");
    }
}

/// FR-283 "Trace document" order (FND-005): the reader and kind refusals
/// precede the object and value limits.
#[trace("TC-766", "FR-283-AC-8")]
#[test]
fn the_kind_refusal_precedes_the_document_limits() {
    let world = world();
    let mut tight = limits(1 << 20);
    tight.clause.observation.values_per_document = 1;
    tight.clause.observation.objects_per_document = 0;
    let result = world.run(
        &world.event,
        vec![model_clause("Small")],
        MonitorTrace::Document(b"[1,2,3]"),
        &[],
        &[],
        &tight,
    );
    let Err(StageFailure::Refused(MonitorRefusal::TraceDocument { record, pointer })) = result
    else {
        panic!("a trace document defect, got {result:?}");
    };
    assert_eq!(
        (
            record.catalog.code(),
            record.catalog.cause(),
            pointer.as_str()
        ),
        ("invalid_runtime_input", "wrong-value-kind", "")
    );
}

/// A `monitor` over `clauses` of `unit` and its `Typed` `trace`.
fn run_clauses(
    world: &World,
    unit: &Compiled,
    clauses: &[&str],
    trace: &TraceInput,
    selections: &[TemporalClockSelection],
    packages: &fsl_semantics::model::intake::ModelPackageInput,
) -> Result<MonitorOutcome, StageFailure<MonitorRefusal>> {
    let request = MonitorRequest {
        clauses: clauses.iter().map(|name| model_clause(name)).collect(),
        trace: MonitorTrace::Typed(trace),
        snapshots: &world.documents.snapshots,
        packages,
        sources: &unit.sources,
        temporal_selections: selections,
    };
    monitor(
        unit.unit.package(),
        &request,
        &limits(1 << 20),
        &Cancel::new(),
    )
    .map(|staged| staged.into_value())
}

/// FR-283-AC-16: a missing selection and an empty `packages` each name the
/// clause the rule picks (the owner of the missing selection when selected,
/// otherwise the first selected clause), with no record.
#[trace("TC-765", "FR-283-AC-16")]
#[test]
fn request_defects_name_the_owner_or_the_first_clause() {
    let mut world = world();
    let refs = world.refs("n", &[0, 2, 0]);
    let trace = window(refs, &[0, 2, 5], 5, binding("model-steps"));
    let all = world.window.selections.clone();
    assert_eq!(all.len(), 2, "Window and Window2 each bear a clock");
    let packages = world.documents.packages.clone();

    // `Window2`'s selection is the one missing, so it is named although
    // `Window` is selected first.
    let missing = run_clauses(
        &world,
        &world.window,
        &["Window", "Window2"],
        &trace,
        &all[..1],
        &packages,
    );
    assert_eq!(
        request_defect(missing),
        (
            "Window2".to_owned(),
            "missing_declaration".to_owned(),
            "missing-selection".to_owned(),
            std::collections::BTreeMap::from([("member", "temporal_selections".to_owned())])
        )
    );

    // Empty `packages` fails the strict read, naming the first selected.
    let empty = fsl_semantics::model::intake::ModelPackageInput::default();
    let strict = run_clauses(
        &world,
        &world.window,
        &["Window2", "Window"],
        &trace,
        &all,
        &empty,
    );
    assert_eq!(
        request_defect(strict),
        (
            "Window2".to_owned(),
            "invalid_runtime_input".to_owned(),
            "invalid-value".to_owned(),
            std::collections::BTreeMap::from([
                ("member", "packages".to_owned()),
                ("stage", "strict-read".to_owned()),
            ])
        )
    );
}

/// FR-283-AC-16: a package checked against a library dependency whose own
/// domain package document `packages` omits is refused at the `closure`
/// stage.
#[trace("TC-765", "FR-283-AC-16")]
#[test]
fn a_missing_library_domain_package_is_refused_at_the_closure_stage() {
    let mut world = world();
    let library = DependencyInput::new([fsl_replay::spine::SuppliedLibrary {
        identity: "test/lib".to_owned(),
        source: SourceIdentity::new("agent-ix", "lib"),
        path: "lib.native".to_owned(),
        bytes: b"language \"ix:native\" edition \"1-draft\";\n\
                 profile v = \"filament.value.complete/v1\";\n\
                 model L = \"test/counter\";\n\
                 function ok using v(): Boolean pure { true }\n"
            .to_vec(),
    }])
    .expect("an admissible dependency input");
    let text = window_unit().replacen("model M", "import \"test/lib\" as g;\nmodel M", 1);
    let unit = compile_with(&world.documents, text, &library);
    let refs = world.refs("c", &[0, 2, 0]);
    let trace = window(refs, &[0, 2, 5], 5, binding("model-steps"));
    let selections = unit.selections.clone();
    let empty = fsl_semantics::model::intake::ModelPackageInput::default();
    let result = run_clauses(&world, &unit, &["Window"], &trace, &selections, &empty);
    assert_eq!(
        request_defect(result),
        (
            "Window".to_owned(),
            "invalid_runtime_input".to_owned(),
            "invalid-value".to_owned(),
            std::collections::BTreeMap::from([
                ("member", "packages".to_owned()),
                ("stage", "closure".to_owned()),
            ])
        )
    );
}

/// FR-283-AC-20: the batch `monitor` reads its emission back under the
/// caller's `i2.*` ceilings, and a reached one is the limit failure.
#[trace("FR-283-AC-20")]
#[test]
fn a_batch_read_back_ceiling_is_a_limit_failure() {
    let mut world = world();
    let unit = compile_with(&world.documents, window_unit(), &DependencyInput::default());
    let refs = world.refs("b", &[0, 2, 0]);
    let trace = window(refs, &[0, 2, 5], 5, binding("model-steps"));
    let request = MonitorRequest {
        clauses: vec![model_clause("Window")],
        trace: MonitorTrace::Typed(&trace),
        snapshots: &world.documents.snapshots,
        packages: &world.documents.packages,
        sources: &unit.sources,
        temporal_selections: &unit.selections,
    };
    let mut lowered = limits(1 << 20);
    lowered.spine.imports = lowered.spine.imports.with_nodes(1);
    match monitor(unit.unit.package(), &request, &lowered, &Cancel::new()) {
        Err(StageFailure::Limit(limit)) => {
            assert_eq!(limit.setting(), fsl_foundation::Setting::I2Nodes);
        }
        other => panic!("expected the node ceiling, got {other:?}"),
    }
}

/// FR-283-AC-13: over FR-501-AC-7's trace (stamps 0, 1, 1, no order keys) as a
/// `Typed` `Timestamped` trace with an agreeing `binding`, `until` reports a
/// `TraceRefused` record `invalid_runtime_input`/`invalid-value` at position 2,
/// category refusal, exit 20.
#[trace("TC-766", "FR-283-AC-13")]
#[test]
fn a_tied_stamp_without_order_keys_is_a_trace_refused_record() {
    let mut world = world();
    let refs = world.refs("u", &[0, 1, 2]);
    let mut trace = window(refs, &[0, 1, 1], 5, binding("model-steps"));
    if let TraceInput::Timestamped { window, .. } = &mut trace {
        window.missing_valuations.clear();
    }
    let outcome = world
        .run(
            &world.until,
            vec![model_clause("Until")],
            MonitorTrace::Typed(&trace),
            &world.until.sources,
            &world.until.selections,
            &limits(1 << 20),
        )
        .expect("the request completes");
    let record = only(&outcome);
    assert_eq!(record.verdict, MonitorVerdict::TraceRefused);
    assert_eq!(record.category, Category::Refusal);
    assert_eq!(record.report().disposition.exit_code(), 20);
    let ClauseDisposition::TemporalRefusal(refusal) = &record.report().disposition else {
        panic!("a trace refusal, got {:?}", record.report().disposition);
    };
    assert!(
        matches!(
            refusal,
            spine::TemporalTraceRefusal::SameStampOrderUnavailable { position: 2 }
        ),
        "{refusal:?}"
    );
    let code = refusal.catalog_code();
    assert_eq!(code.code(), "invalid_runtime_input");
    assert_eq!(code.cause(), "invalid-value");
}
