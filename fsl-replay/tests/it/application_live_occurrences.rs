// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-013: one live-occurrence limit across the application scheduler and FSL machine.

use filament_eval::{
    Admission, Body, BodyFactory, BodyFailure, Evaluation, FamilyOutcome, LiveContext, Resume,
    SessionLimits, Transition,
};
use filament_exact::{Integer, LimitKind, Needed, Outcome, Stop, Value};
use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
use filament_semantic_value::object_closure::ObjectClosure;
use fsl_foundation::SourceIdentity;
use fsl_replay::{
    acquire_checked_closure, call_site, ApplicationEnvironment, CallableSelection,
    CheckedClosureHandle, CompileUnit, DependencyInput, ReplayLimits, StageLimits,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use fsl_replay_spine::route::{route_bounds, route_ctx, route_exec, test_limits};
use ix_trace_rs::trace;

const HEADER: &str =
    "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n";
const PATH: &str = "live-occurrences.native";

struct Fixture {
    handle: CheckedClosureHandle,
    p: CallableSelection,
    c: CallableSelection,
}

struct RequestFactory {
    callee: fsl_replay::NodeKey,
    arguments: Vec<Value>,
}

impl BodyFactory for RequestFactory {
    fn begin(&self) -> Box<dyn Body> {
        Box::new(RequestBody {
            callee: self.callee.clone(),
            arguments: self
                .arguments
                .iter()
                .map(|argument| {
                    argument
                        .checked_copy(fixture_bounds(), fixture_storage())
                        .expect("a request argument copies")
                })
                .collect(),
        })
    }
}

struct RequestBody {
    callee: fsl_replay::NodeKey,
    arguments: Vec<Value>,
}

impl Body for RequestBody {
    fn resume(
        &mut self,
        input: Resume,
        _context: &mut LiveContext,
        _exec: &mut filament_eval::Exec<'_>,
    ) -> Result<Transition, BodyFailure> {
        match input {
            Resume::Start(_) => Ok(Transition::Call(filament_eval::ChildRequest {
                callee: self.callee.clone(),
                arguments: std::mem::take(&mut self.arguments),
                site: ExpressionLocation::at(ExpressionOwner::Expression, &[]),
            })),
            Resume::Child(result) => Ok(Transition::Done(*result)),
            Resume::Again => panic!("requesting host body resumes with its child result"),
        }
    }
}

fn identity() -> SourceIdentity {
    SourceIdentity::new("test", "live-occurrences")
}

fn source(c_has_three_arguments: bool) -> String {
    let c_parameters = if c_has_three_arguments {
        "a: Integer, b: Integer, x: Integer"
    } else {
        "a: Integer, b: Integer"
    };
    let c_arguments = if c_has_three_arguments {
        "a, b, x"
    } else {
        "a, b, 0"
    };
    let p_arguments = if c_has_three_arguments {
        "a, b, 0"
    } else {
        "a, b"
    };
    format!(
        "{HEADER}function n using v(a: Integer, b: Integer, x: Integer): Integer pure {{ 0 }}\nfunction c using v({c_parameters}): Integer pure {{ n({c_arguments}) }}\nfunction p using v(a: Integer, b: Integer): Integer pure {{ c({p_arguments}) }}\n"
    )
}

fn key(source: &str, name: &str) -> fsl_replay::NodeKey {
    let selection =
        fsl_replay::QualifiedName::unqualified(name, fixture_bounds(), fixture_storage())
            .expect("function name is a non-empty identifier");
    let bounds = route_bounds(test_limits(), &filament_exact::Cancel::new());
    let exec = route_exec(&bounds);
    call_site(
        &fsl_cst::ParserContext::new(),
        identity(),
        fsl_replay::CallSiteUnit::new("fixture".to_owned(), PATH, source.as_bytes()),
        fsl_replay::CallSiteInputs {
            packages: &fsl_semantics::model::intake::ModelPackageInput::new(),
            dependencies: &DependencyInput::default(),
            clocks: &fsl_replay::RequestClocks::default(),
        },
        &selection,
        &exec,
    )
    .expect("function selection locates in source")
    .site
    .function
}

fn fixture(c_has_three_arguments: bool) -> Fixture {
    let source = source(c_has_three_arguments);
    let dependencies = DependencyInput::default();
    let p_key = key(&source, "p");
    let c_key = key(&source, "c");
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let exec = fixture.exec();
    let acquired = acquire_checked_closure(
        CompileUnit {
            source: identity(),
            package_name: "fixture".to_owned(),
            path: PATH,
            bytes: source.as_bytes(),
        },
        &Default::default(),
        &dependencies,
        StageLimits::default(),
        ReplayLimits::default(),
        &exec,
    )
    .expect("checked closure is acquired");
    let handle = acquired.handle().clone();
    let p = handle
        .lookup_callable(
            handle.package_name(),
            &p_key,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("p is an admitted callable");
    let c = handle
        .lookup_callable(
            handle.package_name(),
            &c_key,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("c is an admitted callable");
    Fixture { handle, p, c }
}

fn integer(value: u64) -> Value {
    Value::Integer(Integer::from(value))
}

fn run(fixture: &Fixture, host_root: bool, c_has_three_arguments: bool, limit: u64) -> Evaluation {
    let mut registry = fixture.handle.registry();
    if host_root {
        let arguments = if c_has_three_arguments {
            vec![integer(1), integer(2), integer(3)]
        } else {
            vec![integer(1), integer(2)]
        };
        assert_eq!(
            registry.register(
                &fixture.p,
                fixture.p.signature(),
                RequestFactory {
                    callee: fixture.c.key().clone(),
                    arguments,
                },
            ),
            Ok(Admission::Accepted)
        );
    }
    let environment = ApplicationEnvironment::new(ObjectClosure::default());
    let bounds = route_bounds(test_limits(), &filament_exact::Cancel::new());
    let mut ctx = route_ctx(&bounds, filament_eval::StorageLimits::default());
    let evaluation = registry
        .begin_call(
            &fixture.p,
            vec![integer(1), integer(2)],
            SessionLimits {
                live_occurrences: limit,
                held: 0,
                held_frames: 0,
            },
            &environment,
            ctx.exec_mut(),
        )
        .expect("root application is admitted")
        .run()
        .expect("application yields its evaluation");
    evaluation
}

/// The evaluation stopped at the live-occurrence limit `expected_limit`: `live`
/// occurrences were held and the refused frame needed `frame` more.
fn assert_incomplete(evaluation: &Evaluation, expected_limit: u64, live: u64, frame: u64) {
    let FamilyOutcome::Evaluated(Outcome::Stopped(Stop::ValueLimit {
        limit,
        bound,
        needed,
    })) = &evaluation.outcome
    else {
        panic!(
            "expected live-occurrence stop, got {:?}",
            evaluation.outcome
        );
    };
    assert_eq!(*limit, LimitKind::LiveOccurrences);
    assert_eq!(*bound, expected_limit);
    assert_eq!(*needed, Needed::Exact(live + frame));
}

fn completed_integer(evaluation: &Evaluation) -> &Integer {
    let FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value))) = &evaluation.outcome
    else {
        panic!(
            "expected completed integer evaluation, got {:?}",
            evaluation.outcome
        );
    };
    value
}

/// TC-3124: the root frame is counted once for either an interpreted or host root.
#[trace("TC-3124", "NFR-130-AC-5")]
#[test]
fn live_occurrences_aggregate_across_host_and_interpreted_roots() {
    let three = fixture(true);
    let interpreted_stop = run(&three, false, true, 10);
    let host_stop = run(&three, true, true, 10);
    assert_incomplete(&interpreted_stop, 10, 7, 4);
    assert_incomplete(&host_stop, 10, 7, 4);
    assert_eq!(interpreted_stop.location, host_stop.location);
    assert!(interpreted_stop.location.is_some());
    assert_eq!(interpreted_stop.peak_live_occurrences, 7);
    assert_eq!(host_stop.peak_live_occurrences, 7);

    let two = fixture(false);
    let interpreted_complete = run(&two, false, false, 10);
    let host_complete = run(&two, true, false, 10);
    assert_eq!(
        completed_integer(&interpreted_complete),
        completed_integer(&host_complete)
    );
    assert_eq!(interpreted_complete.peak_live_occurrences, 10);
    assert_eq!(host_complete.peak_live_occurrences, 10);
}

/// A refused root has not opened a frame and must not contribute live
/// occurrences to the peak.
#[trace("NFR-130-AC-5")]
#[test]
fn unopened_host_root_is_not_counted_in_live_occurrences() {
    let fixture = fixture(true);
    let evaluation = run(&fixture, true, true, 2);

    assert_incomplete(&evaluation, 2, 0, 3);
    assert_eq!(evaluation.peak_live_occurrences, 0);
}

/// TC-3125: the acquired application facade forwards the caller's session limit.
#[trace("TC-3125", "FR-485-AC-19")]
#[test]
fn registry_live_occurrence_limit_is_the_callers() {
    let three = fixture(true);
    let interpreted_stop = run(&three, false, true, 10);
    let host_stop = run(&three, true, true, 10);
    assert_incomplete(&interpreted_stop, 10, 7, 4);
    assert_incomplete(&host_stop, 10, 7, 4);
    assert_eq!(interpreted_stop.location, host_stop.location);
    assert!(interpreted_stop.location.is_some());
    assert_eq!(interpreted_stop.peak_live_occurrences, 7);
    assert_eq!(host_stop.peak_live_occurrences, 7);

    let two = fixture(false);
    let interpreted_complete = run(&two, false, false, 10);
    let host_complete = run(&two, true, false, 10);
    assert_eq!(
        completed_integer(&interpreted_complete),
        completed_integer(&host_complete)
    );
    assert_eq!(interpreted_complete.peak_live_occurrences, 10);
    assert_eq!(host_complete.peak_live_occurrences, 10);

    let limited = run(&three, true, true, 6);
    assert_incomplete(&limited, 6, 3, 4);
}
