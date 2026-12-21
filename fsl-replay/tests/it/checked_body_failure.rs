// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-485-AC-15: owner-authored FSV failures cross the public application boundary.

use filament_eval::{
    settle, settle_environment, Admission, Body, BodyFactory, BodyFailure, CallFailure, Evaluation,
    FamilyOutcome, Resume, Transition,
};
use filament_exact::{
    Bounds, Cancel, CancelCause, Integer, Needed, Outcome, PhysicalStop, Stop, UnionMember, Value,
    ValueType,
};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::declaration::{
    CompositeDeclaration, CompositeShape, EnvironmentFailure, TypeEnvironment,
    TypeEnvironmentLimits, UnionMemberDeclaration,
};
use filament_semantic_value::object_closure::ObjectClosure;
use fsl_replay::spine::{self, ParseRequest, SpineLimits};
use fsl_replay::{
    acquire_checked_closure, ApplicationEnvironment, CallableSelection, CheckedClosureCompilation,
    CheckedClosureHandle, DependencyInput, NodeKey, NominalDeclaration, NominalDeclarationForm,
    NominalDeclarationMember, ReplayLimits, SourceIdentity, StageLimits,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_identifier, fixture_storage};
use fsl_replay_spine::route::{route_ctx, test_bounds};
use ix_trace_rs::trace;
use std::sync::{Arc, Mutex};

const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.value.complete/v1\";\n\
     union Payload { One(Integer) }\n\
     union Other { Other(Integer) }\n\
     function f using v(x: Payload): Integer pure { 1 }\n\
     function g using v(x: Other): Integer pure { 2 }\n";

#[derive(Default)]
struct Capture {
    failure: Option<EnvironmentFailure>,
}

type CaptureRef = Arc<Mutex<Capture>>;

enum Action {
    MembershipFalse {
        types: Box<TypeEnvironment>,
        expected: ValueType,
        value: Box<Value>,
    },
    SealRefused {
        types: Box<TypeEnvironment>,
        handle: NodeKey,
        final_key: NodeKey,
        bindings: Vec<UnionMember>,
        capture: CaptureRef,
    },
    /// An allocator denial or an unrepresentable size, settled by `settle`.
    Physical {
        stop: Stop,
    },
    /// The environment admission stops on a cancelled handle.
    Cancelled {
        declarations: Vec<CompositeDeclaration>,
        cancel: Cancel,
    },
    Fault,
}

struct ActionFactory(Arc<Action>);

impl BodyFactory for ActionFactory {
    fn begin(&self) -> Box<dyn Body> {
        Box::new(ActionBody(Arc::clone(&self.0)))
    }
}

struct ActionBody(Arc<Action>);

impl Body for ActionBody {
    fn resume(
        &mut self,
        input: Resume,
        _context: &mut filament_eval::LiveContext,
        exec: &mut filament_eval::Exec<'_>,
    ) -> Result<Transition, BodyFailure> {
        assert!(matches!(input, Resume::Start(_)));
        match &*self.0 {
            Action::MembershipFalse {
                types,
                expected,
                value,
            } => {
                match types.admits(expected, value, exec.bounds(), exec.builder()) {
                    Ok(false) => Ok(Transition::Done(Evaluation {
                        outcome: FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(
                            Integer::from(7_u64),
                        ))),
                        location: None,
                        losses: vec![],
                        stop: None,
                        peak_live_occurrences: 0,
                    })),
                    Ok(true) => panic!("the mismatched value was admitted"),
                    Err(error) => Err(settle_environment(error)
                        .expect_err("an environment failure is not a stop")),
                }
            }
            Action::SealRefused {
                types,
                handle,
                final_key,
                bindings,
                capture,
            } => match types
                .checked_copy(exec.bounds(), exec.builder())
                .expect("the environment copies")
                .seal_union_verified(
                    handle.clone(),
                    final_key.clone(),
                    bindings.clone(),
                    exec.bounds(),
                    exec.builder(),
                ) {
                Err(error) => {
                    if let filament_semantic_value::declaration::EnvironmentError::Failure(
                        failure,
                    ) = &error
                    {
                        capture.lock().expect("capture mutex").failure = Some(failure.clone());
                    }
                    Err(settle_environment(error).expect_err("a refusal is not a stop"))
                }
                Ok(()) => panic!("mismatched checked union bindings unexpectedly sealed"),
            },
            Action::Physical { stop } => Err(settle(stop.clone())
                .expect_err("a physical stop is a body failure, not an outcome")),
            Action::Cancelled {
                declarations,
                cancel,
            } => {
                let declarations = declarations
                    .iter()
                    .map(|declaration| {
                        declaration
                            .checked_copy(exec.bounds(), exec.builder())
                            .expect("the declaration copies")
                    })
                    .collect::<Vec<_>>();
                cancel.cancel(CancelCause::Requested);
                let bounds = Bounds::new(*exec.bounds().limits(), cancel.clone());
                let storage = exec.builder().clone();
                match TypeEnvironment::bounded(
                    declarations,
                    [],
                    TypeEnvironmentLimits::default(),
                    &bounds,
                    &storage,
                ) {
                    Err(error) => {
                        let stop = settle_environment(error)
                            .expect("a cancellation is a stop, not a body failure");
                        Ok(Transition::Done(Evaluation {
                            outcome: FamilyOutcome::Evaluated(Outcome::Stopped(stop)),
                            location: None,
                            losses: vec![],
                            stop: None,
                            peak_live_occurrences: 0,
                        }))
                    }
                    Ok(_) => panic!("a cancelled handle did not stop type-environment admission"),
                }
            }
            Action::Fault => Err(BodyFailure::Fault(InternalFault::new(
                "generated-body",
                "broken-invariant",
            ))),
        }
    }
}

struct Fixture {
    _acquired: CheckedClosureCompilation,
    handle: CheckedClosureHandle,
    selection: CallableSelection,
    payload: CompositeDeclaration,
    payload_environment: TypeEnvironment,
    refusal_environment: TypeEnvironment,
    other_bindings: Vec<UnionMember>,
    argument: Value,
}

fn fixture() -> Fixture {
    let source = SourceIdentity::new("a", "body-failure");
    let limits = SpineLimits::default();
    let cancel = Cancel::new();
    let parsed = spine::parse(
        &ParseRequest {
            source: &source,
            path: "body-failure.native",
            bytes: UNIT.as_bytes(),
        },
        limits.source,
        &cancel,
    )
    .expect("fixture parses")
    .into_value();
    let models = spine::select(
        &parsed,
        &Default::default(),
        limits.model,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("fixture selects")
    .into_value();
    let checked = spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            &DependencyInput::default(),
            limits,
            fixture_bounds(),
            fixture_storage(),
        ),
    )
    .expect("fixture checks")
    .into_value();
    let graph = checked.package().checker_record();
    let function_node = |name: &str| {
        graph
            .function_identity(name)
            .expect("checked function identity")
            .clone()
    };
    let composite_node = |name: &str| {
        let node = graph
            .semantic_graph()
            .nodes()
            .find(|node| {
                node.declaration()
                    .and_then(|name| name.last())
                    .is_some_and(|segment| segment.as_str() == name)
            })
            .expect("checked composite declaration");
        node.key().clone()
    };
    let f_node = function_node("f");
    let g_node = function_node("g");
    let payload_node = composite_node("Payload");
    let other_node = composite_node("Other");
    drop(checked);

    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let acquired = acquire_checked_closure(
        fsl_replay::CompileUnit {
            source,
            package_name: "fixture".to_owned(),
            path: "body-failure.native",
            bytes: UNIT.as_bytes(),
        },
        &Default::default(),
        &DependencyInput::default(),
        StageLimits::default(),
        ReplayLimits::default(),
        &fixture.exec(),
    )
    .expect("closure acquired");
    let handle = acquired.handle().clone();
    let selection = handle
        .lookup_callable(
            handle.package_name(),
            &f_node,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("f selected");
    let other_selection = handle
        .lookup_callable(
            handle.package_name(),
            &g_node,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("g selected");
    let payload_view = handle
        .nominal_declaration(
            &selection,
            &payload_node,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("Payload declaration is reachable from f");
    let other_view = handle
        .nominal_declaration(
            &other_selection,
            &other_node,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("Other declaration is reachable from g");
    let payload = composite(&payload_view);
    let payload_environment = environment(&payload_view, composite(&payload_view));
    let refusal_environment = admit(vec![composite(&payload_view)])
        .expect("owner-authored Payload declaration admits before binding");
    let union_variant = |view: &NominalDeclaration| {
        let [NominalDeclarationMember::UnionMember { variant, .. }] = view.members() else {
            panic!("expected the checked union declaration to have one member")
        };
        variant.clone()
    };
    let argument = payload_environment
        .union(
            payload.key(),
            union_variant(&payload_view),
            vec![Value::Integer(Integer::from(1_u64))],
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("Payload value admits");
    Fixture {
        _acquired: acquired,
        handle,
        selection,
        payload,
        payload_environment,
        refusal_environment,
        other_bindings: verified_union_members(&other_view),
        argument,
    }
}

fn composite(view: &NominalDeclaration) -> CompositeDeclaration {
    assert_eq!(view.form(), NominalDeclarationForm::Union);
    let members = view
        .members()
        .iter()
        .map(|member| match member {
            NominalDeclarationMember::UnionMember {
                member, payload, ..
            } => UnionMemberDeclaration::resolved(
                fixture_identifier(member.identifier()),
                payload
                    .iter()
                    .map(|value_type| {
                        value_type
                            .checked_copy(fixture_bounds(), fixture_storage())
                            .expect("a payload type copies")
                    })
                    .collect(),
            ),
            other => panic!("unexpected member in union declaration: {other:?}"),
        })
        .collect();
    let name = view
        .qualified_name()
        .iter()
        .map(|part| part.as_str())
        .collect::<Vec<_>>()
        .join("::");
    CompositeDeclaration::new(view.key().clone(), name, CompositeShape::Union(members))
}

fn verified_union_members(view: &NominalDeclaration) -> Vec<UnionMember> {
    view.members()
        .iter()
        .map(|member| match member {
            NominalDeclarationMember::UnionMember { member, .. } => member.clone(),
            other => panic!("unexpected member in union declaration: {other:?}"),
        })
        .collect()
}

fn admit(declarations: Vec<CompositeDeclaration>) -> Result<TypeEnvironment, EnvironmentFailure> {
    TypeEnvironment::bounded(
        declarations,
        [],
        TypeEnvironmentLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .map_err(|error| match error {
        filament_semantic_value::declaration::EnvironmentError::Failure(failure) => failure,
        stopped => panic!("the fixture admission stopped: {stopped:?}"),
    })
}

fn environment(view: &NominalDeclaration, declaration: CompositeDeclaration) -> TypeEnvironment {
    let mut environment =
        admit(vec![declaration]).expect("owner-authored union declaration admits");
    environment
        .seal_union_verified(
            view.key().clone(),
            view.node().clone(),
            verified_union_members(view),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("checked union member bindings seal the declaration");
    environment
}

fn copy_environment(environment: &TypeEnvironment) -> TypeEnvironment {
    environment
        .checked_copy(fixture_bounds(), fixture_storage())
        .expect("the environment copies")
}

fn copy_declaration(declaration: &CompositeDeclaration) -> CompositeDeclaration {
    declaration
        .checked_copy(fixture_bounds(), fixture_storage())
        .expect("the declaration copies")
}

fn run(fixture: &Fixture, action: Action) -> Result<Evaluation, CallFailure> {
    let mut registry = fixture.handle.registry();
    let admission = registry
        .register(
            &fixture.selection,
            fixture.selection.signature(),
            ActionFactory(Arc::new(action)),
        )
        .expect("selection belongs to registry acquisition");
    assert!(matches!(admission, Admission::Accepted));
    let environment = ApplicationEnvironment::new(ObjectClosure::default());
    let bounds = test_bounds();
    let mut ctx = route_ctx(&bounds, filament_eval::StorageLimits::default());
    registry
        .begin_call_default(
            &fixture.selection,
            vec![fixture
                .argument
                .checked_copy(fixture_bounds(), fixture_storage())
                .expect("the argument copies")],
            &environment,
            ctx.exec_mut(),
        )
        .expect("valid root argument begins")
        .run()
}

fn expected_failure(capture: &CaptureRef) -> EnvironmentFailure {
    capture
        .lock()
        .expect("capture mutex")
        .failure
        .clone()
        .expect("the public FSV operation returned a failure")
}

fn assert_fsv_failure(result: Result<Evaluation, CallFailure>, expected: EnvironmentFailure) {
    let Err(CallFailure::Body(body_failure)) = result else {
        panic!("body-side FSV failure did not remain typed: {result:?}");
    };
    let BodyFailure::FsvEnvironment { failure } = body_failure.as_ref() else {
        panic!("body-side FSV failure did not retain its environment variant");
    };
    assert_eq!(failure, &expected);
}

fn assert_body_failure(result: Result<Evaluation, CallFailure>, expected: BodyFailure) {
    let Err(CallFailure::Body(body_failure)) = result else {
        panic!("body-side failure did not remain typed: {result:?}");
    };
    assert_eq!(body_failure.as_ref(), &expected);
}

/// Exercise the real FSV operations from a public FSL body and preserve their typed results.
#[trace("FR-485-AC-15", "FR-401-AC-12", "FR-401-AC-13")]
#[test]
fn fsv_body_failures_cross_checked_application_without_losing_shape() {
    let fixture = fixture();
    let payload_type = ValueType::Composite(fixture.payload.key());

    let result = run(
        &fixture,
        Action::MembershipFalse {
            types: Box::new(copy_environment(&fixture.payload_environment)),
            expected: payload_type,
            value: Box::new(Value::Integer(Integer::from(99_u64))),
        },
    );
    let evaluation = result.expect("Ok(false) is not an error");
    assert!(matches!(
        evaluation.outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value))) if value == Integer::from(7_u64)
    ));

    // A cancelled handle is a stop, never a body failure or a verdict.
    let result = run(
        &fixture,
        Action::Cancelled {
            declarations: vec![copy_declaration(&fixture.payload)],
            cancel: Cancel::new(),
        },
    );
    let evaluation = result.expect("a cancellation ends the application as a stop");
    assert!(matches!(
        evaluation.outcome,
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Cancelled {
            cause: CancelCause::Requested
        }))
    ));

    // The allocator denial and the unrepresentable size are body failures.
    let result = run(
        &fixture,
        Action::Physical {
            stop: Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: 64,
            }),
        },
    );
    assert_body_failure(
        result,
        BodyFailure::Allocation {
            requested_bytes: 64,
        },
    );
    let result = run(
        &fixture,
        Action::Physical {
            stop: Stop::Physical(PhysicalStop::Capacity {
                requested: Needed::Unrepresentable,
            }),
        },
    );
    assert_body_failure(
        result,
        BodyFailure::Capacity {
            requested: Needed::Unrepresentable,
        },
    );

    let refused_capture = Arc::new(Mutex::new(Capture::default()));
    let result = run(
        &fixture,
        Action::SealRefused {
            types: Box::new(copy_environment(&fixture.refusal_environment)),
            handle: fixture.payload.key(),
            final_key: fixture
                .payload_environment
                .union_key(fixture.payload.key())
                .unwrap(),
            bindings: fixture.other_bindings.clone(),
            capture: Arc::clone(&refused_capture),
        },
    );
    let refused = expected_failure(&refused_capture);
    assert!(matches!(refused, EnvironmentFailure::Refused(_)));
    assert_fsv_failure(result, refused);

    let result = run(&fixture, Action::Fault);
    let Err(CallFailure::Body(body_failure)) = result else {
        panic!("body fault did not remain a typed call failure: {result:?}");
    };
    let BodyFailure::Fault(fault) = body_failure.as_ref() else {
        panic!("the generated body invariant did not remain a fault");
    };
    assert_eq!(fault.stage(), "generated-body");
    assert_eq!(fault.invariant(), "broken-invariant");
}
