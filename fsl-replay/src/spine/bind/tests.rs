// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1053: FR-367's binding of a call's named values to a scalar
//! application occurrence.

use filament_contract_model::{
    read_checked_package, CheckedOccurrence, CheckedPackageDispatchResult, CheckedPackageReadLimits,
};
use filament_exact::{Cancel, Integer, Outcome, Value};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;
use filament_contract_model::{CheckedPackageV2, CheckedScalarOperand, CheckedScalarOperandChild, CheckedScalarOperandError, CheckedScalarOperandRange};
use filament_exact::{NodeKey, ValueType};
use filament_semantic_value::{location::ExpressionOwner as BodyOrigin, provenance::OccurrenceKey};
use fsl_foundation::Code;
use fsl_package_base::wire_id::WireGraph;
use crate::spine::{AdmittedModels, Call, CheckedUnit, EmittedUnit, RunRefusal};
use fsl_replay_spine::{execute::scalar_site::walk::applies, scalar::operator::ScalarOperator, spine::call::select};

use super::*;
use fsl_replay_spine::spine::call_site::value_identity::callable_parameter_keys;

use crate::spine::call_fixtures::{lookup_driver_context, lookup_driver_fixture};
use crate::test_support::{fixture_bounds, fixture_key, fixture_object_reference, fixture_origin, fixture_storage};
use crate::spine::{
    bind_scalar_operands, check, package as emit, parse, run, select as select_models, CallArgument,
    CallOutcome, DependencyInput, ParseRequest, SpineLimits,
};

const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
                      profile v = \"filament.model.complete/v1\";\n";

/// One compiled and emitted unit, as `run` holds it after its package stage.
struct Unit {
    source: String,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    dependencies: DependencyInput,
    models: AdmittedModels,
    checked: CheckedUnit,
    emitted: EmittedUnit,
}

fn identity() -> fsl_foundation::SourceIdentity {
    fsl_foundation::SourceIdentity::new("agent-ix", "bind-fixture")
}

fn compile_source(
    source: String,
    packages: fsl_semantics::model::intake::ModelPackageInput,
) -> Unit {
    compile_with(source, packages, DependencyInput::default())
}

fn compile_with(
    source: String,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    dependencies: DependencyInput,
) -> Unit {
    let cancel = Cancel::new();
    let bounds = fsl_replay_spine::route::route_bounds(fsl_replay_spine::route::test_limits(), &cancel);
    let storage = fsl_replay_base::test_support::fixture_storage();
    let identity = identity();
    let limits = SpineLimits::default();
    let parsed = parse(
        &ParseRequest {
            source: &identity,
            path: "bind.native",
            bytes: source.as_bytes(),
        },
        limits.source,
        &cancel,
    )
    .expect("the unit parses")
    .into_value();
    let models = select_models(&parsed, &packages, limits.model, &bounds, storage)
        .expect("the models select")
        .into_value();
    let checked = check(
        &parsed,
        crate::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            &dependencies,
            limits,
            &bounds,
            storage,
        ),
    )
    .expect("the unit checks")
    .into_value();
    let emitted = emit(&checked, Default::default(), &cancel)
        .expect("the unit emits")
        .into_value();
    Unit {
        source,
        packages,
        dependencies,
        models,
        checked,
        emitted,
    }
}

fn compile(functions: &str) -> Unit {
    compile_source(
        format!("{HEADER}{functions}\n"),
        fsl_semantics::model::intake::ModelPackageInput::new(),
    )
}

/// The caller's one admission of `unit`'s emitted bytes.
fn admit(unit: &Unit) -> Box<CheckedPackageV2> {
    let evidence = crate::spine::admission_evidence(
        &unit.models,
        &unit.checked,
        &unit.emitted,
        SpineLimits::default().imports,
        fsl_package_base::EmitLimits::fixture(),
        &filament_exact::Cancel::new(),
    )
    .expect("the admission evidence assembles");
    match read_checked_package(
        unit.emitted.package().bytes(),
        CheckedPackageReadLimits::bounded(),
        &evidence,
    ) {
        CheckedPackageDispatchResult::AdmittedV2(admitted) => admitted,
        other => panic!("the emitted package admits: {other:?}"),
    }
}

/// `admitted`'s graph.
fn wire_graph(admitted: &CheckedPackageV2) -> WireGraph {
    WireGraph::new(
        admitted
            .resolved_graph()
            .nodes
            .iter()
            .map(|node| &node.node_id),
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap()
}

/// The binder's package inputs over `admitted`.
fn inputs<'a>(unit: &'a Unit, admitted: &'a CheckedPackageV2, graph: &'a WireGraph) -> Package<'a> {
    Package {
        admitted,
        graph,
        models: &unit.models,
        checked: unit.checked.package(),
    }
}

fn arg(parameter: &str, value: i64) -> CallArgument {
    CallArgument {
        parameter: parameter.to_owned(),
        value: Value::Integer(Integer::from(value)),
    }
}

fn call(function: &str, arguments: Vec<CallArgument>) -> Call {
    Call {
        clocks: Default::default(),
        wire_arguments: Vec::new(),
        canonical_values: false,
        snapshot: None,
        function: function.to_owned(),
        arguments,
        accounting: crate::limits::default_value_limits(),
        storage: filament_eval::StorageLimits::default(),
        supplied: Default::default(),
        backend: filament_eval::ExecutionBackendChoice::Interpreter,
        live_occurrences: crate::spine::DEFAULT_LIVE_OCCURRENCES,
    }
}

fn bind_with(
    unit: &Unit,
    call: &Call,
    occurrence: &ScalarOccurrence,
    objects: &ObjectEnvironment,
) -> Result<BindOutcome, Box<RunRefusal>> {
    let bounds = fsl_replay_spine::route::test_bounds();
    bind_scalar_operands(
        &admit(unit),
        &unit.models,
        &unit.checked,
        call,
        occurrence,
        objects,
        &fsl_replay_spine::route::route_exec(&bounds),
    )
}

fn bind_call(
    unit: &Unit,
    call: &Call,
    occurrence: &ScalarOccurrence,
) -> Result<BindOutcome, Box<RunRefusal>> {
    bind_with(unit, call, occurrence, &ObjectEnvironment::default())
}

/// The call bound, or a test failure naming what else came back.
fn bound(unit: &Unit, call: &Call, occurrence: &ScalarOccurrence) -> BoundScalarOperands {
    match bind_call(unit, call, occurrence) {
        Ok(BindOutcome::Bound(bound)) => bound,
        other => panic!("expected a binding, got {other:?}"),
    }
}

fn refused(unit: &Unit, call: &Call, occurrence: &ScalarOccurrence) -> BindRefusal {
    match bind_call(unit, call, occurrence) {
        Ok(BindOutcome::Refused(refusal)) => refusal,
        other => panic!("expected a refusal, got {other:?}"),
    }
}

fn wire(key: filament_exact::NodeKey) -> NodeKey {
    key.clone()
}

/// Every occurrence in `function`'s body of a node `keep` accepts.
fn occurrences_in(
    unit: &Unit,
    function: &str,
    keep: impl Fn(&fsl_semantics::check::SemanticNode) -> bool,
) -> Vec<ScalarOccurrence> {
    let graph = unit.checked.package().checker_record();
    graph
        .occurrences(fixture_bounds(), fixture_storage())
        .expect("fixture occurrences are admitted")
        // A scalar application is an `expression` occurrence; a Boolean
        // clause body also holds `claim` and `declaration` occurrences of
        // its node (FSpec FR-290).
        .filter(|(_, origin, _)| origin.role().as_str() == "expression")
        .filter(|(_, _, location)| {
            matches!(&location.origin, BodyOrigin::Body { function: f, .. } if f == function)
        })
        .filter(|(key, _, _)| {
            graph
                .semantic_graph()
                .node(key.clone())
                .is_some_and(&keep)
        })
        .map(|(key, origin, _)| ScalarOccurrence {
            function: function.to_owned(),
            application: wire(key.clone()),
            occurrence: OccurrenceKey::new(wire(key), origin),
        })
        .collect()
}

/// The one occurrence of `operator` in `function`'s body.
fn the_application(unit: &Unit, function: &str, operator: ScalarOperator) -> ScalarOccurrence {
    let mut found = occurrences_in(unit, function, |node| applies(node, operator));
    assert_eq!(found.len(), 1, "one {operator:?} in {function}");
    found.remove(0)
}

fn parameter_node(unit: &Unit, function: &str, name: &str) -> NodeKey {
    let package = unit.checked.package();
    let callable = package
        .checked()
        .functions()
        .callable(function)
        .expect("declared");
    let keys = callable_parameter_keys(package, &callable).expect("parameter nodes");
    let position = callable
        .parameters()
        .iter()
        .position(|(parameter, _)| parameter == name)
        .expect("declared parameter");
    wire(keys[position].clone())
}

fn bound_range(lower: i128, upper: i128) -> CheckedScalarOperandRange {
    CheckedScalarOperandRange { lower, upper }
}

/// The source of the argument at `index` for parameter `parameter`: a
/// parameter's level is its declared position.
fn argument_source(index: usize, parameter: &str, node: NodeKey) -> OperandSource {
    OperandSource::Argument {
        argument: index,
        parameter: parameter.to_owned(),
        node,
        level: if parameter == "b" { "1" } else { "0" }.to_owned(),
    }
}

const SUB: &str = "function sub using v(a: Int[0, 9], b: Int[0, 9]): Int[-9, 9] pure { a - b }";

/// What `run` returns for `call` over `unit`'s source, as the refusal.
fn run_refusal(unit: &Unit, call: &Call, objects: &ObjectEnvironment) -> Box<RunRefusal> {
    run(crate::RunRequest::new(
        crate::CompileUnit {
            source: identity(),
            package_name: "fixture".to_owned(),
            path: "bind.native",
            bytes: unit.source.as_bytes(),
        },
        &unit.packages,
        &unit.dependencies,
        SpineLimits::default(),
        call,
        objects,
        &Cancel::new(),
    ))
    .expect_err("run refuses the call")
}

/// FR-367-AC-1: the operand order is the application's, never the call's
/// argument order.
#[trace("TC-1053", "FR-367-AC-1")]
#[test]
fn tc_1053_step_1_operands_bind_in_application_order() {
    let unit = compile(SUB);
    let occurrence = the_application(&unit, "sub", ScalarOperator::Subtract);
    let (a, b) = (
        parameter_node(&unit, "sub", "a"),
        parameter_node(&unit, "sub", "b"),
    );

    let reversed = bound(
        &unit,
        &call("sub", vec![arg("b", 2), arg("a", 7)]),
        &occurrence,
    );
    assert_eq!(reversed.values(), [7, 2]);
    assert_eq!(
        reversed.operands(),
        [
            BoundOperand {
                ordinal: 0,
                value: 7,
                range: bound_range(0, 9),
                source: argument_source(1, "a", a.clone()),
            },
            BoundOperand {
                ordinal: 1,
                value: 2,
                range: bound_range(0, 9),
                source: argument_source(0, "b", b.clone()),
            },
        ]
    );
    assert_eq!(reversed.occurrence(), &occurrence);

    let listed = bound(
        &unit,
        &call("sub", vec![arg("a", 7), arg("b", 2)]),
        &occurrence,
    );
    assert_eq!(listed.values(), [7, 2]);
    assert_eq!(
        listed
            .operands()
            .iter()
            .map(|o| o.source.clone())
            .collect::<Vec<_>>(),
        [argument_source(0, "a", a), argument_source(1, "b", b)]
    );

    let swapped =
        compile("function sub using v(a: Int[0, 9], b: Int[0, 9]): Int[-9, 9] pure { b - a }");
    let occurrence = the_application(&swapped, "sub", ScalarOperator::Subtract);
    let swapped = bound(
        &swapped,
        &call("sub", vec![arg("b", 2), arg("a", 7)]),
        &occurrence,
    );
    assert_eq!(swapped.values(), [2, 7]);
}

/// FR-367-AC-2: literals, repeated parameters and unary operators.
#[trace("TC-1053", "FR-367-AC-2")]
#[test]
fn tc_1053_step_2_literals_repeats_and_unary_operands() {
    let unit = compile(
        "function plus using v(a: Int[0, 9]): Int[1, 10] pure { a + 1 }\n\
         function lead using v(a: Int[0, 9]): Int[1, 10] pure { 1 + a }\n\
         function twice using v(a: Int[0, 9]): Int[-9, 9] pure { a - a }\n\
         function neg using v(a: Int[0, 9]): Int[-9, 0] pure { -a }",
    );
    let four = || vec![arg("a", 4)];

    let occurrence = the_application(&unit, "plus", ScalarOperator::Add);
    let plus = bound(&unit, &call("plus", four()), &occurrence);
    assert_eq!(plus.values(), [4, 1]);
    assert!(matches!(
        plus.operands()[0].source,
        OperandSource::Argument { argument: 0, .. }
    ));
    let literal = &plus.operands()[1];
    assert_eq!(literal.range, bound_range(1, 1));
    assert_eq!(literal.source, OperandSource::InlineLiteral);

    let occurrence = the_application(&unit, "lead", ScalarOperator::Add);
    assert_eq!(
        bound(&unit, &call("lead", four()), &occurrence).values(),
        [1, 4]
    );

    let occurrence = the_application(&unit, "twice", ScalarOperator::Subtract);
    let twice = bound(&unit, &call("twice", four()), &occurrence);
    let a = parameter_node(&unit, "twice", "a");
    assert_eq!(twice.values(), [4, 4]);
    assert_eq!(
        twice
            .operands()
            .iter()
            .map(|o| (o.ordinal, o.source.clone()))
            .collect::<Vec<_>>(),
        [
            (0, argument_source(0, "a", a.clone())),
            (1, argument_source(0, "a", a))
        ]
    );

    let occurrence = the_application(&unit, "neg", ScalarOperator::Negate);
    let neg = bound(&unit, &call("neg", four()), &occurrence);
    assert_eq!(neg.values(), [4]);
    assert_eq!(neg.operands().len(), 1);
}

/// FR-367-AC-2: a Contract IR inline literal term binds with no node. Source
/// compilation never yields one, so the operand list is Contract IR's shape
/// built by hand and resolved against a compiled unit.
#[trace("TC-1053", "FR-367-AC-2")]
#[test]
fn tc_1053_step_2_inline_literal_term_binds_without_a_node() {
    let unit = compile("function plus using v(a: Int[0, 9]): Int[1, 10] pure { a + 1 }");
    let admitted = admit(&unit);
    let graph = wire_graph(&admitted);
    let package = inputs(&unit, &admitted, &graph);
    let occurrence = the_application(&unit, "plus", ScalarOperator::Add);
    let exec = fsl_replay_spine::route::route_exec(fixture_bounds());
    let selected = select(unit.checked.package(), "plus", &exec).unwrap();
    let arguments = [Value::Integer(Integer::from(4_i64))];
    let call = call("plus", vec![arg("a", 4)]);
    let resolver = Resolver::new(&package, &call, selected.parameters, &arguments, &exec).unwrap();
    let operands = [CheckedScalarOperand {
        ordinal: 0,
        child: CheckedScalarOperandChild::InlineLiteral {
            application: graph.wire_id(&occurrence.application).unwrap(),
            occurrence: CheckedOccurrence {
                role: filament_contract_model::CheckedOccurrenceRole::Expression,
                ordinal: 0,
            },
            ordinal: 0,
        },
        range: bound_range(7, 7),
    }];
    let Ok(bound) = resolver.bind(&operands) else {
        panic!("an inline literal term binds");
    };
    assert_eq!(
        bound,
        [BoundOperand {
            ordinal: 0,
            value: 7,
            range: bound_range(7, 7),
            source: OperandSource::InlineLiteral,
        }]
    );
}

/// FR-367-AC-3: binding refusals are `run`'s own, and carry no operand.
#[trace("TC-1053", "FR-367-AC-3")]
#[test]
fn tc_1053_step_3_binding_refusals_equal_runs() {
    let unit = compile(SUB);
    let occurrence = the_application(&unit, "sub", ScalarOperator::Subtract);
    let objects = ObjectEnvironment::default();

    let missing = call("sub", vec![arg("a", 7)]);
    let refusal = bind_call(&unit, &missing, &occurrence).unwrap_err();
    assert!(matches!(&*refusal, RunRefusal::UnboundParameter { parameter } if parameter == "b"));
    assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
    assert_eq!(
        format!("{refusal:?}"),
        format!("{:?}", run_refusal(&unit, &missing, &objects))
    );

    let extra = call("sub", vec![arg("a", 7), arg("b", 2), arg("c", 1)]);
    let refusal = bind_call(&unit, &extra, &occurrence).unwrap_err();
    assert!(matches!(&*refusal, RunRefusal::UnknownParameter { parameter } if parameter == "c"));
    assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
    assert_eq!(
        format!("{refusal:?}"),
        format!("{:?}", run_refusal(&unit, &extra, &objects))
    );

    let twice = call("sub", vec![arg("a", 7), arg("a", 6), arg("b", 2)]);
    let refusal = bind_call(&unit, &twice, &occurrence).unwrap_err();
    assert!(matches!(&*refusal, RunRefusal::DuplicateArgument { parameter } if parameter == "a"));
    assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
    assert_eq!(
        format!("{refusal:?}"),
        format!("{:?}", run_refusal(&unit, &twice, &objects))
    );
}

/// FR-367-AC-4: a mistyped value, and FR-100's order among refusals; no
/// occurrence refusal precedes an admission refusal.
#[trace("TC-1053", "FR-367-AC-4")]
#[test]
fn tc_1053_step_3_mistyped_arguments_equal_runs() {
    let unit = compile(SUB);
    let occurrence = the_application(&unit, "sub", ScalarOperator::Subtract);
    let objects = ObjectEnvironment::default();
    let boolean = || CallArgument {
        parameter: "a".to_owned(),
        value: Value::Boolean(true),
    };
    let cases = [
        call("sub", vec![boolean(), arg("b", 2)]),
        call("sub", vec![arg("a", 10), arg("b", 2)]),
    ];
    for case in &cases {
        let refusal = bind_call(&unit, case, &occurrence).unwrap_err();
        assert!(
            matches!(*refusal, RunRefusal::WrongValueKind { position: 0 }),
            "{refusal:?}"
        );
        assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
        assert_eq!(
            format!("{refusal:?}"),
            format!("{:?}", run_refusal(&unit, case, &objects))
        );
    }

    let both = call("sub", vec![boolean()]);
    let refusal = bind_call(&unit, &both, &occurrence).unwrap_err();
    assert!(matches!(&*refusal, RunRefusal::UnboundParameter { parameter } if parameter == "b"));

    // An occurrence refusal never precedes an admission refusal.
    let mut stale = occurrence.clone();
    stale.function = "other".to_owned();
    let refusal = bind_call(&unit, &cases[1], &stale).unwrap_err();
    assert!(matches!(
        *refusal,
        RunRefusal::WrongValueKind { position: 0 }
    ));
}

/// FR-367-AC-4: a reference of a foreign universe, and one absent from the
/// complete population, keep `run`'s model-aware refusals.
#[trace("TC-1053", "FR-367-AC-4")]
#[test]
fn tc_1053_step_3_reference_admission_equals_runs() {
    let fixture = lookup_driver_fixture(
        "function mk using v(r: M::Gadget, a: Int[0, 9]): Int[1, 10] pure { a + 1 }",
    );
    let unit = compile_source(fixture.source.clone(), fixture.packages.clone());
    let (objects, _, present, _) = lookup_driver_context(&fixture);
    let occurrence = the_application(&unit, "mk", ScalarOperator::Add);
    let reference = |reference: filament_exact::ObjectReference| {
        call(
            "mk",
            vec![
                CallArgument {
                    parameter: "r".to_owned(),
                    value: Value::Reference(reference),
                },
                arg("a", 4),
            ],
        )
    };

    let good = call_with_reference(&unit, &objects, &occurrence, reference(present.clone()));
    assert_eq!(good.values(), [4, 1]);

    let foreign = fixture_object_reference(
        crate::spine::fixture_ids::universe(0xa5),
        present.object_type().clone(),
        present.object().as_str(),
    );
    let foreign_call = reference(foreign);
    let refusal = bind_with(&unit, &foreign_call, &occurrence, &objects).unwrap_err();
    assert!(
        matches!(&*refusal, RunRefusal::Admission { position: 0, refusal }
        if matches!(refusal.cause, ModelRefusalCause::ForeignUniverse { .. }))
    );
    assert_eq!(refusal.code(), Code::ForeignReference);
    assert_eq!(
        format!("{refusal:?}"),
        format!("{:?}", run_refusal(&unit, &foreign_call, &objects))
    );

    let dangling = fixture_object_reference(
        present.universe().clone(),
        present.object_type().clone(),
        "absent-from-the-population",
    );
    let dangling_call = reference(dangling);
    let refusal = bind_with(&unit, &dangling_call, &occurrence, &objects).unwrap_err();
    assert!(matches!(
        *refusal,
        RunRefusal::DanglingReference { position: 0 }
    ));
    assert_eq!(refusal.code(), Code::DanglingReference);
    assert_eq!(
        format!("{refusal:?}"),
        format!("{:?}", run_refusal(&unit, &dangling_call, &objects))
    );
}

fn call_with_reference(
    unit: &Unit,
    objects: &ObjectEnvironment,
    occurrence: &ScalarOccurrence,
    call: Call,
) -> BoundScalarOperands {
    match bind_with(unit, &call, occurrence, objects) {
        Ok(BindOutcome::Bound(bound)) => bound,
        other => panic!("expected a binding, got {other:?}"),
    }
}

use fsl_semantics::model::refusal::ModelRefusalCause;

/// FR-367-AC-5: each way the occurrence is not the claim's.
#[trace("TC-1053", "FR-367-AC-5")]
#[test]
fn tc_1053_step_4_occurrence_identity_refusals() {
    let unit = compile(&format!(
        "profile d = \"filament.value.integer-division.floor/v1\";\n{SUB}\n\
         function other using v(a: Int[0, 9], b: Int[0, 9]): Int[0, 81] pure {{ a * b }}\n\
         function eq using v(a: Int[0, 9], b: Int[0, 9]): Boolean pure {{ a = b }}\n\
         function quot using v(a: Int[0, 9], b: Int[1, 9]): Integer pure {{ a div b }}"
    ));
    let values = || call("sub", vec![arg("a", 7), arg("b", 2)]);
    let sub = the_application(&unit, "sub", ScalarOperator::Subtract);
    let node = sub.application.clone();

    // An occurrence key the node lacks, while the node has another.
    let mut stale = sub.clone();
    stale.occurrence = OccurrenceKey::new(
        node.clone(),
        fixture_origin(sub.occurrence.origin().role().as_str(), 99),
    );
    assert_eq!(
        refused(&unit, &values(), &stale),
        BindRefusal::ScalarIdentity(BindIdentityCause::Occurrence {
            occurrence: stale.occurrence.clone()
        })
    );
    assert_eq!(bound(&unit, &values(), &sub).values(), [7, 2]);

    // The right node and ordinal cannot authenticate a different role.
    let mut wrong_role = sub.clone();
    wrong_role.occurrence = OccurrenceKey::new(
        node.clone(),
        fixture_origin("not-an-occurrence-role", sub.occurrence.origin().ordinal()),
    );
    assert_eq!(
        refused(&unit, &values(), &wrong_role),
        BindRefusal::ScalarIdentity(BindIdentityCause::Occurrence {
            occurrence: wrong_role.occurrence.clone()
        })
    );

    // The node of another function, which shares sub's parameter nodes.
    let mut foreign = the_application(&unit, "other", ScalarOperator::Multiply);
    foreign.function = "sub".to_owned();
    assert_eq!(
        refused(&unit, &values(), &foreign),
        BindRefusal::ScalarIdentity(BindIdentityCause::Node {
            node: foreign.application
        })
    );
    let other = the_application(&unit, "other", ScalarOperator::Multiply);
    let under_other = call("other", vec![arg("a", 7), arg("b", 2)]);
    assert_eq!(bound(&unit, &under_other, &other).values(), [7, 2]);

    // A node outside the called function's body.
    let equality = occurrences_in(&unit, "eq", |node| node.body().application_term().is_some_and(|term| term.operation.identity() == "filament.op.integer.eq"));
    assert_eq!(equality.len(), 1);
    let outside = ScalarOccurrence {
        function: "sub".to_owned(),
        ..equality[0].clone()
    };
    assert_eq!(
        refused(&unit, &values(), &outside),
        BindRefusal::ScalarIdentity(BindIdentityCause::Node {
            node: outside.application
        })
    );

    // A node absent from the package.
    let absent = fixture_key(
        "fixture",
        vec![filament_exact::PathSegment::Text("node".into())],
        0xee,
    );
    let absent = ScalarOccurrence {
        application: absent.clone(),
        occurrence: OccurrenceKey::new(absent, sub.occurrence.origin().clone()),
        function: "sub".to_owned(),
    };
    assert_eq!(
        refused(&unit, &values(), &absent),
        BindRefusal::ScalarIdentity(BindIdentityCause::Node {
            node: absent.application
        })
    );

    // A function name that differs from the call's.
    let mut renamed = sub.clone();
    renamed.function = "other".to_owned();
    assert_eq!(
        refused(&unit, &values(), &renamed),
        BindRefusal::ScalarIdentity(BindIdentityCause::Function {
            claimed: "other".to_owned(),
            called: "sub".to_owned()
        })
    );

    // An equality application.
    let under_eq = call("eq", vec![arg("a", 7), arg("b", 2)]);
    assert_eq!(
        refused(&unit, &under_eq, &equality[0]),
        BindRefusal::ScalarIdentity(BindIdentityCause::Operator {
            node: equality[0].application.clone()
        })
    );
    let division = the_application(
        &unit,
        "quot",
        ScalarOperator::Divide(filament_exact::DivisionProfile::Floor),
    );
    let under_quot = call("quot", vec![arg("a", 7), arg("b", 2)]);
    assert_eq!(
        refused(&unit, &under_quot, &division),
        BindRefusal::ScalarIdentity(BindIdentityCause::Operator {
            node: division.application,
        })
    );
    assert_eq!(
        BindRefusal::ScalarIdentity(BindIdentityCause::Operator { node: node.clone() }).code(),
        Code::StaleDependency
    );
    assert_eq!(
        BindRefusal::ScalarIdentity(BindIdentityCause::Operator { node }).cause(),
        Some("content-mismatch")
    );
}

/// FR-367-AC-6: an unbounded operand and a nested application.
#[trace("TC-1053", "FR-367-AC-6")]
#[test]
fn tc_1053_step_5_unbounded_and_nested_operands() {
    let unit = compile(
        "function w using v(a: Integer): Integer pure { a + 1 }\n\
         function n using v(a: Int[0, 9]): Int[0, 12] pure { (a + 1) + 2 }",
    );
    let occurrence = the_application(&unit, "w", ScalarOperator::Add);
    assert_eq!(
        refused(&unit, &call("w", vec![arg("a", 4)]), &occurrence),
        BindRefusal::Operands(CheckedScalarOperandError::UnboundedRange)
    );
    let refusal = BindRefusal::Operands(CheckedScalarOperandError::UnboundedRange);
    assert_eq!(refusal.code(), Code::UnsupportedConstruct);
    assert_eq!(refusal.cause(), Some("expression-form"));

    // Source compilation types the inner `a + 1` as an unbounded `Integer`,
    // so Contract IR refuses the outer's operand list before any operand is
    // classified; the inner binds.
    let applications = occurrences_in(&unit, "n", |node| applies(node, ScalarOperator::Add));
    assert_eq!(applications.len(), 2);
    let n = call("n", vec![arg("a", 4)]);
    let outcomes: Vec<_> = applications
        .iter()
        .map(|occurrence| bind_call(&unit, &n, occurrence).unwrap())
        .collect();
    let inner: Vec<_> = outcomes
        .iter()
        .filter_map(|outcome| match outcome {
            BindOutcome::Bound(bound) => Some(bound.values()),
            _ => None,
        })
        .collect();
    assert_eq!(inner, [vec![4, 1]]);

    // An operand that is a nested application (not a literal, not a
    // parameter) refuses `OperandNotParameter` and binds no partial list.
    let admitted = admit(&unit);
    let graph = wire_graph(&admitted);
    let package = inputs(&unit, &admitted, &graph);
    let exec = fsl_replay_spine::route::route_exec(fixture_bounds());
    let selected = select(unit.checked.package(), "n", &exec).unwrap();
    let arguments = [Value::Integer(Integer::from(4_i64))];
    let request = call("n", vec![arg("a", 4)]);
    let resolver = Resolver::new(&package, &request, selected.parameters, &arguments, &exec).unwrap();
    let nested = applications
        .iter()
        .find(|occurrence| {
            matches!(
                bind_call(&unit, &request, occurrence),
                Ok(BindOutcome::Refused(_))
            )
        })
        .expect("the outer application refuses");
    let operands = [CheckedScalarOperand {
        ordinal: 0,
        child: CheckedScalarOperandChild::GraphChild(graph.wire_id(&nested.application).unwrap()),
        range: bound_range(0, 12),
    }];
    let Err(Halt::Refused(refusal)) = resolver.bind(&operands) else {
        panic!("a nested application operand refuses");
    };
    assert_eq!(refusal, BindRefusal::OperandNotParameter { ordinal: 0 });
    assert_eq!(refusal.code(), Code::UnsupportedConstruct);
    assert_eq!(refusal.cause(), Some("expression-form"));
}

/// FR-367-AC-7: a value past `i64` refuses; a range endpoint past it does not.
#[trace("TC-1053", "FR-367-AC-7")]
#[test]
fn tc_1053_step_6_values_past_i64_refuse() {
    let unit = compile(
        "function big using v(a: Int[0, 100000000000000000000]): Int[0, 100000000000000000001] pure { a + 1 }\n\
         function lit using v(a: Int[0, 9]): Int[0, 9223372036854775817] pure { a + 9223372036854775808 }",
    );
    let big = the_application(&unit, "big", ScalarOperator::Add);
    let fits = Integer::from(i64::MAX);
    let at_max = CallArgument {
        parameter: "a".to_owned(),
        value: Value::Integer(fits),
    };
    let bound = bound(&unit, &call("big", vec![at_max]), &big);
    assert_eq!(bound.values(), [i64::MAX, 1]);
    assert_eq!(
        bound.operands()[0].range,
        bound_range(0, 100_000_000_000_000_000_000)
    );

    let past = CallArgument {
        parameter: "a".to_owned(),
        value: Value::Integer(Integer::from(i128::from(i64::MAX) + 1)),
    };
    let refusal = refused(&unit, &call("big", vec![past]), &big);
    assert_eq!(
        refusal,
        BindRefusal::OperandNotNative {
            ordinal: 0,
            value: "9223372036854775808".to_owned()
        }
    );
    assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
    assert_eq!(refusal.cause(), None);

    let lit = the_application(&unit, "lit", ScalarOperator::Add);
    assert_eq!(
        refused(&unit, &call("lit", vec![arg("a", 4)]), &lit),
        BindRefusal::OperandNotNative {
            ordinal: 1,
            value: "9223372036854775808".to_owned()
        }
    );
}

/// FR-367-AC-8: binding is repeatable and evaluates nothing.
#[trace("TC-1053", "FR-367-AC-8")]
#[test]
fn tc_1053_step_7_binding_does_not_evaluate() {
    let unit = compile("function plus using v(a: Int[0, 9]): Int[1, 10] pure { a + 1 }");
    let occurrence = the_application(&unit, "plus", ScalarOperator::Add);
    let request = call("plus", vec![arg("a", 4)]);
    assert_eq!(
        bound(&unit, &request, &occurrence),
        bound(&unit, &request, &occurrence)
    );

    // The call's root frame needs more live occurrences than it is given:
    // `run` stops at `evaluation.live_occurrences`, and the binding
    // evaluates nothing.
    let occurrence = the_application(&unit, "plus", ScalarOperator::Add);
    let mut starved = call("plus", vec![arg("a", 4)]);
    starved.live_occurrences = 1;
    let evaluated = run(crate::RunRequest::new(
        crate::CompileUnit {
            source: identity(),
            package_name: "fixture".to_owned(),
            path: "bind.native",
            bytes: unit.source.as_bytes(),
        },
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &unit.dependencies,
        SpineLimits::default(),
        &starved,
        &ObjectEnvironment::default(),
        &Cancel::new(),
    ))
    .unwrap();
    let CallOutcome::Incomplete(incomplete) = evaluated.outcome else {
        panic!("run stops at evaluation.live_occurrences, got {evaluated:?}");
    };
    assert_eq!(
        incomplete.stop.cause,
        fsl_foundation::stop_record::StopCause::LiveFrames
    );
    assert_eq!(
        incomplete.setting_name(),
        Some(fsl_foundation::stop_record::LIVE_FRAMES_SETTING)
    );
    assert_eq!(bound(&unit, &starved, &occurrence).values(), [4, 1]);
}

/// FR-367-AC-10: a `let` binder operand is a parameter node no argument
/// supplies.
#[trace("TC-1053", "FR-367-AC-10")]
#[test]
fn tc_1053_step_5_binder_operand_is_not_an_argument() {
    let unit = compile("function lt using v(a: Int[0, 9]): Int[0, 11] pure { let x = a in x + 1 }");
    let adds = occurrences_in(&unit, "lt", |node| applies(node, ScalarOperator::Add));
    // `x + 1`; the binding `a` is no application.
    assert_eq!(adds.len(), 1);
    let refusal = refused(&unit, &call("lt", vec![arg("a", 4)]), &adds[0]);
    assert_eq!(
        refusal,
        BindRefusal::OperandNotArgument {
            ordinal: 0,
            parameter: "x".to_owned(),
            level: "1".to_owned()
        }
    );
    assert_eq!(refusal.code(), Code::UnsupportedConstruct);
    assert_eq!(refusal.cause(), Some("expression-form"));
}

/// FR-367-AC-4: a reference of another selected model keeps `run`'s
/// `foreign-model-selection` refusal at the bind entry.
#[trace("TC-1053", "FR-367-AC-4")]
#[test]
fn tc_1053_step_3_foreign_model_selection_equals_runs() {
    let base = include_str!("../../../../tests/fixtures/spine-model.semantic-ir.json");
    let first = base.as_bytes().to_vec();
    let second = base
        .replace("acme/orders", "acme/billing")
        .replace("Gadget", "Gizmo")
        .replace("Widget", "Sprocket")
        .replace("Rock", "Stone")
        .into_bytes();
    let source = format!(
        "{HEADER}model M = \"acme/orders\";\n\
         model N = \"acme/billing\";\n\
         function mk using v(r: M::Gadget, a: Int[0, 9]): Int[1, 10] pure {{ a + 1 }}\n"
    );
    let unit = compile_source(
        source,
        fsl_model_intake::package_input(
            [first.as_slice(), second.as_slice()],
            fixture_bounds(), fixture_storage(),
        ).unwrap(),
    );
    let occurrence = the_application(&unit, "mk", ScalarOperator::Add);
    let (other, key, identity) = unit
        .models
        .models()
        .iter()
        .find_map(|model| {
            model
                .view
                .type_identities()
                .iter()
                .find(|(key, _)| key.node.rsplit('/').next() == Some("Gizmo"))
                .map(|(key, identity)| (&model.view, key.clone(), identity.clone()))
        })
        .expect("the second model declares Gizmo");
    let foreign = fixture_object_reference(
        other
            .object_universe_of(&key)
            .expect("a universe")
            .identity(fixture_bounds(), fixture_storage())
            .expect("a universe identity"),
        identity,
        "g1",
    );
    let request = call(
        "mk",
        vec![
            CallArgument {
                parameter: "r".to_owned(),
                value: Value::Reference(foreign),
            },
            arg("a", 4),
        ],
    );
    let objects = ObjectEnvironment::default();
    let refusal = bind_with(&unit, &request, &occurrence, &objects).unwrap_err();
    assert!(
        matches!(&*refusal, RunRefusal::Admission { position: 0, refusal }
            if matches!(refusal.cause, ModelRefusalCause::ForeignModelSelection { .. })),
        "{refusal:?}"
    );
    assert_eq!(refusal.code(), Code::ForeignReference);
    assert_eq!(
        format!("{refusal:?}"),
        format!("{:?}", run_refusal(&unit, &request, &objects))
    );
}

/// FR-367-AC-1: a unit that imports a library binds, as `run` accepts it with
/// the same dependency input.
#[trace("TC-1053", "FR-367-AC-1")]
#[test]
fn tc_1053_step_1_a_unit_importing_a_library_binds() {
    let geometry = crate::spine::SuppliedLibrary {
        identity: "test/geometry".to_owned(),
        source: fsl_foundation::SourceIdentity::new("a", "geometry"),
        path: "geometry.native".to_owned(),
        bytes: format!("{HEADER}function f using v(x: Int[0, 9]): Boolean pure {{ x < 5 }}\n")
            .into_bytes(),
    };
    let unit = compile_with(
        format!(
            "{HEADER}import \"test/geometry\" as g;\n\
             function plus using v(a: Int[0, 9]): Int[1, 10] pure {{ a + 1 }}\n"
        ),
        fsl_semantics::model::intake::ModelPackageInput::new(),
        DependencyInput::new(vec![geometry]).expect("an admissible dependency input"),
    );
    assert_eq!(unit.checked.package().dependencies().len(), 1);
    let occurrence = the_application(&unit, "plus", ScalarOperator::Add);
    let request = call("plus", vec![arg("a", 4)]);
    assert_eq!(bound(&unit, &request, &occurrence).values(), [4, 1]);
    let completed = run(crate::RunRequest::new(
        crate::CompileUnit {
            source: identity(),
            package_name: "fixture".to_owned(),
            path: "bind.native",
            bytes: unit.source.as_bytes(),
        },
        &unit.packages,
        &unit.dependencies,
        SpineLimits::default(),
        &request,
        &ObjectEnvironment::default(),
        &Cancel::new(),
    ));
    assert!(completed.is_ok(), "{completed:?}");
}

/// A unit over the `test/graph` model with one `Node` object `n1` whose
/// `items` are `items`, and the reference to it.
fn node_unit(
    functions: &str,
    items: &[i64],
) -> (Unit, ObjectEnvironment, filament_exact::ObjectReference) {
    use crate::graph_fixture::{domain_document, PACKAGE};
    use filament_semantic_value::object_closure::ObjectClosure;

    let document = domain_document();
    let source = format!(
        "{HEADER}model M = {PACKAGE:?};\n\
         type Digit = Int[0, 9];\n\
         function shape using v(s: Sequence<Digit>[0, 3]): Boolean pure {{ true }}\n\
         {functions}\n"
    );
    let unit = compile_source(
        source,
        fsl_model_intake::package_input(
            [document.as_slice()], fixture_bounds(), fixture_storage(),
        ).unwrap(),
    );
    let graph = unit.checked.package().checker_record();
    let ValueType::Collection(declared) = &graph
        .checked()
        .functions()
        .callable("shape")
        .expect("declared")
        .parameters()[0]
        .1
    else {
        panic!("s is a collection");
    };
    let sequence = match filament_exact::form_collection(
        declared,
        items
            .iter()
            .map(|item| Value::Integer(Integer::from(*item)))
            .collect(),
        fixture_bounds(),
        fixture_storage(),
    ) {
        Outcome::Completed(value) => value,
        Outcome::Stopped(stop) => panic!("fixture sequence must admit: {stop:?}"),
    };
    let view = &unit.models.models()[0].view;
    let (key, identity) = view
        .type_identities()
        .iter()
        .find(|(key, _)| key.node.rsplit('/').next() == Some("Node"))
        .map(|(key, identity)| (key.clone(), identity.clone()))
        .expect("Node is declared");
    let reference = fixture_object_reference(
        view.object_universe_of(&key)
            .expect("a universe")
            .identity(fixture_bounds(), fixture_storage())
            .expect("a universe identity"),
        identity,
        "n1",
    );
    let world = ObjectClosure::new(
        graph.scope().types(),
        [(
            reference.clone(),
            vec![
                ("items", filament_exact::FieldValue::Present(sequence)),
                ("next", filament_exact::FieldValue::Absent),
            ],
        )],
        &[],
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the object closure admits");
    (unit, ObjectEnvironment::new(world), reference)
}

fn node_call(
    function: &str,
    reference: &filament_exact::ObjectReference,
    rest: Vec<CallArgument>,
) -> Call {
    let mut arguments = vec![CallArgument {
        parameter: "n".to_owned(),
        value: Value::Reference(reference.clone()),
    }];
    arguments.extend(rest);
    call(function, arguments)
}

/// FR-367-AC-10: a quantifier-bound variable operand is a parameter node no
/// argument supplies.
#[trace("TC-1053", "FR-367-AC-10")]
#[test]
fn tc_1053_step_5_quantifier_binder_operand_is_not_an_argument() {
    let (unit, objects, reference) = node_unit(
        "function q using v(n: Reference<M::Node>): Boolean pure \
         { forall(x in deref(n).items: x + 1 > 0) }",
        &[1, 2],
    );
    let adds = occurrences_in(&unit, "q", |node| applies(node, ScalarOperator::Add));
    assert_eq!(adds.len(), 1);
    let request = node_call("q", &reference, Vec::new());
    let Ok(BindOutcome::Refused(refusal)) = bind_with(&unit, &request, &adds[0], &objects) else {
        panic!("a quantifier binder operand refuses");
    };
    assert_eq!(
        refusal,
        BindRefusal::OperandNotArgument {
            ordinal: 0,
            parameter: "x".to_owned(),
            level: "1".to_owned()
        }
    );
}

/// FR-367-AC-11: the entry binds from the caller's one admission. The
/// emitted unit and its bytes are dropped before the entry runs, and the
/// entry has no byte input, so nothing is read or admitted a second time.
#[trace("TC-1053", "FR-367-AC-11")]
#[test]
fn tc_1053_step_9_binds_from_the_callers_admission_without_the_bytes() {
    let unit = compile(SUB);
    let occurrence = the_application(&unit, "sub", ScalarOperator::Subtract);
    let admitted = admit(&unit);
    let Unit {
        models,
        checked,
        emitted,
        ..
    } = unit;
    drop(emitted);

    let bounds = fsl_replay_spine::route::test_bounds();
    let outcome = bind_scalar_operands(
        &admitted,
        &models,
        &checked,
        &call("sub", vec![arg("b", 2), arg("a", 7)]),
        &occurrence,
        &ObjectEnvironment::default(),
        &fsl_replay_spine::route::route_exec(&bounds),
    );
    let Ok(BindOutcome::Bound(bound)) = outcome else {
        panic!("the admitted package binds, got {outcome:?}");
    };
    assert_eq!(bound.values(), [7, 2]);
    assert_eq!(bound.occurrence(), &occurrence);
}
