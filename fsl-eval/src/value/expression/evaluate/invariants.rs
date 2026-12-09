// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-090 producer probes and FR-096 received-kernel provenance.

use super::*;
use filament_checked::node::{CheckedLiteral, RecordSlot};
use filament_exact::{IntegerInterval, ValueArc};
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::location::ExpressionOwner as Origin;
use filament_checked::CheckedBody;
use ix_trace_rs::trace;

#[path = "../../../../../tests/support/admitted_charge.rs"]
mod admitted_charge;
use admitted_charge::admitted_charge_points;

macro_rules! probe {
    ($identifier:expr, $machine:ident, $charges:expr, $action:block) => {{
        probe_environment!(
            $identifier,
            $machine,
            ObjectEnvironment::default(),
            $charges,
            $action
        )
    }};
}

macro_rules! probe_environment {
    ($identifier:expr, $machine:ident, $objects:expr, $charges:expr, $action:block) => {{
        let (package, _) = super::tests::population_function_package();
        probe_package!($identifier, $machine, package, $objects, $charges, $action)
    }};
}

macro_rules! probe_package {
    ($identifier:expr, $machine:ident, $package:expr, $objects:expr, $charges:expr, $action:block) => {{
        let package = $package;
        let graph = package.graph();
        let objects = $objects;
        let dispatch_tables = graph.evaluator_dispatch_tables();
        probe_package_with_dispatch_tables!(
            $identifier,
            $machine,
            graph,
            objects,
            $charges,
            dispatch_tables,
            $action
        )
    }};
}

macro_rules! probe_package_with_dispatch_tables {
    ($identifier:expr, $machine:ident, $graph:expr, $objects:expr, $charges:expr, $dispatch_tables:expr, $action:block) => {{
        let graph = $graph;
        let objects = $objects;
        let dispatch_tables = $dispatch_tables;
        let mut meter = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED);
        let _fault = {
            let mut __probe_machine_storage = CheckedMachine::new(
                graph.evaluator_scope(),
                graph,
                &objects,
                &mut meter,
                &dispatch_tables,
            );
            let $machine = &mut __probe_machine_storage;
            let result: Result<(), Halt> = $action;
            let fault = match result {
                Err(Halt::Fault(fault)) => fault,
                Err(_) => panic!("producer returned an ordinary halt: {}", $identifier),
                Ok(()) => panic!("producer was not reached: {}", $identifier),
            };
            assert_eq!(fault.stage(), "S6a");
            assert_eq!(fault.invariant(), $identifier);
            assert_eq!(fault.kernel_cause(), None);
            assert_eq!(
                fault.category(),
                filament_semantic_value::catalog::Category::InternalFailure
            );
            fault
        };
        let expected: &[ChargePoint] = &$charges;
        assert_eq!(admitted_charge_points(&meter), expected, "{}", $identifier);
    }};
}

type SourceCheckedBody = CheckedBody;

fn evaluator_body(
    operands: Vec<ValueType>,
    kind: impl FnOnce(&[filament_checked::node::NodeId]) -> NodeKind<filament_checked::node::NodeId>,
    result: ValueType,
) -> filament_checked::CheckedBody {
    SourceCheckedBody::fixture(operands, kind, result)
        .evaluator_view()
        .clone()
}

fn body(
    kind: impl FnOnce(&[filament_checked::node::NodeId]) -> NodeKind<filament_checked::node::NodeId>,
) -> filament_checked::CheckedBody {
    evaluator_body(
        vec![ValueType::Boolean, ValueType::Boolean],
        kind,
        ValueType::Boolean,
    )
}

fn collection(elements: Vec<Value>) -> ValueArc<CollectionValue> {
    let Value::Collection(value) = filament_exact::from_admitted(
        filament_exact::CollectionType::new(CollectionKind::Sequence, ValueType::Boolean, None),
        elements,
    ) else {
        panic!("collection fixture");
    };
    value
}

fn iteration<'a>(node: CheckedNode<'a>) -> Box<Iteration<CheckedNode<'a>>> {
    Box::new(Iteration {
        node,
        state: IterationState {
            source: collection(vec![Value::Boolean(true)]),
            next: 0,
            awaiting: false,
            results: vec![],
            sources: vec![],
            accumulator: None,
            count: Integer::zero(),
        },
        source_origins: ReferenceOrigins::default(),
        population_origin: None,
        stable_sequence: true,
        source_owner: Owner::None,
        owner: Owner::None,
    })
}

fn reference() -> ObjectReference {
    let (package, _) = super::tests::population_function_package();
    let object_type = package
        .graph()
        .scope()
        .types()
        .object_types()
        .next()
        .unwrap()
        .key();
    ObjectReference::new(
        crate::test_ids::universe_id([0]),
        object_type,
        filament_exact::ObjectId::new("receiver").unwrap(),
    )
}

fn admitted_owner_fixture(
    fields: Vec<filament_semantic_value::declaration::FieldDeclaration>,
) -> (
    filament_semantic_value::declaration::TypeEnvironment,
    fsl_semantics::check::AdmittedModel,
) {
    use filament_checked::key::DeclarationKey;
    use filament_checked::model::domain_package::DomainPackageRef;
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::domain_package::{
        DomainPackage, DomainPackageRecord, ObjectTypeRecord,
    };
    use fsl_semantics::model::domain_package_fixture::DomainPackageRefFixture as _;
    use fsl_semantics::model::normalize::{normalize, NormalizeOutcome};

    let owner_key = DeclarationKey::fixture("model.A");
    let domain = DomainPackage::new(
        DomainPackageRef::fixture("bundle.qsl174-ac10-seam"),
        vec![DomainPackageRecord::ObjectType(ObjectTypeRecord {
            key: owner_key.clone(),
            interface_features: None,
            abstract_type: false,
            supertypes: Vec::new(),
        })],
    );
    let view = match normalize(&domain, ModelNormalizationLimits::UNLIMITED) {
        NormalizeOutcome::Completed(view) => view,
        other => panic!("expected the Owner model fixture to normalize: {other:?}"),
    };
    let owner = view
        .type_identities()
        .get(&owner_key)
        .cloned()
        .expect("the Owner model identity is present");
    assert_eq!(owner, reference().object_type().clone());
    let types = filament_semantic_value::declaration::TypeEnvironment::new(
        [],
        [
            filament_semantic_value::declaration::ObjectTypeDeclaration::new(
                owner, "Owner", fields,
            ),
        ],
    )
    .unwrap();
    let model = fsl_semantics::check::AdmittedModel::new(&domain, &view)
        .expect("the effective view belongs to the Owner fixture");
    (types, model)
}

fn claim_level(machine: &mut CheckedMachine<'_, '_>) {
    set_frames(machine, vec![vec![]]);
    machine.iterations = 0;
    machine.trail = Some(Trail::new(
        super::super::s6a::separation::ObservationIdentity {
            authority: "test".to_owned(),
            identity: "producer-probe".to_owned(),
        },
        None,
    ));
}

fn earlier_charge_controls<'a>(
    package: &'a fsl_package::CheckedPackage,
    objects: &'a ObjectEnvironment,
    point: ChargePoint,
    action: impl for<'meter> FnMut(&mut CheckedMachine<'a, 'meter>) -> Result<(), Halt>,
) {
    let graph = package.graph();
    earlier_charge_controls_with_dispatch_tables(
        graph,
        objects,
        point,
        graph.evaluator_dispatch_tables(),
        action,
    );
}

fn earlier_charge_controls_with_dispatch_tables<'a>(
    graph: &'a fsl_semantics::CheckedGraph,
    objects: &'a ObjectEnvironment,
    point: ChargePoint,
    dispatch_tables: &'a [filament_checked::model::dispatch::DispatchTable],
    mut action: impl for<'meter> FnMut(&mut CheckedMachine<'a, 'meter>) -> Result<(), Halt>,
) {
    for cause in [
        None,
        Some(filament_exact::CancelCause::Requested),
        Some(filament_exact::CancelCause::Deadline),
    ] {
        let mut meter = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED);
        let cancel = cause.map(|cause| {
            let cancel = filament_exact::Cancel::new();
            cancel.cancel(cause);
            cancel
        });
        if let Some(cancel) = &cancel {
            meter = meter.with_cancel(cancel.clone());
        } else {
            meter = meter.with_injected_denial(filament_exact::InjectedDenial {
                point,
                occurrence: std::num::NonZeroU64::new(1).unwrap(),
            });
        }
        let mut machine = Machine::new(
            graph.evaluator_scope(),
            graph,
            objects,
            &mut meter,
            dispatch_tables,
        );
        let stop = match action(&mut machine) {
            Err(Halt::Stop(Stop::Incomplete(record))) => record,
            Err(Halt::Located(located)) => match located.stop {
                Stop::Incomplete(record) => record,
                _ => panic!("earlier charge did not stay Incomplete"),
            },
            _ => panic!("earlier charge failed to precede the producer"),
        };
        assert_eq!(stop.charge_point, point);
        drop(machine);
        assert!(meter.admitted_charges().is_empty());
        if let Some(cancel) = cancel {
            assert_eq!(cancel.tripped(), cause);
        }
    }
}

fn finish_tasks(machine: &mut CheckedMachine<'_, '_>) -> Result<(), Halt> {
    while let Some(task) = machine.tasks.pop() {
        machine.step(task)?;
    }
    Ok(())
}

fn checked_dispatch_package() -> fsl_package::CheckedPackage {
    checked_dispatch_package_with_candidate(filament_checked::model::dispatch::DispatchCandidate {
        body: 0,
        precondition: Some(1),
        precondition_clauses: vec![1],
    })
}

fn checked_dispatch_package_with_candidate(
    candidate: filament_checked::model::dispatch::DispatchCandidate,
) -> fsl_package::CheckedPackage {
    use fsl_forms::{BuiltinType, Expression, FunctionDeclaration, TypeForm};
    use fsl_semantics::check::{DispatchOperation, PackageDeclarations};
    use filament_checked::model::dispatch::DispatchTable as SourceDispatchTable;
    let span = fsl_foundation::Span { start: 0, end: 0 };
    let owner = reference().object_type().clone();
    let (types, model) = admitted_owner_fixture(vec![]);
    let receiver = || {
        TypeForm::builtin(BuiltinType::Reference, span)
            .with_arguments(vec![TypeForm::name("Owner", span)])
    };
    let function = |name, body| {
        FunctionDeclaration::new(
            name,
            vec![("receiver".to_owned(), receiver())],
            TypeForm::builtin(BuiltinType::Boolean, span),
            None,
            body,
        )
    };
    let declarations = {
        let mut declarations = PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture".to_owned(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.types = types;
        declarations.models = vec![model];
        declarations.functions = vec![
            function("Body", Expression::boolean(true)),
            function("Guard", Expression::call("GuardCheck".to_owned(), vec![])),
            FunctionDeclaration::new(
                "GuardCheck",
                vec![],
                TypeForm::builtin(BuiltinType::Boolean, span),
                None,
                Expression::boolean(true),
            ),
        ];
        declarations.dispatch_operations = vec![DispatchOperation {
            receiver_type: owner.clone(),
            member: "step".to_owned(),
            parameters: vec![],
            required_arity: 0,
            result: ValueType::Boolean,
            selected_operation_owner: owner.clone(),
            selected_operation: "step".to_owned(),
            table: 0,
        }];
        declarations.dispatch_tables = vec![SourceDispatchTable::new(
            vec![(owner.clone(), candidate)],
            1,
        )];
        declarations
    };
    fsl_package::CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                filament_semantic_value::checking::CheckingLimits::default(),
                &crate::value::S6aRewardEvaluator,
            )
            .unwrap(),
    )
}

fn evaluator_dispatch_table_with_candidate(
    candidate: filament_checked::model::dispatch::DispatchCandidate,
) -> Vec<filament_checked::model::dispatch::DispatchTable> {
    let receiver = reference().object_type().clone();
    vec![filament_checked::construct::dispatch_table(
        vec![(
            receiver,
            filament_checked::construct::dispatch_candidate(
                candidate.body,
                candidate.precondition,
                candidate.precondition_clauses,
            ),
        )],
        1,
    )]
}

fn set_values(machine: &mut CheckedMachine<'_, '_>, values: Vec<Value>) {
    machine.values = values;
    machine.value_guard_provenance = vec![false; machine.values.len()];
    machine.value_reference_origins = vec![ReferenceOrigins::default(); machine.values.len()];
}

fn set_frames(machine: &mut CheckedMachine<'_, '_>, frames: Vec<Vec<Option<Value>>>) {
    machine.frame_reference_origins = frames
        .iter()
        .map(|frame| vec![ReferenceOrigins::default(); frame.len()])
        .collect();
    machine.frame_guard_provenance = frames
        .iter()
        .map(|frame| vec![false; frame.len()])
        .collect();
    machine.frames = frames;
}

#[test]
#[trace("TC-917", "FR-090-AC-15", "FR-090-AC-16")]
fn dispatch_table_candidate_and_each_callable_consumer_fault_at_its_own_site() {
    use filament_checked::model::dispatch::DispatchCandidate;
    let node = body(|ids| NodeKind::Dispatch {
        receiver: ids[0],
        operation: 0,
        table: usize::MAX,
        arguments: vec![],
    });
    probe_package!(
        "dispatch-table-unresolved",
        m,
        checked_dispatch_package(),
        ObjectEnvironment::default(),
        [],
        {
            m.push_value(Value::Reference(reference()), false);
            m.apply(node.root())
        }
    );
    let node = body(|ids| NodeKind::Dispatch {
        receiver: ids[0],
        operation: 0,
        table: 0,
        arguments: vec![],
    });
    let foreign = ObjectReference::new(
        crate::test_ids::universe_id([0]),
        crate::test_ids::effective_id([0xfe]),
        filament_exact::ObjectId::new("foreign-subtype").unwrap(),
    );
    probe_package!(
        "dispatch-candidate-unresolved",
        m,
        checked_dispatch_package(),
        ObjectEnvironment::default(),
        [ChargePoint::DispatchSelect],
        {
            m.push_value(Value::Reference(foreign.clone()), false);
            m.apply(node.root())
        }
    );
    let package = checked_dispatch_package();
    earlier_charge_controls(
        &package,
        &ObjectEnvironment::default(),
        ChargePoint::DispatchSelect,
        |m| {
            m.push_value(Value::Reference(foreign.clone()), false);
            m.apply(node.root())
        },
    );
    // Mutate exactly one callable index in an otherwise linked table:
    // precondition lookup, selected body after precondition lookup, bare body.
    for (precondition, selected) in [
        (Some(usize::MAX), 0),
        (Some(1), usize::MAX),
        (None, usize::MAX),
    ] {
        let package = checked_dispatch_package();
        let graph = package.graph();
        let dispatch_tables = evaluator_dispatch_table_with_candidate(DispatchCandidate {
            body: selected,
            precondition,
            precondition_clauses: vec![],
        });
        probe_package_with_dispatch_tables!(
            "evaluation-callable-unresolved",
            m,
            graph,
            ObjectEnvironment::default(),
            [ChargePoint::DispatchSelect],
            dispatch_tables.as_slice(),
            {
                m.push_value(Value::Reference(reference()), false);
                m.apply(node.root())
            }
        );
        earlier_charge_controls_with_dispatch_tables(
            graph,
            &ObjectEnvironment::default(),
            ChargePoint::DispatchSelect,
            &dispatch_tables,
            |m| {
                m.push_value(Value::Reference(reference()), false);
                m.apply(node.root())
            },
        );
    }
    probe_package!(
        "evaluation-callable-unresolved",
        m,
        checked_dispatch_package(),
        ObjectEnvironment::default(),
        [],
        {
            m.push_frame(vec![], vec![], None)
                .unwrap_or_else(|_| panic!("the empty fixture frame admits"));
            m.push_value(Value::Boolean(true), false);
            m.step(Task::DispatchGuard(Box::new(DispatchGuard {
                body_function: usize::MAX,
                arguments: vec![Value::Reference(reference())],
                failure: PreconditionFailure::new(
                    "step".to_owned(),
                    "Body".to_owned(),
                    reference(),
                ),
                node: node.root(),
                owners: Vec::new(),
                reference_origins: Vec::new(),
            })))
        }
    );
}

#[test]
#[trace("TC-917", "FR-090-AC-16")]
fn resolved_dispatch_and_callable_consumers_keep_the_matching_valid_prefixes() {
    use filament_checked::model::dispatch::DispatchCandidate;
    let objects = ObjectEnvironment::default();
    let receiver = reference();
    let node = evaluator_body(
        vec![ValueType::Reference(receiver.object_type().clone())],
        |ids| NodeKind::Dispatch {
            receiver: ids[0],
            operation: 0,
            table: 0,
            arguments: vec![],
        },
        ValueType::Boolean,
    );
    for guarded in [true, false] {
        let package = checked_dispatch_package_with_candidate(DispatchCandidate {
            body: 0,
            precondition: guarded.then_some(1),
            precondition_clauses: guarded.then_some(1).into_iter().collect(),
        });
        let graph = package.graph();
        let mut meter = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED);
        let mut machine = Machine::new(
            graph.evaluator_scope(),
            graph,
            &objects,
            &mut meter,
            graph.evaluator_dispatch_tables(),
        );
        machine.push_value(Value::Reference(receiver.clone()), false);
        machine
            .apply(node.root())
            .unwrap_or_else(|_| panic!("linked dispatch"));
        finish_tasks(&mut machine).unwrap_or_else(|_| panic!("linked callable bodies"));
        assert!(matches!(machine.values.as_slice(), [Value::Boolean(true)]));
        assert!(machine.frames.is_empty());
        drop(machine);
        let mut expected = vec![ChargePoint::DispatchSelect, ChargePoint::FunctionCall];
        if guarded {
            expected.push(ChargePoint::FunctionCall);
        }
        assert_eq!(admitted_charge_points(&meter), expected);
    }
    let package = checked_dispatch_package();
    let graph = package.graph();
    let mut meter = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED);
    let mut machine = Machine::new(
        graph.evaluator_scope(),
        graph,
        &objects,
        &mut meter,
        graph.evaluator_dispatch_tables(),
    );
    machine
        .push_frame(vec![Some(Value::Reference(receiver.clone()))], vec![], None)
        .unwrap_or_else(|_| panic!("the receiver fixture frame admits"));
    machine.push_value(Value::Boolean(true), false);
    machine
        .step(Task::DispatchGuard(Box::new(DispatchGuard {
            body_function: 0,
            arguments: vec![Value::Reference(receiver.clone())],
            failure: PreconditionFailure::new(
                "step".to_owned(),
                "Body".to_owned(),
                receiver.clone(),
            ),
            node: node.root(),
            owners: Vec::new(),
            reference_origins: Vec::new(),
        })))
        .unwrap_or_else(|_| panic!("linked guard body"));
    finish_tasks(&mut machine).unwrap_or_else(|_| panic!("guard result"));
    assert!(matches!(machine.values.as_slice(), [Value::Boolean(true)]));
    drop(machine);
    assert_eq!(admitted_charge_points(&meter), [ChargePoint::FunctionCall]);
    let node = evaluator_body(
        vec![ValueType::Reference(receiver.object_type().clone())],
        |ids| NodeKind::Call {
            function: 0,
            arguments: vec![ids[0]],
        },
        ValueType::Boolean,
    );
    let mut meter = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED);
    let mut machine = Machine::new(
        graph.evaluator_scope(),
        graph,
        &objects,
        &mut meter,
        graph.evaluator_dispatch_tables(),
    );
    machine.push_value(Value::Reference(receiver), false);
    machine
        .apply(node.root())
        .unwrap_or_else(|_| panic!("local callable"));
    finish_tasks(&mut machine).unwrap_or_else(|_| panic!("local call result"));
    assert!(matches!(machine.values.as_slice(), [Value::Boolean(true)]));
    drop(machine);
    assert_eq!(admitted_charge_points(&meter), [ChargePoint::FunctionCall]);
}

fn quantity_units() -> filament_semantic_value::quantity::UnitTable {
    use filament_semantic_value::unit::{DimensionNode, NominalDeclaration, UnitGraph, UnitNode};
    let dimension_a = crate::test_ids::node_key([0xa1]);
    let dimension_b = crate::test_ids::node_key([0xb1]);
    let unit_a = crate::test_ids::node_key([0xa2]);
    let unit_b = crate::test_ids::node_key([0xb2]);
    let nominal = |name: &str| NominalDeclaration {
        qualified_declaration: vec![name.to_owned()],
        preimage: vec![],
    };
    let dimensions = std::collections::BTreeMap::from([
        (
            dimension_a.clone(),
            DimensionNode::checked(vec![], nominal("Length")).unwrap(),
        ),
        (
            dimension_b.clone(),
            DimensionNode::checked(vec![], nominal("Time")).unwrap(),
        ),
    ]);
    let units = std::collections::BTreeMap::from([
        (
            unit_a,
            UnitNode::checked(
                dimension_a.clone(),
                None,
                Rational::from_integer(Integer::one()),
                Rational::from_integer(Integer::zero()),
                nominal("Metre"),
            )
            .unwrap(),
        ),
        (
            unit_b,
            UnitNode::checked(
                dimension_b.clone(),
                None,
                Rational::from_integer(Integer::one()),
                Rational::from_integer(Integer::zero()),
                nominal("Second"),
            )
            .unwrap(),
        ),
    ]);
    let graph = UnitGraph::from_checked_nodes(&dimensions, &units).unwrap();
    filament_semantic_value::quantity::UnitTable::declared(&graph)
}

#[test]
#[trace("TC-917", "FR-090-AC-15", "FR-090-AC-16")]
fn imported_callable_consumer_uses_a_real_emitted_and_admitted_library() {
    use fsl_forms::{
        BuiltinType, DeclarationSpans, Expression, ExpressionSpans, FunctionDeclaration, TypeForm,
    };
    use fsl_semantics::check::{AdmittedImport, PackageDeclarations};
    use fsl_semantics::library::LibraryName;
    let span = fsl_foundation::Span { start: 0, end: 4 };
    let mut declarations = PackageDeclarations::new(
        fsl_semantics::check::admitted_source(
            fsl_foundation::SourceIdentity::new("a", "callable"),
            b"true",
        ),
        "fixture:callable".to_owned(),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    declarations.functions.push(
        FunctionDeclaration::new(
            "Body",
            vec![],
            TypeForm::builtin(BuiltinType::Boolean, span),
            None,
            Expression::boolean(true),
        )
        .with_spans(DeclarationSpans {
            declaration: span,
            body: ExpressionSpans::new(span).expect("the literal has a root span"),
            measure: None,
        })
        .expect("the literal span matches the body"),
    );
    let library = fsl_package::CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                filament_semantic_value::checking::CheckingLimits::default(),
                &crate::value::S6aRewardEvaluator,
            )
            .unwrap(),
    );
    let identity = LibraryName::new("fixture:callable").unwrap();
    let emission = fsl_package::emit(
        &library,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
    )
    .unwrap();
    let view = fsl_package::read_import_view(
        &library,
        &emission,
        identity.clone(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &mut fsl_package::AdmittedPackages::default(),
        fsl_package::V2ReadLimits::fixture(),
        fsl_package::EmitLimits::fixture(),
    )
    .unwrap();
    let callee = library.graph().callable("Body").unwrap().identity.clone();
    let mut declarations = PackageDeclarations::new(
        fsl_semantics::check::fixture_source(),
        "fixture".to_owned(),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    declarations.types = a_declared_type();
    declarations.imports.insert(
        "lib".to_owned(),
        AdmittedImport {
            identity,
            view,
            graph: library.shared_graph(),
        },
    );
    let package = fsl_package::CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                filament_semantic_value::checking::CheckingLimits::default(),
                &crate::value::S6aRewardEvaluator,
            )
            .unwrap(),
    );
    let node = body(|_| NodeKind::ImportedCall {
        callee: callee.clone(),
        function: usize::MAX,
        arguments: vec![],
    });
    probe_package!(
        "evaluation-callable-unresolved",
        m,
        &package,
        ObjectEnvironment::default(),
        [],
        { m.apply(node.root()) }
    );
    let node = body(|_| NodeKind::ImportedCall {
        callee,
        function: 0,
        arguments: vec![],
    });
    let graph = package.graph();
    let objects = ObjectEnvironment::default();
    let mut meter = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED);
    let mut machine = Machine::new(
        graph.evaluator_scope(),
        graph,
        &objects,
        &mut meter,
        graph.evaluator_dispatch_tables(),
    );
    machine
        .apply(node.root())
        .unwrap_or_else(|_| panic!("admitted imported callable"));
    finish_tasks(&mut machine).unwrap_or_else(|_| panic!("imported body result"));
    assert!(matches!(machine.values.as_slice(), [Value::Boolean(true)]));
    assert!(machine.imported.is_empty());
    drop(machine);
    assert_eq!(admitted_charge_points(&meter), [ChargePoint::FunctionCall]);
}

#[test]
#[trace("TC-917", "FR-090-AC-15", "FR-090-AC-16")]
fn quantity_operation_and_ordering_rejections_reach_the_real_typed_operators() {
    let units = quantity_units();
    let mut ids = units.ids();
    let left = Value::Quantity(filament_exact::Quantity::new(
        Rational::from_integer(Integer::one()),
        ids.next().unwrap(),
    ));
    let right = Value::Quantity(filament_exact::Quantity::new(
        Rational::from_integer(Integer::one()),
        ids.next().unwrap(),
    ));
    let node = body(|ids| NodeKind::Quantity(ArithmeticOperator::Add, ids[0], ids[1]));
    probe!("quantity-operation-rejected", m, [], {
        m.units = UnitScope::new(&units);
        set_values(m, vec![left.clone(), right.clone()]);
        m.apply(node.root())
    });
    probe!("ordered-quantity-comparison-rejected", m, [], {
        m.units = UnitScope::new(&units);
        m.order(
            OrderingOperator::Less,
            OrderedKind::Quantities,
            &left,
            &right,
        )
        .map(|_| ())
    });
    let (package, _) = super::tests::population_function_package();
    let objects = ObjectEnvironment::default();
    let graph = package.graph();
    let mut meter = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED);
    let mut machine = Machine::new(
        graph.evaluator_scope(),
        graph,
        &objects,
        &mut meter,
        graph.evaluator_dispatch_tables(),
    );
    machine.units = UnitScope::new(&units);
    assert!(!machine
        .order(
            OrderingOperator::Less,
            OrderedKind::Quantities,
            &left,
            &left
        )
        .unwrap_or_else(|_| panic!("same-unit comparison")));
    set_values(&mut machine, vec![left.clone(), left.clone()]);
    machine
        .apply(node.root())
        .unwrap_or_else(|_| panic!("same-unit addition"));
    let Value::Quantity(sum) = machine.values.pop().unwrap() else {
        panic!("quantity sum");
    };
    let Value::Quantity(left) = left else {
        unreachable!()
    };
    assert_eq!(
        sum.magnitude(),
        &Rational::from_integer(Integer::from(2_i64))
    );
    assert_eq!(sum.unit(), left.unit());
}

/// TC-917 (FR-090-AC-15): a quantity whose unit the evaluating scope does not
/// resolve is an S6a internal fault, never a refusal or a value, for both a
/// quantity operation and a quantity ordering. The quantities carry unit ids
/// declared by another unit table; the machine's own package declares no
/// units. The checked-expression route no longer reaches this state: checking
/// resolves every quantity type, admission matches argument units to
/// parameter units, and an expression checked against another graph is
/// refused before evaluation (#2098, FR-049-AC-1). The object-environment
/// route is closed too (QSL-1470, QSL-1565, FR-049-AC-2/AC-3): a call or
/// expression entry refuses an object environment holding a value that is
/// not of the declared type under the package's own types,
/// `invalid_runtime_input`/`wrong-value-kind`, and an attribute read refuses
/// it on the entries that do not admit the environment
/// (`equality_matrix.rs`). No caller input reaches this fault, so the probe
/// drives the machine directly.
#[test]
#[trace("TC-917", "FR-090-AC-15")]
fn an_unresolved_unit_past_admission_is_an_internal_fault() {
    let units = quantity_units();
    let metre = Value::Quantity(filament_exact::Quantity::new(
        Rational::from_integer(Integer::one()),
        units.ids().next().unwrap(),
    ));
    let node = body(|ids| NodeKind::Quantity(ArithmeticOperator::Add, ids[0], ids[1]));
    probe!("quantity-unit-unresolved-past-admission", m, [], {
        set_values(m, vec![metre.clone(), metre.clone()]);
        m.apply(node.root())
    });
    probe!("quantity-unit-unresolved-past-admission", m, [], {
        m.order(
            OrderingOperator::Less,
            OrderedKind::Quantities,
            &metre,
            &metre,
        )
        .map(|_| ())
    });
}

#[test]
#[trace("TC-917", "FR-090-AC-15", "FR-090-AC-16")]
fn query_stop_provenance_rejects_a_missing_selected_position_at_the_real_quantifier() {
    use super::super::s6a::separation::{ObservationIdentity, Provenance};
    use fsl_forms::{BinderQuery, BuiltinType, Expression, FunctionDeclaration, TypeForm};
    use fsl_semantics::check::PackageDeclarations;
    let span = fsl_foundation::Span { start: 0, end: 0 };
    let mut declarations = PackageDeclarations::new(
        fsl_semantics::check::fixture_source(),
        "fixture".to_owned(),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    declarations.functions.push(FunctionDeclaration::new(
        "Quantified",
        vec![(
            "items".to_owned(),
            TypeForm::collection(CollectionKind::Sequence, span)
                .with_arguments(vec![TypeForm::builtin(BuiltinType::Boolean, span)])
                .with_bounds(vec!["0".into(), "1".into()]),
        )],
        TypeForm::builtin(BuiltinType::Boolean, span),
        None,
        Expression::query(
            BinderQuery::Forall,
            "element",
            Expression::name("items"),
            Expression::name("element"),
        ),
    ));
    let package = fsl_package::CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                filament_semantic_value::checking::CheckingLimits::default(),
                &crate::value::S6aRewardEvaluator,
            )
            .unwrap(),
    );
    let graph = package.graph();
    let node = graph.function_state(0).unwrap().body;
    let objects = ObjectEnvironment::default();
    for missing_position in [true, false] {
        let mut meter = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED);
        let mut machine = Machine::new(
            graph.evaluator_scope(),
            graph,
            &objects,
            &mut meter,
            graph.evaluator_dispatch_tables(),
        );
        claim_level(&mut machine);
        let mut i = iteration(node.evaluator_node());
        i.state.next = 1;
        let provenance = Provenance::member(
            ObservationIdentity {
                authority: "test".to_owned(),
                identity: "producer-probe".to_owned(),
            },
            reference(),
            "items".to_owned(),
        );
        let provenance = if missing_position {
            provenance.select(&[]).unwrap()
        } else {
            provenance
        };
        machine
            .trail
            .as_mut()
            .unwrap()
            .record(&Value::Collection(i.state.source.clone()), provenance);
        let result = machine.note_stop(&i);
        if missing_position {
            let Err(Halt::Fault(fault)) = result else {
                panic!("provenance producer");
            };
            assert_eq!(fault.invariant(), "query-stop-provenance-position-invalid");
            assert_eq!(fault.stage(), "S6a");
            assert_eq!(fault.kernel_cause(), None);
        } else {
            result.unwrap_or_else(|_| panic!("valid provenance position"));
            assert_eq!(
                machine
                    .trail
                    .as_ref()
                    .unwrap()
                    .provenance(&Value::Collection(i.state.source.clone()))
                    .unwrap()
                    .position(0),
                Some(0)
            );
        }
        drop(machine);
        assert!(meter.admitted_charges().is_empty());
    }
}

#[test]
#[trace("TC-917", "FR-090-AC-15", "FR-090-AC-16")]
fn result_stack_reference_and_import_shapes_reach_their_actual_producers() {
    let literal = body(|_| NodeKind::Literal(CheckedLiteral(Value::Boolean(true))));
    probe!("evaluation-result-stack-invalid", m, [], {
        m.push_value(Value::Boolean(false), false);
        m.drive(literal.root()).map(|_| ()).map_err(Halt::Fault)
    });
    let field = FieldRef::new(reference().object_type().clone(), "missing");
    let reaches = body(|ids| NodeKind::Reaches {
        source: ids[0],
        target: ids[1],
        edge: field.clone(),
    });
    for values in [
        vec![Value::Boolean(true), Value::Boolean(true)],
        vec![Value::Boolean(true), Value::Reference(reference())],
    ] {
        probe!("reaches-reference-value-expected", m, [], {
            set_values(m, values);
            m.apply(reaches.root())
        });
    }
    let attribute = body(|ids| NodeKind::Attribute {
        reference: ids[0],
        field: field.clone(),
        optional: false,
        derefed: false,
    });
    probe!("attribute-reference-value-expected", m, [], {
        m.push_value(Value::Boolean(true), false);
        m.apply(attribute.root())
    });
    probe!("attribute-slot-unresolved", m, [], {
        m.push_value(Value::Reference(reference()), false);
        m.apply(attribute.root())
    });
    let dispatch = body(|ids| NodeKind::Dispatch {
        receiver: ids[0],
        operation: usize::MAX,
        table: 0,
        arguments: vec![],
    });
    probe!("dispatch-operation-unresolved", m, [], {
        m.push_value(Value::Reference(reference()), false);
        m.apply(dispatch.root())
    });
    // A node of a package no import supplies.
    let callee = crate::test_ids::node_key([0xfe]);
    let imported = body(|_| NodeKind::ImportedCall {
        callee,
        function: 0,
        arguments: vec![],
    });
    probe!("evaluation-imported-graph-unresolved", m, [], {
        m.apply(imported.root())
    });
    let edge = FieldRef::new(reference().object_type().clone(), "missing");
    probe!("edge-attribute-unresolved", m, [], {
        m.edge_targets(literal.root(), &reference(), &edge)
            .map(|_| ())
    });
}

#[test]
#[trace("TC-917", "FR-090-AC-15", "FR-090-AC-16")]
fn query_type_consumers_are_exercised_individually_after_population_resolution() {
    let binding = super::tests::population_binding(Some(3));
    let population = Value::Population(binding.population_id());
    let all = evaluator_body(
        vec![ValueType::Population(Some(3))],
        |ids| NodeKind::AllInstances { population: ids[0] },
        ValueType::Boolean,
    );
    probe!("all-instances-collection-result-expected", m, [], {
        m.push_value(population.clone(), false);
        m.apply(all.root())
    });
    let lookup = body(|ids| NodeKind::Lookup {
        population: ids[0],
        reference: ids[1],
        absence: filament_semantic_value::absence::AbsenceMode::Empty,
    });
    probe!("query-population-type-expected", m, [], {
        set_values(m, vec![population.clone(), Value::Boolean(true)]);
        m.apply(lookup.root())
    });
    let lookup = evaluator_body(
        vec![ValueType::Population(Some(3)), ValueType::Boolean],
        |ids| NodeKind::Lookup {
            population: ids[0],
            reference: ids[1],
            absence: filament_semantic_value::absence::AbsenceMode::Empty,
        },
        ValueType::Boolean,
    );
    probe_environment!(
        "lookup-reference-type-expected",
        m,
        ObjectEnvironment::default()
            .with_population(binding.clone())
            .unwrap(),
        [],
        {
            set_values(m, vec![population.clone(), Value::Boolean(true)]);
            m.apply(lookup.root())
        }
    );
    for result_type in [ValueType::Boolean, ValueType::option(ValueType::Boolean)] {
        let lookup = evaluator_body(
            vec![
                ValueType::Population(Some(3)),
                ValueType::Reference(reference().object_type().clone()),
            ],
            |ids| NodeKind::Lookup {
                population: ids[0],
                reference: ids[1],
                absence: filament_semantic_value::absence::AbsenceMode::Empty,
            },
            result_type,
        );
        probe_environment!(
            "lookup-reference-result-expected",
            m,
            ObjectEnvironment::default()
                .with_population(binding.clone())
                .unwrap(),
            [],
            {
                set_values(m, vec![population.clone(), Value::Reference(reference())]);
                m.apply(lookup.root())
            }
        );
    }
}

#[test]
#[trace("TC-917", "FR-090-AC-15", "FR-090-AC-16", "FR-397-AC-9")]
fn both_ieee_profile_checks_and_conversion_operand_check_are_real_producers() {
    let ieee = body(|ids| {
        NodeKind::Ieee(
            ArithmeticOperator::Add,
            filament_exact::RoundingMode::Exact,
            ids[0],
            ids[1],
        )
    });
    probe!("ieee-profile-unresolved", m, [], {
        set_values(
            m,
            vec![
                Value::Float(filament_exact::IeeeValue::binary32(0)),
                Value::Float(filament_exact::IeeeValue::binary32(0)),
            ],
        );
        m.apply(ieee.root())
    });
    let domain = filament_exact::RationalDomain::new(
        IntegerInterval::spanning(Integer::zero(), Integer::one()),
        IntegerInterval::spanning(Integer::one(), Integer::one()),
    )
    .unwrap();
    let convert = body(|ids| NodeKind::IeeeToRational(ids[0], domain));
    probe!("ieee-conversion-float-value-expected", m, [], {
        m.push_value(Value::Boolean(true), false);
        m.apply(convert.root())
    });
    probe!("ieee-profile-unresolved", m, [], {
        m.push_value(Value::Float(filament_exact::IeeeValue::binary32(0)), false);
        m.apply(convert.root())
    });
    let profile = fsl_semantics::value::admit_ieee_profile(
        &[fsl_semantics::value::DefinitionRole::IeeeProfile.reference()],
        &[],
    )
    .unwrap();
    let graph = {
        let mut declarations = fsl_semantics::check::PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture".to_owned(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.ieee_profile = Some(profile);
        declarations.types = a_declared_type();
        declarations
    }
    .check(
        CheckMode::Linked,
        filament_semantic_value::checking::CheckingLimits::default(),
        &crate::value::S6aRewardEvaluator,
    )
    .unwrap();
    let package = fsl_package::CheckedPackage::link(graph);
    probe_package!(
        "ieee-operation-rejected",
        m,
        package,
        ObjectEnvironment::default(),
        [],
        {
            set_values(
                m,
                vec![
                    Value::Float(filament_exact::IeeeValue::binary32(0)),
                    Value::Float(filament_exact::IeeeValue::binary64(0)),
                ],
            );
            m.apply(ieee.root())
        }
    );
}

/// One declared type: FR-746 admits no empty checked graph, and these
/// packages otherwise declare nothing the probe reads.
fn a_declared_type() -> filament_semantic_value::declaration::TypeEnvironment {
    let declaration = filament_semantic_value::declaration::CompositeDeclaration::new(
        crate::test_ids::node_key([9]),
        "Placeholder",
        CompositeShape::Record(vec![]),
    );
    filament_semantic_value::declaration::TypeEnvironment::new([declaration], []).unwrap()
}

#[test]
#[trace("TC-917", "FR-090-AC-15", "FR-090-AC-16")]
fn field_slot_and_record_constructor_fail_at_the_actual_application_sites() {
    let key = crate::test_ids::node_key([4]);
    let field = body(|ids| NodeKind::Field {
        operand: ids[0],
        field: filament_checked::node::RecordField::new(key.clone(), "absent"),
        optional: false,
    });
    probe!("field-slot-unresolved", m, [], {
        m.push_value(
            filament_exact::from_admitted_slots(
                key.clone(),
                vec![FieldValue::Present(Value::Boolean(true))].into_boxed_slice(),
            ),
            false,
        );
        m.apply(field.root())
    });
    let declaration = filament_semantic_value::declaration::CompositeDeclaration::new(
        key.clone(),
        "Holder",
        CompositeShape::Record(vec![
            filament_semantic_value::declaration::FieldDeclaration::new(
                "required",
                ValueType::Boolean,
                filament_exact::Presence::Required,
            ),
        ]),
    );
    let graph = {
        let mut declarations = fsl_semantics::check::PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture".to_owned(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.types =
            filament_semantic_value::declaration::TypeEnvironment::new([declaration], []).unwrap();
        declarations
    }
    .check(
        CheckMode::Linked,
        filament_semantic_value::checking::CheckingLimits::default(),
        &crate::value::S6aRewardEvaluator,
    )
    .unwrap();
    let package = fsl_package::CheckedPackage::link(graph);
    let record = body(|_| NodeKind::Record {
        declaration: key,
        slots: vec![RecordSlot::Absent],
    });
    probe_package!(
        "record-construction-rejected",
        m,
        package,
        ObjectEnvironment::default(),
        [],
        { m.apply(record.root()) }
    );
}

fn object_package(
    value_type: ValueType,
    presence: filament_exact::Presence,
) -> fsl_package::CheckedPackage {
    let (types, model) = admitted_owner_fixture(vec![
        filament_semantic_value::declaration::FieldDeclaration::new("edge", value_type, presence),
    ]);
    let graph = {
        let mut declarations = fsl_semantics::check::PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture".to_owned(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.types = types;
        declarations.models = vec![model];
        declarations
    }
    .check(
        CheckMode::Linked,
        filament_semantic_value::checking::CheckingLimits::default(),
        &crate::value::S6aRewardEvaluator,
    )
    .unwrap();
    fsl_package::CheckedPackage::link(graph)
}

/// QSL-1470 (FR-049-AC-2/AC-3): the machine's attribute read, which the
/// protocol reader's projection also evaluates through, and
/// `reaches`'s edge read take their slot through `admitted_slot`, so a stored
/// value that is not of the package's declared type refuses instead of
/// reaching a shape fault or projecting another type.
#[test]
#[trace("TC-136", "FR-049-AC-2", "FR-049-AC-3")]
fn the_reader_and_edge_reads_refuse_a_stored_value_of_another_type() {
    let reference_type = ValueType::Reference(reference().object_type().clone());
    let field = FieldRef::new(reference().object_type().clone(), "edge");
    let storage = object_package(ValueType::Boolean, filament_exact::Presence::Optional);
    let closure = filament_semantic_value::object_closure::ObjectClosure::new(
        storage.graph().scope().types(),
        [(
            reference(),
            vec![("edge", FieldValue::Present(Value::Boolean(true)))],
        )],
        &[],
    )
    .unwrap();
    let package = object_package(reference_type.clone(), filament_exact::Presence::Required);
    let graph = package.graph();
    let objects = ObjectEnvironment::new(closure);
    let mut meter = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED);
    let mut machine = Machine::new(
        graph.evaluator_scope(),
        graph,
        &objects,
        &mut meter,
        graph.evaluator_dispatch_tables(),
    );
    let literal = body(|_| NodeKind::Literal(CheckedLiteral(Value::Boolean(true))));
    assert!(matches!(
        machine.edge_targets(literal.root(), &reference(), &field),
        Err(Halt::Family(FamilyResult::Refused(_)))
    ));
    // The reader's attribute read is the machine's own `Attribute` arm
    // (FR-390-AC-16), here over the reference operand already evaluated.
    let attribute = body(|ids| NodeKind::Attribute {
        reference: ids[0],
        field: field.clone(),
        optional: false,
        derefed: false,
    });
    machine.push_value(Value::Reference(reference()), false);
    assert!(matches!(
        machine.apply(attribute.root()),
        Err(Halt::Family(FamilyResult::Refused(_)))
    ));
}

#[test]
#[trace("TC-917", "FR-090-AC-15", "FR-090-AC-16")]
fn edge_traversal_shape_probes_reach_all_seven_detecting_sites() {
    let literal = body(|_| NodeKind::Literal(CheckedLiteral(Value::Boolean(true))));
    let field = FieldRef::new(reference().object_type().clone(), "edge");
    let unknown = ObjectReference::new(
        crate::test_ids::universe_id([0]),
        crate::test_ids::effective_id([0xfe]),
        filament_exact::ObjectId::new("unknown").unwrap(),
    );
    probe!("edge-attribute-declarations-unresolved", m, [], {
        m.edge_targets(literal.root(), &unknown, &field).map(|_| ())
    });
    let package = object_package(
        ValueType::Reference(reference().object_type().clone()),
        filament_exact::Presence::Required,
    );
    probe_package!(
        "edge-slot-unresolved",
        m,
        package,
        ObjectEnvironment::default(),
        [],
        {
            m.edge_targets(literal.root(), &reference(), &field)
                .map(|_| ())
        }
    );
    let reference_type = ValueType::Reference(reference().object_type().clone());
    let sequence = ValueType::collection(filament_exact::CollectionType::new(
        CollectionKind::Sequence,
        reference_type.clone(),
        None,
    ));
    for (expected, stored_type, stored, identifier) in [
        (
            reference_type.clone(),
            ValueType::Boolean,
            FieldValue::Present(Value::Boolean(true)),
            "edge-reference-slot-invalid",
        ),
        (
            sequence.clone(),
            ValueType::Boolean,
            FieldValue::Absent,
            "edge-sequence-slot-invalid",
        ),
        (
            sequence,
            ValueType::collection(filament_exact::CollectionType::new(
                CollectionKind::Sequence,
                ValueType::Boolean,
                None,
            )),
            FieldValue::Present(Value::Collection(collection(vec![Value::Boolean(true)]))),
            "edge-reference-element-expected",
        ),
        (
            ValueType::Boolean,
            ValueType::Boolean,
            FieldValue::Present(Value::Boolean(true)),
            "edge-field-type-invalid",
        ),
    ] {
        // Each closure is genuinely admitted against its storage environment.
        // Only the checked machine's field declaration is deliberately mismatched.
        let storage = object_package(stored_type, filament_exact::Presence::Optional);
        let closure = filament_semantic_value::object_closure::ObjectClosure::new(
            storage.graph().scope().types(),
            [(reference(), vec![("edge", stored)])],
            &[],
        )
        .unwrap();
        // The stored slot is read past admission (a mismatched slot is caller
        // input that `edge_targets` refuses), so the shape sites are probed
        // on the slot itself.
        let package = object_package(expected, filament_exact::Presence::Required);
        let declared = package
            .graph()
            .scope()
            .types()
            .attributes(reference().object_type().clone())
            .unwrap()
            .iter()
            .next()
            .unwrap();
        let slot = closure
            .attribute(storage.graph().scope().types(), &reference(), &field)
            .unwrap()
            .clone();
        let fault = match CheckedMachine::slot_edge_targets(declared.field(), &slot) {
            Err(Halt::Fault(fault)) => fault,
            _ => panic!("producer was not reached: {identifier}"),
        };
        assert_eq!(fault.stage(), "S6a");
        assert_eq!(fault.invariant(), identifier);
    }
    for stored in [FieldValue::Absent, FieldValue::Null] {
        let package = object_package(reference_type.clone(), filament_exact::Presence::Optional);
        let closure = filament_semantic_value::object_closure::ObjectClosure::new(
            package.graph().scope().types(),
            [(reference(), vec![("edge", stored)])],
            &[],
        )
        .unwrap();
        let objects = ObjectEnvironment::new(closure);
        let graph = package.graph();
        let mut meter = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED);
        let m = Machine::new(
            graph.evaluator_scope(),
            graph,
            &objects,
            &mut meter,
            graph.evaluator_dispatch_tables(),
        );
        assert!(m
            .edge_targets(literal.root(), &reference(), &field)
            .unwrap_or_else(|_| panic!("optional empty edge"))
            .is_empty());
        assert!(meter.admitted_charges().is_empty());
    }
}

#[test]
#[trace("TC-917", "FR-090-AC-15", "FR-090-AC-16")]
fn ordering_lookup_and_profile_rejections_are_not_kernel_refusals() {
    let member = Value::Enum(filament_exact::EnumMember::new(
        crate::test_ids::variant_id([0xfd]),
        0,
    ));
    probe!("ordered-enumeration-variant-unresolved", m, [], {
        m.order(OrderingOperator::Less, OrderedKind::Enums, &member, &member)
            .map(|_| ())
    });
    for distinct in [false, true] {
        let declaration = filament_semantic_value::enumeration::EnumDeclaration::new(
            crate::test_ids::node_key([0xfa]),
            distinct,
            vec!["A".to_owned()],
        )
        .unwrap();
        let other = if distinct {
            filament_semantic_value::enumeration::EnumDeclaration::new(
                crate::test_ids::node_key([0xfb]),
                true,
                vec!["A".to_owned()],
            )
            .unwrap()
        } else {
            declaration.clone()
        };
        let left = declaration
            .member("A", crate::test_ids::node_key([0xfc]))
            .unwrap();
        let right = other
            .member("A", crate::test_ids::node_key([0xfd]))
            .unwrap();
        let left_value = Value::Enum(filament_exact::EnumMember::new(left.variant(), 0));
        let right_value = Value::Enum(filament_exact::EnumMember::new(right.variant(), 0));
        let mut index = EnumMemberIndex::default();
        index.record(left);
        index.record(right);
        probe!("ordered-enumeration-comparison-rejected", m, [], {
            m.enum_members = &index;
            m.order(
                OrderingOperator::Less,
                OrderedKind::Enums,
                &left_value,
                &right_value,
            )
            .map(|_| ())
        });
    }
    let payload = filament_exact::TextPayload::from_utf8(b"a").unwrap();
    let mut admission = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED);
    let mut text = |profile| {
        let kind = filament_exact::TextType::new(0, 1, profile).unwrap();
        let Outcome::Completed(text) = filament_exact::admit_text(&payload, &kind, &mut admission)
        else {
            panic!("text fixture admission");
        };
        Value::Text(text)
    };
    let left = text(filament_exact::TextProfile::UnicodeScalars);
    let right = text(filament_exact::TextProfile::BinaryUtf8);
    probe!("ordered-text-comparison-rejected", m, [], {
        m.order(OrderingOperator::Less, OrderedKind::Texts, &left, &right)
            .map(|_| ())
    });
}

#[test]
#[trace("TC-917", "FR-090-AC-16")]
fn real_required_reference_and_sequence_edges_have_the_uncharged_valid_prefix() {
    let receiver = reference();
    let reference_type = ValueType::Reference(receiver.object_type().clone());
    let sequence_type =
        filament_exact::CollectionType::new(CollectionKind::Sequence, reference_type.clone(), None);
    let sequence = filament_exact::from_admitted(
        sequence_type.clone(),
        vec![Value::Reference(receiver.clone())],
    );
    let literal = body(|_| NodeKind::Literal(CheckedLiteral(Value::Boolean(true))));
    let field = FieldRef::new(receiver.object_type().clone(), "edge");
    for (value_type, stored) in [
        (reference_type.clone(), Value::Reference(receiver.clone())),
        (ValueType::collection(sequence_type), sequence),
    ] {
        let package = object_package(value_type.clone(), filament_exact::Presence::Required);
        let graph = package.graph();
        let closure = filament_semantic_value::object_closure::ObjectClosure::new(
            graph.scope().types(),
            [(
                receiver.clone(),
                vec![("edge", FieldValue::Present(stored))],
            )],
            &[],
        )
        .unwrap();
        let objects = ObjectEnvironment::new(closure);
        let mut meter = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED);
        let mut machine = Machine::new(
            graph.evaluator_scope(),
            graph,
            &objects,
            &mut meter,
            graph.evaluator_dispatch_tables(),
        );
        let targets = machine
            .edge_targets(literal.root(), &receiver, &field)
            .unwrap_or_else(|_| panic!("admitted required edge"));
        assert_eq!(targets, vec![receiver.clone()]);
        let attribute = evaluator_body(
            vec![reference_type.clone()],
            |ids| NodeKind::Attribute {
                reference: ids[0],
                field: field.clone(),
                optional: false,
                derefed: false,
            },
            value_type,
        );
        machine.push_value(Value::Reference(receiver.clone()), false);
        machine
            .apply(attribute.root())
            .unwrap_or_else(|_| panic!("admitted attribute read"));
        match machine.pop().unwrap_or_else(|_| panic!("attribute result")) {
            Value::Reference(value) => assert_eq!(value, receiver),
            Value::Collection(value) => {
                assert!(matches!(value.elements(), [Value::Reference(value)] if value == &receiver))
            }
            _ => panic!("attribute changed its admitted value kind"),
        }
        drop(machine);
        assert!(meter.admitted_charges().is_empty());
    }
}

#[test]
#[trace(
    "TC-136",
    "FR-049-AC-2",
    "FR-049-AC-3",
    "FR-401-AC-9",
    "FR-401-AC-10",
    "TC-1191"
)]
fn an_out_of_type_stored_value_is_refused_at_the_public_call_and_evaluate_entries() {
    use super::super::{CheckedPackageEvaluation, QualifiedName};
    use filament_eval::CallFailure;
    use fsl_forms::{BinaryOperator, BuiltinType, Expression, FunctionDeclaration, TypeForm};
    use fsl_semantics::check::PackageDeclarations;
    let span = fsl_foundation::Span { start: 0, end: 0 };
    let expected =
        ValueType::Int(IntegerInterval::new(Integer::zero(), Integer::from(9_i64)).unwrap());
    let (types, model) = admitted_owner_fixture(vec![
        filament_semantic_value::declaration::FieldDeclaration::new(
            "edge",
            expected.clone(),
            filament_exact::Presence::Required,
        ),
    ]);
    let operand = || Expression::field(Expression::deref(Expression::name("receiver")), "edge");
    let expression = Expression::binary(BinaryOperator::Equal, operand(), operand());
    let mut declarations = PackageDeclarations::new(
        fsl_semantics::check::fixture_source(),
        "fixture".to_owned(),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    declarations.types = types;
    declarations.models.push(model);
    declarations.functions.push(FunctionDeclaration::new(
        "Compare",
        vec![(
            "receiver".to_owned(),
            TypeForm::builtin(BuiltinType::Reference, span)
                .with_arguments(vec![TypeForm::name("Owner", span)]),
        )],
        TypeForm::builtin(BuiltinType::Boolean, span),
        None,
        expression.clone(),
    ));
    let package = fsl_package::CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                filament_semantic_value::checking::CheckingLimits::default(),
                &crate::value::S6aRewardEvaluator,
            )
            .unwrap(),
    );
    let checked = package
        .graph()
        .check_expression(
            vec![(
                "receiver".to_owned(),
                ValueType::Reference(reference().object_type().clone()),
            )],
            &expression,
            None,
            CheckMode::Kernel,
            filament_semantic_value::checking::CheckingLimits::default(),
        )
        .unwrap();
    // Admit real storage against Integer, then read it against the separately
    // checked Int[0,9] declaration. No fault/result/cause is injected.
    let storage = object_package(ValueType::Integer, filament_exact::Presence::Required);
    for stored in [-1_i64, 1_i64] {
        let closure = filament_semantic_value::object_closure::ObjectClosure::new(
            storage.graph().scope().types(),
            [(
                reference(),
                vec![(
                    "edge",
                    FieldValue::Present(Value::Integer(Integer::from(stored))),
                )],
            )],
            &[],
        )
        .unwrap();
        let objects = ObjectEnvironment::new(closure);
        for call in [false, true] {
            let mut input_meter = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED);
            let input = if call {
                package.call(
                    &QualifiedName::unqualified("Compare").unwrap(),
                    vec![Value::Boolean(true)],
                    &objects,
                    &mut input_meter,
                )
            } else {
                package.evaluate(
                    &checked,
                    vec![Value::Boolean(true)],
                    &objects,
                    &mut input_meter,
                )
            };
            assert!(matches!(
                input,
                Err(CallFailure::Input(
                    filament_semantic_value::call::InputRefusal::WrongValueKind { .. }
                ))
            ));
            assert!(input_meter.admitted_charges().is_empty());
            let mut meter = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED);
            let arguments = vec![Value::Reference(reference())];
            let result = if call {
                package.call(
                    &QualifiedName::unqualified("Compare").unwrap(),
                    arguments,
                    &objects,
                    &mut meter,
                )
            } else {
                package.evaluate(&checked, arguments, &objects, &mut meter)
            };
            if stored < 0 {
                // QSL-1565 (FR-049-AC-2/AC-3): the stored -1 is caller input
                // outside the declared `Int[0, 9]`, so the entry refuses the
                // object environment before any charge, rather than reaching
                // the equality-source fault.
                let record = match result {
                    Err(CallFailure::Admission(failure)) => match *failure {
                        filament_eval::CallAdmissionFailure::Refused(record) => record,
                        other => panic!("an entry refusal, not {other:?}"),
                    },
                    other => panic!("an out-of-type stored value refuses at entry: {other:?}"),
                };
                assert_eq!(
                    (record.record.catalog.code(), record.record.catalog.cause()),
                    ("invalid_runtime_input", "wrong-value-kind")
                );
                assert!(meter.admitted_charges().is_empty());
                continue;
            }
            assert!(matches!(
                result.unwrap().outcome,
                filament_eval::FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true)))
            ));
            if call {
                let mut denied = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED)
                    .with_injected_denial(filament_exact::InjectedDenial {
                        point: ChargePoint::FunctionCall,
                        occurrence: std::num::NonZeroU64::new(1).unwrap(),
                    });
                let outcome = package
                    .call(
                        &QualifiedName::unqualified("Compare").unwrap(),
                        vec![Value::Reference(reference())],
                        &objects,
                        &mut denied,
                    )
                    .unwrap();
                assert!(
                    matches!(outcome.outcome, FamilyOutcome::Evaluated(Outcome::Incomplete(record))
                    if record.charge_point == ChargePoint::FunctionCall)
                );
                assert!(denied.admitted_charges().is_empty());
                for cause in [
                    filament_exact::CancelCause::Requested,
                    filament_exact::CancelCause::Deadline,
                ] {
                    let cancel = filament_exact::Cancel::new();
                    cancel.cancel(cause);
                    let mut stopped = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED)
                        .with_cancel(cancel.clone());
                    let outcome = package
                        .call(
                            &QualifiedName::unqualified("Compare").unwrap(),
                            vec![Value::Reference(reference())],
                            &objects,
                            &mut stopped,
                        )
                        .unwrap();
                    assert!(
                        matches!(outcome.outcome, FamilyOutcome::Evaluated(Outcome::Incomplete(record))
                        if record.charge_point == ChargePoint::FunctionCall)
                    );
                    assert_eq!(cancel.tripped(), Some(cause));
                    assert!(stopped.admitted_charges().is_empty());

                    // FR-401-AC-10: `call_supplied` under a run over a
                    // different, uncancelled handle gives the same located
                    // incomplete result, and leaves the run's handle alone.
                    let caller = filament_exact::Cancel::new();
                    let mut run = filament_semantic_value::supplied_stop::SuppliedRun::new(
                        filament_semantic_value::supplied_stop::SuppliedLimits::default(),
                        caller.clone(),
                    )
                    .unwrap();
                    let meter_handle = filament_exact::Cancel::new();
                    meter_handle.cancel(cause);
                    let mut supplied = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED)
                        .with_cancel(meter_handle.clone());
                    let outcome = package
                        .call_supplied(
                            &QualifiedName::unqualified("Compare").unwrap(),
                            vec![Value::Reference(reference())],
                            &objects,
                            &mut supplied,
                            &mut run,
                        )
                        .unwrap();
                    assert!(
                        matches!(outcome.outcome, FamilyOutcome::Evaluated(Outcome::Incomplete(record))
                        if record.charge_point == ChargePoint::FunctionCall)
                    );
                    assert!(supplied.admitted_charges().is_empty());
                    assert_eq!(meter_handle.tripped(), Some(cause));
                    assert_eq!(caller.tripped(), None);
                }
            }
        }
    }
}

#[test]
#[trace("TC-918", "FR-096-AC-19", "FR-096-AC-21", "FR-090-AC-17")]
fn native_integer_capacity_breach_becomes_a_typed_internal_fault() {
    let cause = filament_exact::CheckedInvariantCause::NativeIntegerCapacityBreach;
    assert!(fsl_semantics::check::received_kernel_causes().contains(&cause));
    let refusal = Refusal::CheckedInvariant { cause };
    assert_eq!(kernel_refusal_record(&refusal, None), None);
    let fault = CheckedMachine::stopped_at_depth(Stop::Refused(refusal), None, 0).unwrap_err();
    assert_eq!(fault.stage(), "S6a");
    assert_eq!(fault.invariant(), "checked-program-invariant");
    assert_eq!(fault.kernel_cause(), Some(cause));
    assert_eq!(fault.catalog_code().code(), "runtime_invariant");
}

#[test]
#[trace("TC-918", "FR-096-AC-19", "FR-090-AC-17")]
fn every_received_kernel_payload_survives_stop_and_public_fault_conversion() {
    let location = Location::root(Origin::Expression);
    for cause in fsl_semantics::check::received_kernel_causes() {
        let refusal = Refusal::CheckedInvariant { cause };
        assert_eq!(refusal.code(), None);
        assert_eq!(refusal.cause(), None);
        assert_eq!(kernel_refusal_record(&refusal, None), None);
        let mut meter = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED);
        charge_call(&mut meter).unwrap();
        let before = meter.admitted_charges().to_vec();
        for location in [None, Some(&location)] {
            let fault =
                CheckedMachine::stopped_at_depth(Stop::Refused(refusal.clone()), location, 0)
                    .unwrap_err();
            assert_eq!(fault.stage(), "S6a");
            assert_eq!(fault.invariant(), "checked-program-invariant");
            assert_eq!(fault.kernel_cause(), Some(cause));
            assert_eq!(
                fault.category(),
                filament_semantic_value::catalog::Category::InternalFailure
            );
            assert_eq!(fault.catalog_code().code(), "runtime_invariant");
            // Both public entries use map_err(CallFailure::Fault) unchanged.
            let filament_eval::CallFailure::Fault(carried) =
                filament_eval::CallFailure::Fault(fault.clone())
            else {
                panic!("public call/evaluate fault conversion changed category");
            };
            assert_eq!(carried, fault);
            assert_eq!(meter.admitted_charges(), before);
        }
    }
    let evaluation =
        CheckedMachine::stopped_at_depth(Stop::Undefined(Undefined::NoneValue), Some(&location), 0)
            .unwrap();
    assert!(matches!(
        evaluation.outcome,
        FamilyOutcome::Evaluated(Outcome::Undefined(Undefined::NoneValue))
    ));
}

#[test]
#[trace("TC-917", "FR-090-AC-15", "FR-090-AC-16")]
fn stack_extraction_and_frame_producers_report_their_own_invariants() {
    probe!("evaluation-value-stack-underflow", m, [], {
        m.pop().map(|_| ())
    });
    probe!("evaluation-value-stack-underflow", m, [], {
        m.pop_many(2).map(|_| ())
    });
    probe!("integer-value-expected", m, [], {
        m.push_value(Value::Boolean(true), false);
        m.pop_integer().map(|_| ())
    });
    probe!("boolean-value-expected", m, [], {
        m.push_value(Value::Integer(Integer::one()), false);
        m.pop_boolean().map(|_| ())
    });
    probe!("collection-value-expected", m, [], {
        m.push_value(Value::Boolean(true), false);
        m.pop_collection().map(|_| ())
    });
    probe!("rational-value-expected", m, [], {
        m.push_value(Value::Boolean(true), false);
        m.pop_rational().map(|_| ())
    });
    probe!("decimal-value-expected", m, [], {
        m.push_value(Value::Boolean(true), false);
        m.pop_decimal().map(|_| ())
    });
    for frame in [vec![], vec![vec![]]] {
        probe!("evaluation-local-slot-unresolved", m, [], {
            set_frames(m, frame);
            m.slot(0).map(|_| ())
        });
    }
    let local = body(|_| NodeKind::Local(0));
    probe!("evaluation-local-value-unbound", m, [], {
        m.push_frame(vec![None], vec![], None)
            .unwrap_or_else(|_| panic!("the unbound fixture frame admits"));
        m.eval(local.root())
    });
    probe!("evaluation-return-frame-missing", m, [], {
        m.step(Task::Return)
    });
    let root = body(|_| NodeKind::Literal(CheckedLiteral(Value::Boolean(true))));
    probe!("evaluation-return-frame-missing", m, [], {
        m.push_value(Value::Boolean(true), false);
        m.step(Task::DispatchGuard(Box::new(DispatchGuard {
            body_function: 0,
            arguments: vec![],
            failure: PreconditionFailure::new(
                "probe".to_owned(),
                "probe".to_owned(),
                ObjectReference::new(
                    crate::test_ids::universe_id([0]),
                    m.world.types().object_types().next().unwrap().key(),
                    filament_exact::ObjectId::new("receiver").unwrap(),
                ),
            ),
            node: root.root(),
            owners: Vec::new(),
            reference_origins: Vec::new(),
        })))
    });
    probe!("evaluation-branch-node-expected", m, [], {
        m.step(Task::Branch(root.root()))
    });
    probe!("evaluation-connective-node-expected", m, [], {
        m.step(Task::Short(root.root(), None))
    });
    for root in [
        body(|_| NodeKind::Literal(CheckedLiteral(Value::Boolean(true)))),
        body(|_| NodeKind::Local(0)),
        body(|ids| NodeKind::Let {
            slot: 0,
            name: "x".to_owned(),
            value: ids[0],
            body: ids[1],
        }),
        body(|ids| NodeKind::If {
            condition: ids[0],
            then: ids[1],
            otherwise: ids[1],
        }),
        body(|ids| {
            NodeKind::Connective(Connective::And, ConnectiveOrigin::Authored, ids[0], ids[1])
        }),
        body(|ids| NodeKind::Pre(ids[0])),
    ] {
        probe!("evaluation-apply-node-invalid", m, [], {
            m.apply(root.root())
        });
    }
}

#[test]
#[trace("TC-917", "FR-090-AC-16")]
fn admitted_stack_values_bound_locals_and_branch_keep_the_uncharged_valid_prefix() {
    let (package, _) = super::tests::population_function_package();
    let graph = package.graph();
    let objects = ObjectEnvironment::default();
    let mut meter = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED);
    let mut machine = Machine::new(
        graph.evaluator_scope(),
        graph,
        &objects,
        &mut meter,
        graph.evaluator_dispatch_tables(),
    );
    machine.push_value(Value::Boolean(true), false);
    assert!(matches!(
        machine.pop().unwrap_or_else(|_| panic!("pop")),
        Value::Boolean(true)
    ));
    set_values(
        &mut machine,
        vec![
            Value::Boolean(false),
            Value::Integer(Integer::one()),
            Value::Boolean(true),
        ],
    );
    let values = machine.pop_many(2).unwrap_or_else(|_| panic!("pop_many"));
    assert!(
        matches!(values.as_slice(), [Value::Integer(value), Value::Boolean(true)] if value == &Integer::one())
    );
    assert!(matches!(machine.values.as_slice(), [Value::Boolean(false)]));
    assert!(!machine
        .pop_boolean()
        .unwrap_or_else(|_| panic!("Boolean extraction")));
    machine.push_value(Value::Integer(Integer::one()), false);
    assert_eq!(
        machine
            .pop_integer()
            .unwrap_or_else(|_| panic!("Integer extraction")),
        Integer::one()
    );
    let rational = Rational::new(Integer::one(), Integer::from(2_i64)).unwrap();
    machine.push_value(Value::Rational(rational.clone()), false);
    assert_eq!(
        machine
            .pop_rational()
            .unwrap_or_else(|_| panic!("Rational extraction")),
        rational
    );
    let decimal = Decimal::new(Integer::from(125_i64), 2);
    machine.push_value(Value::Decimal(decimal.clone()), false);
    let extracted = machine
        .pop_decimal()
        .unwrap_or_else(|_| panic!("Decimal extraction"));
    assert_eq!(
        extracted.normalized().coefficient(),
        &Integer::from(125_i64)
    );
    assert_eq!(extracted.normalized().scale(), 2);
    let source = collection(vec![Value::Boolean(true)]);
    machine.push_value(Value::Collection(source.clone()), false);
    assert!(ValueArc::ptr_eq(
        &machine
            .pop_collection()
            .unwrap_or_else(|_| panic!("collection extraction")),
        &source
    ));
    machine
        .push_frame(
            vec![Some(Value::Boolean(true)), Some(Value::Boolean(false))],
            vec![false, false],
            None,
        )
        .unwrap_or_else(|_| panic!("the Boolean fixture frame admits"));
    assert!(matches!(
        machine.slot(0).unwrap_or_else(|_| panic!("bound slot")),
        Some(Value::Boolean(true))
    ));
    let local = body(|_| NodeKind::Local(0));
    machine
        .eval(local.root())
        .unwrap_or_else(|_| panic!("bound local"));
    assert!(matches!(
        machine.pop().unwrap_or_else(|_| panic!("local result")),
        Value::Boolean(true)
    ));
    let branch_expression = fsl_forms::Expression::if_then_else(
        fsl_forms::Expression::boolean(false),
        fsl_forms::Expression::boolean(true),
        fsl_forms::Expression::boolean(false),
    );
    let branch = graph
        .check_expression(
            vec![],
            &branch_expression,
            None,
            CheckMode::Kernel,
            filament_semantic_value::checking::CheckingLimits::default(),
        )
        .unwrap_or_else(|_| panic!("typed branch fixture"));
    machine.push_value(Value::Boolean(false), false);
    machine
        .step(Task::Branch(branch.root().evaluator_node()))
        .unwrap_or_else(|_| panic!("checked branch"));
    finish_tasks(&mut machine).unwrap_or_else(|_| panic!("branch result"));
    assert!(matches!(
        machine.pop().unwrap_or_else(|_| panic!("branch pop")),
        Value::Boolean(false)
    ));
    machine
        .step(Task::Return)
        .unwrap_or_else(|_| panic!("existing return frame"));
    assert!(machine.frames.is_empty());
    assert!(machine.values.is_empty());
    let literal = body(|_| NodeKind::Literal(CheckedLiteral(Value::Boolean(true))));
    let result = machine.drive(literal.root()).unwrap();
    assert!(matches!(
        result.outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true)))
    ));
    drop(machine);
    assert!(meter.admitted_charges().is_empty());
}

#[test]
#[trace("TC-917", "FR-090-AC-16")]
fn valid_required_and_optional_projection_preserves_values_without_a_charge() {
    let slot = FieldValue::Present(Value::Boolean(true));
    let required = CheckedMachine::project(
        &TypeEnvironment::default(),
        &slot,
        false,
        &ValueType::Boolean,
        false,
    )
    .unwrap_or_else(|_| panic!("required projection"));
    assert!(matches!(required, Value::Boolean(true)));
    let optional = CheckedMachine::project(
        &TypeEnvironment::default(),
        &slot,
        true,
        &ValueType::option(ValueType::Boolean),
        false,
    )
    .unwrap_or_else(|_| panic!("optional projection"));
    assert!(
        matches!(optional, Value::Option(value) if matches!(value.payload(), Some(Value::Boolean(true))))
    );
}

#[test]
#[trace("TC-917", "FR-090-AC-15", "FR-090-AC-16")]
fn application_shapes_and_constructor_rejections_reach_their_detecting_sites() {
    let bad_key = crate::test_ids::node_key([0xfe]);
    let target = DecimalType::new(
        Integer::from(-10_i64),
        Integer::from(10_i64),
        0,
        2,
        filament_exact::RoundingMode::Exact,
    )
    .unwrap();
    for (root, values, expected) in [
        (
            body(|ids| NodeKind::ConvertDecimal(ids[0], target.clone())),
            vec![Value::Boolean(true)],
            "decimal-conversion-operand-invalid",
        ),
        (
            body(|ids| {
                NodeKind::Ieee(
                    ArithmeticOperator::Add,
                    filament_exact::RoundingMode::Exact,
                    ids[0],
                    ids[1],
                )
            }),
            vec![Value::Boolean(true), Value::Boolean(true)],
            "ieee-float-value-expected",
        ),
        (
            body(|ids| NodeKind::Quantity(ArithmeticOperator::Add, ids[0], ids[1])),
            vec![Value::Boolean(true), Value::Boolean(true)],
            "quantity-value-expected",
        ),
        (
            body(|ids| NodeKind::Field {
                operand: ids[0],
                field: filament_checked::node::RecordField::new(
                    crate::test_ids::node_key([4]),
                    "x",
                ),
                optional: false,
            }),
            vec![Value::Boolean(true)],
            "field-composite-value-expected",
        ),
        (
            body(|ids| NodeKind::Present(ids[0])),
            vec![Value::Boolean(true)],
            "option-value-expected",
        ),
        (
            body(|ids| NodeKind::Value(ids[0])),
            vec![Value::Boolean(true)],
            "option-value-expected",
        ),
        (
            body(|_| NodeKind::Call {
                function: usize::MAX,
                arguments: vec![],
            }),
            vec![],
            "evaluation-callable-unresolved",
        ),
        (
            body(|ids| NodeKind::Tuple {
                declaration: bad_key.clone(),
                arguments: vec![ids[0]],
            }),
            vec![Value::Boolean(true)],
            "tuple-construction-rejected",
        ),
        (
            body(|_| NodeKind::Record {
                declaration: bad_key,
                slots: vec![],
            }),
            vec![],
            "record-declaration-unresolved",
        ),
        (
            body(|ids| NodeKind::Flatten(ids[0])),
            vec![],
            "flatten-collection-result-expected",
        ),
        (
            body(|ids| NodeKind::AllInstances { population: ids[0] }),
            vec![Value::Boolean(true)],
            "query-population-value-expected",
        ),
        (
            body(|ids| NodeKind::Lookup {
                population: ids[0],
                reference: ids[1],
                absence: filament_semantic_value::absence::AbsenceMode::Empty,
            }),
            vec![Value::Boolean(true), Value::Boolean(true)],
            "query-population-value-expected",
        ),
        (
            body(|ids| NodeKind::Dispatch {
                receiver: ids[0],
                operation: 0,
                table: 0,
                arguments: vec![],
            }),
            vec![Value::Boolean(true)],
            "dispatch-reference-value-expected",
        ),
    ] {
        probe!(expected, m, [], {
            set_values(m, values);
            m.apply(root.root())
        });
    }
    let root = evaluator_body(
        vec![ValueType::Boolean],
        |ids| NodeKind::Flatten(ids[0]),
        ValueType::collection(filament_exact::CollectionType::new(
            CollectionKind::Sequence,
            ValueType::Boolean,
            None,
        )),
    );
    probe!(
        "flatten-inner-collection-expected",
        m,
        [ChargePoint::CollectionVisit],
        {
            m.push_value(
                Value::Collection(collection(vec![Value::Boolean(true)])),
                false,
            );
            m.apply(root.root())
        }
    );
    let (package, _) = super::tests::population_function_package();
    earlier_charge_controls(
        &package,
        &ObjectEnvironment::default(),
        ChargePoint::CollectionVisit,
        |m| {
            m.push_value(
                Value::Collection(collection(vec![Value::Boolean(true)])),
                false,
            );
            m.apply(root.root())
        },
    );
    let root = body(|ids| NodeKind::AllInstances { population: ids[0] });
    probe!("query-population-type-expected", m, [], {
        // Use a genuine binding identity; failure precedes population resolution.
        let binding = super::tests::population_binding(Some(3));
        m.push_value(Value::Population(binding.population_id()), false);
        m.apply(root.root())
    });
}

#[test]
#[trace("TC-917", "FR-090-AC-15", "FR-090-AC-16")]
fn projection_and_ordering_shape_faults_keep_their_original_channels() {
    let slot = FieldValue::Present(Value::Integer(Integer::one()));
    probe!("field-option-payload-rejected", m, [], {
        let _ = m;
        CheckedMachine::project(
            &TypeEnvironment::default(),
            &slot,
            true,
            &ValueType::option(ValueType::Boolean),
            false,
        )
        .map(|_| ())
    });
    for slot in [FieldValue::Absent, FieldValue::Null] {
        probe!("field-projection-shape-invalid", m, [], {
            let _ = m;
            CheckedMachine::project(
                &TypeEnvironment::default(),
                &slot,
                false,
                &ValueType::Boolean,
                false,
            )
            .map(|_| ())
        });
        let control = CheckedMachine::project(
            &TypeEnvironment::default(),
            &slot,
            true,
            &ValueType::option(ValueType::Boolean),
            false,
        );
        assert!(matches!(control, Ok(Value::Option(option)) if option.payload().is_none()));
    }
    probe!("ordered-operand-kind-invalid", m, [], {
        m.order(
            OrderingOperator::Less,
            OrderedKind::Integers,
            &Value::Boolean(true),
            &Value::Boolean(false),
        )
        .map(|_| ())
    });
}

/// FR-359-AC-10: an optional field projects a payload that conforms to the
/// field's record type, keeping its own type; a payload that does not still
/// reports `field-option-payload-rejected`.
#[test]
#[trace("FR-359-AC-10", "TC-1002")]
fn a_conforming_option_payload_projects_and_an_unrelated_one_is_rejected() {
    use filament_semantic_value::declaration::{CompositeDeclaration, FieldDeclaration};
    let [money, taxed, fee] = [1, 2, 3].map(|byte| crate::test_ids::node_key([byte]));
    let record = |key, name: &str, supertypes: Vec<filament_exact::NodeKey>| {
        CompositeDeclaration::new(
            key,
            name,
            CompositeShape::Record(vec![FieldDeclaration::new(
                "amount",
                ValueType::Integer,
                filament_exact::Presence::Required,
            )]),
        )
        .with_supertypes(supertypes)
    };
    let types = TypeEnvironment::new(
        [
            record(money.clone(), "Money", vec![]),
            record(taxed.clone(), "TaxedMoney", vec![money.clone()]),
            record(fee.clone(), "Fee", vec![]),
        ],
        [],
    )
    .unwrap();
    let value = |key| {
        types
            .record(
                key,
                vec![(
                    "amount",
                    FieldValue::Present(Value::Integer(Integer::one())),
                )],
            )
            .unwrap()
    };
    let payload = ValueType::option(ValueType::Composite(money));
    let child = CheckedMachine::project(
        &types,
        &FieldValue::Present(value(taxed.clone())),
        true,
        &payload,
        false,
    )
    .ok()
    .expect("a conforming payload projects");
    let Value::Option(option) = child else {
        panic!("an option");
    };
    assert_eq!(
        format!("{:?}", option.payload()),
        format!("{:?}", Some(&value(taxed)))
    );
    probe!("field-option-payload-rejected", m, [], {
        let _ = m;
        CheckedMachine::project(
            &types,
            &FieldValue::Present(value(fee)),
            true,
            &payload,
            false,
        )
        .map(|_| ())
    });
}

#[test]
#[trace("TC-917", "FR-090-AC-15", "FR-090-AC-16")]
fn iteration_resume_finish_and_stop_reporting_reach_distinct_producers() {
    let literal = body(|_| NodeKind::Literal(CheckedLiteral(Value::Boolean(true))));
    probe!("iteration-node-invalid", m, [], {
        m.start_iteration(literal.root())
    });
    probe!("iteration-node-invalid", m, [], {
        let mut i = iteration(literal.root());
        i.state.awaiting = true;
        i.state.next = 1;
        m.push_value(Value::Boolean(true), false);
        m.iterate(i)
    });
    probe!(
        "iteration-node-invalid",
        m,
        [ChargePoint::CollectionVisit],
        { m.iterate(iteration(literal.root())) }
    );
    let (package, _) = super::tests::population_function_package();
    earlier_charge_controls(
        &package,
        &ObjectEnvironment::default(),
        ChargePoint::CollectionVisit,
        |m| m.iterate(iteration(literal.root())),
    );
    probe!("iteration-node-invalid", m, [], {
        m.finish(*iteration(literal.root()))
    });
    probe!("query-stop-node-expected", m, [], {
        claim_level(m);
        m.note_stop(&iteration(literal.root()))
    });
    for visit in [Visit::Filter, Visit::Forall, Visit::Exists, Visit::Count] {
        let root = body(|ids| NodeKind::Query {
            visit,
            slot: 0,
            name: "x".to_owned(),
            source: ids[0],
            body: ids[1],
        });
        let wrong = Value::Integer(Integer::one());
        probe!("query-body-value-invalid", m, [], {
            let mut i = iteration(root.root());
            i.state.awaiting = true;
            i.state.next = 1;
            m.push_value(wrong, false);
            m.iterate(i)
        });
    }
    let sum = body(|ids| NodeKind::Query {
        visit: Visit::Sum,
        slot: 0,
        name: "x".to_owned(),
        source: ids[0],
        body: ids[1],
    });
    probe!("sum-accumulator-value-invalid", m, [], {
        let mut i = iteration(sum.root());
        i.state.awaiting = true;
        i.state.next = 1;
        i.state.accumulator = Some(Value::Boolean(true));
        m.push_value(Value::Integer(Integer::one()), false);
        m.iterate(i)
    });
    let fold = body(|ids| NodeKind::Fold {
        accumulator: 0,
        binder: 1,
        accumulator_name: "acc".to_owned(),
        binder_name: "x".to_owned(),
        source: ids[0],
        step: ids[1],
        identity: Some(ids[0]),
    });
    probe!(
        "fold-accumulator-missing",
        m,
        [ChargePoint::CollectionVisit],
        { m.iterate(iteration(fold.root())) }
    );
    earlier_charge_controls(
        &package,
        &ObjectEnvironment::default(),
        ChargePoint::CollectionVisit,
        |m| m.iterate(iteration(fold.root())),
    );
    probe!("fold-accumulator-missing", m, [], {
        m.finish(*iteration(fold.root()))
    });
    let query = body(|ids| NodeKind::Query {
        visit: Visit::Map,
        slot: 0,
        name: "x".to_owned(),
        source: ids[0],
        body: ids[1],
    });
    for next in [0, 2] {
        probe!("iteration-source-position-invalid", m, [], {
            let mut i = iteration(query.root());
            i.state.awaiting = true;
            i.state.next = next;
            m.push_value(Value::Boolean(true), false);
            m.iterate(i)
        });
        probe!("query-stop-position-invalid", m, [], {
            claim_level(m);
            let mut i = iteration(query.root());
            i.state.next = next;
            m.note_stop(&i)
        });
    }
    for visit in [Visit::Map, Visit::Filter] {
        let root = body(|ids| NodeKind::Query {
            visit,
            slot: 0,
            name: "x".to_owned(),
            source: ids[0],
            body: ids[1],
        });
        probe!("query-collection-result-expected", m, [], {
            m.finish(*iteration(root.root()))
        });
    }
}

#[test]
#[trace("TC-917", "FR-090-AC-16")]
fn scalar_query_resume_retains_the_valid_result_and_preserves_earlier_stops() {
    let (package, _) = super::tests::population_function_package();
    let graph = package.graph();
    let objects = ObjectEnvironment::default();
    for (visit, result) in [
        (Visit::Forall, Value::Boolean(false)),
        (Visit::Exists, Value::Boolean(true)),
        (Visit::Count, Value::Boolean(true)),
        (Visit::Sum, Value::Integer(Integer::one())),
    ] {
        let source_type = ValueType::collection(filament_exact::CollectionType::new(
            CollectionKind::Sequence,
            ValueType::Boolean,
            None,
        ));
        let result_type = match visit {
            Visit::Count | Visit::Sum => ValueType::Integer,
            _ => ValueType::Boolean,
        };
        let operand_type = if visit == Visit::Sum {
            ValueType::Integer
        } else {
            ValueType::Boolean
        };
        let root = evaluator_body(
            vec![source_type, operand_type],
            |ids| NodeKind::Query {
                visit,
                slot: 0,
                name: "x".to_owned(),
                source: ids[0],
                body: ids[1],
            },
            result_type,
        );
        let mut meter = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED);
        let mut machine = Machine::new(
            graph.evaluator_scope(),
            graph,
            &objects,
            &mut meter,
            graph.evaluator_dispatch_tables(),
        );
        let mut pending = iteration(root.root());
        pending.state.awaiting = true;
        pending.state.next = 1;
        machine.iterations = 1;
        machine.push_value(result.clone(), false);
        machine
            .iterate(pending)
            .unwrap_or_else(|_| panic!("valid scalar query resume"));
        assert_eq!(machine.iterations, 0);
        assert!(machine.tasks.is_empty());
        match visit {
            Visit::Forall => assert!(matches!(machine.values.as_slice(), [Value::Boolean(false)])),
            Visit::Exists => assert!(matches!(machine.values.as_slice(), [Value::Boolean(true)])),
            Visit::Count | Visit::Sum => assert!(matches!(machine.values.as_slice(),
                [Value::Integer(value)] if value == &Integer::one())),
            _ => panic!("unselected query visit"),
        }
        drop(machine);
        assert_eq!(
            admitted_charge_points(&meter),
            [ChargePoint::CollectionResultRetain]
        );
        earlier_charge_controls(
            &package,
            &objects,
            ChargePoint::CollectionResultRetain,
            |machine| {
                let mut pending = iteration(root.root());
                pending.state.awaiting = true;
                pending.state.next = 1;
                machine.iterations = 1;
                machine.push_value(result.clone(), false);
                machine.iterate(pending)
            },
        );
    }
}

#[test]
#[trace("TC-917", "FR-090-AC-16")]
fn fold_resume_and_finish_retain_the_real_accumulator_and_earlier_stop() {
    fn run<'a>(
        machine: &mut CheckedMachine<'a, '_>,
        node: CheckedNode<'a>,
        resume: bool,
    ) -> Result<(), Halt> {
        let mut pending = iteration(node);
        pending.state.next = 1;
        pending.state.accumulator = Some(Value::Boolean(!resume));
        machine.iterations = 1;
        if resume {
            pending.state.awaiting = true;
            machine.push_value(Value::Boolean(true), false);
            machine.iterate(pending)
        } else {
            machine.finish(*pending)
        }
    }
    let (package, _) = super::tests::population_function_package();
    let graph = package.graph();
    let objects = ObjectEnvironment::default();
    let source_type = ValueType::collection(filament_exact::CollectionType::new(
        CollectionKind::Sequence,
        ValueType::Boolean,
        None,
    ));
    let root = evaluator_body(
        vec![source_type, ValueType::Boolean, ValueType::Boolean],
        |ids| NodeKind::Fold {
            accumulator: 0,
            binder: 1,
            accumulator_name: "acc".to_owned(),
            binder_name: "x".to_owned(),
            source: ids[0],
            step: ids[1],
            identity: Some(ids[2]),
        },
        ValueType::Boolean,
    );
    for resume in [false, true] {
        let mut meter = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED);
        let mut machine = Machine::new(
            graph.evaluator_scope(),
            graph,
            &objects,
            &mut meter,
            graph.evaluator_dispatch_tables(),
        );
        run(&mut machine, root.root(), resume).unwrap_or_else(|_| panic!("valid fold accumulator"));
        assert!(matches!(machine.values.as_slice(), [Value::Boolean(true)]));
        assert_eq!(machine.iterations, 0);
        assert!(machine.tasks.is_empty());
        drop(machine);
        assert_eq!(
            admitted_charge_points(&meter),
            [ChargePoint::CollectionResultRetain]
        );
        assert_eq!(meter.consumed(filament_exact::LimitKind::ResultUnits), 1);
        earlier_charge_controls(
            &package,
            &objects,
            ChargePoint::CollectionResultRetain,
            |machine| run(machine, root.root(), resume),
        );
    }
}

#[test]
#[trace("TC-917", "FR-090-AC-18")]
fn record_present_value_branch_has_a_local_count_and_zip_proof() {
    let source: String = include_str!("../evaluate.rs")
        .chars()
        .filter(|c| !c.is_whitespace())
        .collect();
    let record = source
        .split("NodeKind::Record{declaration,slots}=>")
        .nth(1)
        .expect("record detecting producer")
        .split("NodeKind::Collection{")
        .next()
        .unwrap();
    // The evaluator pops exactly the present slots' values and hands them to
    // the shared construction, whose count and zip carry the proof.
    assert!(record.contains("self.pop_many(present_slots(slots))?"));
    assert!(record.contains("construct_record(self.world.types(),declaration,slots,values)"));
    let shared: String = include_str!("../../composite.rs")
        .chars()
        .filter(|c| !c.is_whitespace())
        .collect();
    assert!(shared.contains(".filter(|slot|matches!(slot,RecordSlot::Present(_)))"));
    assert!(shared.contains(".count()"));
    assert!(shared.contains("slots.iter().zip(declared)"));
    assert!(shared.contains("values.next().ok_or(CompositeFault::RecordPresentValueMissing)"));
    assert!(shared.contains("RecordPresentValueMissing=>\"record-present-value-missing\""));
    let pop_many = source
        .split("fnpop_many_forwarded(")
        .nth(1)
        .unwrap()
        .split("fnpop_integer")
        .next()
        .unwrap();
    assert!(pop_many.contains("checked_sub(count)"));
    assert!(pop_many.contains("self.values.split_off(start)"));
    // pop_many supplies exactly present values or stops earlier; zip visits
    // only a prefix of slots and consumes one value per Present slot.
    // Thus the defensive values.next() failure has no executable fixture.
}

/// Run `$step` as one evaluation step of a machine that tracks binder owners
/// and evaluate to the owner of `$slot` afterwards.
macro_rules! slot_owner_after_step {
    ($slots:expr, $slot:expr, |$m:ident| $step:expr) => {{
        let (package, _) = super::tests::population_function_package();
        let graph = package.graph();
        let objects = ObjectEnvironment::default();
        let mut meter = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED);
        let mut machine = Machine::new(
            graph.evaluator_scope(),
            graph,
            &objects,
            &mut meter,
            graph.evaluator_dispatch_tables(),
        );
        machine.owners = Some(Owners::default());
        machine
            .push_frame(
                vec![None; $slots],
                Vec::new(),
                Some(vec![Owner::None; $slots]),
            )
            .unwrap_or_else(|_| panic!("the absent fixture slots admit"));
        if let Some(owners) = machine.owners.as_mut() {
            owners.begin_step();
        }
        machine.iterations = 1;
        let $m = &mut machine;
        $step.unwrap_or_else(|_| panic!("the iteration step runs"));
        machine
            .owners
            .as_ref()
            .map_or(Owner::None, |owners| owners.slot($slot))
    }};
}

#[test]
#[trace("FR-520-AC-11", "TC-1315")]
fn a_query_binds_each_element_to_the_owner_of_its_source() {
    let query = body(|ids| NodeKind::Query {
        visit: Visit::Exists,
        slot: 0,
        name: "x".to_owned(),
        source: ids[0],
        body: ids[1],
    });
    let owner = slot_owner_after_step!(2, 0, |m| {
        let mut pending = iteration(query.root());
        pending.source_owner = Owner::Binder(7);
        pending.owner = Owner::Binder(7);
        m.iterate(pending)
    });
    assert_eq!(owner, Owner::Binder(7));
}

#[test]
#[trace("FR-520-AC-11", "TC-1315")]
fn a_fold_binds_its_accumulator_and_element_to_the_owner_of_its_source() {
    let fold = body(|ids| NodeKind::Fold {
        accumulator: 0,
        binder: 1,
        accumulator_name: "acc".to_owned(),
        binder_name: "x".to_owned(),
        source: ids[0],
        step: ids[1],
        identity: Some(ids[0]),
    });
    for slot in [0, 1] {
        let owner = slot_owner_after_step!(2, slot, |m| {
            let mut pending = iteration(fold.root());
            pending.source_owner = Owner::Binder(7);
            pending.owner = Owner::Binder(7);
            pending.state.accumulator = Some(Value::Boolean(true));
            m.iterate(pending)
        });
        assert_eq!(owner, Owner::Binder(7), "slot {slot}");
    }
}

#[test]
#[trace("FR-520-AC-11", "TC-1315")]
fn a_seq_binds_each_integer_to_the_owner_of_its_bounds() {
    let seq = body(|ids| NodeKind::Seq {
        slot: 0,
        name: "x".to_owned(),
        low: ids[0],
        high: ids[1],
        body: ids[1],
    });
    let owner = slot_owner_after_step!(2, 0, |m| {
        m.iterate_seq(Box::new(SeqIteration {
            node: seq.root(),
            state: Sequence {
                next: Integer::zero(),
                high: Integer::one(),
                awaiting: false,
                results: Vec::new(),
            },
            source_owner: Owner::Binder(7),
            owner: Owner::Binder(7),
        }))
    });
    assert_eq!(owner, Owner::Binder(7));
}

/// A result of the previous body, owned by a binder other than the source's,
/// is on the stack: the machine tracks owners and the step has just begun.
fn push_other_binders_result<'a, N: NodeSource<'a>>(m: &mut Machine<'a, '_, N>, result: Value) {
    if let Some(owners) = m.owners.as_mut() {
        owners.absorb(Owner::Binder(9));
    }
    m.push_value(result, false);
    if let Some(owners) = m.owners.as_mut() {
        owners.begin_step();
    }
}

#[test]
#[trace("FR-520-AC-11", "TC-1315")]
fn a_query_element_after_the_first_keeps_its_source_owner_not_the_merged_results() {
    let query = body(|ids| NodeKind::Query {
        visit: Visit::Exists,
        slot: 0,
        name: "x".to_owned(),
        source: ids[0],
        body: ids[1],
    });
    let owner = slot_owner_after_step!(2, 0, |m| {
        let mut pending = iteration(query.root());
        pending.state.source = collection(vec![Value::Boolean(true), Value::Boolean(true)]);
        pending.source_owner = Owner::Binder(7);
        pending.owner = Owner::Binder(7);
        pending.state.awaiting = true;
        pending.state.next = 1;
        push_other_binders_result(m, Value::Boolean(false));
        m.iterate(pending)
    });
    assert_eq!(owner, Owner::Binder(7));
}

#[test]
#[trace("FR-520-AC-11", "TC-1315")]
fn a_fold_element_after_the_first_keeps_its_source_owner_and_the_accumulator_takes_the_merge() {
    let fold = body(|ids| NodeKind::Fold {
        accumulator: 0,
        binder: 1,
        accumulator_name: "acc".to_owned(),
        binder_name: "x".to_owned(),
        source: ids[0],
        step: ids[1],
        identity: Some(ids[0]),
    });
    for (slot, expected) in [(0, Owner::Mixed), (1, Owner::Binder(7))] {
        let owner = slot_owner_after_step!(2, slot, |m| {
            let mut pending = iteration(fold.root());
            pending.state.source = collection(vec![Value::Boolean(true), Value::Boolean(true)]);
            pending.source_owner = Owner::Binder(7);
            pending.owner = Owner::Binder(7);
            pending.state.accumulator = Some(Value::Boolean(true));
            pending.state.awaiting = true;
            pending.state.next = 1;
            push_other_binders_result(m, Value::Boolean(true));
            m.iterate(pending)
        });
        assert_eq!(owner, expected, "slot {slot}");
    }
}

#[test]
#[trace("FR-520-AC-11", "TC-1315")]
fn a_seq_integer_after_the_first_keeps_its_bounds_owner_not_the_merged_results() {
    let seq = body(|ids| NodeKind::Seq {
        slot: 0,
        name: "x".to_owned(),
        low: ids[0],
        high: ids[1],
        body: ids[1],
    });
    let owner = slot_owner_after_step!(2, 0, |m| {
        push_other_binders_result(m, Value::Boolean(true));
        m.iterate_seq(Box::new(SeqIteration {
            node: seq.root(),
            state: Sequence {
                next: Integer::one(),
                high: Integer::one().add(&Integer::one()),
                awaiting: true,
                results: Vec::new(),
            },
            source_owner: Owner::Binder(7),
            owner: Owner::Binder(7),
        }))
    });
    assert_eq!(owner, Owner::Binder(7));
}

#[test]
#[trace("FR-520-AC-11", "TC-1315")]
fn a_dispatched_call_binds_the_receivers_owner_to_its_callee_frames() {
    use filament_checked::model::dispatch::DispatchCandidate;
    let objects = ObjectEnvironment::default();
    let receiver = reference();
    let node = evaluator_body(
        vec![ValueType::Reference(receiver.object_type().clone())],
        |ids| NodeKind::Dispatch {
            receiver: ids[0],
            operation: 0,
            table: 0,
            arguments: vec![],
        },
        ValueType::Boolean,
    );
    for guarded in [true, false] {
        let package = checked_dispatch_package_with_candidate(DispatchCandidate {
            body: 0,
            precondition: guarded.then_some(1),
            precondition_clauses: guarded.then_some(1).into_iter().collect(),
        });
        let graph = package.graph();
        let mut meter = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED);
        let mut machine = Machine::new(
            graph.evaluator_scope(),
            graph,
            &objects,
            &mut meter,
            graph.evaluator_dispatch_tables(),
        );
        machine.owners = Some(Owners::default());
        if let Some(owners) = machine.owners.as_mut() {
            owners.begin_step();
            owners.absorb(Owner::Binder(3));
        }
        machine.push_value(Value::Reference(receiver.clone()), false);
        if let Some(owners) = machine.owners.as_mut() {
            owners.begin_step();
        }
        machine
            .apply(node.root())
            .unwrap_or_else(|_| panic!("linked dispatch"));
        let owner_of_top_frame = |machine: &CheckedMachine<'_, '_>| {
            machine
                .owners
                .as_ref()
                .map_or(Owner::None, |owners| owners.slot(0))
        };
        assert_eq!(
            owner_of_top_frame(&machine),
            Owner::Binder(3),
            "the frame the dispatch pushes, guarded: {guarded}"
        );
        let mut guard_steps = 0;
        while let Some(task) = machine.tasks.pop() {
            let is_guard = matches!(task, Task::DispatchGuard(_));
            if let Some(owners) = machine.owners.as_mut() {
                owners.begin_step();
            }
            machine
                .step(task)
                .unwrap_or_else(|_| panic!("linked callable bodies"));
            if is_guard {
                guard_steps += 1;
                assert_eq!(
                    owner_of_top_frame(&machine),
                    Owner::Binder(3),
                    "the body frame the guard pushes"
                );
            }
        }
        assert_eq!(guard_steps, usize::from(guarded));
    }
}
