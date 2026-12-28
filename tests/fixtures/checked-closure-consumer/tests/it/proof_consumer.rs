// SPDX-License-Identifier: AGPL-3.0-or-later
//! A separate crate acquires the original checked proof input through FSL.

use filament_contract_model::{
    read_checked_package, CheckedNodeKind, CheckedOccurrenceRole, CheckedPackageDispatchResult,
    CheckedPackageReadLimits, CheckedPackageV2, CheckedTerm, FunctionForm, RequirementRecord,
    SelectedExactIdentities,
};
use filament_exact::{
    form_collection, from_admitted_map, from_admitted_slots, Cancel, FieldValue, Integer, NodeKey,
    PopulationId, StorageBudget, StorageClass, Value, ValueLimits, ValueType,
};
use filament_semantic_value::checking::CheckMode;
use fsl_proof_ir::goal::{EvidenceIdentity, Goal, GoalKind, GoalValue};
use fsl_proof_ir::inventory::ProofTool;
use fsl_proof_ir::rule::RuleKind;
use fsl_proof_ir::shape::{
    AdmittedUnitWorld, Declarations, DeclaredField, FieldInput, Nominal, Presence,
    ProductDeclaration, ReferenceDomain, Shape, Size,
};
use fsl_proof_ir::term::{
    checked_function_parts, original_operation, original_reads, prepare_member, BoundId, Bounds,
    CheckedOperation, DiagnosticCode, Encoding, Eval, Invocation, MemberOrigin, MemberSource,
    Occurrence, Op, Phase, PhysicalPlan, Program, ProgramId, ProofRefusal, ReadSite, Receipt,
    Representation, RepresentationValidity, Resolved,
};
use fsl_proof_ir::transport::{
    admit, decode, FieldState, Occurrence as ValueOccurrence, TransportError,
};
use fsl_proof_ir::visit::{walk, Edge, Event};
use fsl_replay::spine::{self, ParseRequest, SpineLimits, UnitCheckOptions};
use fsl_replay::{
    acquire_checked_closure, CheckedClosureCompilation, CompileUnit, DefinitionRole, ReplayLimits,
    SourceIdentity, StageLimits,
};
use ix_trace_rs::trace;

const SOURCE: &str = r#"
language "ix:native" edition "1-draft";
profile P = "filament.model.complete/v1";
model Config = "example/config-version";
record Payload { flags: Map<Boolean, Sequence<Boolean>[0, 1]>[0, 2]; }
function inspect using P(input: Payload): Boolean pure { true }
abstraction Link using P {
  operation Config::ConfigVersion::attemptUpdate to "contract_subject::label" receiver "self" () result means Boolean;
}
post Check using P on Config::ConfigVersion::attemptUpdate { result }
"#;

mod contract_subject {
    pub struct Item {
        pub version_number: u64,
    }

    pub fn label(item: &Item) -> bool {
        item.version_number == 1
    }
}

type Abi = fn(&contract_subject::Item) -> bool;
const SNAPSHOT: &str = include_str!("proof_consumer.rs");
const DOMAIN: &[u8] =
    include_bytes!("../../../../../examples/config-version/model.semantic-ir.json");

struct FixtureResolution<'a> {
    operation: CheckedOperation<'a>,
    invoke: Abi,
}

impl<'a> FixtureResolution<'a> {
    fn admit(operation: CheckedOperation<'a>, snapshot: &str, invoke: Abi) -> Option<Self> {
        let binding = operation.binding()?;
        (snapshot == SNAPSHOT
            && std::ptr::fn_addr_eq(invoke, contract_subject::label as Abi)
            && binding
                .function
                .iter()
                .map(AsRef::<str>::as_ref)
                .eq(["contract_subject", "label"]))
        .then_some(Self { operation, invoke })
    }
}

struct OriginalMember<'a> {
    occurrence: Occurrence<'a>,
    rule: RuleKind,
    selected: MemberOrigin<'a>,
    types: &'a OriginalTypes<'a>,
    bounds: Bounds,
    reads: Vec<ReadSite<'a>>,
    invocation: Invocation<'a, &'a str, Abi>,
}

impl<'a> MemberSource<'a, &'a str, Abi> for OriginalMember<'a> {
    type Declarations = OriginalTypes<'a>;

    fn declarations(&self) -> &Self::Declarations {
        self.types
    }

    fn selection(&self) -> Option<MemberOrigin<'a>> {
        Some(self.selected)
    }

    fn original(&self) -> Occurrence<'a> {
        self.occurrence
    }
    fn kind(&self) -> RuleKind {
        self.rule
    }
    fn bounds(&self) -> &Bounds {
        &self.bounds
    }
    fn reads(&self) -> &[ReadSite<'a>] {
        &self.reads
    }
    fn invocation(&self) -> &Invocation<'a, &'a str, Abi> {
        &self.invocation
    }
}

struct OriginalTypes<'a> {
    identities: &'a SelectedExactIdentities,
    nominal: Option<(&'a NodeKey, Nominal<'a>, Option<FixtureTypeLoan<'a>>)>,
    quantity_scope: Option<&'a AdmittedUnitWorld<'a>>,
}

struct FixtureTypeLoan<'a> {
    package: &'a CheckedPackageV2,
    subject: &'a filament_contract_model::CheckedNodeId,
    domain: &'a ValueType,
}

impl<'a> Declarations<'a> for OriginalTypes<'a> {
    fn exact_identities(&self) -> &SelectedExactIdentities {
        self.identities
    }
    fn quantity_scope(&self, _package: &'a CheckedPackageV2) -> Option<&'a AdmittedUnitWorld<'a>> {
        self.quantity_scope
    }
    fn query_binders(
        &self,
        original: Occurrence<'a>,
        query: &'a CheckedTerm,
        bounds: &filament_exact::Bounds,
        storage: &StorageBudget,
    ) -> Result<fsl_proof_ir::shape::QueryBinders<'a>, ProofRefusal<'a>> {
        fsl_package::original_query_binders(original, query, bounds, storage)
    }
    fn nominal(&self, key: &NodeKey) -> Option<Nominal<'a>> {
        self.nominal
            .as_ref()
            .and_then(|(original, nominal, _)| (key == *original).then_some(*nominal))
    }
    fn inferred_type(
        &self,
        package: &'a CheckedPackageV2,
        subject: &filament_contract_model::CheckedNodeId,
    ) -> Option<&'a ValueType> {
        let (_, _, Some(loan)) = self.nominal.as_ref()? else {
            return None;
        };
        (std::ptr::eq(loan.package, package)
            && std::ptr::eq(
                package.structural_key(subject)?,
                package.structural_key(loan.subject)?,
            ))
        .then_some(loan.domain)
    }
    fn reference(
        &self,
        _: fsl_proof_ir::shape::DomainSite<'_, 'a>,
    ) -> Result<Option<ReferenceDomain<'a>>, fsl_proof_ir::term::ProofRefusal<'a>> {
        Ok(None)
    }

    fn population(
        &self,
        _: fsl_proof_ir::shape::DomainSite<'_, 'a>,
    ) -> Result<Option<(&'a ValueType, &'a PopulationId)>, fsl_proof_ir::term::ProofRefusal<'a>>
    {
        Ok(None)
    }
}

struct BackendPlan<'a> {
    program: &'a Program<'a>,
    goal: EvidenceIdentity,
    tool: ProofTool,
    shape_path: Vec<&'static str>,
    reads: [Representation; 1],
    bound: Vec<BoundId>,
    resolved: Option<&'a FixtureResolution<'a>>,
}

impl<'a> PhysicalPlan for BackendPlan<'a> {
    type Source = OriginalMember<'a>;
    type Agreement = ();
    type Invocation = FixtureResolution<'a>;
    fn program(&self) -> ProgramId {
        self.program.id()
    }
    fn backend(&self) -> ProofTool {
        self.tool
    }
    fn invocation(&self) -> Option<(CheckedOperation<'_>, &Self::Invocation)> {
        self.resolved.map(|resolved| (resolved.operation, resolved))
    }

    fn encodings(&self) -> &[Encoding<'_, Self::Agreement>] {
        &[]
    }
    fn layout(&self) -> &[Representation] {
        &self.reads
    }
    fn unwind(&self) -> &[BoundId] {
        &self.bound
    }
    fn lemmas(&self) -> &[Receipt] {
        &[]
    }
}

fn execution() -> (filament_exact::Bounds, StorageBudget) {
    let bounds = filament_exact::Bounds::new(
        ValueLimits {
            integer_bits: 1_000,
            decimal_digits: 1_000,
            scale_expansion: 1_000,
            text_input_bytes: 1_000,
            text_scalars: 1_000,
            normalized_scalars: 1_000,
            unit_edges: 1_000,
            value_occurrences: 1_000,
        },
        Cancel::new(),
    );
    let storage = StorageBudget::new(StorageClass::Builder, 200_000_000);
    (bounds, storage)
}

fn compile_fixture(
    source: &str,
    model: Option<&[u8]>,
    bounds: &filament_exact::Bounds,
    storage: &StorageBudget,
) -> CheckedClosureCompilation {
    let exec = fsl_foundation::exec::Exec::route_root(
        bounds,
        fsl_foundation::exec::StorageOwner::new(storage.clone(), "storage.builder_bytes"),
    );
    let models = fsl_model_intake::package_input(model, bounds, storage).unwrap();
    acquire_checked_closure(
        CompileUnit {
            source: SourceIdentity::new("consumer", "linked.native"),
            package_name: "linked".to_owned(),
            path: "linked.native",
            bytes: source.as_bytes(),
        },
        &models,
        &Default::default(),
        StageLimits::default(),
        ReplayLimits::default(),
        &exec,
    )
    .expect("compile the original proof fixture")
}

fn read_fixture(
    compilation: &CheckedClosureCompilation,
    model: Option<&[u8]>,
) -> Box<CheckedPackageV2> {
    let emitted = compilation.package();
    let mut evidence = emitted.evidence().clone();
    if let Some(model) = model {
        evidence
            .insert_domain_package_document("example/config-version", model)
            .expect("supply the original selected model to the strict reader");
    }
    match read_checked_package(
        emitted.package().bytes(),
        CheckedPackageReadLimits::bounded(),
        &evidence,
    ) {
        CheckedPackageDispatchResult::AdmittedV2(package) => package,
        other => panic!("strict package read: {other:?}"),
    }
}

#[test]
#[trace("FSpec-FR-840-AC-2", "FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn compiled_linked_program_has_one_call_and_one_owned_result_goal() {
    let (bounds, storage) = execution();
    let compilation = compile_fixture(SOURCE, Some(DOMAIN), &bounds, &storage);
    let emitted = compilation.package();
    let package = read_fixture(&compilation, Some(DOMAIN));
    let (requirement, occurrence) = package
        .requirement_items()
        .iter()
        .find_map(|row| {
            let occurrence = Occurrence::from_checked(&package, &row.claim, &row.occurrence)?;
            (row.occurrence.role == CheckedOccurrenceRole::Claim
                && matches!(row.record, Some(RequirementRecord::OperationContract(_))))
            .then_some((row, occurrence))
        })
        .expect("original postcondition row");
    let frame = package
        .resolved_graph()
        .nodes
        .iter()
        .find_map(|node| match &node.body {
            CheckedTerm::AbstractionRelation { frames, .. } => frames
                .iter()
                .find(|frame| frame.operation.as_ref() == "attemptUpdate"),
            _ => None,
        })
        .expect("original admitted binding");
    let original_operation = original_operation(
        MemberOrigin::Requirement(requirement),
        RuleKind::Postcondition,
        occurrence,
        &bounds,
        &storage,
    )
    .expect("checked operation selection")
    .expect("the selected claim owes an operation");
    assert!(std::ptr::eq(original_operation.binding().unwrap(), frame));
    let CheckedTerm::Application { arguments, .. } = &occurrence.original().body else {
        panic!("postcondition application")
    };
    let [_, _, condition] = arguments.as_slice() else {
        panic!("postcondition parameters and condition")
    };
    let function_node = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| {
            package.node_kind(&node.node_id)
                == Some(CheckedNodeKind::Function(FunctionForm::PureFunction))
        })
        .expect("the native function that reads the nested argument");
    let function = Occurrence::from_checked(
        &package,
        &function_node.node_id,
        &function_node.occurrences[0],
    )
    .expect("the original function declaration");
    let (parameters, function_body) = checked_function_parts(&function_node.body).unwrap();
    let [CheckedTerm::Reference { target: input }] = parameters else {
        panic!("original function parameter")
    };
    let input_node = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| &node.node_id == input)
        .expect("input node");
    let input = Occurrence::from_checked(&package, input, &input_node.occurrences[0])
        .expect("original parameter occurrence");
    use fsl_package::{EvaluationWitnessSupplier, SourceWitnessSupplier};
    let identities = SourceWitnessSupplier::new(emitted.shared_emission())
        .supply(&package, &bounds, &storage)
        .expect("join the original native type witnesses")
        .identities
        .expect("the checked closure produces its identity witnesses");
    let projected = package
        .project_exact_type_bounded(input.node(), &identities, &bounds, &storage)
        .expect("input's checked positional domain");
    let record = projected.source_record_view().expect("authored Payload");
    let record_node = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| package.structural_key(&node.node_id) == Some(&record.structural_node))
        .expect("authored record declaration");
    let declaration =
        Occurrence::from_checked(&package, &record_node.node_id, &record_node.occurrences[0])
            .expect("authored declaration occurrence");
    let fields = [DeclaredField {
        identity: FieldInput::Named {
            declaration,
            name: &record.members[0].admitted_name,
            position: 0,
        },
        ty: record.members[0]
            .value_type
            .as_deref()
            .expect("map field type"),
        presence: Presence::Required,
    }];
    let types = OriginalTypes {
        identities: &identities,
        nominal: Some((
            &record.record_key,
            Nominal::Product(ProductDeclaration::Record(declaration), &fields),
            None,
        )),
        quantity_scope: None,
    };
    let snapshot = SNAPSHOT;
    let item = ["contract_subject".to_owned(), "label".to_owned()];
    let abi: Abi = contract_subject::label;
    let result_domain = ValueType::Boolean;
    let cloned_binding = frame.clone();
    let ValueType::Map(flags) = fields[0].ty else {
        panic!("original flags map")
    };
    let cardinality = flags.bound().expect("original bounded map");
    let ValueType::Collection(sequence) = flags.values() else {
        panic!("original sequence value")
    };
    let sequence_length = sequence.bound().expect("original bounded sequence");
    let member = |binding| OriginalMember {
        occurrence,
        rule: RuleKind::Postcondition,
        selected: MemberOrigin::Requirement(requirement),
        types: &types,
        bounds: Bounds::admit(Box::new([]), Box::new([]), 0, None).unwrap(),
        reads: vec![ReadSite::project(
            occurrence,
            Phase::Result,
            0,
            condition,
            &result_domain,
        )],
        invocation: Invocation::Call(
            &snapshot,
            Resolved::project(&item, &item[..1], &[], &abi, binding, [0; 32], [0; 32]),
        ),
    };
    let selected = member(frame);
    let prepared =
        prepare_member(&selected, &bounds, &storage).expect("checked call and its result");
    let program = prepared.program();
    assert_eq!(prepared.operation().unwrap().operation(), "attemptUpdate");
    assert!(std::ptr::eq(program.requirement().unwrap(), requirement));
    let block = &program.blocks()[program.entry().ordinal() as usize];
    let call = &block.body()[0];
    assert!(matches!(call.operation(), Op::Call(_)));
    assert!(program.reads().next().is_none());
    let action = program.site_entry(call.site()).unwrap().call().unwrap();
    assert!(std::ptr::eq(action.operation().binding().unwrap(), frame));
    assert!(std::ptr::eq(
        action.frame().unwrap(),
        package.term(action.operation().frame()).unwrap()
    ));
    assert!(action.authored_effects().is_none());
    assert!(program.site(call.site()).is_none());
    let [(result, _)] = call.outputs() else {
        panic!("exactly one original operation result");
    };
    let result_site = result.site().expect("the checked result's own value site");
    let output = program
        .site(result_site)
        .unwrap()
        .read()
        .call_result()
        .unwrap();
    assert!(std::ptr::eq(
        output.type_subject(),
        &frame.result_view.as_ref().unwrap().type_id
    ));
    assert!(std::ptr::eq(output.frame(), frame));
    let goal = program.goals().next().unwrap();
    assert_eq!(goal.condition(), *result);
    assert_ne!(goal.site(), result_site);
    assert_ne!(goal.site(), call.site());
    for foreign_site in [call.site(), goal.site()] {
        assert!(program
            .representation(
                foreign_site,
                Box::new([*result]),
                RepresentationValidity::ExactDomain,
            )
            .is_err());
    }
    assert!(std::ptr::eq(
        program.site(goal.site()).unwrap().read().path(),
        condition
    ));
    let nested_origin = MemberOrigin::Function(function);
    let nested_census = original_reads(
        nested_origin,
        RuleKind::Function,
        function,
        &Invocation::<&str, Abi>::InputsOnly,
        &bounds,
        &storage,
    )
    .unwrap();
    let nested_input = nested_census
        .bindings()
        .next()
        .unwrap()
        .project(projected.value_type())
        .unwrap();
    let mut nested_member = OriginalMember {
        occurrence: function,
        rule: RuleKind::Function,
        selected: nested_origin,
        types: &types,
        bounds: Bounds::admit(
            Box::new([]),
            Box::new([Size::Finite(cardinality), Size::Finite(sequence_length)]),
            3,
            None,
        )
        .unwrap(),
        reads: vec![
            nested_input,
            ReadSite::project(function, Phase::Entry, 0, function_body, &result_domain),
        ],
        invocation: Invocation::InputsOnly,
    };
    let nested = prepare_member(&nested_member, &bounds, &storage).expect("checked nested inputs");
    let nested_program = nested.program();
    let mut shape_path = vec![];
    walk(
        nested_program,
        nested_program.reads().next().unwrap().shape(),
        &bounds,
        &storage,
        |event| {
            match event {
                Event::Enter(_, Shape::Product { .. }) => shape_path.push("record"),
                Event::Enter(_, Shape::Map { .. }) => shape_path.push("map"),
                Event::Enter(_, Shape::Seq { .. }) => shape_path.push("sequence"),
                Event::Edge(Edge::Field(field), _) => assert!(matches!(
                    nested_program.field_identity(field),
                    Some(FieldInput::Named {
                        name: "flags",
                        position: 0,
                        ..
                    })
                )),
                _ => {}
            }
            Ok(())
        },
    )
    .unwrap();
    let (bound, original_size) = nested_program.bound(0).expect("checked positional bound");
    assert_eq!(original_size, Size::Finite(cardinality));
    let (sequence_bound, original_length) =
        nested_program.bound(1).expect("checked sequence length");
    assert_eq!(original_length, Size::Finite(sequence_length));
    let nested_goal = nested_program.goals().next().unwrap();
    let nested_material = nested
        .material(BackendPlan {
            program: nested_program,
            goal: nested_goal.evidence(),
            tool: ProofTool::Lean,
            shape_path,
            reads: [nested_program
                .representation(
                    nested_goal.site(),
                    Box::new([nested_goal.condition()]),
                    RepresentationValidity::ExactDomain,
                )
                .unwrap()],
            bound: vec![bound, sequence_bound],
            resolved: None,
        })
        .unwrap();
    assert_eq!(
        nested_material.plan().shape_path,
        ["record", "map", "sequence"]
    );
    assert_eq!(nested_material.plan().unwind(), [bound, sequence_bound]);
    let sequence_value = form_collection(sequence, vec![Value::Boolean(false)], &bounds, &storage)
        .completed()
        .unwrap();
    let flags_value = from_admitted_map(
        flags.checked_copy(&bounds, &storage).unwrap(),
        vec![(Value::Boolean(true), sequence_value)],
        &bounds,
        &storage,
    )
    .unwrap();
    let payload = from_admitted_slots(
        record.record_key.clone(),
        Box::new([FieldValue::Present(flags_value)]),
        &bounds,
        &storage,
    )
    .completed()
    .unwrap();
    let nested_program = nested_material.program();
    let input_shape = nested_program.reads().next().unwrap().shape();
    let payload = decode(nested_program, input_shape, payload, &bounds, &storage).unwrap();
    let value = admit(nested_program, input_shape, &payload, &bounds, &storage).unwrap();
    let mut observations = Vec::new();
    value
        .walk(&bounds, &storage, |event| {
            match event {
                ValueOccurrence::Field(field, FieldState::Present) => {
                    assert!(matches!(
                        nested_program.field_identity(field),
                        Some(FieldInput::Named { name: "flags", .. })
                    ));
                    observations.push("flags");
                }
                ValueOccurrence::Count(1) => observations.push("one"),
                ValueOccurrence::Exact(Value::Boolean(true)) => observations.push("true"),
                ValueOccurrence::Exact(Value::Boolean(false)) => observations.push("false"),
                _ => {}
            }
            Ok(())
        })
        .unwrap();
    assert_eq!(observations, ["flags", "one", "true", "one", "false"]);
    let null = from_admitted_slots(
        record.record_key.clone(),
        Box::new([FieldValue::Null]),
        &bounds,
        &storage,
    )
    .completed()
    .unwrap();
    assert!(matches!(
        decode(nested_program, input_shape, null, &bounds, &storage),
        Err(TransportError::Discriminant(shape)) if shape == input_shape
    ));
    assert!(matches!(
        admit(
            nested_program,
            input_shape,
            &payload,
            &bounds,
            &storage.clone()
        ),
        Err(TransportError::ForeignScope)
    ));
    let operation = program.operation().expect("semantic call");
    let resolution = FixtureResolution::admit(operation, snapshot, abi)
        .expect("fixture's registered executable");
    let plan = |tool, resolved| {
        let representation = program
            .representation(
                result_site,
                Box::new([goal.condition()]),
                RepresentationValidity::ExactDomain,
            )
            .unwrap();
        BackendPlan {
            program,
            goal: goal.evidence(),
            tool,
            shape_path: Vec::new(),
            reads: [representation],
            bound: Vec::new(),
            resolved,
        }
    };
    for tool in ProofTool::ALL {
        let resolved = (tool != ProofTool::Lean).then_some(&resolution);
        let material = prepared.material(plan(tool, resolved)).unwrap();
        assert!(std::ptr::eq(material.source(), &selected));
        assert_eq!(material.plan().backend(), tool);
        assert_eq!(material.plan().layout()[0].site(), result_site);
        assert_eq!(
            material.program().goals().next().unwrap().evidence(),
            material.plan().goal
        );
        if let Some((_, admitted)) = material.plan().invocation() {
            for input in [true, false] {
                let observation = (admitted.invoke)(&contract_subject::Item {
                    version_number: u64::from(input),
                });
                assert!(
                    matches!(goal.reify(goal.evidence(), Eval::Val(Value::Boolean(observation), ())), Ok(Eval::Val(GoalValue::Truth(value), ())) if value == input)
                );
            }
        }
    }
    let substitute: Abi = |_| false;
    assert!(FixtureResolution::admit(operation, snapshot, substitute).is_none());
    assert!(FixtureResolution::admit(operation, "other source", abi).is_none());
    assert!(prepared.material(plan(ProofTool::Kani, None)).is_err());
    let counterfeit = member(&cloned_binding);
    assert!(prepare_member(&counterfeit, &bounds, &storage).is_err());
    let mut missing_call = member(frame);
    missing_call.invocation = Invocation::InputsOnly;
    assert!(prepare_member(&missing_call, &bounds, &storage).is_err());
    let mut wrong_phase = member(frame);
    wrong_phase.reads[0] =
        ReadSite::project(occurrence, Phase::Current, 0, condition, &result_domain);
    assert!(prepare_member(&wrong_phase, &bounds, &storage).is_err());
    let mut wrong_lane = member(frame);
    wrong_lane.reads[0] =
        ReadSite::project(occurrence, Phase::Result, 1, condition, &result_domain);
    assert!(prepare_member(&wrong_lane, &bounds, &storage).is_err());
    drop(nested_material);
    drop(nested);
    let swapped_bounds = Bounds::admit(
        Box::new([]),
        Box::new([Size::Finite(sequence_length), Size::Finite(cardinality)]),
        3,
        None,
    )
    .unwrap();
    let original_bounds = std::mem::replace(&mut nested_member.bounds, swapped_bounds);
    assert!(prepare_member(&nested_member, &bounds, &storage).is_err());

    nested_member.bounds = original_bounds;
    nested_member.reads.remove(0);
    assert!(matches!(
        prepare_member(&nested_member, &bounds, &storage),
        Err(ProofRefusal::Admission(diagnostic))
            if diagnostic.code() == DiagnosticCode::MissingMember
    ));
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn generated_function_retains_its_declaration_and_nonboolean_completion_goal() {
    let source = r#"
language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function advance using v(input: Integer): Integer pure { input + 1 }
"#;
    let (bounds, storage) = execution();
    let compilation = compile_fixture(source, None, &bounds, &storage);
    let package = read_fixture(&compilation, None);
    check_generated_integer_goal(&package, &bounds, &storage, &[(3, Some(4))]);
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-3")]
fn generated_division_goal_retains_the_selected_law_and_reached_zero() {
    let header = r#"
language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
"#;
    for (law, quotient, remainder) in [
        (DefinitionRole::IntegerDivisionTruncating, [2, -2], [-1, 1]),
        (DefinitionRole::IntegerDivisionFloor, [2, -3], [-1, -2]),
        (DefinitionRole::IntegerDivisionEuclidean, [3, -2], [2, 1]),
    ] {
        for (operator, [positive, negative]) in [("div", quotient), ("rem", remainder)] {
            let source = format!(
                "{header}function divide using v(input: Integer): Integer pure {{ input {operator} -3 }}"
            );
            let (bounds, storage) = execution();
            let package = compile_typed_value_fixture(
                &source,
                CheckMode::Linked,
                Some(law),
                &bounds,
                &storage,
            );
            check_generated_integer_goal(
                &package,
                &bounds,
                &storage,
                &[(-7, Some(positive)), (7, Some(negative))],
            );
            let source = format!(
                "{header}function divide using v(input: Integer): Integer pure {{ -7 {operator} input }}"
            );
            let package = compile_typed_value_fixture(
                &source,
                CheckMode::Kernel,
                Some(law),
                &bounds,
                &storage,
            );
            check_generated_integer_goal(
                &package,
                &bounds,
                &storage,
                &[(-3, Some(positive)), (0, None)],
            );
        }
    }
    let source =
        format!("{header}function modulo using v(input: Integer): Integer pure {{ -7 mod input }}");
    let (bounds, storage) = execution();
    let package = compile_typed_value_fixture(&source, CheckMode::Kernel, None, &bounds, &storage);
    check_generated_integer_goal(
        &package,
        &bounds,
        &storage,
        &[(3, Some(2)), (-3, Some(2)), (0, None)],
    );
}

fn compile_typed_value_fixture(
    source: &str,
    mode: CheckMode,
    law: Option<DefinitionRole>,
    bounds: &filament_exact::Bounds,
    storage: &StorageBudget,
) -> Box<CheckedPackageV2> {
    let emitted = emit_typed_value_fixture(source, mode, law, bounds, storage);
    match read_checked_package(
        emitted.package().bytes(),
        CheckedPackageReadLimits::bounded(),
        emitted.evidence(),
    ) {
        CheckedPackageDispatchResult::AdmittedV2(package) => package,
        other => panic!("strict checked-value package read: {other:?}"),
    }
}

fn emit_typed_value_fixture(
    source: &str,
    mode: CheckMode,
    law: Option<DefinitionRole>,
    bounds: &filament_exact::Bounds,
    storage: &StorageBudget,
) -> fsl_replay::EmittedUnit {
    let identity = SourceIdentity::new("consumer", "checked-value.native");
    let limits = SpineLimits::default();
    let parsed = spine::parse(
        &ParseRequest {
            source: &identity,
            path: "checked-value.native",
            bytes: source.as_bytes(),
        },
        limits.source,
        bounds.cancel(),
    )
    .expect("parse checked-value fixture")
    .into_value();
    let models = spine::select(&parsed, &Default::default(), limits.model, bounds, storage)
        .expect("select checked-value fixture")
        .into_value();
    let dependencies = Default::default();
    let checked = spine::check(
        &parsed,
        UnitCheckOptions {
            check_mode: Some(mode),
            integer_division: law
                .map(|role| fsl_replay::admit_integer_division(&[role.reference()], None).unwrap()),
            ..UnitCheckOptions::new(
                "checked-value".to_owned(),
                &models,
                &dependencies,
                limits,
                bounds,
                storage,
            )
        },
    )
    .expect("check checked-value fixture")
    .into_value();
    spine::package(&checked, limits.package, bounds.cancel())
        .expect("emit checked-value fixture")
        .into_value()
}

fn with_generated_scalar_goal(
    package: &CheckedPackageV2,
    bounds: &filament_exact::Bounds,
    storage: &StorageBudget,
    check: impl FnOnce(Goal<'_, '_>, &filament_contract_model::CheckedNodeId),
) {
    with_generated_goal(
        package,
        OriginalTypes {
            identities: &SelectedExactIdentities::default(),
            nominal: None,
            quantity_scope: None,
        },
        bounds,
        storage,
        check,
    );
}

fn with_witnessed_generated_goal(
    compiled: &CheckedClosureCompilation,
    package: &CheckedPackageV2,
    bounds: &filament_exact::Bounds,
    storage: &StorageBudget,
    check: impl FnOnce(Goal<'_, '_>, &filament_contract_model::CheckedNodeId),
) {
    with_emitted_generated_goal(compiled.package(), package, bounds, storage, check);
}

fn with_emitted_generated_goal(
    emitted: &fsl_replay::EmittedUnit,
    package: &CheckedPackageV2,
    bounds: &filament_exact::Bounds,
    storage: &StorageBudget,
    check: impl FnOnce(Goal<'_, '_>, &filament_contract_model::CheckedNodeId),
) {
    with_emitted_function_goal(emitted, package, RuleKind::Function, bounds, storage, check);
}

fn with_emitted_function_goal(
    emitted: &fsl_replay::EmittedUnit,
    package: &CheckedPackageV2,
    rule: RuleKind,
    bounds: &filament_exact::Bounds,
    storage: &StorageBudget,
    check: impl FnOnce(Goal<'_, '_>, &filament_contract_model::CheckedNodeId),
) {
    use fsl_package::{EvaluationWitnessSupplier, SourceWitnessSupplier};

    let identities = SourceWitnessSupplier::new(emitted.shared_emission())
        .supply(package, bounds, storage)
        .expect("the emitted checked unit supplies its original witness rows")
        .identities
        .expect("the original fixture has selected exact identities");
    try_with_function_goal(
        package,
        OriginalTypes {
            identities: &identities,
            nominal: None,
            quantity_scope: None,
        },
        rule,
        bounds,
        storage,
        |goal, input| check(goal, input.expect("at least one declared argument")),
    )
    .unwrap();
}

fn with_generated_goal(
    package: &CheckedPackageV2,
    types: OriginalTypes<'_>,
    bounds: &filament_exact::Bounds,
    storage: &StorageBudget,
    check: impl FnOnce(Goal<'_, '_>, &filament_contract_model::CheckedNodeId),
) {
    try_with_generated_goal(package, types, bounds, storage, check).unwrap();
}

fn try_with_generated_goal(
    package: &CheckedPackageV2,
    types: OriginalTypes<'_>,
    bounds: &filament_exact::Bounds,
    storage: &StorageBudget,
    check: impl FnOnce(Goal<'_, '_>, &filament_contract_model::CheckedNodeId),
) -> Result<(), DiagnosticCode> {
    try_with_function_goal(
        package,
        types,
        RuleKind::Function,
        bounds,
        storage,
        |goal, input| {
            check(goal, input.expect("at least one declared argument"));
        },
    )
}

fn try_with_function_goal(
    package: &CheckedPackageV2,
    types: OriginalTypes<'_>,
    rule: RuleKind,
    bounds: &filament_exact::Bounds,
    storage: &StorageBudget,
    check: impl FnOnce(Goal<'_, '_>, Option<&filament_contract_model::CheckedNodeId>),
) -> Result<(), DiagnosticCode> {
    let function = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| {
            matches!(
                package.node_kind(&node.node_id),
                Some(CheckedNodeKind::Function(_))
            )
        })
        .unwrap();
    let declaration = function
        .occurrences
        .iter()
        .find(|occurrence| occurrence.role == CheckedOccurrenceRole::Declaration)
        .unwrap();
    let original = Occurrence::from_checked(package, &function.node_id, declaration).unwrap();
    let (parameters, body) = checked_function_parts(&function.body).unwrap();
    let input = match parameters.first() {
        Some(CheckedTerm::Reference { target }) => Some(target),
        Some(_) => panic!("a declared argument must reference its checked node"),
        None => None,
    };
    let CheckedTerm::Reference { target: result } = body else {
        panic!("one exact source body")
    };
    let identities = types.identities;
    let result_type = package
        .project_exact_type_bounded(result, identities, bounds, storage)
        .unwrap();
    let selected = MemberOrigin::Function(original);
    let census = original_reads(
        selected,
        rule,
        original,
        &Invocation::<&str, Abi>::InputsOnly,
        bounds,
        storage,
    )
    .unwrap();
    let input_types = census
        .bindings()
        .map(|binding| {
            package
                .project_exact_type_bounded(binding.target(), identities, bounds, storage)
                .unwrap()
        })
        .collect::<Vec<_>>();
    let mut reads = census
        .bindings()
        .zip(&input_types)
        .map(|(binding, ty)| binding.project(ty.value_type()).unwrap())
        .collect::<Vec<_>>();
    reads.push(ReadSite::project(
        original,
        Phase::Entry,
        0,
        body,
        result_type.value_type(),
    ));
    let generated = OriginalMember {
        occurrence: original,
        selected,
        types: &types,
        rule,
        bounds: Bounds::admit(Box::new([]), Box::new([]), 0, None).unwrap(),
        reads,
        invocation: Invocation::InputsOnly,
    };
    let checked = prepare_member(&generated, bounds, storage).map_err(|failure| match failure {
        ProofRefusal::Admission(diagnostic) => {
            assert!(std::ptr::eq(
                diagnostic.original().unwrap().package(),
                package
            ));
            diagnostic.code()
        }
        ProofRefusal::Stopped(stop) => panic!("fixture budget stopped: {stop:?}"),
    })?;
    assert!(checked.program().requirement().is_none());
    let goal = checked.program().goals().next().unwrap();
    assert_eq!(
        goal.kind(),
        match rule {
            RuleKind::Function => GoalKind::Definedness,
            RuleKind::Value => GoalKind::Truth,
            _ => panic!("fixture only admits authored functions"),
        }
    );
    assert!(std::ptr::eq(goal.origin().original(), function));
    check(goal, input);
    Ok(())
}

fn check_generated_integer_goal(
    package: &CheckedPackageV2,
    bounds: &filament_exact::Bounds,
    storage: &StorageBudget,
    cases: &[(i64, Option<i64>)],
) {
    with_generated_scalar_goal(package, bounds, storage, |goal, binding| {
        assert_generated_integer_goal(goal, binding, cases);
    });
}

fn assert_generated_integer_goal(
    goal: Goal<'_, '_>,
    binding: &filament_contract_model::CheckedNodeId,
    cases: &[(i64, Option<i64>)],
) {
    let program = goal.program();
    let bindings = program.indexed_sites().collect::<Vec<_>>();
    for instruction in program.site_instructions() {
        let (id, site) = bindings[instruction.id().ordinal() as usize];
        assert_eq!(instruction.id(), id);
        assert!(std::ptr::eq(instruction.site_entry(), site));
    }
    let result = program
        .site_instructions()
        .find(|instruction| {
            instruction.id() == goal.site() && matches!(instruction.operation(), Op::Apply(_))
        })
        .expect("original result application");
    let [(result_slot, result_shape)] = result.outputs() else {
        panic!("the original result has one typed slot")
    };
    assert_eq!(*result_slot, goal.condition());
    assert_eq!(*result_shape, result.site().unwrap().shape());
    let input = program
        .site_instructions()
        .find(|instruction| matches!(instruction.operation(), Op::Read))
        .expect("original input instruction");
    let [(input_slot, _)] = input.outputs() else {
        panic!("the original input has one typed slot")
    };
    assert_eq!(
        input.site().unwrap().read().domain(),
        result.site().unwrap().read().domain()
    );
    assert!(program
        .representation(
            goal.site(),
            Box::new([*input_slot]),
            RepresentationValidity::ExactDomain
        )
        .is_err());
    program
        .representation(
            goal.site(),
            Box::new([*result_slot]),
            RepresentationValidity::ExactDomain,
        )
        .expect("the original result's physical representation");
    assert!(goal
        .reify(goal.evidence(), Eval::Val(Value::Boolean(true), ()))
        .is_err());
    assert!(matches!(
        goal.reify(goal.evidence(), Eval::Val(Value::Integer(Integer::from(4_u64)), ())),
        Ok(Eval::Val(GoalValue::Defined(Value::Integer(value)), ())) if value.to_u64() == Some(4)
    ));
    for &(input, expected) in cases {
        let mut reads = 0;
        let evaluated = goal
            .evaluate(|_, site| {
                reads += 1;
                assert!(std::ptr::eq(
                    site.read().binding().unwrap().target(),
                    binding
                ));
                Eval::Val(Value::Integer(Integer::from(input)), ())
            })
            .unwrap();
        assert_eq!(reads, 1);
        match (evaluated, expected) {
            (Eval::Val(GoalValue::Defined(Value::Integer(value)), ()), Some(expected)) => {
                assert_eq!(value, Integer::from(expected));
            }
            (Eval::Undefined(site, fsl_proof_ir::term::Cause::Domain(law)), None) => {
                let instruction = program.blocks()[0]
                    .body()
                    .iter()
                    .find(|instruction| {
                        instruction.site() == site
                            && matches!(instruction.operation(), Op::Apply(id) if *id == law)
                    })
                    .expect("the native fault belongs to the reached checked law");
                assert_eq!(instruction.checked_operands().unwrap().len(), 2);
            }
            (other, expected) => panic!("expected {expected:?}, got {other:?}"),
        }
    }
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_ieee_conversion_preserves_reached_flags_at_the_checked_site() {
    use filament_exact::{IeeeFlag, IeeeValue};
    use fsl_proof_ir::law::ScalarObservation;

    let (bounds, storage) = execution();
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function widen using v(input: Float32): Float64 pure {
    convert<Float64>(input)
}
"#;
    let compiled = compile_fixture(source, None, &bounds, &storage);
    let package = read_fixture(&compiled, None);
    with_generated_scalar_goal(&package, &bounds, &storage, |goal, binding| {
        for (input, expected, invalid) in [
            (0x3f80_0000, 0x3ff0_0000_0000_0000, false),
            (0x7f80_0001, 0x7ff8_0000_0000_0001, true),
        ] {
            let mut flags = Vec::new();
            let evaluated = goal
                .evaluate_observing(
                    |_, site| {
                        assert!(std::ptr::eq(
                            site.read().binding().unwrap().target(),
                            binding
                        ));
                        Eval::Val(Value::Float(IeeeValue::binary32(input)), ())
                    },
                    |site, observation| {
                        flags.push((site, observation));
                        Ok(())
                    },
                )
                .unwrap();
            assert!(matches!(evaluated,
                Eval::Val(GoalValue::Defined(Value::Float(value)), ()) if value.bits() == expected
            ));
            if !invalid {
                assert!(flags.is_empty());
            } else {
                let [(site, ScalarObservation::IeeeFlags(flags))] = flags.as_slice() else {
                    panic!("a reached signaling NaN retains one observation")
                };
                assert_eq!(*site, goal.site());
                assert_eq!(flags.iter().collect::<Vec<_>>(), [IeeeFlag::Invalid]);
                assert!(goal
                    .evaluate(|_, _| Eval::Val(Value::Float(IeeeValue::binary32(input)), ()))
                    .is_err());
            }
        }
    });
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_ieee_conversion_retains_strict_and_payload_refusals_at_the_site() {
    use filament_exact::{IeeeFlag, IeeeValue, IeeeWidth, Refusal, SemanticStop};
    use fsl_proof_ir::term::Cause;

    let (bounds, storage) = execution();
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function narrow using v(input: Float64): Float32 pure {
    convert<Float32>(input)
}
"#;
    let compiled = compile_fixture(source, None, &bounds, &storage);
    let package = read_fixture(&compiled, None);
    with_generated_scalar_goal(&package, &bounds, &storage, |goal, _| {
        let evaluate = |bits| {
            goal.evaluate_observing(
                |_, _| Eval::Val(Value::Float(IeeeValue::binary64(bits)), ()),
                |_, _| panic!("a refused conversion produces no successful observation"),
            )
            .unwrap()
        };
        assert!(matches!(
            evaluate(0x3ff0_0000_0800_0000),
            Eval::Refused(site, Cause::Semantic(_, SemanticStop::Refused(Refusal::IeeeNotExact {
                target: IeeeWidth::Binary32, would_be,
            }))) if site == goal.site() && would_be.iter().collect::<Vec<_>>() == [IeeeFlag::Inexact]
        ));
        assert!(matches!(
            evaluate(0x7ff8_0000_0040_0000),
            Eval::Refused(site, Cause::Semantic(_, SemanticStop::Refused(
                Refusal::IeeeNanPayloadNotRepresentable {
                    target: IeeeWidth::Binary32, source: IeeeWidth::Binary64,
                }
            ))) if site == goal.site()
        ));
    });
}

#[path = "proof_consumer/accumulation.rs"]
mod accumulation;
#[path = "proof_consumer/chained_conversion.rs"]
mod chained_conversion;
#[path = "proof_consumer/collections.rs"]
mod collections;
#[path = "proof_consumer/conversion_domains.rs"]
mod conversion_domains;
#[path = "proof_consumer/decimal.rs"]
mod decimal;
#[path = "proof_consumer/flat_map.rs"]
mod flat_map;
#[path = "proof_consumer/ieee.rs"]
mod ieee;
#[path = "proof_consumer/lazy.rs"]
mod lazy;
#[path = "proof_consumer/linked_result.rs"]
mod linked_result;
#[path = "proof_consumer/map_ops.rs"]
mod map_ops;
#[path = "proof_consumer/model_union.rs"]
mod model_union;
#[path = "proof_consumer/option.rs"]
mod option;
#[path = "proof_consumer/quantity.rs"]
mod quantity;
#[path = "proof_consumer/quantity_sum.rs"]
mod quantity_sum;
#[path = "proof_consumer/rational.rs"]
mod rational;
#[path = "proof_consumer/scalar_equality.rs"]
mod scalar_equality;
#[path = "proof_consumer/sum.rs"]
mod sum;
#[path = "proof_consumer/text_conversion.rs"]
mod text_conversion;
#[path = "proof_consumer/union_constructor.rs"]
mod union_constructor;
