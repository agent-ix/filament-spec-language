// SPDX-License-Identifier: AGPL-3.0-or-later
//! A separate crate acquires the original checked proof input through FSL.

use filament_contract_model::{
    read_checked_package, CheckedOccurrenceRole, CheckedPackageDispatchResult,
    CheckedPackageReadLimits, CheckedTerm, RequirementRecord, SelectedExactIdentities,
};
use filament_exact::{
    Cancel, NodeKey, PopulationId, StorageBudget, StorageClass, Value, ValueLimits, ValueType,
};
use fsl_proof_ir::goal::{EvidenceIdentity, GoalValue};
use fsl_proof_ir::inventory::ProofTool;
use fsl_proof_ir::rule::RuleKind;
use fsl_proof_ir::shape::{
    Declarations, DeclaredField, FieldInput, Nominal, Presence, ProductDeclaration,
    ReferenceDomain, Shape, Size,
};
use fsl_proof_ir::term::{
    prepare_member, BoundId, Bounds, CheckedOperation, Encoding, Eval, Invocation, MemberOrigin,
    MemberSource, Occurrence, Op, Phase, PhysicalPlan, Program, ProgramId, ReadSite, Receipt,
    Representation, RepresentationValidity, Resolved,
};
use fsl_proof_ir::visit::{walk, Edge, Event};
use fsl_replay::{acquire_checked_closure, CompileUnit, ReplayLimits, SourceIdentity, StageLimits};
use ix_trace_rs::trace;

const SOURCE: &str = r#"
language "ix:native" edition "1-draft";
profile P = "filament.model.complete/v1";
record Payload { flags: Map<Boolean, Sequence<Boolean>[0, 1]>[0, 2]; }
object Item identity (id) {
  id: Int[0, 9];
  population items;
  operation label(input: Payload): Boolean;
}
abstraction Link using P {
  type Item to "Item" { id to "id" means Int[0, 9]; };
  operation Item::label to "contract_subject::label" receiver "self" (input to "input" means Payload) result means Boolean;
}
post Check using P on Item::label { result }
"#;

mod contract_subject {
    pub struct Item;

    pub struct Payload {
        pub flags: std::collections::BTreeMap<bool, Vec<bool>>,
    }

    pub fn label(_item: &Item, input: Payload) -> bool {
        input
            .flags
            .get(&true)
            .and_then(|flags| flags.first())
            .copied()
            .unwrap_or(false)
    }
}

type Abi = fn(&contract_subject::Item, contract_subject::Payload) -> bool;
const SNAPSHOT: &str = include_str!("proof_consumer.rs");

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
        RuleKind::Postcondition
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
    key: &'a NodeKey,
    declaration: Occurrence<'a>,
    fields: &'a [DeclaredField<'a>],
}

impl<'a> Declarations<'a> for OriginalTypes<'a> {
    fn exact_identities(&self) -> &SelectedExactIdentities {
        self.identities
    }
    fn nominal(&self, key: &NodeKey) -> Option<Nominal<'a>> {
        (key == self.key).then_some(Nominal::Product(
            ProductDeclaration::Record(self.declaration),
            self.fields,
        ))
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
    bound: [BoundId; 2],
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

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn compiled_linked_program_has_one_call_and_one_owned_result_goal() {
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
    let exec = fsl_foundation::exec::Exec::route_root(
        &bounds,
        fsl_foundation::exec::StorageOwner::new(storage.clone(), "storage.builder_bytes"),
    );
    let compilation = acquire_checked_closure(
        CompileUnit {
            source: SourceIdentity::new("consumer", "linked.native"),
            package_name: "linked".to_owned(),
            path: "linked.native",
            bytes: SOURCE.as_bytes(),
        },
        &Default::default(),
        &Default::default(),
        StageLimits::default(),
        ReplayLimits::default(),
        &exec,
    )
    .expect("compile the original linked postcondition");
    let emitted = compilation.package();
    let package = match read_checked_package(
        emitted.package().bytes(),
        CheckedPackageReadLimits::bounded(),
        emitted.evidence(),
    ) {
        CheckedPackageDispatchResult::AdmittedV2(package) => package,
        other => panic!("strict package read: {other:?}"),
    };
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
                .find(|frame| frame.operation.as_ref() == "label"),
            _ => None,
        })
        .expect("original admitted binding");
    let CheckedTerm::Application { arguments, .. } = &occurrence.original().body else {
        panic!("postcondition application")
    };
    let [CheckedTerm::Aggregate { members, .. }, _, condition] = arguments.as_slice() else {
        panic!("postcondition parameters and condition")
    };
    let CheckedTerm::Reference { target: input } = &members[2] else {
        panic!("original operation parameter")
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
        key: &record.record_key,
        declaration,
        fields: &fields,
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
        selected: MemberOrigin::Requirement(requirement),
        types: &types,
        bounds: Bounds::admit(
            Box::new([]),
            Box::new([Size::Finite(cardinality), Size::Finite(sequence_length)]),
            3,
            None,
        )
        .unwrap(),
        reads: vec![
            ReadSite::project(
                input,
                Phase::Entry,
                0,
                &input.original().body,
                projected.value_type(),
            ),
            ReadSite::project(occurrence, Phase::Result, 0, condition, &result_domain),
        ],
        invocation: Invocation::Call(
            &snapshot,
            Resolved::project(&item, &item[..1], &[], &abi, binding, [0; 32], [0; 32]),
        ),
    };
    let selected = member(frame);
    let prepared =
        prepare_member(&selected, &bounds, &storage).expect("checked call and result read");
    let program = prepared.program();
    assert_eq!(prepared.operation().unwrap().operation(), "label");
    assert!(std::ptr::eq(program.requirement().unwrap(), requirement));
    let block = &program.blocks()[program.entry().ordinal() as usize];
    assert!(matches!(block.body()[1].operation(), Op::Call(_)));
    assert!(matches!(block.body()[2].operation(), Op::Read));
    let goal = program.goals().next().unwrap();
    assert!(std::ptr::eq(
        program.site(goal.site()).unwrap().read().path(),
        condition
    ));
    let mut shape_path = vec![];
    walk(
        program,
        program.reads().next().unwrap().shape(),
        &bounds,
        &storage,
        |event| {
            match event {
                Event::Enter(_, Shape::Product { .. }) => shape_path.push("record"),
                Event::Enter(_, Shape::Map { .. }) => shape_path.push("map"),
                Event::Enter(_, Shape::Seq { .. }) => shape_path.push("sequence"),
                Event::Edge(Edge::Field(field), _) => assert!(matches!(
                    program.field_identity(field),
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
    let (bound, original_size) = program.bound(0).expect("checked positional bound");
    assert_eq!(original_size, Size::Finite(cardinality));
    let (sequence_bound, original_length) = program.bound(1).expect("checked sequence length");
    assert_eq!(original_length, Size::Finite(sequence_length));
    let operation = program.operation().expect("semantic call");
    let resolution = FixtureResolution::admit(operation, snapshot, abi)
        .expect("fixture's registered executable");
    let plan = |tool, resolved| {
        let representation = program
            .representation(
                goal.site(),
                Box::new([goal.condition()]),
                RepresentationValidity::ExactDomain,
            )
            .unwrap();
        BackendPlan {
            program,
            goal: goal.evidence(),
            tool,
            shape_path: shape_path.clone(),
            reads: [representation],
            bound: [bound, sequence_bound],
            resolved,
        }
    };
    for tool in ProofTool::ALL {
        let resolved = (tool != ProofTool::Lean).then_some(&resolution);
        let material = prepared.material(plan(tool, resolved)).unwrap();
        assert!(std::ptr::eq(material.source(), &selected));
        assert_eq!(material.plan().backend(), tool);
        assert_eq!(material.plan().layout()[0].site(), goal.site());
        assert_eq!(material.plan().unwind(), [bound, sequence_bound]);
        assert_eq!(material.plan().shape_path, ["record", "map", "sequence"]);
        assert_eq!(
            material.program().goals().next().unwrap().evidence(),
            material.plan().goal
        );
        if let Some((_, admitted)) = material.plan().invocation() {
            for input in [true, false] {
                let observation = (admitted.invoke)(
                    &contract_subject::Item,
                    contract_subject::Payload {
                        flags: [(true, vec![input])].into(),
                    },
                );
                assert!(
                    matches!(goal.reify(goal.evidence(), Eval::Val(Value::Boolean(observation), ())), Ok(Eval::Val(GoalValue::Truth(value), ())) if value == input)
                );
            }
        }
    }
    let substitute: Abi = |_, _| false;
    assert!(FixtureResolution::admit(operation, snapshot, substitute).is_none());
    assert!(FixtureResolution::admit(operation, "other source", abi).is_none());
    assert!(prepared.material(plan(ProofTool::Kani, None)).is_err());
    let counterfeit = member(&cloned_binding);
    assert!(prepare_member(&counterfeit, &bounds, &storage).is_err());
    let mut missing_input = member(frame);
    missing_input.reads.remove(0);
    assert!(prepare_member(&missing_input, &bounds, &storage).is_err());
    let mut missing_call = member(frame);
    missing_call.invocation = Invocation::InputsOnly;
    assert!(prepare_member(&missing_call, &bounds, &storage).is_err());
    let mut wrong_phase = member(frame);
    wrong_phase.reads[1] =
        ReadSite::project(occurrence, Phase::Current, 0, condition, &result_domain);
    assert!(prepare_member(&wrong_phase, &bounds, &storage).is_err());
    let mut wrong_lane = member(frame);
    wrong_lane.reads[1] =
        ReadSite::project(occurrence, Phase::Result, 1, condition, &result_domain);
    assert!(prepare_member(&wrong_lane, &bounds, &storage).is_err());
    let mut wrong_bound = member(frame);
    wrong_bound.bounds = Bounds::admit(
        Box::new([]),
        Box::new([Size::Finite(sequence_length), Size::Finite(cardinality)]),
        3,
        None,
    )
    .unwrap();
    assert!(prepare_member(&wrong_bound, &bounds, &storage).is_err());
}
