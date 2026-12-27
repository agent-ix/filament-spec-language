// SPDX-License-Identifier: AGPL-3.0-or-later
//! A downstream reader can borrow the original checked proof selection.

use filament_contract_model::{
    CheckedNodeKind, CheckedOccurrenceRole, CheckedTerm, RequirementRecord, SelectedExactIdentities,
};
use filament_exact::{PopulationId, Value, ValueType};
use fsl_proof_ir::goal::{GoalKind, GoalValue};
use fsl_proof_ir::inventory::ProofTool;
use fsl_proof_ir::rule::{ClaimRoute, RuleKind};
use fsl_proof_ir::shape::{Declarations, Nominal, ReferenceDomain, Shape};
use fsl_proof_ir::term::{
    checked_function_parts, prepare_member, BoundId, Bounds, CheckedOperation, Encoding, Eval,
    Invocation, MemberOrigin, MemberSource, Occurrence, Phase, PhysicalPlan, Program, ProgramId,
    ReadSite, Receipt, Representation, Selected,
};
use ix_trace_rs::trace;

mod support;

fn execution_bounds() -> filament_exact::Bounds {
    use filament_exact::{Bounds, Cancel, ValueLimits};
    Bounds::new(
        ValueLimits {
            integer_bits: 1000,
            decimal_digits: 1000,
            scale_expansion: 1000,
            text_input_bytes: 1000,
            text_scalars: 1000,
            normalized_scalars: 1000,
            unit_edges: 1000,
            value_occurrences: 1000,
        },
        Cancel::new(),
    )
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn external_reader_projects_the_original_checked_requirement() {
    let package = support::checked_package();
    let rows = package.requirement_items();
    let item = &rows[0];
    let occurrence = Occurrence::from_checked(&package, &item.claim, &item.occurrence).unwrap();
    let inputs = [occurrence];
    let selected = Selected::project(occurrence, rows, &inputs, &item.record, &item.extent, 0);
    assert!(std::ptr::eq(selected.occurrence().package(), &*package));
    assert_eq!(selected.request_index(), 0);
    assert_eq!(selected.inputs()[0].site(), &item.occurrence);
    assert!(std::ptr::eq(&selected.members()[0], item));
    assert!(std::ptr::eq(selected.bindings(), &item.record));
    assert!(std::ptr::eq(selected.scope(), &item.extent));

    let mut changed = item.occurrence.clone();
    changed.ordinal = u64::MAX;
    assert!(Occurrence::from_checked(&package, &item.claim, &changed).is_none());
    assert!(matches!(
        ClaimRoute::from_form(filament_contract_model::ClaimForm::ValueValidity),
        ClaimRoute::Rule(_)
    ));
}

struct Member<'a> {
    original: Occurrence<'a>,
    selected: MemberOrigin<'a>,
    types: &'a CheckedTypes,
    kind: RuleKind,
    bounds: Bounds,
    reads: Vec<ReadSite<'a>>,
}

impl<'a> MemberSource<'a, (), ()> for Member<'a> {
    type Declarations = CheckedTypes;

    fn declarations(&self) -> &Self::Declarations {
        self.types
    }

    fn selection(&self) -> Option<MemberOrigin<'a>> {
        Some(self.selected)
    }

    fn original(&self) -> Occurrence<'a> {
        self.original
    }
    fn kind(&self) -> RuleKind {
        self.kind
    }
    fn bounds(&self) -> &Bounds {
        &self.bounds
    }
    fn reads(&self) -> &[ReadSite<'a>] {
        &self.reads
    }
    fn invocation(&self) -> &Invocation<'a, (), ()> {
        &Invocation::InputsOnly
    }
}

struct CheckedTypes(SelectedExactIdentities);

impl<'a> Declarations<'a> for CheckedTypes {
    fn exact_identities(&self) -> &SelectedExactIdentities {
        &self.0
    }
    fn nominal(&self, _key: &filament_exact::NodeKey) -> Option<Nominal<'a>> {
        None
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

struct Plan<'a> {
    program: &'a Program<'a>,
    tool: ProofTool,
}

impl<'a> PhysicalPlan for Plan<'a> {
    type Source = Member<'a>;
    type Agreement = ();
    type Invocation = ();
    fn program(&self) -> ProgramId {
        self.program.id()
    }
    fn backend(&self) -> ProofTool {
        self.tool
    }
    fn invocation(&self) -> Option<(CheckedOperation<'_>, &Self::Invocation)> {
        None
    }

    fn encodings(&self) -> &[Encoding<'_, Self::Agreement>] {
        &[]
    }
    fn layout(&self) -> &[Representation] {
        &[]
    }
    fn unwind(&self) -> &[BoundId] {
        &[]
    }
    fn lemmas(&self) -> &[Receipt] {
        &[]
    }
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn external_owner_prepares_checked_read_and_reuses_its_goal() {
    let package = support::checked_package();
    let requirement = &package.requirement_items()[1];
    let original =
        Occurrence::from_checked(&package, &requirement.claim, &requirement.occurrence).unwrap();
    let types = CheckedTypes(SelectedExactIdentities::default());
    let bounds = execution_bounds();
    let storage =
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 1_000_000);
    let checked = package
        .project_exact_type_bounded(original.node(), &types.0, &bounds, &storage)
        .unwrap();
    let read = ReadSite::project(
        original,
        Phase::Entry,
        0,
        &original.original().body,
        checked.value_type(),
    );
    let Some(RequirementRecord::ValueValidity(original_record)) = &requirement.record else {
        panic!("the original checked value requirement")
    };
    let [root] = original_record.extent_roots.as_slice() else {
        panic!("one admitted parameter")
    };
    let parameter = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| &node.node_id == root)
        .unwrap();
    let parameter = Occurrence::from_checked(&package, root, &parameter.occurrences[0]).unwrap();
    let input = package
        .project_exact_type_bounded(parameter.node(), &types.0, &bounds, &storage)
        .unwrap();
    let entry = ReadSite::project(
        parameter,
        Phase::Entry,
        0,
        &parameter.original().body,
        input.value_type(),
    );
    let mut member = Member {
        original,
        selected: MemberOrigin::Requirement(requirement),
        types: &types,
        kind: RuleKind::Value,
        bounds: Bounds::admit(Box::new([]), Box::new([]), 0, None).unwrap(),
        reads: vec![entry, read],
    };
    let prepared = prepare_member(&member, &bounds, &storage).unwrap();
    assert!(std::ptr::eq(prepared.job(), &member));
    let program = prepared.program();
    assert_eq!(program.goals().len(), 1);
    let goal = program.goals().next().unwrap();
    let original_site = program.site(goal.site()).unwrap();
    assert!(std::ptr::eq(original_site.read().path(), read.path()));
    assert_eq!(
        program.slot_shape(goal.condition()),
        Some(original_site.shape())
    );
    assert!(matches!(
        program.shape(original_site.shape()),
        Some(Shape::Bool)
    ));

    for tool in ProofTool::ALL {
        let material = prepared.material(Plan { program, tool }).unwrap();
        assert!(std::ptr::eq(material.source(), &member));
        assert_eq!(material.plan().backend(), tool);
        assert_eq!(
            material.program().goals().next().unwrap().evidence(),
            goal.evidence()
        );
    }
    assert!(matches!(
        goal.reify(goal.evidence(), Eval::Val(Value::Boolean(false), 12)),
        Ok(Eval::Val(GoalValue::Truth(false), 12))
    ));
    let again = prepare_member(&member, &bounds, &storage).unwrap();
    let foreign = again.program().goals().next().unwrap().evidence();
    assert!(goal
        .reify(foreign, Eval::Val(Value::Boolean(true), ()))
        .is_err());
    drop(again);
    drop(prepared);
    let cloned_requirement = requirement.clone();
    member.selected = MemberOrigin::Requirement(&cloned_requirement);
    assert!(prepare_member(&member, &bounds, &storage).is_err());
    member.selected = MemberOrigin::Requirement(&package.requirement_items()[0]);
    assert!(prepare_member(&member, &bounds, &storage).is_err());
    member.selected = MemberOrigin::Requirement(requirement);
    member.reads.swap(0, 1);
    assert!(prepare_member(&member, &bounds, &storage).is_err());
    member.reads.pop();
    assert!(prepare_member(&member, &bounds, &storage).is_err());
    member.reads = vec![entry, read];
    member.bounds = Bounds::admit(Box::new([]), Box::new([]), 0, Some(1)).unwrap();
    assert!(prepare_member(&member, &bounds, &storage).is_err());
    member.bounds = Bounds::admit(Box::new([8]), Box::new([]), 0, None).unwrap();
    assert!(prepare_member(&member, &bounds, &storage).is_err());
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn generated_function_retains_its_declaration_and_nonboolean_completion_goal() {
    let package = support::checked_package();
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
    let original = Occurrence::from_checked(&package, &function.node_id, declaration).unwrap();
    let (parameters, body) = checked_function_parts(&function.body).unwrap();
    let [CheckedTerm::Reference { target: input }] = parameters else {
        panic!("one declared argument")
    };
    let CheckedTerm::Reference { target: result } = body else {
        panic!("one exact source body")
    };
    let input_node = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| &node.node_id == input)
        .unwrap();
    let input_site = Occurrence::from_checked(&package, input, &input_node.occurrences[0]).unwrap();
    let types = CheckedTypes(SelectedExactIdentities::default());
    let bounds = execution_bounds();
    let storage =
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 1_000_000);
    let input_type = package
        .project_exact_type_bounded(input, &types.0, &bounds, &storage)
        .unwrap();
    let result_type = package
        .project_exact_type_bounded(result, &types.0, &bounds, &storage)
        .unwrap();
    let generated = Member {
        original,
        selected: MemberOrigin::Function(original),
        types: &types,
        kind: RuleKind::Function,
        bounds: Bounds::admit(Box::new([]), Box::new([]), 0, None).unwrap(),
        reads: vec![
            ReadSite::project(
                input_site,
                Phase::Entry,
                0,
                &input_node.body,
                input_type.value_type(),
            ),
            ReadSite::project(original, Phase::Entry, 0, body, result_type.value_type()),
        ],
    };
    let checked = prepare_member(&generated, &bounds, &storage).unwrap();
    assert!(checked.program().requirement().is_none());
    let goal = checked.program().goals().next().unwrap();
    assert_eq!(goal.kind(), GoalKind::Definedness);
    assert!(std::ptr::eq(goal.origin().original(), function));
    assert!(goal
        .reify(goal.evidence(), Eval::Val(Value::Boolean(true), ()))
        .is_err());
    assert!(matches!(
        goal.reify(goal.evidence(), Eval::Val(Value::Integer(filament_exact::Integer::from(4_u64)), ())),
        Ok(Eval::Val(GoalValue::Defined(Value::Integer(value)), ())) if value.to_u64() == Some(4)
    ));
}
