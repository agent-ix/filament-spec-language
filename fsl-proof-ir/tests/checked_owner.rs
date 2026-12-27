// SPDX-License-Identifier: AGPL-3.0-or-later
//! A downstream reader can borrow the original checked proof selection.

use filament_contract_model::SelectedExactIdentities;
use filament_exact::{PopulationId, Value, ValueType};
use fsl_proof_ir::inventory::ProofTool;
use fsl_proof_ir::rule::{ClaimRoute, RuleKind};
use fsl_proof_ir::shape::{Declarations, Nominal, ReferenceDomain, Shape};
use fsl_proof_ir::term::{
    prepare_member, BoundId, Bounds, Encoding, Eval, Invocation, MemberSource, Occurrence, Phase,
    PhysicalPlan, Program, ProgramId, ReadSite, Receipt, Representation, Selected,
};
use ix_trace_rs::trace;

mod support;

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
    bounds: Bounds,
    reads: [ReadSite<'a>; 1],
}

impl<'a> MemberSource<'a, (), ()> for Member<'a> {
    fn original(&self) -> Occurrence<'a> {
        self.original
    }
    fn kind(&self) -> RuleKind {
        RuleKind::Value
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
    fn reference(&self, _ty: &'a ValueType) -> Option<ReferenceDomain<'a>> {
        None
    }
    fn population(&self, _ty: &'a ValueType) -> Option<(&'a ValueType, &'a PopulationId)> {
        None
    }
}

struct Plan<'a> {
    program: &'a Program<'a>,
    tool: ProofTool,
}

impl PhysicalPlan for Plan<'_> {
    type Agreement = ();
    fn program(&self) -> ProgramId {
        self.program.id()
    }
    fn backend(&self) -> ProofTool {
        self.tool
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
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6", "FSpec-FR-841-AC-1")]
fn external_owner_prepares_checked_read_and_reuses_its_goal() {
    let package = support::checked_package();
    let requirement = &package.requirement_items()[1];
    let original =
        Occurrence::from_checked(&package, &requirement.claim, &requirement.occurrence).unwrap();
    let types = CheckedTypes(SelectedExactIdentities::default());
    let bounds = support::bounds();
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
    let member = Member {
        original,
        bounds: Bounds::admit(Box::new([]), Box::new([]), 0, None).unwrap(),
        reads: [read],
    };
    let prepared = prepare_member(&member, requirement, &types, &bounds, &storage).unwrap();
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
        let material = program.material(Plan { program, tool }).unwrap();
        assert_eq!(material.plan().backend(), tool);
        assert_eq!(
            material.program().goals().next().unwrap().evidence(),
            goal.evidence()
        );
    }
    assert!(matches!(
        goal.reify(goal.evidence(), Eval::Val(Value::Boolean(false), 12)),
        Ok(Eval::Val(false, 12))
    ));
    let again = prepare_member(&member, requirement, &types, &bounds, &storage).unwrap();
    let foreign = again.program().goals().next().unwrap().evidence();
    assert!(goal
        .reify(foreign, Eval::Val(Value::Boolean(true), ()))
        .is_err());
    assert!(prepare_member(&member, &requirement.clone(), &types, &bounds, &storage).is_err());
    assert!(prepare_member(
        &member,
        &package.requirement_items()[0],
        &types,
        &bounds,
        &storage
    )
    .is_err());
}
