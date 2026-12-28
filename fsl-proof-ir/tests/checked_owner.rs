// SPDX-License-Identifier: AGPL-3.0-or-later
//! A downstream reader can borrow the original checked proof selection.

use filament_contract_model::{RequirementRecord, SelectedExactIdentities};
use filament_exact::{Integer, PopulationId, Value, ValueType};
use fsl_proof_ir::goal::GoalValue;
use fsl_proof_ir::inventory::ProofTool;
use fsl_proof_ir::law::{Law, OperationId};
use fsl_proof_ir::rule::{ClaimRoute, RuleKind};
use fsl_proof_ir::shape::{Declarations, Nominal, ReferenceDomain, Shape};
use fsl_proof_ir::term::{
    original_reads, prepare_member, BoundId, Bounds, Cause, CheckedOperation, DiagnosticCode,
    Encoding, Eval, Invocation, MemberOrigin, MemberSource, Occurrence, Op, Phase, PhysicalPlan,
    Program, ProgramId, ProofRefusal, ReadSite, Receipt, Representation, Selected,
};
use ix_trace_rs::trace;

mod support;
use support::execution_bounds;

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

    fn declarations(&'a self) -> &'a Self::Declarations {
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
    fn nominal(&'a self, _key: &filament_exact::NodeKey) -> Option<Nominal<'a>> {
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
    encodings: [Encoding<'a, ()>; 1],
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
        &self.encodings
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
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6", "FR-277-AC-1")]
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
    let census = original_reads(
        MemberOrigin::Requirement(requirement),
        RuleKind::Value,
        original,
        &Invocation::<(), ()>::InputsOnly,
        &bounds,
        &storage,
    )
    .unwrap();
    assert!(census.inputs().eq([root]));
    let mut bindings = census.bindings();
    let binding = bindings.next().unwrap();
    assert!(bindings.next().is_none());
    assert_eq!(binding.position(), 0);
    assert!(std::ptr::eq(binding.target(), root));
    assert!(std::ptr::eq(binding.original().site(), original.site()));
    let entry = binding.project(input.value_type()).unwrap();
    let condition = census.condition();
    assert!(std::ptr::eq(condition.type_subject(), original.node()));
    assert!(std::ptr::eq(condition.path(), read.path()));
    assert_eq!(condition.phase(), read.phase());

    let mut member = Member {
        original,
        selected: MemberOrigin::Requirement(requirement),
        types: &types,
        kind: RuleKind::Value,
        bounds: Bounds::admit(Box::new([]), Box::new([]), 0, None).unwrap(),
        reads: vec![entry, read],
    };
    let before = storage.live();
    let prepared = prepare_member(&member, &bounds, &storage).unwrap();
    assert!(storage.live() > before);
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
    let retained = program.reads().next().unwrap().read().binding().unwrap();
    assert_eq!(retained.position(), 0);
    assert!(std::ptr::eq(retained.target(), root));
    assert!(std::ptr::eq(retained.original().site(), original.site()));

    let entry_block = &program.blocks()[program.entry().ordinal() as usize];
    let [load, literal, application, assertion] = entry_block.body() else {
        panic!("the condition is lowered after the single original input read");
    };
    assert!(matches!(load.operation(), Op::Read));
    assert!(matches!(literal.operation(), Op::Const(_)));
    assert!(matches!(assertion.operation(), Op::Assert(_)));
    let Op::Apply(law) = application.operation() else {
        panic!("the original comparison has one catalog application");
    };
    assert!(
        matches!(program.law(*law), Some(Law::Catalog(law)) if law.operation() == OperationId::IntegerGt)
    );
    let filament_contract_model::CheckedTerm::Application { arguments, .. } = read.path() else {
        panic!("the original checked condition is an application");
    };
    assert!(std::ptr::eq(
        application.checked_operands().unwrap(),
        arguments.as_slice()
    ));
    assert_eq!(
        application.inputs(),
        &[load.outputs()[0].0, literal.outputs()[0].0]
    );
    assert!(application
        .inputs()
        .iter()
        .all(|slot| slot.site().is_some()));
    assert_eq!(application.outputs()[0].0.site(), Some(goal.site()));
    assert_eq!(program.reads().len(), 1);

    for (argument, expected) in [(0_i64, false), (1, true)] {
        let mut reads = 0;
        let evaluated = goal
            .evaluate(|_, site| {
                reads += 1;
                let observed = site.read().binding().unwrap();
                assert!(std::ptr::eq(
                    observed.original().package(),
                    parameter.package()
                ));
                assert!(std::ptr::eq(observed.target(), root));
                assert_eq!(observed.position(), binding.position());
                Eval::Val(Value::Integer(Integer::from(argument)), ())
            })
            .unwrap();
        assert_eq!(reads, 1);
        assert!(matches!(evaluated, Eval::Val(GoalValue::Truth(value), ()) if value == expected));
    }

    for tool in ProofTool::ALL {
        let material = prepared
            .material(Plan {
                program,
                tool,
                encodings: [Encoding::Exact],
            })
            .unwrap();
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
    let foreign_goal = again.program().goals().next().unwrap();
    let foreign = foreign_goal.evidence();
    assert!(goal
        .reify(foreign, Eval::Val(Value::Boolean(true), ()))
        .is_err());
    let unreached = literal.site();
    for wrong in [unreached, foreign_goal.site()] {
        for evaluation in [
            Eval::Undefined(wrong, Cause::Unsupported),
            Eval::Refused(wrong, Cause::Unsupported),
            Eval::Incomplete(wrong, Cause::Unsupported),
        ] {
            let mut supplied = Some(evaluation);
            assert!(matches!(
                goal.evaluate(|_, _| supplied.take().unwrap()),
                Err(ProofRefusal::Admission(diagnostic)) if diagnostic.code() == DiagnosticCode::ForeignOwner
            ));
        }
    }
    assert!(matches!(
        goal.evaluate(|active, _| Eval::Undefined(active, Cause::Unsupported)),
        Ok(Eval::Undefined(site, Cause::Unsupported)) if site == load.site()
    ));
    drop(again);
    drop(prepared);
    assert_eq!(storage.live(), before);
    let uses = &parameter.original().occurrences;
    assert!(
        uses.len() > 1,
        "the parameter has multiple checked use occurrences"
    );
    for use_site in &uses[..2] {
        let used = Occurrence::from_checked(&package, root, use_site).unwrap();
        member.reads[0] = ReadSite::project(
            used,
            Phase::Entry,
            0,
            &used.original().body,
            input.value_type(),
        );
        assert!(prepare_member(&member, &bounds, &storage).is_err());
    }
    member.reads[0] = entry;
    let too_small = filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 0);
    assert!(matches!(
        prepare_member(&member, &bounds, &too_small),
        Err(ProofRefusal::Stopped(filament_exact::Stop::Physical(
            filament_exact::PhysicalStop::WorkspaceLimit { .. }
        )))
    ));
    assert_eq!(too_small.live(), 0);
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
