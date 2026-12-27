// SPDX-License-Identifier: AGPL-3.0-or-later

use filament_contract_model::exact_fixture;
use filament_exact::{PhysicalStop, Stop, StorageBudget, StorageClass};
use ix_trace_rs::trace;

use super::*;
use crate::shape::{FieldInput, Presence, SumDeclaration};
use crate::visit::{walk, Edge, Event, VisitRefusal};

fn selected(package: &CheckedPackageV2) -> Occurrence<'_> {
    let row = &package.requirement_items()[0];
    Occurrence::from_checked(package, &row.claim, &row.occurrence).unwrap()
}

struct Draft<'a> {
    builder: ProgramBuilder<'a>,
    original: Occurrence<'a>,
    entry: BlockId,
    read: SiteId,
    boolean: ShapeId,
    predicate: Slot,
}

impl<'a> Draft<'a> {
    fn open(original: Occurrence<'a>, domain: &'a ValueType, linked: bool) -> Self {
        let bounds = Bounds::admit(Box::new([]), Box::new([]), 5, None).unwrap();
        let mut builder = ProgramBuilder::new(original, RuleKind::Value, bounds, linked).unwrap();
        let boolean = builder.reserve_shape().unwrap();
        builder.define_shape(boolean, Shape::Bool).unwrap();
        let predicate = builder.slot(boolean).unwrap();
        let site = ReadSite::project(original, Phase::Entry, 0, &original.original().body, domain);
        let read = builder.site(site, boolean).unwrap();
        let entry = builder.reserve_block().unwrap();
        Self {
            builder,
            original,
            entry,
            read,
            boolean,
            predicate,
        }
    }

    fn instruction(
        &self,
        operation: Op,
        inputs: Box<[Slot]>,
    ) -> Result<Instruction<'a>, Diagnostic<'a>> {
        self.builder.instruction(InstructionInput {
            operation,
            inputs,
            outputs: Box::new([]),
            children: Box::new([]),
            site: self.read,
            origin: self.original,
        })
    }

    fn finish(mut self) -> Program<'a> {
        self.builder.record_read(self.read).unwrap();
        let read = self
            .builder
            .instruction(InstructionInput {
                operation: Op::Read,
                inputs: Box::new([]),
                outputs: Box::new([(self.predicate, self.boolean)]),
                children: Box::new([]),
                site: self.read,
                origin: self.original,
            })
            .unwrap();
        let goal = self.builder.goal().unwrap();
        let assertion = self
            .instruction(Op::Assert(goal), Box::new([self.predicate]))
            .unwrap();
        let exit = self.instruction(Op::Return, Box::new([])).unwrap();
        self.builder
            .define_block(self.entry, Box::new([]), Box::new([read, assertion]), exit)
            .unwrap();
        self.builder.seal(self.entry).unwrap()
    }
}

struct TestPlan(ProgramId);

impl PhysicalPlan for TestPlan {
    type Agreement = ();

    fn program(&self) -> ProgramId {
        self.0
    }

    fn backend(&self) -> ProofTool {
        ProofTool::Lean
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

struct TestEmitter;

impl Emit for TestEmitter {
    type Plan = TestPlan;
    type Out = ProgramId;

    fn emit<'a>(
        &mut self,
        material: &Material<'_, 'a, Self::Plan>,
    ) -> Result<Self::Out, Diagnostic<'a>> {
        Ok(material.program().id())
    }
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn material_always_carries_the_program_from_the_concrete_plan() {
    let package = crate::test_support::checked_package();
    let occurrence = selected(&package);
    let domain = ValueType::Boolean;
    let program = Draft::open(occurrence, &domain, false).finish();
    let other_program = Draft::open(occurrence, &domain, false).finish();
    let material = program.material(TestPlan(program.id())).unwrap();
    assert!(std::ptr::eq(material.program(), &program));
    assert_eq!(TestEmitter.emit(&material).unwrap(), program.id());
    assert!(matches!(
        program.material(TestPlan(other_program.id())),
        Err(refusal) if refusal.code() == DiagnosticCode::ForeignOwner
    ));
}

struct Member<'a> {
    original: Occurrence<'a>,
    reads: &'a [ReadSite<'a>],
    invocation: Invocation<'a, (), ()>,
}

impl<'a> MemberSource<'a, (), ()> for Member<'a> {
    fn original(&self) -> Occurrence<'a> {
        self.original
    }

    fn reads(&self) -> &[ReadSite<'a>] {
        self.reads
    }

    fn invocation(&self) -> &Invocation<'a, (), ()> {
        &self.invocation
    }
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn prepared_member_uses_its_owners_reads_and_invocation() {
    let package = crate::test_support::checked_package();
    let occurrence = selected(&package);
    let domain = ValueType::Boolean;
    let program = Draft::open(occurrence, &domain, false).finish();
    let linked = Draft::open(occurrence, &domain, true).finish();
    let exact = [program.reads().next().unwrap().read()];
    let member = Member {
        original: occurrence,
        reads: &exact,
        invocation: Invocation::InputsOnly,
    };
    let prepared = PreparedMember::project(&member, &program).unwrap();
    assert!(std::ptr::eq(prepared.job(), &member));
    assert!(std::ptr::eq(
        prepared.reads().next().unwrap().read().path(),
        &occurrence.original().body
    ));
    assert!(std::ptr::eq(
        prepared.reads().next().unwrap().read().domain(),
        &domain
    ));
    assert!(matches!(
        PreparedMember::project(&member, &linked),
        Err(refusal) if refusal.code() == DiagnosticCode::InvalidProgram
    ));
    assert!(matches!(
        PreparedMember::project(&Member { reads: &[], ..member }, &program),
        Err(refusal) if refusal.code() == DiagnosticCode::InvalidProgram
    ));
    let other_package = crate::test_support::checked_package();
    assert!(matches!(
        PreparedMember::project(
            &Member {
                original: selected(&other_package),
                reads: &exact,
                invocation: Invocation::InputsOnly,
            },
            &program,
        ),
        Err(refusal) if refusal.code() == DiagnosticCode::ForeignOwner
    ));
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn assertion_requires_one_boolean_and_cannot_be_omitted() {
    let package = crate::test_support::checked_package();
    let domain = ValueType::Boolean;
    let mut draft = Draft::open(selected(&package), &domain, false);
    let goal = draft.builder.goal().unwrap();
    assert_eq!(
        draft
            .instruction(Op::Assert(goal), Box::new([]))
            .unwrap_err()
            .code(),
        DiagnosticCode::InvalidProgram
    );
    let exit = draft.instruction(Op::Return, Box::new([])).unwrap();
    draft
        .builder
        .define_block(draft.entry, Box::new([]), Box::new([]), exit)
        .unwrap();
    assert_eq!(
        draft.builder.seal(draft.entry).unwrap_err().code(),
        DiagnosticCode::MissingMember
    );
}

#[test]
#[trace("FSpec-FR-840-AC-5")]
fn recursive_walk_keeps_arm_order_and_original_storage_owner() {
    let package = crate::test_support::checked_package();
    let domain = ValueType::Boolean;
    let mut draft = Draft::open(selected(&package), &domain, false);
    let root = draft.builder.reserve_shape().unwrap();
    let recursive = draft
        .builder
        .field(FieldInput::BuiltinPayload(0), root, Presence::Optional)
        .unwrap();
    let field = recursive.name();
    let arm = draft.builder.arm(1, Box::new([recursive])).unwrap();
    let base = draft.builder.arm(0, Box::new([])).unwrap();
    draft
        .builder
        .define_shape(
            root,
            Shape::Sum {
                declaration: SumDeclaration::Option,
                arms: Box::new([base, arm]),
            },
        )
        .unwrap();
    let program = draft.finish();
    assert!(matches!(
        program.field_identity(field),
        Some(FieldInput::BuiltinPayload(0))
    ));
    let bounds = exact_fixture::bounds();
    let storage = exact_fixture::storage();
    let mut observed = Vec::new();
    walk(&program, root, &bounds, &storage, |event| {
        match event {
            Event::Enter(_, _) => observed.push(("enter", 0)),
            Event::Edge(Edge::Arm(tag), None) => observed.push(("arm", tag.position())),
            Event::Edge(Edge::Payload(tag, _), Some(_)) => {
                observed.push(("payload", tag.position()))
            }
            Event::Recursive(id) => observed.push(("recursive", id.ordinal())),
            Event::Exit(_) => observed.push(("exit", 0)),
            event => panic!("unexpected shape event {event:?}"),
        }
        Ok(())
    })
    .unwrap();
    assert_eq!(
        observed,
        [
            ("enter", 0),
            ("arm", 0),
            ("arm", 1),
            ("payload", 1),
            ("recursive", root.ordinal()),
            ("exit", 0),
        ]
    );
    assert_eq!(storage.live(), 0);
    let exhausted = StorageBudget::new(StorageClass::Retained, 0);
    assert!(matches!(
        walk(&program, root, &bounds, &exhausted, |_| {
            panic!("traversal must stop before reading the root")
        }),
        Err(VisitRefusal::Stopped(Stop::Physical(
            PhysicalStop::WorkspaceLimit { .. }
        )))
    ));
}
