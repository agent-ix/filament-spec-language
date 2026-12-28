// SPDX-License-Identifier: AGPL-3.0-or-later

use filament_contract_model::exact_fixture;
use filament_exact::{PhysicalStop, Stop, StorageBudget, StorageClass};
use ix_trace_rs::trace;

use super::*;
use crate::law::Operator;
use crate::shape::{FieldInput, Presence, SumDeclaration};
use crate::visit::{walk, Edge, Event, VisitRefusal};
use std::sync::atomic::{AtomicBool, Ordering};

fn selected(package: &CheckedPackageV2) -> Occurrence<'_> {
    let row = &package.requirement_items()[0];
    Occurrence::from_checked(package, &row.claim, &row.occurrence).unwrap()
}

struct Draft<'a> {
    builder: ProgramBuilder<'a, Member<'a>, String, ()>,
    original: Occurrence<'a>,
    entry: BlockId,
    read: SiteId,
    boolean: ShapeId,
    predicate: Slot,
}

impl<'a> Draft<'a> {
    fn open(member: &'a Member<'a>) -> Self {
        let original = member.original();
        let mut builder = ProgramBuilder::new(member).unwrap();
        let boolean = builder.reserve_shape().unwrap();
        builder.define_shape(boolean, Shape::Bool).unwrap();
        let predicate = builder.slot(boolean).unwrap();
        let read = builder.site(member.reads[0], boolean).unwrap();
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

    fn finish(self) -> PreparedMember<'a, Member<'a>, String, ()> {
        self.try_finish().unwrap()
    }

    fn try_finish(mut self) -> Result<PreparedMember<'a, Member<'a>, String, ()>, Diagnostic<'a>> {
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
        self.builder.seal(self.entry)
    }
}

struct TestPlan<'a>(ProgramId, std::marker::PhantomData<Member<'a>>);

impl<'a> PhysicalPlan for TestPlan<'a> {
    type Source = Member<'a>;
    type Agreement = TestAgreementRow;
    type Invocation = ();

    fn program(&self) -> ProgramId {
        self.0
    }

    fn backend(&self) -> ProofTool {
        ProofTool::Lean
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

struct QualifiedPlan<'a> {
    program: ProgramId,
    original: Occurrence<'a>,
    expected: Box<[QualifiedExpectation]>,
    encodings: Box<[Encoding<'a, TestAgreementRow>]>,
    lemmas: &'a [Receipt],
}

struct QualifiedExpectation {
    law: LawId,
    receipt: Receipt,
    staged_artifact: Digest,
}

#[derive(Debug)]
struct TestAgreementRow {
    value: u8,
    receipt: Receipt,
}

impl QualifiedEvidence for TestAgreementRow {
    fn receipt(&self) -> Option<&Receipt> {
        Some(&self.receipt)
    }
}

impl<'a> PhysicalPlan for QualifiedPlan<'a> {
    type Source = Member<'a>;
    type Agreement = TestAgreementRow;
    type Invocation = ();

    fn program(&self) -> ProgramId {
        self.program
    }

    fn backend(&self) -> ProofTool {
        ProofTool::Lean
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
        self.lemmas
    }

    fn attests_qualified_use(
        &self,
        program: &Program<'_>,
        law: LawId,
        evidence: &Self::Agreement,
        receipt: &Receipt,
    ) -> bool {
        let Some(expected) = self.expected.iter().find(|expected| expected.law == law) else {
            return false;
        };
        program.id() == self.program
            && program.original().same(self.original)
            && evidence.receipt() == Some(receipt)
            && receipt == &expected.receipt
            && receipt.artifact() == expected.staged_artifact
    }
}

#[test]
#[trace("FSpec-FR-840-AC-6")]
fn qualified_plan_borrows_its_receipt_only_through_the_existing_slot() {
    let package = crate::test_support::checked_package();
    let occurrence = selected(&package);
    let domain = ValueType::Boolean;
    let member = Member::inputs(occurrence, &domain);
    let mut draft = Draft::open(&member);
    draft
        .builder
        .law(Law::Builtin(Operator::Read, Profile([1; 32])))
        .unwrap();
    draft
        .builder
        .law(Law::Builtin(Operator::Read, Profile([2; 32])))
        .unwrap();
    let prepared = draft.finish();
    let first_law = prepared.program().law_id(0).expect("the first original law");
    let second_law = prepared.program().law_id(1).expect("the second original law");
    let row = TestAgreementRow {
        value: 7,
        receipt: Receipt {
            subject: [7; 32],
            policy: [8; 32],
            artifact: [9; 32],
            dependencies: Box::new([[10; 32]]),
        },
    };
    let second_row = TestAgreementRow {
        value: 8,
        receipt: Receipt {
            subject: [17; 32],
            policy: [18; 32],
            artifact: [19; 32],
            dependencies: Box::new([[20; 32]]),
        },
    };
    let plan = QualifiedPlan {
        program: prepared.program().id(),
        original: prepared.program().original(),
        expected: Box::new([
            QualifiedExpectation {
                law: first_law,
                receipt: row.receipt.clone(),
                staged_artifact: row.receipt.artifact(),
            },
            QualifiedExpectation {
                law: second_law,
                receipt: second_row.receipt.clone(),
                staged_artifact: second_row.receipt.artifact(),
            },
        ]),
        encodings: Box::new([Encoding::Qualified(&row), Encoding::Qualified(&second_row)]),
        lemmas: &[],
    };
    let [Encoding::Qualified(qualified), Encoding::Qualified(second_qualified)] = plan.encodings() else {
        panic!("qualified rows are carried by the plan's existing encoding slots")
    };
    assert!(std::ptr::eq(*qualified, &row));
    assert_eq!(qualified.value, 7);
    assert!(std::ptr::eq(
        qualified.receipt().expect("the slot requires the opaque receipt"),
        &row.receipt
    ));
    assert!(std::ptr::eq(*second_qualified, &second_row));
    assert!(prepared.material(plan).is_ok());
}

#[test]
#[trace("FSpec-FR-840-AC-6")]
fn qualified_slot_rejects_wrong_law_and_sibling_artifact() {
    let package = crate::test_support::checked_package();
    let occurrence = selected(&package);
    let domain = ValueType::Boolean;
    let member = Member::inputs(occurrence, &domain);
    let mut draft = Draft::open(&member);
    draft
        .builder
        .law(Law::Builtin(Operator::Read, Profile([11; 32])))
        .unwrap();
    draft
        .builder
        .law(Law::Builtin(Operator::Read, Profile([21; 32])))
        .unwrap();
    let prepared = draft.finish();
    let owner_law = prepared.program().law_id(0).expect("first original law");
    let second_law = prepared.program().law_id(1).expect("second original law");
    let row = TestAgreementRow {
        value: 12,
        receipt: Receipt {
            subject: [12; 32],
            policy: [13; 32],
            artifact: [14; 32],
            dependencies: Box::new([]),
        },
    };

    let other_program_law = {
        let mut other = Draft::open(&member);
        other
            .builder
            .law(Law::Builtin(Operator::Read, Profile([15; 32])))
            .unwrap()
    };
    let second_row = TestAgreementRow {
        value: 22,
        receipt: Receipt {
            subject: [22; 32],
            policy: [23; 32],
            artifact: [24; 32],
            dependencies: Box::new([]),
        },
    };
    let expectations = || {
        Box::new([
            QualifiedExpectation {
                law: owner_law,
                receipt: row.receipt.clone(),
                staged_artifact: row.receipt.artifact(),
            },
            QualifiedExpectation {
                law: second_law,
                receipt: second_row.receipt.clone(),
                staged_artifact: second_row.receipt.artifact(),
            },
        ])
    };
    let wrong_slot = QualifiedPlan {
        program: prepared.program().id(),
        original: prepared.program().original(),
        expected: expectations(),
        encodings: Box::new([Encoding::Qualified(&second_row), Encoding::Qualified(&row)]),
        lemmas: &[],
    };
    assert!(matches!(
        prepared.material(wrong_slot),
        Err(Diagnostic {
            code: DiagnosticCode::ForeignOwner,
            ..
        })
    ));

    let wrong_law = QualifiedPlan {
        program: prepared.program().id(),
        original: prepared.program().original(),
        expected: Box::new([
            QualifiedExpectation {
                law: other_program_law,
                receipt: row.receipt.clone(),
                staged_artifact: row.receipt.artifact(),
            },
            QualifiedExpectation {
                law: second_law,
                receipt: second_row.receipt.clone(),
                staged_artifact: second_row.receipt.artifact(),
            },
        ]),
        encodings: Box::new([Encoding::Qualified(&row), Encoding::Qualified(&second_row)]),
        lemmas: &[],
    };
    assert!(matches!(
        prepared.material(wrong_law),
        Err(Diagnostic {
            code: DiagnosticCode::ForeignOwner,
            ..
        })
    ));

    let sibling_package = crate::test_support::checked_package();
    let sibling_occurrence = selected(&sibling_package);
    let sibling_member = Member::inputs(sibling_occurrence, &domain);
    let mut sibling_draft = Draft::open(&sibling_member);
    sibling_draft
        .builder
        .law(Law::Builtin(Operator::Read, Profile([16; 32])))
        .unwrap();
    let sibling_prepared = sibling_draft.finish();
    let wrong_site = QualifiedPlan {
        program: prepared.program().id(),
        original: sibling_prepared.program().original(),
        expected: expectations(),
        encodings: Box::new([Encoding::Qualified(&row), Encoding::Qualified(&second_row)]),
        lemmas: &[],
    };
    assert!(matches!(
        prepared.material(wrong_site),
        Err(Diagnostic {
            code: DiagnosticCode::ForeignOwner,
            ..
        })
    ));

    let sibling_artifact = QualifiedPlan {
        program: prepared.program().id(),
        original: prepared.program().original(),
        expected: {
            let mut expected = expectations();
            expected[0].staged_artifact = [99; 32];
            expected
        },
        encodings: Box::new([Encoding::Qualified(&row), Encoding::Qualified(&second_row)]),
        lemmas: &[],
    };
    assert!(matches!(
        prepared.material(sibling_artifact),
        Err(Diagnostic {
            code: DiagnosticCode::ForeignOwner,
            ..
        })
    ));
}

#[test]
#[trace("FSpec-FR-840-AC-6")]
fn qualified_slot_rejects_substituted_dependency() {
    let package = crate::test_support::checked_package();
    let occurrence = selected(&package);
    let domain = ValueType::Boolean;
    let member = Member::inputs(occurrence, &domain);

    let expected = Receipt {
        subject: [1; 32],
        policy: [2; 32],
        artifact: [3; 32],
        dependencies: Box::new([[4; 32]]),
    };
    let mut dependency_draft = Draft::open(&member);
    dependency_draft
        .builder
        .law(Law::Builtin(Operator::Read, Profile([4; 32])))
        .unwrap();
    dependency_draft.builder.dependencies.push(expected.clone());
    let dependency_prepared = dependency_draft.finish();
    let dependency_law = dependency_prepared
        .program()
        .law_id(0)
        .expect("the original law");
    let dependency_row = TestAgreementRow {
        value: 11,
        receipt: expected.clone(),
    };
    macro_rules! plan_for {
        ($row:expr, $expected_receipt:expr) => {
            QualifiedPlan {
                program: dependency_prepared.program().id(),
                original: dependency_prepared.program().original(),
                expected: Box::new([QualifiedExpectation {
                    law: dependency_law,
                    receipt: $expected_receipt.clone(),
                    staged_artifact: $expected_receipt.artifact(),
                }]),
                encodings: Box::new([Encoding::Qualified($row)]),
                lemmas: dependency_prepared.program().dependencies(),
            }
        };
    }
    assert!(matches!(
        dependency_prepared.material(plan_for!(&dependency_row, expected)),
        Ok(_)
    ));

    let subject_mutation = TestAgreementRow {
        value: dependency_row.value,
        receipt: Receipt {
            subject: [99; 32],
            ..expected.clone()
        },
    };
    assert!(matches!(
        dependency_prepared.material(plan_for!(&subject_mutation, expected)),
        Err(Diagnostic {
            code: DiagnosticCode::ForeignOwner,
            ..
        })
    ));

    let policy_mutation = TestAgreementRow {
        value: dependency_row.value,
        receipt: Receipt {
            policy: [98; 32],
            ..expected.clone()
        },
    };
    assert!(matches!(
        dependency_prepared.material(plan_for!(&policy_mutation, expected)),
        Err(Diagnostic {
            code: DiagnosticCode::ForeignOwner,
            ..
        })
    ));

    let artifact_mutation = TestAgreementRow {
        value: dependency_row.value,
        receipt: Receipt {
            artifact: [97; 32],
            ..expected.clone()
        },
    };
    assert!(matches!(
        dependency_prepared.material(plan_for!(&artifact_mutation, expected)),
        Err(Diagnostic {
            code: DiagnosticCode::ForeignOwner,
            ..
        })
    ));

    let dependency_mutation = TestAgreementRow {
        value: dependency_row.value,
        receipt: Receipt {
            dependencies: Box::new([[99; 32]]),
            ..expected.clone()
        },
    };
    assert!(matches!(
        dependency_prepared.material(plan_for!(&dependency_mutation, expected)),
        Err(Diagnostic {
            code: DiagnosticCode::ForeignOwner,
            ..
        })
    ));

    let substituted_lemma = Receipt {
        subject: [99; 32],
        ..expected.clone()
    };
    assert!(matches!(
        dependency_prepared.material(QualifiedPlan {
            program: dependency_prepared.program().id(),
            original: dependency_prepared.program().original(),
            expected: Box::new([QualifiedExpectation {
                law: dependency_law,
                receipt: dependency_row.receipt.clone(),
                staged_artifact: dependency_row.receipt.artifact(),
            }]),
            encodings: Box::new([Encoding::Qualified(&dependency_row)]),
            lemmas: std::slice::from_ref(&substituted_lemma),
        }),
        Err(Diagnostic {
            code: DiagnosticCode::MissingMember,
            ..
        })
    ));
}

struct TestEmitter<'a>(std::marker::PhantomData<Member<'a>>);

impl<'owner> Emit for TestEmitter<'owner> {
    type Plan = TestPlan<'owner>;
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
    let member = Member::inputs(occurrence, &domain);
    let prepared = Draft::open(&member).finish();
    let other = Draft::open(&member).finish();
    let program = prepared.program();
    let mut emitter = TestEmitter(std::marker::PhantomData);
    let material = prepared
        .material(TestPlan(program.id(), std::marker::PhantomData))
        .unwrap();
    assert!(std::ptr::eq(material.program(), program));
    assert!(std::ptr::eq(material.source(), &member));
    assert_eq!(emitter.emit(&material).unwrap(), program.id());
    assert!(matches!(
        prepared.material(TestPlan(other.program().id(), std::marker::PhantomData)),
        Err(refusal) if refusal.code() == DiagnosticCode::ForeignOwner
    ));
}

#[derive(Debug)]
struct Member<'a> {
    original: Occurrence<'a>,
    bounds: Bounds,
    reads: Vec<ReadSite<'a>>,
    invocation: Invocation<'a, String, ()>,
    alternate: Option<Invocation<'a, String, ()>>,
    switched: AtomicBool,
}

impl<'a> Member<'a> {
    fn inputs(original: Occurrence<'a>, domain: &'a ValueType) -> Self {
        Self {
            original,
            bounds: Bounds::admit(Box::new([]), Box::new([]), 5, None).unwrap(),
            reads: vec![ReadSite::project(
                original,
                Phase::Entry,
                0,
                &original.original().body,
                domain,
            )],
            invocation: Invocation::InputsOnly,
            alternate: None,
            switched: AtomicBool::new(false),
        }
    }
}

struct NoDeclarations;

impl<'a> crate::shape::Declarations<'a> for NoDeclarations {
    fn exact_identities(&self) -> &filament_contract_model::SelectedExactIdentities {
        static IDENTITIES: std::sync::OnceLock<filament_contract_model::SelectedExactIdentities> =
            std::sync::OnceLock::new();
        IDENTITIES.get_or_init(Default::default)
    }

    fn nominal(&self, _: &filament_exact::NodeKey) -> Option<crate::shape::Nominal<'a>> {
        None
    }

    fn reference(
        &self,
        _: crate::shape::DomainSite<'_, 'a>,
    ) -> Result<Option<crate::shape::ReferenceDomain<'a>>, ProofRefusal<'a>> {
        Ok(None)
    }

    fn population(
        &self,
        _: crate::shape::DomainSite<'_, 'a>,
    ) -> Result<Option<(&'a ValueType, &'a filament_exact::PopulationId)>, ProofRefusal<'a>> {
        Ok(None)
    }
}

impl<'a> MemberSource<'a, String, ()> for Member<'a> {
    type Declarations = NoDeclarations;

    fn declarations(&self) -> &Self::Declarations {
        &NoDeclarations
    }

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

    fn invocation(&self) -> &Invocation<'a, String, ()> {
        if self.switched.load(Ordering::Relaxed) {
            self.alternate.as_ref().unwrap()
        } else {
            &self.invocation
        }
    }
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn prepared_member_uses_its_owners_reads_and_invocation() {
    let package = crate::test_support::checked_package();
    let occurrence = selected(&package);
    let domain = ValueType::Boolean;
    let member = Member::inputs(occurrence, &domain);
    let prepared = Draft::open(&member).finish();
    assert!(std::ptr::eq(prepared.job(), &member));
    assert!(std::ptr::eq(
        prepared.reads().next().unwrap().read().path(),
        &occurrence.original().body
    ));
    assert!(std::ptr::eq(
        prepared.reads().next().unwrap().read().domain(),
        &domain
    ));
    let mut two_reads = Member::inputs(occurrence, &domain);
    two_reads.reads.push(ReadSite::project(
        occurrence,
        Phase::Result,
        0,
        &occurrence.original().body,
        &domain,
    ));
    assert!(matches!(
        Draft::open(&two_reads).try_finish(),
        Err(refusal) if refusal.code() == DiagnosticCode::InvalidProgram
    ));
    let other_package = crate::test_support::checked_package();
    let foreign = selected(&other_package);
    let draft = Draft::open(&member);
    assert!(matches!(
        draft.builder.instruction(InstructionInput {
            operation: Op::Return,
            inputs: Box::new([]),
            outputs: Box::new([]),
            children: Box::new([]),
            site: draft.read,
            origin: foreign,
        }),
        Err(refusal) if refusal.code() == DiagnosticCode::ForeignOwner
    ));
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn lowering_retains_the_first_call_when_the_source_switches_its_projection() {
    let package = crate::test_support::checked_package();
    let occurrence = selected(&package);
    let domain = ValueType::Boolean;
    let original_snapshot = "fn check() -> bool { true }".to_owned();
    let changed_snapshot = "fn check() -> bool { false }".to_owned();
    let item = ["check".to_owned()];
    let arguments = [ValueType::Boolean, ValueType::Integer];
    let frame = CheckedAbstractionFrame {
        context: occurrence.node().clone(),
        operation: "check".into(),
        function: vec!["check".into()],
        receiver: "Test".into(),
        parameters: Vec::new(),
        result_view: None,
    };
    let abi = ();
    let call = |snapshot, closure| {
        Invocation::Call(
            snapshot,
            Resolved::project(&item, &[], &arguments, &abi, &frame, [1; 32], closure),
        )
    };
    let mut original = Member::inputs(occurrence, &domain);
    original.invocation = call(&original_snapshot, [1; 32]);
    original.alternate = Some(call(&changed_snapshot, [2; 32]));
    let draft = Draft::open(&original);
    original.switched.store(true, Ordering::Relaxed);
    assert!(matches!(
        original.invocation(),
        Invocation::Call(snapshot, _) if std::ptr::eq(*snapshot, &changed_snapshot)
    ));
    let prepared = draft.finish();
    assert!(std::ptr::eq(prepared.program().bounds(), &original.bounds));
    let Invocation::Call(snapshot, resolved) = prepared.invocation() else {
        panic!("lowering preserves the original checked call");
    };
    assert!(std::ptr::eq(*snapshot, &original_snapshot));
    assert!(std::ptr::eq(resolved.args(), arguments.as_slice()));
    assert!(matches!(
        resolved.args(),
        [ValueType::Boolean, ValueType::Integer]
    ));
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn assertion_requires_one_boolean_and_cannot_be_omitted() {
    let package = crate::test_support::checked_package();
    let domain = ValueType::Boolean;
    let member = Member::inputs(selected(&package), &domain);
    let mut draft = Draft::open(&member);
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
    let member = Member::inputs(selected(&package), &domain);
    let mut draft = Draft::open(&member);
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
    let prepared = draft.finish();
    let program = prepared.program();
    assert!(matches!(
        program.field_identity(field),
        Some(FieldInput::BuiltinPayload(0))
    ));
    let bounds = exact_fixture::bounds();
    let storage = exact_fixture::storage();
    let mut observed = Vec::new();
    walk(program, root, &bounds, &storage, |event| {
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
        walk(program, root, &bounds, &exhausted, |_| {
            panic!("traversal must stop before reading the root")
        }),
        Err(VisitRefusal::Stopped(Stop::Physical(
            PhysicalStop::WorkspaceLimit { .. }
        )))
    ));
}
