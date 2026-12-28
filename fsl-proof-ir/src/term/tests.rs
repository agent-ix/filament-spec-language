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
        outcomes: None,
        type_arguments: None,
        effects: None,
        executor: None,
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

#[test]
#[trace("FSpec-FR-840-AC-2", "FSpec-FR-840-AC-5")]
fn active_transport_preserves_nested_options_and_foreign_shapes_refuse() {
    use crate::transport::{
        admit, reify_node, ActiveField, ActiveNode, FieldState, Occurrence as Event, TransportError,
    };
    use filament_exact::OptionValue;

    let package = crate::test_support::checked_package();
    let owner = selected(&package);
    let bounds = exact_fixture::bounds();
    let storage = exact_fixture::storage();
    let boolean = ValueType::Boolean;
    let payload = ValueType::option(ValueType::Boolean, &bounds, &storage).unwrap();
    let domain = ValueType::option(
        payload.checked_copy(&bounds, &storage).unwrap(),
        &bounds,
        &storage,
    )
    .unwrap();
    let member = Member::inputs(owner, &boolean);
    let mut draft = Draft::open(&member);
    let root = draft
        .builder
        .project_shape(
            ReadSite::project(owner, Phase::Entry, 0, &owner.original().body, &domain),
            &NoDeclarations,
            &bounds,
            &storage,
        )
        .unwrap();
    let prepared = draft.finish();
    let program = prepared.program();
    assert!(std::ptr::eq(program.shape_domain(root).unwrap(), &domain));

    let inner = OptionValue::construct(ValueType::Boolean, None, &bounds, &storage)
        .completed()
        .unwrap();
    let value = OptionValue::construct(payload, Some(inner), &bounds, &storage)
        .completed()
        .unwrap();
    let admitted = admit(program, root, &value, &bounds, &storage).unwrap();
    let mut arms = Vec::new();
    let mut present = 0;
    admitted
        .walk(&bounds, &storage, |event| {
            match event {
                Event::Arm(tag) => arms.push(tag.position()),
                Event::Field(_, FieldState::Present) => present += 1,
                _ => {}
            }
            Ok(())
        })
        .unwrap();
    assert_eq!(arms, [1, 0]);
    assert_eq!(present, 1);

    let Some(Shape::Sum { arms, .. }) = program.shape(root) else {
        panic!("the outer option");
    };
    let some = &arms[1];
    let [field] = some.payload() else {
        panic!("the optional payload");
    };
    let Some(Shape::Sum { arms, .. }) = program.shape(field.shape()) else {
        panic!("the inner option");
    };
    let none = reify_node(
        program,
        field.shape(),
        ActiveNode::Arm(arms[0].tag(), &[]),
        &bounds,
        &storage,
    )
    .unwrap();
    let restored = reify_node(
        program,
        root,
        ActiveNode::Arm(some.tag(), &[ActiveField::Present(field.name(), &none)]),
        &bounds,
        &storage,
    )
    .unwrap();
    assert!(matches!(
        restored.exact(),
        Value::Option(outer)
            if matches!(outer.payload(), Some(Value::Option(inner)) if inner.payload().is_none())
    ));
    let reconstructed = admit(program, root, restored.exact(), &bounds, &storage).unwrap();
    assert!(admitted
        .same_observation(&reconstructed, &bounds, &storage)
        .unwrap());
    assert!(matches!(
        reify_node(
            program,
            root,
            ActiveNode::Arm(some.tag(), &[ActiveField::Null(field.name())]),
            &bounds,
            &storage,
        ),
        Err(TransportError::Discriminant(shape)) if shape == root
    ));

    let replacement = Value::Boolean(false);
    assert!(matches!(
        admit(program, root, &replacement, &bounds, &storage),
        Err(TransportError::Domain(shape)) if shape == root
    ));
    let foreign = Draft::open(&member).finish();
    assert!(matches!(
        admit(foreign.program(), root, &value, &bounds, &storage),
        Err(TransportError::ForeignShape(shape)) if shape == root
    ));
    assert!(matches!(
        admit(
            program,
            root,
            &value,
            &bounds,
            &StorageBudget::new(StorageClass::Retained, 0),
        ),
        Err(TransportError::Stopped(Stop::Physical(
            PhysicalStop::WorkspaceLimit { .. }
        )))
    ));

    assert_eq!(program.read_site_ids().len(), 1);
    for (id, site) in program.indexed_sites() {
        assert_eq!(id, program.read_site_ids()[0]);
        assert!(std::ptr::eq(site, program.site(id).unwrap()));
        assert!(foreign.program().site(id).is_none());
    }
}

#[test]
#[trace("FSpec-FR-840-AC-2", "FSpec-FR-840-AC-5", "FR-359-AC-4", "FR-359-AC-9")]
fn an_ancestor_slot_roundtrips_the_concrete_record_and_its_fields() {
    use crate::transport::{
        admit, reify_node, ActiveField, ActiveNode, Occurrence as TransportEvent, ReifiedValue,
        TransportError,
    };
    use filament_exact::{from_admitted_slots, FieldValue, PathSegment};

    let package = crate::test_support::checked_package();
    let owner = selected(&package);
    let bounds = exact_fixture::bounds();
    let storage = exact_fixture::storage();
    let key = |name: &str| {
        exact_fixture::node_key("record-family", vec![PathSegment::Text(name.into())], 0).unwrap()
    };
    let ancestor = key("Ancestor");
    let child = key("Child");
    let domain = ValueType::Composite(ancestor.clone());
    let boolean = ValueType::Boolean;
    let member = Member::inputs(owner, &boolean);
    let mut draft = Draft::open(&member);
    let root = draft.builder.reserve_shape().unwrap();
    let [base, extra, inherited] = [("base", 0), ("extra", 0), ("base", 1)]
        .map(|(name, position)| {
        draft.builder.field(
            FieldInput::Named { declaration: owner, name, position },
            draft.boolean,
            Presence::Required,
        ).unwrap()
    });
    let extra_id = extra.name();
    let inherited_id = inherited.name();
    let mut base_arm = draft.builder.arm(0, Box::new([base])).unwrap();
    base_arm.record = Some(ancestor.clone());
    let mut child_arm = draft.builder.arm(1, Box::new([extra, inherited])).unwrap();
    child_arm.record = Some(child.clone());
    let child_tag = child_arm.tag();
    let boolean_shape = draft.boolean;
    draft.builder.define_projected_shape(
        root,
        &domain,
        Shape::Sum {
            declaration: SumDeclaration::RecordFamily(owner),
            arms: Box::new([base_arm, child_arm]),
        },
    ).unwrap();
    let equality = draft.builder.law(Law::Equality(root)).unwrap();
    let prepared = draft.finish();
    let program = prepared.program();
    let true_value = ReifiedValue::leaf(program, boolean_shape, Value::Boolean(true), &bounds, &storage).unwrap();
    let false_value = ReifiedValue::leaf(program, boolean_shape, Value::Boolean(false), &bounds, &storage).unwrap();
    let reified = reify_node(
        program, root,
        ActiveNode::Arm(child_tag, &[
            ActiveField::Present(extra_id, &true_value),
            ActiveField::Present(inherited_id, &false_value),
        ]),
        &bounds, &storage,
    ).unwrap();
    let Value::Composite(actual) = reified.exact() else { panic!("the concrete record"); };
    assert_eq!(actual.declaration(), &child);
    assert!(matches!(actual.slots(), [
        FieldValue::Present(Value::Boolean(true)),
        FieldValue::Present(Value::Boolean(false)),
    ]));
    let source = from_admitted_slots(
        child,
        Box::new([FieldValue::Present(Value::Boolean(true)), FieldValue::Present(Value::Boolean(false))]),
        &bounds, &storage,
    ).completed().unwrap();
    let original = admit(program, root, &source, &bounds, &storage).unwrap();
    let reconstructed = admit(program, root, reified.exact(), &bounds, &storage).unwrap();
    assert!(original.same_observation(&reconstructed, &bounds, &storage).unwrap());
    let base = from_admitted_slots(
        ancestor,
        Box::new([FieldValue::Present(Value::Boolean(false))]),
        &bounds, &storage,
    ).completed().unwrap();
    let base = admit(program, root, &base, &bounds, &storage).unwrap();
    assert!(!original.expression_equal(equality, &base, &bounds, &storage).unwrap());
    let mut slots = Vec::new();
    original.walk(&bounds, &storage, |event| {
        if let TransportEvent::Enter(_, Some(position)) = event {
            slots.push(position.edge);
        }
        Ok(())
    }).unwrap();
    assert_eq!(slots, [Edge::Payload(child_tag, extra_id), Edge::Payload(child_tag, inherited_id)]);

    let impostor = from_admitted_slots(
        key("Unrelated"),
        Box::new([FieldValue::Present(Value::Boolean(true)), FieldValue::Present(Value::Boolean(false))]),
        &bounds, &storage,
    ).completed().unwrap();
    assert!(matches!(
        admit(program, root, &impostor, &bounds, &storage),
        Err(TransportError::Domain(shape)) if shape == root
    ));
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FR-531-AC-34")]
fn union_clock_declarations_are_not_exact_payload_slots() {
    use crate::transport::{
        admit, reify_node, ActiveField, ActiveNode, Occurrence as TransportEvent, ReifiedValue,
    };
    use filament_exact::{PathSegment, UnionMember};

    let package = crate::test_support::checked_package();
    let original = selected(&package);
    let bounds = exact_fixture::bounds();
    let storage = exact_fixture::storage();
    let boolean_type = ValueType::Boolean;
    let member = Member::inputs(original, &boolean_type);
    let mut draft = Draft::open(&member);
    let field = draft
        .builder
        .field(FieldInput::BuiltinPayload(0), draft.boolean, Presence::Required)
        .unwrap();
    let field_id = field.name();
    let boolean = draft.boolean;
    let key = exact_fixture::node_key(
        "clock-union",
        vec![PathSegment::Text("Union".into())],
        0,
    ).unwrap();
    let mut mixed = draft.builder.arm(0, Box::new([field])).unwrap();
    mixed.member = Some(UnionMember::construct(
        key.clone(), "mixed".to_owned(), &bounds, &storage,
    ).unwrap());
    mixed.clock_places = Box::new([0]);
    let tag = mixed.tag();
    let mut empty = draft.builder.arm(1, Box::new([])).unwrap();
    empty.member = Some(UnionMember::construct(
        key, "empty".to_owned(), &bounds, &storage,
    ).unwrap());
    let root = draft.builder.reserve_shape().unwrap();
    draft.builder.define_shape(
        root,
        Shape::Sum {
            declaration: SumDeclaration::Union(original),
            arms: Box::new([mixed, empty]),
        },
    ).unwrap();
    let prepared = draft.finish();
    let program = prepared.program();
    let exact = ReifiedValue::leaf(program, boolean, Value::Boolean(true), &bounds, &storage).unwrap();
    let value = reify_node(
        program,
        root,
        ActiveNode::Arm(tag, &[ActiveField::Present(field_id, &exact)]),
        &bounds,
        &storage,
    ).unwrap();
    assert!(matches!(value.exact(), Value::Union(union)
        if union.member().identifier() == "mixed"
            && matches!(union.payload(), [Value::Boolean(true)])
    ));
    let mut payloads = 0;
    admit(program, root, value.exact(), &bounds, &storage).unwrap().walk(
        &bounds, &storage, |event| {
            if matches!(event, TransportEvent::Exact(Value::Boolean(true))) {
                payloads += 1;
            }
            Ok(())
        },
    ).unwrap();
    assert_eq!(payloads, 1);
}

#[test]
#[trace("FSpec-FR-840-AC-2")]
fn canonical_json_walk_visits_recursive_active_arms_and_original_number_text() {
    use crate::transport::{admit, Occurrence as Event};
    use filament_exact::JsonObject;

    let package = crate::test_support::checked_package();
    let owner = selected(&package);
    let bounds = exact_fixture::bounds();
    let storage = exact_fixture::storage();
    let boolean = ValueType::Boolean;
    let domain = ValueType::JsonObject;
    let member = Member::inputs(owner, &boolean);
    let mut draft = Draft::open(&member);
    let root = draft
        .builder
        .project_shape(
            ReadSite::project(owner, Phase::Entry, 0, &owner.original().body, &domain),
            &NoDeclarations,
            &bounds,
            &storage,
        )
        .unwrap();
    let prepared = draft.finish();
    let value = Value::JsonObject(
        JsonObject::from_json_text(r#"{"a":[true,null,"x\n",1.50]}"#, &bounds, &storage).unwrap(),
    );
    let admitted = admit(prepared.program(), root, &value, &bounds, &storage).unwrap();
    let mut arms = Vec::new();
    let mut strings = Vec::new();
    let mut numbers = Vec::new();
    let mut open = Vec::new();
    admitted
        .walk(&bounds, &storage, |event| {
            match event {
                Event::Enter(shape, _) => open.push(shape),
                Event::Exit(shape) => assert_eq!(open.pop(), Some(shape)),
                Event::Arm(tag) => arms.push(tag.position()),
                Event::Unicode(ch) => strings.push(ch),
                Event::JsonNumber(number) => numbers.push(number),
                _ => {}
            }
            Ok(())
        })
        .unwrap();
    assert!(open.is_empty());
    assert_eq!(arms, [5, 4, 1, 0, 3, 2]);
    assert_eq!(strings, ['a', 'x', '\n']);
    assert_eq!(numbers, ["1.5"]);

    let primitive =
        Value::JsonObject(JsonObject::from_json_text("null", &bounds, &storage).unwrap());
    let admitted = admit(prepared.program(), root, &primitive, &bounds, &storage).unwrap();
    let mut arms = Vec::new();
    admitted
        .walk(&bounds, &storage, |event| {
            if let Event::Arm(tag) = event {
                arms.push(tag.position());
            }
            Ok(())
        })
        .unwrap();
    assert_eq!(arms, [0]);
}

#[test]
#[trace("FSpec-FR-840-AC-2", "FSpec-FR-840-AC-5")]
fn checked_transport_compares_equal_domains_at_distinct_sites() {
    use crate::transport::{admit, TransportError};

    let package = crate::test_support::checked_package();
    let owner = selected(&package);
    let bounds = exact_fixture::bounds();
    let storage = exact_fixture::storage();
    let boolean = ValueType::Boolean;
    let member = Member::inputs(owner, &boolean);
    let mut draft = Draft::open(&member);
    let read = ReadSite::project(owner, Phase::Entry, 0, &owner.original().body, &boolean);
    let [left, right] = std::array::from_fn(|_| {
        draft
            .builder
            .project_shape(read, &NoDeclarations, &bounds, &storage)
            .unwrap()
    });
    assert_ne!(left, right);
    let equality = draft.builder.law(Law::Equality(left)).unwrap();
    let transfer = draft.builder.law(Law::Transport(left, right)).unwrap();
    let prepared = draft.finish();
    let program = prepared.program();
    let yes = Value::Boolean(true);
    let no = Value::Boolean(false);
    let left = admit(program, left, &yes, &bounds, &storage).unwrap();
    let right_true = admit(program, right, &yes, &bounds, &storage).unwrap();
    let right_false = admit(program, right, &no, &bounds, &storage).unwrap();
    assert!(left
        .expression_equal(equality, &right_true, &bounds, &storage)
        .unwrap());
    assert!(!left
        .expression_equal(equality, &right_false, &bounds, &storage)
        .unwrap());
    assert!(matches!(
        left.transfer(transfer, &bounds, &storage),
        Ok(Value::Boolean(true))
    ));
    assert!(matches!(
        left.expression_equal(transfer, &right_true, &bounds, &storage),
        Err(TransportError::ForeignLaw(law)) if law == transfer
    ));
}

#[test]
#[trace("FSpec-FR-840-AC-2")]
fn ieee_observation_retains_signed_zero_separately_from_expression_equality() {
    use crate::transport::admit;
    use filament_exact::{FloatType, IeeeValue, IeeeWidth};

    let package = crate::test_support::checked_package();
    let owner = selected(&package);
    let bounds = exact_fixture::bounds();
    let storage = exact_fixture::storage();
    let boolean = ValueType::Boolean;
    let domain = ValueType::Float(FloatType::exact(IeeeWidth::Binary32));
    let member = Member::inputs(owner, &boolean);
    let mut draft = Draft::open(&member);
    let root = draft
        .builder
        .project_shape(
            ReadSite::project(owner, Phase::Entry, 0, &owner.original().body, &domain),
            &NoDeclarations,
            &bounds,
            &storage,
        )
        .unwrap();
    let law = draft.builder.law(Law::Equality(root)).unwrap();
    let prepared = draft.finish();
    let program = prepared.program();
    let zero = Value::Float(IeeeValue::binary32(0));
    let negative_zero = Value::Float(IeeeValue::binary32(1 << 31));
    let zero = admit(program, root, &zero, &bounds, &storage).unwrap();
    let negative_zero = admit(program, root, &negative_zero, &bounds, &storage).unwrap();
    assert!(!zero
        .same_observation(&negative_zero, &bounds, &storage)
        .unwrap());
    assert!(zero
        .expression_equal(law, &negative_zero, &bounds, &storage)
        .unwrap());
    assert_eq!(
        zero.compare_keys(&negative_zero, &bounds, &storage)
            .unwrap(),
        None
    );
}

#[test]
#[trace("FSpec-FR-840-AC-2", "FSpec-FR-840-AC-5")]
fn population_transport_retains_snapshot_order_and_distinguishes_empty_completeness() {
    use crate::shape::{
        PopulationObject, PopulationObservation, PopulationRelationship, PopulationSnapshot,
        PopulationValues, ReferenceDomain, ReferenceTypeCatalog, RelationshipDeclaration,
        RelationshipDirection, RelationshipEnd, RelationshipLink,
    };
    use crate::transport::{admit, Occurrence as Event, TransportError};
    use filament_exact::{
        CardinalityBound, EffectiveId, FieldValue, ObjectId, ObjectReference, PathSegment,
        PopulationId, UniverseId,
    };

    struct Model;
    impl ReferenceTypeCatalog for Model {
        fn conforms(
            &self,
            actual: &EffectiveId,
            expected: &EffectiveId,
            bounds: &ExecutionBounds,
            _: &StorageBudget,
        ) -> Result<bool, Stop> {
            bounds.poll()?;
            Ok(actual == expected)
        }
    }
    struct ObservedFields(FieldValue);
    impl PopulationValues for ObservedFields {
        fn field(&self, _: &ObjectReference, position: usize) -> Option<(&str, &FieldValue)> {
            (position == 0).then_some(("enabled", &self.0))
        }
    }
    struct Snapshot<'a> {
        original: &'a ObservedFields,
        candidate: PopulationObservation<'a>,
    }
    impl PopulationSnapshot for Snapshot<'_> {
        fn population<'a>(
            &'a self,
            _: &PopulationId,
            original: PopulationObservation<'_>,
        ) -> Option<PopulationObservation<'a>> {
            original.has_field_owner(self.original).then_some(self.candidate)
        }

        fn relationship<'a>(
            &'a self,
            _: RelationshipDeclaration<'_>,
            _: &ExecutionBounds,
            _: &StorageBudget,
            visit: &mut dyn FnMut(
                Option<bool>,
                &mut dyn Iterator<Item = RelationshipLink<'a>>,
            ) -> Result<(), Stop>,
        ) -> Result<(), Stop> {
            visit(Some(true), &mut std::iter::empty())
        }
    }

    let package = crate::test_support::checked_package();
    let owner = selected(&package);
    let bounds = exact_fixture::bounds();
    let storage = exact_fixture::storage();
    let node = |name: &str| {
        exact_fixture::node_key("population", vec![PathSegment::Text(name.into())], 0).unwrap()
    };
    let effective = exact_fixture::effective(None, exact_fixture::original("population", "Item"));
    let universe = UniverseId::construct(node("universe"), &bounds, &storage).unwrap();
    let key = PopulationId::construct(node("items"), &bounds, &storage).unwrap();
    let reference = |name: &str| {
        ObjectReference::construct(
            universe.clone(),
            effective.clone(),
            ObjectId::construct(name.into(), &bounds, &storage).unwrap(),
            &bounds,
            &storage,
        )
        .unwrap()
    };
    let members = [reference("first"), reference("second")];
    let original_types = [(effective.clone(), universe.clone())];
    let model = Model;
    let fields = ObservedFields(FieldValue::Present(Value::Boolean(false)));
    let boolean = ValueType::Boolean;
    let member = Member::inputs(owner, &boolean);
    let mut draft = Draft::open(&member);
    let object = draft.builder.reserve_shape().unwrap();
    draft
        .builder
        .define_shape(
            object,
            Shape::Ref(ReferenceDomain::project_members(
                &effective,
                &key,
                &original_types,
                &model,
            )),
        )
        .unwrap();
    let enabled = draft
        .builder
        .field(
            FieldInput::ObjectAttribute {
                declaration: owner,
                name: "enabled",
                position: 0,
            },
            draft.boolean,
            Presence::Required,
        )
        .unwrap();
    let with_live = PopulationObservation::project(&members, true).with_values(&fields);
    let with_partial = PopulationObservation::project(&[], false).with_values(&fields);
    let with_empty = PopulationObservation::project(&[], true).with_values(&fields);
    let end = RelationshipEnd {
        object: &effective,
        role: None,
        multiplicity: None,
    };
    let relationship = RelationshipDeclaration {
        package: "population",
        node: "peer",
        ends: [end, end],
        direction: RelationshipDirection::Bidirectional,
    };
    let link = RelationshipLink {
        ends: [&members[0], &members[1]],
        positions: [Some(7), Some(29)],
        authored_populations: Some(["primary", "alias"]),
    };
    let [live, incomplete, complete, missing, too_many] = [
        (Some(with_live), 2),
        (Some(with_partial), 2),
        (Some(with_empty), 2),
        (None, 2),
        (Some(with_live), 1),
    ]
    .map(|(observation, max)| {
        let shape = draft.builder.reserve_shape().unwrap();
        draft
            .builder
            .define_shape(
                shape,
                Shape::Population {
                    object,
                    cap: Size::Finite(CardinalityBound::at_most(max)),
                    key: &key,
                    observation,
                    objects: Box::new([PopulationObject {
                        concrete: &effective,
                        fields: Box::new([enabled.clone()]),
                    }]),
                    relationships: Box::new([PopulationRelationship {
                        declaration: relationship,
                        complete: observation.map(|extent| extent.complete()),
                        links: if observation.is_some_and(|extent| !extent.members().is_empty()) {
                            Box::new([link])
                        } else {
                            Box::new([])
                        },
                    }]),
                },
            )
            .unwrap();
        shape
    });
    let prepared = draft.finish();
    let program = prepared.program();
    let handle = Value::Population(key.clone());
    for (shape, distinct_complete, expected) in [
        (live, true, &members[..]),
        (complete, true, &[]),
        (incomplete, false, &[]),
    ] {
        let admitted = admit(program, shape, &handle, &bounds, &storage).unwrap();
        let mut census = Vec::new();
        let mut completeness = None;
        let mut observations = 0;
        let mut relationships = Vec::new();
        let mut links = Vec::new();
        admitted
            .walk(&bounds, &storage, |event| {
                match event {
                    Event::PopulationComplete(complete) => completeness = Some(complete),
                    Event::PopulationMember(member) => census.push(member),
                    Event::Exact(Value::Boolean(false)) => observations += 1,
                    Event::PopulationRelationship(index, declaration, complete) => {
                        assert_eq!(declaration.node, "peer");
                        relationships.push((index, complete));
                    }
                    Event::RelationshipLink(index, row, original) => {
                        assert_eq!((index, row), (0, 0));
                        links.push(original);
                    }
                    _ => {}
                }
                Ok(())
            })
            .unwrap();
        assert_eq!(completeness, Some(distinct_complete));
        assert_eq!(observations, expected.len());
        assert_eq!(relationships, [(0, Some(distinct_complete))]);
        if expected.is_empty() {
            assert!(links.is_empty());
        } else {
            assert_eq!(links, [link]);
        }
        assert!(census.into_iter().eq(expected));
    }
    assert!(matches!(
        admit(program, missing, &handle, &bounds, &storage),
        Err(TransportError::MissingObservation(shape)) if shape == missing
    ));
    assert!(matches!(
        admit(program, too_many, &handle, &bounds, &storage),
        Err(TransportError::Cardinality(shape)) if shape == too_many
    ));
    let changed = ObservedFields(FieldValue::Present(Value::Boolean(true)));
    let updated = PopulationObservation::project(&members[1..], true).with_values(&changed);
    let candidate = Snapshot {
        original: &fields,
        candidate: updated,
    };
    let admitted = admit(program, live, &handle, &bounds, &storage).unwrap();
    let mut changed_fields = 0;
    let mut remaining = Vec::new();
    admitted
        .walk_snapshot(&candidate, &bounds, &storage, |event| {
            match event {
                Event::PopulationMember(member) => remaining.push(member),
                Event::Exact(Value::Boolean(true)) => changed_fields += 1,
                Event::RelationshipLink(..) => panic!("the candidate removed its link"),
                _ => {}
            }
            Ok(())
        })
        .unwrap();
    assert_eq!(remaining, [&members[1]]);
    assert_eq!(changed_fields, 1);

    let foreign = Snapshot {
        original: &changed,
        candidate: updated,
    };
    let mut events = 0;
    assert!(matches!(
        admitted.walk_snapshot(&foreign, &bounds, &storage, |_| {
            events += 1;
            Ok(())
        }),
        Err(TransportError::MissingObservation(shape)) if shape == live
    ));
    assert_eq!(events, 0);
}

#[test]
#[trace("FSpec-FR-840-AC-2")]
fn transported_set_rejects_duplicate_and_unsorted_supplied_members() {
    use crate::transport::{
        admit, reify_node, ActiveElement, ActiveNode, ReifiedValue, TransportError,
    };
    use filament_exact::{form_grouped, CardinalityBound, CollectionKind, CollectionType};

    let package = crate::test_support::checked_package();
    let owner = selected(&package);
    let bounds = exact_fixture::bounds();
    let storage = exact_fixture::storage();
    let boolean = ValueType::Boolean;
    let domain = ValueType::collection(
        CollectionType::new(
            CollectionKind::Set,
            ValueType::Boolean,
            Some(CardinalityBound::new(2, 3).unwrap()),
        ),
        &bounds,
        &storage,
    )
    .unwrap();
    let ValueType::Collection(collection) = &domain else {
        panic!("the original set");
    };
    let member = Member::inputs(owner, &boolean);
    let mut draft = Draft::open(&member);
    let root = draft
        .builder
        .project_shape(
            ReadSite::project(owner, Phase::Entry, 0, &owner.original().body, &domain),
            &NoDeclarations,
            &bounds,
            &storage,
        )
        .unwrap();
    let prepared = draft.finish();
    let program = prepared.program();
    let construct = |left, right| {
        form_grouped(
            collection,
            vec![Value::Boolean(left), Value::Boolean(right)],
            &bounds,
            &storage,
        )
        .completed()
        .unwrap()
    };
    let canonical = construct(false, true);
    assert!(admit(program, root, &canonical, &bounds, &storage).is_ok());
    let Some(Shape::Seq { elem, .. }) = program.shape(root) else {
        panic!("the set has a repeated membership shape");
    };
    let yes = ReifiedValue::leaf(program, *elem, Value::Boolean(true), &bounds, &storage).unwrap();
    let no = ReifiedValue::leaf(program, *elem, Value::Boolean(false), &bounds, &storage).unwrap();
    assert!(matches!(
        reify_node(
            program,
            root,
            ActiveNode::Elements(&[ActiveElement::Value(&yes), ActiveElement::Value(&no)]),
            &bounds,
            &storage,
        ),
        Err(TransportError::TraversalOrder(shape)) if shape == root
    ));
    assert!(matches!(
        admit(program, root, &construct(false, false), &bounds, &storage),
        Err(TransportError::DuplicateMember(shape)) if shape == root
    ));
}

#[test]
#[trace("FSpec-FR-840-AC-2")]
fn transported_map_preserves_entry_order_and_refuses_exact_duplicate_keys() {
    use crate::transport::{reify_node, ActiveNode, ReifiedValue, TransportError};
    use filament_exact::{Integer, MapType};

    let package = crate::test_support::checked_package();
    let owner = selected(&package);
    let bounds = exact_fixture::bounds();
    let storage = exact_fixture::storage();
    let domain = ValueType::map(
        MapType::new(ValueType::Integer, ValueType::Boolean, None).unwrap(),
        &bounds,
        &storage,
    ).unwrap();
    let boolean = ValueType::Boolean;
    let member = Member::inputs(owner, &boolean);
    let mut draft = Draft::open(&member);
    let root = draft.builder.project_shape(
        ReadSite::project(owner, Phase::Entry, 0, &owner.original().body, &domain),
        &NoDeclarations, &bounds, &storage,
    ).unwrap();
    let prepared = draft.finish();
    let program = prepared.program();
    let Some(Shape::Map { key, val, .. }) = program.shape(root) else {
        panic!("the original map shape")
    };
    let entry = |number: i64, value| (
        ReifiedValue::leaf(program, *key, Value::Integer(Integer::from(number)), &bounds, &storage).unwrap(),
        ReifiedValue::leaf(program, *val, Value::Boolean(value), &bounds, &storage).unwrap(),
    );
    let distinct = [entry(7, true), entry(2, false)];
    let duplicate = [entry(7, true), entry(7, false)];
    let reify = |entries| reify_node(program, root, ActiveNode::Entries(entries), &bounds, &storage);
    let value = reify(&distinct).unwrap();
    assert!(matches!(value.exact(), Value::Map(map)
        if matches!(map.entries(), [(Value::Integer(first), Value::Boolean(true)),
                                    (Value::Integer(second), Value::Boolean(false))]
            if *first == Integer::from(7_i64) && *second == Integer::from(2_i64))
    ));
    assert!(matches!(
        reify(&duplicate),
        Err(TransportError::DuplicateMember(shape)) if shape == root
    ));
}

#[test]
#[trace("FSpec-FR-840-AC-2")]
fn deep_active_transport_uses_funded_frames_on_a_small_native_stack() {
    use crate::transport::{admit, Occurrence as Event};
    use filament_exact::OptionValue;

    const DEPTH: usize = 512;
    std::thread::Builder::new()
        .stack_size(128 * 1024)
        .spawn(|| {
            let package = crate::test_support::checked_package();
            let owner = selected(&package);
            let bounds = exact_fixture::bounds();
            let storage = exact_fixture::storage();
            let mut domain = ValueType::Boolean;
            let mut value = Value::Boolean(true);
            for _ in 0..DEPTH {
                value = OptionValue::construct_admitted(
                    domain.checked_copy(&bounds, &storage).unwrap(),
                    Some(value),
                    &bounds,
                    &storage,
                )
                .completed()
                .unwrap();
                domain = ValueType::option(domain, &bounds, &storage).unwrap();
            }
            let boolean = ValueType::Boolean;
            let member = Member::inputs(owner, &boolean);
            let mut draft = Draft::open(&member);
            let root = draft
                .builder
                .project_shape(
                    ReadSite::project(owner, Phase::Entry, 0, &owner.original().body, &domain),
                    &NoDeclarations,
                    &bounds,
                    &storage,
                )
                .unwrap();
            let prepared = draft.finish();
            let held = storage.live();
            let admitted = admit(prepared.program(), root, &value, &bounds, &storage).unwrap();
            let mut enter = 0;
            let mut exit = 0;
            admitted
                .walk(&bounds, &storage, |event| {
                    match event {
                        Event::Enter(..) => enter += 1,
                        Event::Exit(..) => exit += 1,
                        _ => {}
                    }
                    Ok(())
                })
                .unwrap();
            assert_eq!(enter, DEPTH + 1);
            assert_eq!(exit, enter);
            assert_eq!(storage.live(), held);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[trace("FSpec-FR-840-AC-2")]
fn binary_utf8_transport_checks_bytes_and_emits_unicode_occurrences() {
    use crate::transport::{admit, Occurrence as Event};
    use filament_exact::{text_from_str, TextProfile, TextType};

    let package = crate::test_support::checked_package();
    let owner = selected(&package);
    let bounds = exact_fixture::bounds();
    let storage = exact_fixture::storage();
    let boolean = ValueType::Boolean;
    let binary = TextType::new(3, 3, TextProfile::BinaryUtf8).unwrap();
    let domain = ValueType::Text(binary);
    let member = Member::inputs(owner, &boolean);
    let mut draft = Draft::open(&member);
    let root = draft
        .builder
        .project_shape(
            ReadSite::project(owner, Phase::Entry, 0, &owner.original().body, &domain),
            &NoDeclarations,
            &bounds,
            &storage,
        )
        .unwrap();
    let prepared = draft.finish();
    let value = Value::Text(
        text_from_str("€", &binary, &bounds, &storage)
            .completed()
            .unwrap(),
    );
    let admitted = admit(prepared.program(), root, &value, &bounds, &storage).unwrap();
    let mut count = None;
    let mut observed = Vec::new();
    admitted
        .walk(&bounds, &storage, |event| {
            match event {
                Event::Count(active) => count = Some(active),
                Event::Unicode(char) => observed.push(char),
                _ => {}
            }
            Ok(())
        })
        .unwrap();
    assert_eq!(count, Some(1));
    assert_eq!(observed, ['€']);
}

#[test]
#[trace("FSpec-FR-840-AC-2")]
fn native_string_and_bytes_emit_the_original_payload_before_elements() {
    use crate::transport::{admit, Occurrence as Event};

    let package = crate::test_support::checked_package();
    let owner = selected(&package);
    let bounds = exact_fixture::bounds();
    let storage = exact_fixture::storage();
    let boolean = ValueType::Boolean;
    let domains = [ValueType::String, ValueType::Bytes];
    let member = Member::inputs(owner, &boolean);
    let mut draft = Draft::open(&member);
    let roots = domains.each_ref().map(|domain| {
        draft.builder.project_shape(
            ReadSite::project(owner, Phase::Entry, 0, &owner.original().body, domain),
            &NoDeclarations,
            &bounds,
            &storage,
        ).unwrap()
    });
    let prepared = draft.finish();
    let values = [
        Value::string("€", &bounds, &storage).unwrap(),
        Value::bytes(&[0, 255], &bounds, &storage).unwrap(),
    ];
    for ((shape, value), length) in roots.into_iter().zip(&values).zip([1, 2]) {
        let admitted = admit(prepared.program(), shape, value, &bounds, &storage).unwrap();
        let mut native_seen = false;
        let mut count = None;
        admitted.walk(&bounds, &storage, |event| {
            match event {
                Event::Exact(native) => {
                    assert!(count.is_none() && std::ptr::eq(native, value));
                    native_seen = true;
                }
                Event::Count(active) => {
                    assert!(native_seen);
                    count = Some(active);
                }
                Event::Unicode(_) | Event::Octet(_) => assert!(count.is_some()),
                _ => {}
            }
            Ok(())
        }).unwrap();
        assert_eq!(count, Some(length));
        assert!(admitted.same_observation(&admitted, &bounds, &storage).unwrap());
    }
}
