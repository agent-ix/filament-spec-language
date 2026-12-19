// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-136 "Selecting the concrete protocol", "Coverage over a protocol
//! subject" and "Order of the checks", and FR-214 (TC-541, TC-659): the S3
//! check of a refinement whose step rows select a protocol clause, over
//! fixture R of the protocol obligation tests as the concrete model and a
//! one-operation model `A` as the abstract one.
//!
//! Every assertion is on the refusal's typed cause and the text of its span.

use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
use fsl_forms::build_unit;
use fsl_foundation::diagnostic::Code;
use fsl_foundation::SourceIdentity;
use ix_trace_rs::trace;

use fsl_foundation::Span;

use crate::check::{
    observation, AbstractSide, CheckCause, LabelStep, PackageDeclarations, RefinementCatalogNode,
    RefinementCause, RefinementFairnessOrigin, RefinementRefusal, RefinementThreadTarget, RowClass,
    RowObservation, SemanticCheckRefusal, SourceCheckedGraph, StepLabel, UnsupportedFeature,
};
use crate::model::accounting::ModelNormalizationLimits;
use crate::model::domain_package::{
    DomainPackage, DomainPackageRecord, Extent, FieldMemberRecord, Multiplicity, NativeValueType,
    ObjectTypeRecord, OperationMemberRecord, OperationParameterRecord, PopulationRecord,
    RecordValueTypeRecord, ScalarTypeRecord, ScalarValueDomain, ValueTypeRef,
};
use crate::model::intake::SelectedModel;
use crate::model::normalize::{normalize, NormalizeOutcome};
use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use filament_checked::model::domain_package::OperationEffect;
use filament_checked::model::refinement::{
    CheckedMemoryStepKind, CheckedProtocolStepKind, CheckedRefinement, CheckedStepClass,
};

#[allow(dead_code)]
mod fixture {
    use crate as semantics;
    include!("../../../../tests/fixtures/protocol_obligations.rs");
}
use fixture::{obligation_model_with, HEADER};

mod pass_pins;

/// Fixture R with the population `nodes` of its `Node`s.
fn concrete_model() -> SelectedModel {
    obligation_model_with(vec![DomainPackageRecord::Population(PopulationRecord {
        key: DeclarationKey {
            package: "example/protocol-obligations".to_owned(),
            node: "ix://example/protocol-obligations/nodes".to_owned(),
        },
        member_types: vec![DeclarationKey {
            package: "example/protocol-obligations".to_owned(),
            node: "ix://example/protocol-obligations/Node".to_owned(),
        }],
        extent: Extent::Closed,
        symmetric: false,
    })])
}

const ABSTRACT: &str = "example/protocol-abstract";

fn abstract_key(name: &str) -> DeclarationKey {
    DeclarationKey {
        package: ABSTRACT.to_owned(),
        node: format!("ix://{ABSTRACT}/{name}"),
    }
}

/// The abstract model `A`: an object type `Acc` with the field `total` and
/// the operations `add()` and `addBy(n)`, which modify their receiver's
/// `total`.
fn abstract_model() -> SelectedModel {
    let records = vec![
        DomainPackageRecord::ObjectType(ObjectTypeRecord {
            key: abstract_key("Acc"),
            interface_features: None,
            abstract_type: false,
            supertypes: Vec::new(),
        }),
        DomainPackageRecord::FieldMember(FieldMemberRecord {
            key: abstract_key("Acc/total"),
            owner: abstract_key("Acc"),
            value_type: ValueTypeRef::Native(NativeValueType::Integer),
            multiplicity: Multiplicity {
                lower: 1,
                upper: Some(1),
                ordered: false,
                unique: true,
            },
            presence: filament_exact::Presence::Required,
            subsets: Vec::new(),
            redefines: None,
            position: 0,
        }),
    ];
    let operation = |name: &str, parameters: Vec<OperationParameterRecord>| {
        DomainPackageRecord::OperationMember(OperationMemberRecord {
            key: abstract_key(&format!("Acc/{name}")),
            owner: abstract_key("Acc"),
            parameters,
            result: None,
            effect: OperationEffect {
                receiver_modifies: vec![abstract_key("Acc/total")],
                ..OperationEffect::default()
            },
            requires: Vec::new(),
            ensures: Vec::new(),
            has_body: false,
            redefines: None,
        })
    };
    let amount = OperationParameterRecord {
        key: abstract_key("Acc/addBy/n"),
        value_type: ValueTypeRef::Native(NativeValueType::Integer),
        multiplicity: Multiplicity {
            lower: 1,
            upper: Some(1),
            ordered: false,
            unique: true,
        },
        presence: filament_exact::Presence::Required,
    };
    let records: Vec<DomainPackageRecord> = records
        .into_iter()
        .chain([
            operation("add", Vec::new()),
            operation("addBy", vec![amount]),
            DomainPackageRecord::Population(PopulationRecord {
                key: abstract_key("accs"),
                member_types: vec![abstract_key("Acc")],
                extent: Extent::Closed,
                symmetric: false,
            }),
        ])
        .collect();
    let package = DomainPackage::new(
        DomainPackageRef {
            identity: ABSTRACT.to_owned(),
        },
        records,
    );
    let NormalizeOutcome::Completed(view) =
        normalize(
            &package,
            ModelNormalizationLimits::UNLIMITED,
            crate::check::test_exact::bounds(),
            crate::check::test_exact::storage(),
        )
    else {
        panic!("the abstract fixture normalizes");
    };
    SelectedModel {
        alias: "A".to_owned(),
        span: fsl_foundation::Span { start: 0, end: 0 },
        view,
        operation_clauses: Vec::new(),
        type_invariants: Vec::new(),
    }
}

/// The unit header: fixture R as `M`, the abstract model as `A`, and the
/// protocol profile when `protocol_profile`.
fn header(protocol_profile: bool) -> String {
    let profile = if protocol_profile {
        "profile pp = \"filament.protocol.finite-global/v1\";\n"
    } else {
        ""
    };
    HEADER.replacen("model M", &format!("{profile}model M"), 1)
        + &format!("model A = \"{ABSTRACT}\";\n")
}

/// A refusal with the text of the unit it is located at.
#[derive(Debug)]
struct Refused {
    refusal: SemanticCheckRefusal,
    at: String,
}

impl Refused {
    fn refinement(&self) -> &RefinementCause {
        let CheckCause::Refinement(refusal) = self.refusal.cause.as_ref() else {
            panic!("a refinement refusal: {:?}", self.refusal);
        };
        &refusal.cause
    }

    fn refinement_refusal(&self) -> &RefinementRefusal {
        let CheckCause::Refinement(refusal) = self.refusal.cause.as_ref() else {
            panic!("a refinement refusal: {:?}", self.refusal);
        };
        refusal
    }

    fn pair(&self) -> (Code, Option<&'static str>) {
        (self.refusal.cause.code(), self.refusal.cause.cause())
    }
}

fn check_text(text: &str) -> Result<SourceCheckedGraph, Vec<Refused>> {
    check_with_internals(text, None)
}

/// `check_text` with the unit's `refinement_internals` value (FR-147).
fn check_with_internals(
    text: &str,
    internals: Option<serde_json::Value>,
) -> Result<SourceCheckedGraph, Vec<Refused>> {
    check_over(text, vec![concrete_model(), abstract_model()], internals)
}

/// Checks the unit `text` over `models`, with its `refinement_internals`
/// value, if any.
fn check_over(
    text: &str,
    models: Vec<SelectedModel>,
    internals: Option<serde_json::Value>,
) -> Result<SourceCheckedGraph, Vec<Refused>> {
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{text}: {:?}", parsed.diagnostics());
    let unit = build_unit(&parsed).expect("S2 builds the unit");
    let mut assembled = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        models,
        Vec::new(),
        crate::check::test_exact::bounds(),
        crate::check::test_exact::storage(),
    )
    .unwrap_or_else(|refusal| panic!("{text}: the assembler refuses: {refusal:?}"))
    .with_unwritten_refinements()
    .with_unwritten_protocols();
    if let Some(internals) = internals {
        assembled = assembled.with_refinement_internals(internals);
    }
    let regions = assembled.regions();
    assembled
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .map_err(|refusals| {
            refusals
                .into_iter()
                .map(|refusal| {
                    let region = regions
                        .refusal_region(&refusal)
                        .unwrap_or_else(|| panic!("{refusal:?} names a region"));
                    let (start, end) = (
                        usize::try_from(region.start()).expect("a start"),
                        usize::try_from(region.end()).expect("an end"),
                    );
                    Refused {
                        at: text[start..end].to_owned(),
                        refusal,
                    }
                })
                .collect()
        })
}

fn checks(text: &str) -> SourceCheckedGraph {
    check_text(text).unwrap_or_else(|refusals| panic!("{text}: {refusals:?}"))
}

fn refused(text: &str) -> Vec<Refused> {
    match check_text(text) {
        Ok(_) => panic!("{text}: expected a refusal"),
        Err(refusals) => refusals,
    }
}

fn only(found: &[Refused]) -> &Refused {
    let [only] = found else {
        panic!("one refusal: {found:?}");
    };
    only
}

/// ADR-027 §7's `Fill` over fixture R: `step` and `undo` in the two branches
/// of the `parallel` `Both`, and the `finish` node `Done`. `parallel` is the
/// text between the name `Both` and its brace.
fn fill(memory: &str) -> String {
    format!(
        "protocol Fill using pp over (k: M::Node) on origin {{\n\
         role w on M::Node;\n\
         run sequence Main {{\n\
         parallel Both {memory} {{\n\
         branch left attempt A by w on M::Node::step contracts [] \
         as (a: M::Flag) {{ true }};\n\
         branch right attempt B by w on M::Node::undo contracts [] \
         as (b: M::Flag) {{ true }};\n\
         }} join all [left, right];\n\
         }}\n\
         finish Done as (d: M::Receipt) {{ true }};\n\
         }}\n"
    )
}

/// The refinement of `A::Acc` by `Fill` that ADR-027 §7 gives (FR-214's
/// first example), with `rows` as its step rows.
fn refinement(rows: &str) -> String {
    named_refinement("FillRefinesAcc", rows)
}

fn named_refinement(name: &str, rows: &str) -> String {
    format!(
        "refinement {name} using t abstract A concrete M {{\n\
         population A::accs from M::nodes;\n\
         object A::Acc from M::Node {{ total = self.total; }}\n\
         {rows}\n\
         }}\n"
    )
}

/// The rows of FR-214-AC-1.
const ROWS: &str = "step M::Node::step -> A::Acc::add(self);\n\
    step M::Node::undo -> A::Acc::add(self);\n\
    step fork M::Fill::Both -> stutter;\n\
    step join M::Fill::Both -> stutter;\n\
    step memory drain -> stutter;\n\
    step M::Fill::Done -> stutter;";

fn unit(protocol: &str, rows: &str) -> String {
    header(true) + protocol + &refinement(rows)
}

/// FR-137-AC-3 (TC-542): a concrete protocol contributes a scheduler member
/// for the root and each parallel branch; authored constraints join them, and
/// `scheduling adversarial` removes only the scheduler-origin members.
#[trace("TC-542", "FR-137-AC-3")]
#[test]
fn protocol_refinement_fairness_includes_default_scheduler_members() {
    let check_scheduler_set = |refinement: Refinement<'_>| {
        let fairness = refinement.concrete_fairness();
        let scheduler: Vec<_> = fairness
            .iter()
            .filter(|member| member.origin() == RefinementFairnessOrigin::Scheduler)
            .collect();
        assert_eq!(scheduler.len(), 3);
        assert!(scheduler.iter().all(|member| {
            member.kind() == FairnessKind::Weak
                && member.granularity() == FairnessGranularity::Whole
                && member.operation_constraint().is_none()
        }));
        let targets: Vec<_> = scheduler
            .iter()
            .map(|member| member.thread_target().expect("scheduler target"))
            .cloned()
            .collect();
        assert_eq!(
            targets,
            [
                RefinementThreadTarget::Root,
                RefinementThreadTarget::Branch {
                    parallel: "Main/Both".to_owned(),
                    branch: "left".to_owned(),
                },
                RefinementThreadTarget::Branch {
                    parallel: "Main/Both".to_owned(),
                    branch: "right".to_owned(),
                },
            ]
        );
    };

    let graph = checks(&unit(&fill(""), ROWS));
    let refinement = only_refinement(&graph);
    check_scheduler_set(refinement);
    assert_eq!(refinement.concrete_fairness().len(), 3);

    let authored = "assume fair weak each M::Node::step;";
    let graph = checks(&unit(&fill(""), &format!("{ROWS}\n{authored}")));
    let refinement = only_refinement(&graph);
    check_scheduler_set(refinement);
    let authored_members: Vec<_> = refinement
        .concrete_fairness()
        .iter()
        .filter(|member| member.origin() == RefinementFairnessOrigin::Authored)
        .collect();
    assert_eq!(authored_members.len(), 1);
    assert_eq!(refinement.concrete_fairness().len(), 4);
    assert_eq!(
        authored_members[0]
            .operation_constraint()
            .expect("authored operation constraint")
            .operation()
            .name(),
        "step"
    );

    let adversarial = fill("").replace(
        "role w on M::Node;",
        "role w on M::Node;\nscheduling adversarial;",
    );
    let graph = checks(&unit(&adversarial, &format!("{ROWS}\n{authored}")));
    let fairness = only_refinement(&graph).concrete_fairness();
    assert_eq!(fairness.len(), 1);
    assert_eq!(fairness[0].origin(), RefinementFairnessOrigin::Authored);

    let graph = checks(&unit(REFUNDS, REFUND_ROWS));
    let scheduler: Vec<_> = only_refinement(&graph)
        .concrete_fairness()
        .iter()
        .filter(|member| member.origin() == RefinementFairnessOrigin::Scheduler)
        .collect();
    assert_eq!(
        scheduler
            .iter()
            .map(|member| member.thread_target().expect("scheduler target"))
            .cloned()
            .collect::<Vec<_>>(),
        [
            RefinementThreadTarget::Root,
            RefinementThreadTarget::CompensationTemplate {
                name: "Refund".to_owned(),
            },
        ]
    );

    let adversarial = REFUNDS.replace(
        "run sequence Main {",
        "scheduling adversarial;\nrun sequence Main {",
    );
    let graph = checks(&unit(&adversarial, REFUND_ROWS));
    assert!(only_refinement(&graph).concrete_fairness().is_empty());
}

/// A checked refinement with the facts beside it.
#[derive(Clone, Copy)]
struct Refinement<'g> {
    record: &'g CheckedRefinement,
    facts: &'g crate::check::source_facts::RefinementFacts,
}

impl std::ops::Deref for Refinement<'_> {
    type Target = CheckedRefinement;

    fn deref(&self) -> &CheckedRefinement {
        self.record
    }
}

impl<'g> Refinement<'g> {
    fn steps(&self) -> &'g [filament_checked::model::refinement::CheckedStepRow] {
        self.record.steps()
    }

    fn concrete_protocol(&self) -> Option<&'g filament_exact::NodeKey> {
        self.record.concrete_protocol()
    }

    fn abstract_side(&self) -> &'g AbstractSide {
        self.facts.abstract_side()
    }

    fn abstract_internal(&self) -> &'g [crate::check::AbstractStepClass] {
        self.facts.abstract_internal()
    }

    fn concrete_fairness(&self) -> &'g [crate::check::RefinementFairness] {
        self.facts.concrete_fairness()
    }

    fn class_catalog(&self) -> Option<&'g crate::check::RefinementClassCatalog> {
        self.facts.class_catalog()
    }

    fn step_simulations(&self) -> &'g [crate::check::StepSimulationEntry] {
        self.facts.step_simulations()
    }
}

fn only_refinement(graph: &SourceCheckedGraph) -> Refinement<'_> {
    let [record] = graph.checked().refinements() else {
        panic!("one refinement: {:?}", graph.checked().refinements());
    };
    Refinement {
        record,
        facts: &graph.refinement_facts()[0],
    }
}

fn assert_missing_row(cause: &RefinementCause, class: RowClass, name: &str) {
    assert!(matches!(
        cause,
        RefinementCause::MissingRow {
            class: found_class,
            name: found_name,
        } if *found_class == class && found_name == name
    ));
}

/// The text of the unit that `span` covers.
fn text_of(text: &str, span: Span) -> &str {
    &text[span.start..span.end]
}

/// `Fill`'s refinement checks, every step class of `Fill` has exactly one row
/// and the attempts are visible while the control steps are internal.
#[trace("TC-659", "FR-214-AC-1")]
#[test]
fn a_protocol_refinement_has_one_row_per_step_class() {
    let graph = checks(&unit(&fill(""), ROWS));
    let refinement = only_refinement(&graph);
    let classes: Vec<&CheckedStepClass> =
        refinement.steps().iter().map(|row| row.class()).collect();
    let node = |name: &str| {
        let protocol = graph.checked().protocol("Fill").expect("the checked Fill");
        protocol
            .controls()
            .controls()
            .iter()
            .find(|control| control.name() == name)
            .map(|control| control.node())
            .or_else(|| {
                protocol
                    .finish()
                    .filter(|(_, finish)| *finish == name)
                    .map(|(node, _)| node)
            })
            .unwrap_or_else(|| panic!("a node {name}"))
    };
    let operation = |name: &str| {
        CheckedStepClass::Operation(DeclarationKey {
            package: "example/protocol-obligations".to_owned(),
            node: format!("ix://example/protocol-obligations/Node/{name}"),
        })
    };
    assert_eq!(
        classes,
        [
            &operation("step"),
            &operation("undo"),
            &CheckedStepClass::ProtocolNode {
                kind: CheckedProtocolStepKind::Fork,
                node: node("Both"),
            },
            &CheckedStepClass::ProtocolNode {
                kind: CheckedProtocolStepKind::Join,
                node: node("Both"),
            },
            &CheckedStepClass::MemoryStep(CheckedMemoryStepKind::Drain),
            &CheckedStepClass::ProtocolNode {
                kind: CheckedProtocolStepKind::Finish,
                node: node("Done"),
            },
        ],
    );
    // The attempts are visible with `add`'s label, the control steps internal.
    let observed: Vec<RowObservation> = refinement.steps().iter().map(observation).collect();
    let label = |observed: &RowObservation| match observed {
        RowObservation::Visible { label } => label.clone(),
        other => panic!("a visible row, got {other:?}"),
    };
    let add = StepLabel {
        step: LabelStep::Operation(abstract_key("Acc/add")),
        open_arguments: Vec::new(),
        binds_result: false,
    };
    assert_eq!(label(&observed[0]), add);
    assert_eq!(label(&observed[1]), add);
    assert_eq!(
        observed[2..],
        [
            RowObservation::Internal,
            RowObservation::Internal,
            RowObservation::Internal,
            RowObservation::Internal
        ]
    );
    // `Fill`'s whole graph is written (its `parallel` since QSL-1186), so
    // its clause key is recorded.
    assert!(refinement.concrete_protocol().is_some());
    // A protocol subject writes no per-step simulation record yet: FR-146
    // gives no extent for a protocol row's `Step` record (STD-493 comment
    // c699936f).
    assert_eq!(refinement.step_simulations(), []);
}

/// Selection half of FR-135-AC-10 (the header grammar is not built): the rows
/// that name `Fill` select it, and the clause is recorded by its
/// node whichever way the clause and the refinement are ordered; a clause
/// whose profile alias the unit does not declare (`pp` under `header(false)`)
/// has no node to record, so the unit refuses `missing-name` at the alias.
#[trace("TC-541", "FR-136-AC-6", "TC-540", "FR-135-AC-10")]
#[test]
fn the_rows_select_the_concrete_protocol_and_record_its_node() {
    let graph = checks(&unit(&fill(""), ROWS));
    let protocol = only_refinement(&graph).concrete_protocol();
    assert!(protocol.is_some());
    // The same key whichever way the clause and the refinement are ordered.
    let reversed = header(true) + &refinement(ROWS) + &fill("");
    assert_eq!(
        only_refinement(&checks(&reversed)).concrete_protocol(),
        protocol
    );

    let text = header(false) + &fill("") + &refinement(ROWS);
    let found = refused(&text);
    let unselected = only(&found);
    assert_eq!(
        unselected.pair(),
        (Code::MissingDeclaration, Some("missing-name"))
    );
    assert_eq!(unselected.at, "pp");
    assert!(matches!(
        unselected.refusal.cause.as_ref(),
        CheckCause::ProtocolAnchor(cause)
            if matches!(cause.as_ref(), crate::check::refusal::ProtocolAnchorCause::MissingProfile { alias, .. } if alias == "pp")
    ));
}

/// A missing `join` or `finish` row refuses naming it, and a second row for
/// one class conflicts with the first.
#[trace("TC-659", "FR-214-AC-2", "FR-136-AC-4")]
#[test]
fn a_missing_or_doubled_row_refuses() {
    let protocol = fill("");
    let without = |row: &str| refinement(&ROWS.replace(row, ""));
    let join = "step join M::Fill::Both -> stutter;";
    let found = refused(&(header(true) + &protocol + &without(join)));
    let join_missing = only(&found);
    assert_eq!(
        join_missing.pair(),
        (Code::MissingDeclaration, Some("missing-name"))
    );
    assert_missing_row(
        join_missing.refinement(),
        RowClass::Node,
        "join M::Fill::Both",
    );
    assert_eq!(join_missing.at, "FillRefinesAcc");

    let finish = "step M::Fill::Done -> stutter;";
    let found = refused(&(header(true) + &protocol + &without(finish)));
    assert_missing_row(only(&found).refinement(), RowClass::Node, "M::Fill::Done");

    // The `fork` and `join` rows absent: the `fork` is named first, in
    // source order. With no row naming `Fill` at all the subject is a model
    // subject, so `Done`'s row is what selects the protocol here.
    let rows = "step M::Node::step -> A::Acc::add(self);\n\
                step M::Node::undo -> A::Acc::add(self);\n\
                step memory drain -> stutter;\n\
                step M::Fill::Done -> stutter;";
    let found = refused(&unit(&protocol, rows));
    let names: Vec<&RefinementCause> = found.iter().map(Refused::refinement).collect();
    assert_eq!(names.len(), 2);
    assert_missing_row(names[0], RowClass::Node, "fork M::Fill::Both");
    assert_missing_row(names[1], RowClass::Node, "join M::Fill::Both");

    // Two rows for the `step` operation, and two for the `join` node.
    let doubled = format!("{ROWS}\nstep M::Node::step -> stutter;");
    let text = unit(&protocol, &doubled);
    let found = refused(&text);
    let second = only(&found);
    assert_eq!(
        second.pair(),
        (Code::InvalidModelBinding, Some("conflicting-binding"))
    );
    assert_eq!(second.at, "step M::Node::step -> stutter;");
    let RefinementCause::Conflicting { name, first } = second.refinement() else {
        panic!("a conflict: {:?}", second.refinement());
    };
    assert_eq!(name, "M::Node::step");
    assert_eq!(
        text_of(&text, *first),
        "step M::Node::step -> A::Acc::add(self);"
    );

    let doubled = format!("{ROWS}\nstep join M::Fill::Both -> any;");
    let found = refused(&unit(&protocol, &doubled));
    let join_twice = only(&found);
    assert_eq!(
        join_twice.pair(),
        (Code::InvalidModelBinding, Some("conflicting-binding"))
    );
    let RefinementCause::Conflicting { name, first } = join_twice.refinement() else {
        panic!("a repeated join row, got {:?}", join_twice.refinement());
    };
    assert_eq!(name, "join M::Fill::Both");
    assert_eq!(*first, join_twice_first(&unit(&protocol, &doubled)));
}

fn join_twice_first(text: &str) -> Span {
    let start = text
        .find("step join M::Fill::Both -> stutter;")
        .expect("the first join row");
    Span {
        start,
        end: start + "step join M::Fill::Both -> stutter;".len(),
    }
}

/// A node row for an attempt maps it and takes precedence over its
/// operation's row, which may remain beside it unused; an attempt with
/// neither row refuses naming its node.
#[trace("TC-659", "FR-214-AC-3", "FR-136-AC-4")]
#[test]
fn an_attempt_node_row_takes_precedence_over_its_operation_row() {
    let protocol = fill("");
    // `A` maps by its node row; `step` stays beside it, unused by `A`.
    let rows = format!("{ROWS}\nstep M::Fill::A -> any;");
    let graph = checks(&unit(&protocol, &rows));
    let refinement = only_refinement(&graph);
    let attempt = refinement
        .steps()
        .iter()
        .find(|row| matches!(row.class(), CheckedStepClass::AttemptNode(_)))
        .expect("the node row of A");
    assert_eq!(observation(attempt), RowObservation::Either);
    assert_eq!(refinement.steps().len(), 7);

    // With the node row, `step`'s operation row is not needed: `A` is the
    // only attempt of `step`.
    let rows = "step M::Fill::A -> stutter;\n\
                step M::Node::undo -> A::Acc::add(self);\n\
                step fork M::Fill::Both -> stutter;\n\
                step join M::Fill::Both -> stutter;\n\
                step memory drain -> stutter;\n\
                step M::Fill::Done -> stutter;";
    let graph = checks(&unit(&protocol, rows));
    assert_eq!(only_refinement(&graph).steps().len(), 6);

    // `B` has neither a node row nor an operation row.
    let rows = "step M::Node::step -> A::Acc::add(self);\n\
                step fork M::Fill::Both -> stutter;\n\
                step join M::Fill::Both -> stutter;\n\
                step memory drain -> stutter;\n\
                step M::Fill::Done -> stutter;";
    let found = refused(&unit(&protocol, rows));
    assert_missing_row(only(&found).refinement(), RowClass::Node, "M::Fill::B");
}

/// One protocol per refinement. Covers FR-136-AC-9's first sentence only: a
/// clause declared in another package cannot be supplied by these fixtures,
/// so its sentence is untested. Rows that name `P`, `Q` and `R` select `P` and
/// refuse `Q` and `R` once each at their first row, naming `P`'s first row; a name that is no
/// protocol refuses at its segment; a clause whose roles act on another model
/// refuses `malformed-declaration` at the protocol name.
#[trace("TC-541", "FR-136-AC-6", "FR-136-AC-9")]
#[test]
fn a_refinement_checks_one_protocol_and_refuses_the_others_once() {
    let other = fill("").replace("protocol Fill", "protocol Other");
    let third = fill("").replace("protocol Fill", "protocol Third");
    let protocols = fill("") + &other + &third;
    let rows = format!(
        "{ROWS}\nstep M::Other::Done -> stutter;\nstep M::Third::Done -> stutter;\n\
         step M::Other::Done -> stutter;\nstep M::Third::Done -> stutter;"
    );
    let text = header(true) + &protocols + &refinement(&rows);
    let found = refused(&text);
    let [other_refusal, third_refusal] = &found[..] else {
        panic!("two refusals: {found:?}");
    };
    for (refused, name, row) in [
        (other_refusal, "Other", "step M::Other::Done -> stutter;"),
        (third_refusal, "Third", "step M::Third::Done -> stutter;"),
    ] {
        assert_eq!(
            refused.pair(),
            (Code::InvalidModelBinding, Some("conflicting-binding"))
        );
        // The first row naming the protocol, not the repeated one.
        assert_eq!(refused.at, row);
        assert_eq!(
            refused.refinement_refusal().span.start,
            text.find(row).unwrap()
        );
        let RefinementCause::Conflicting { name: named, first } = refused.refinement() else {
            panic!("a conflict: {:?}", refused.refinement());
        };
        assert_eq!(named, name);
        assert_eq!(
            text_of(&text, *first),
            "step fork M::Fill::Both -> stutter;"
        );
    }

    // A protocol name that is no clause, at the segment.
    let rows = format!("{ROWS}\nstep M::Nope::Done -> stutter;");
    let found = refused(&unit(&fill(""), &rows));
    let nope = only(&found);
    assert_eq!(
        nope.pair(),
        (Code::MissingDeclaration, Some("missing-name"))
    );
    assert_eq!(nope.at, "Nope");

    // A clause whose roles act on another model.
    let abstract_clause = fill("")
        .replace("protocol Fill", "protocol Abs")
        .replace("role w on M::Node;", "role w on A::Acc;");
    let rows = format!("{ROWS}\nstep M::Abs::Done -> stutter;\nstep M::Abs::Done -> any;");
    let text = header(true) + &fill("") + &abstract_clause + &refinement(&rows);
    let found = refused(&text);
    let wrong_model = found
        .iter()
        .find(|refused| refused.pair().1 == Some("malformed-declaration"))
        .unwrap_or_else(|| panic!("a malformed refusal: {found:?}"));
    assert_eq!(wrong_model.pair().0, Code::InvalidModelBinding);
    assert_eq!(wrong_model.at, "Abs");
    assert!(matches!(
        wrong_model.refinement(),
        RefinementCause::Malformed { name } if name == "Abs"
    ));
    // Once, whichever number of rows name it.
    assert_eq!(
        found
            .iter()
            .filter(|refused| refused.pair().1 == Some("malformed-declaration"))
            .count(),
        1,
        "{found:?}"
    );
}

/// Model-subject half of FR-136-AC-6: a refinement whose rows name no protocol has a model subject and no
/// `concrete_protocol`; a `memory` row then refuses at its kind.
#[trace("TC-541", "FR-136-AC-6")]
#[test]
fn a_refinement_with_no_protocol_row_is_a_model_subject() {
    let rows = "step M::Node::step -> A::Acc::add(self);\n\
                step M::Node::undo -> A::Acc::add(self);";
    let graph = checks(&(header(true) + &refinement(rows)));
    assert_eq!(only_refinement(&graph).concrete_protocol(), None);
    assert_eq!(only_refinement(&graph).steps().len(), 2);

    let with_memory = format!("{rows}\nstep memory flush -> stutter;");
    let found = refused(&(header(true) + &refinement(&with_memory)));
    let flush = only(&found);
    assert_eq!(
        flush.pair(),
        (Code::MissingDeclaration, Some("missing-name"))
    );
    assert_eq!(flush.at, "flush");
}

/// The rows check whether `Fill` is declared before or after the refinement, and a
/// clause refused by its own checks reports its refusals alone.
#[trace("TC-659", "FR-214-AC-5")]
#[test]
fn the_coverage_waits_for_the_clause_and_a_refused_clause_reports_alone() {
    let before = header(true) + &fill("") + &refinement(ROWS);
    let after = header(true) + &refinement(ROWS) + &fill("");
    assert!(check_text(&before).is_ok());
    assert!(check_text(&after).is_ok());

    // A missing row is reported in either order.
    let partial = "step M::Node::step -> A::Acc::add(self);\n\
                   step M::Node::undo -> A::Acc::add(self);\n\
                   step fork M::Fill::Both -> stutter;\n\
                   step memory drain -> stutter;\n\
                   step M::Fill::Done -> stutter;";
    for text in [
        header(true) + &fill("") + &refinement(partial),
        header(true) + &refinement(partial) + &fill(""),
    ] {
        let found = refused(&text);
        assert_missing_row(
            only(&found).refinement(),
            RowClass::Node,
            "join M::Fill::Both",
        );
    }

    // `Fill` refused by its own checks: a nested `memory` default that
    // differs from its outermost `parallel`'s.
    let broken = fill("memory tso").replace(
        "branch left attempt A by w on M::Node::step contracts [] as (a: M::Flag) { true };",
        "branch left parallel Inner memory sc { \
         branch x attempt X by w on M::Node::step contracts [] as (xx: M::Flag) { true }; \
         branch y attempt Y by w on M::Node::step contracts [] as (yy: M::Flag) { true }; \
         } join all [x, y];",
    );
    for text in [
        header(true) + &broken + &refinement(ROWS),
        header(true) + &refinement(ROWS) + &broken,
    ] {
        let found = refused(&text);
        assert!(!found.is_empty());
        for refused in &found {
            assert!(
                matches!(
                    refused.refusal.cause.as_ref(),
                    CheckCause::ProtocolAnchor(_)
                ),
                "the clause's own refusal alone: {refused:?}"
            );
        }
    }
}

/// A refusal of a row the clause does not decide is still
/// reported beside a refused clause's own refusals.
#[trace("TC-541", "FR-136-AC-8")]
#[test]
fn a_refusal_of_a_row_outside_the_clause_is_reported_beside_a_refused_clause() {
    let broken = fill("memory tso").replace(
        "branch left attempt A by w on M::Node::step contracts [] as (a: M::Flag) { true };",
        "branch left parallel Inner memory sc { \
         branch x attempt X by w on M::Node::step contracts [] as (xx: M::Flag) { true }; \
         branch y attempt Y by w on M::Node::step contracts [] as (yy: M::Flag) { true }; \
         } join all [x, y];",
    );
    // `add` takes no argument: the row is refused whatever the clause is.
    let rows = ROWS.replace(
        "step M::Node::step -> A::Acc::add(self);",
        "step M::Node::step -> A::Acc::add(self, 1);",
    );
    let found = refused(&(header(true) + &broken + &refinement(&rows)));
    assert!(
        found
            .iter()
            .any(|refused| refused.pair() == (Code::IllTyped, Some("operator-ineligible"))),
        "{found:?}"
    );
    assert!(
        found.iter().any(|refused| matches!(
            refused.refusal.cause.as_ref(),
            CheckCause::ProtocolAnchor(_)
        )),
        "the clause's own refusal: {found:?}"
    );
    assert!(
        found.iter().all(|refused| !matches!(
            refused.refinement_or_none(),
            Some(RefinementCause::MissingRow { .. })
        )),
        "no coverage refusal: {found:?}"
    );
    // The one-list check reports the protocol's own refusals first, then the
    // refinement's row refusal, and nothing a later stage adds in
    // consequence of the refused protocol.
    let first_row = found
        .iter()
        .position(|refused| refused.refinement_or_none().is_some())
        .expect("the row refusal is reported");
    assert!(
        found[..first_row].iter().all(|refused| matches!(
            refused.refusal.cause.as_ref(),
            CheckCause::ProtocolAnchor(_)
        )) && first_row > 0,
        "protocol refusals lead: {found:?}"
    );
    assert!(
        found.iter().all(|refused| matches!(
            refused.refusal.cause.as_ref(),
            CheckCause::ProtocolAnchor(_) | CheckCause::Refinement(_)
        )),
        "no later-stage consequence: {found:?}"
    );
}

impl Refused {
    fn refinement_or_none(&self) -> Option<&RefinementCause> {
        match self.refusal.cause.as_ref() {
            CheckCause::Refinement(refusal) => Some(&refusal.cause),
            _ => None,
        }
    }
}

/// Row half of FR-214-AC-4; the abstract-protocol half (the internal list and
/// the node label) is `a_concrete_protocol_refines_an_abstract_protocol`. A
/// row's target gives its observation: `-> any` gives `Either`, `stutter`
/// `Internal` and an abstract application `Visible` with the operation and
/// the arguments the row leaves open as its label.
#[trace("TC-659", "FR-214-AC-4")]
#[test]
fn a_row_target_gives_its_observation() {
    let rows = "step M::Node::step -> A::Acc::addBy(self, _);\n\
                step M::Node::undo -> A::Acc::addBy(self, 1);\n\
                step fork M::Fill::Both -> stutter;\n\
                step join M::Fill::Both -> any;\n\
                step memory drain -> stutter;\n\
                step M::Fill::Done -> stutter;";
    let graph = checks(&unit(&fill(""), rows));
    let observed: Vec<RowObservation> = only_refinement(&graph)
        .steps()
        .iter()
        .map(observation)
        .collect();
    let label = |open_arguments| RowObservation::Visible {
        label: StepLabel {
            step: LabelStep::Operation(abstract_key("Acc/addBy")),
            open_arguments,
            binds_result: false,
        },
    };
    assert_eq!(
        observed,
        [
            label(vec![0]),
            label(Vec::new()),
            RowObservation::Internal,
            RowObservation::Either,
            RowObservation::Internal,
            RowObservation::Internal,
        ]
    );
}

/// TC-1057's `Refunds`: an attempt `Tried` of `step`, the effect `Applied`,
/// the commit `Committed`, the `Refund` template (which compensates with
/// `step`), the `finish` node `Closed` and the `activation on each` trigger.
const REFUNDS: &str = "protocol Refunds using pp over (view: M::Node)\n\
    on each (opened: M::Tick) when (opened.ready) {\n\
    capture order: M::Total = view.total;\n\
    role Service on M::Node;\n\
    compensate Refund for Main::Applied as (forward: M::Receipt)\n\
        by Service on M::Node::step using e clock \"refund-clock\" {\n\
      capture target: M::Total = forward.total;\n\
      activate first (trigger: M::Flag) when { not trigger.ready and target >= 0 } {\n\
        capture activated: Boolean = trigger.ready;\n\
      }\n\
      within [0,30]; attempts 3 of M::Attempt;\n\
      retry (earlier: M::Attempt, later: M::Attempt) {\n\
        earlier.tally < 3 and later.tally = earlier.tally + 1\n\
        and target >= 0 and not activated\n\
      };\n\
      commit Main::Committed;\n\
      recover (recovered: M::Receipt) { recovered.n = 1 and target >= 0 and not activated };\n\
    }\n\
    run sequence Main {\n\
      attempt Tried by Service on M::Node::step contracts [] as (attempted: M::Flag) { true };\n\
      effect Applied of Main::Tried as (applied: M::Receipt) { true };\n\
      commit Committed by Service as (committed: M::Flag) { true };\n\
    }\n\
    finish Closed as (closed: M::Receipt) { true };\n\
    }\n";

/// The rows `Refunds` needs.
const REFUND_ROWS: &str = "step M::Node::step -> A::Acc::add(self);\n\
    step M::Refunds::Applied -> stutter;\n\
    step M::Refunds::Committed -> stutter;\n\
    step M::Refunds::Closed -> stutter;\n\
    step cend M::Refunds::Refund -> stutter;\n\
    step cfail M::Refunds::Refund -> stutter;\n\
    step ctimeout M::Refunds::Refund -> stutter;\n\
    step cexpire M::Refunds::Refund -> stutter;\n\
    step activate M::Refunds -> stutter;";

/// `rows` without the row `row`.
fn without(rows: &str, row: &str) -> String {
    assert_eq!(rows.matches(row).count(), 1, "{row} is a row");
    rows.replace(row, "")
}

/// The `Refund` template's `cend`, `cfail`, `ctimeout` and `cexpire`, the
/// `effect` and `commit` nodes, the `finish` node and the trigger each need a
/// row, and the template's `cattempt` is covered by the operation's row.
#[trace("TC-659", "FR-214-AC-3")]
#[test]
fn a_template_a_trigger_and_event_nodes_need_their_own_rows() {
    let graph = checks(&unit(REFUNDS, REFUND_ROWS));
    let refinement = only_refinement(&graph);
    let classes: Vec<&CheckedStepClass> =
        refinement.steps().iter().map(|row| row.class()).collect();
    for class in [
        CheckedStepClass::CompensationEnd("Refund".to_owned()),
        CheckedStepClass::CompensationFail("Refund".to_owned()),
        CheckedStepClass::CompensationTimeout("Refund".to_owned()),
        CheckedStepClass::CompensationExpire("Refund".to_owned()),
        CheckedStepClass::Trigger,
    ] {
        assert!(classes.contains(&&class), "{class:?} in {classes:?}");
    }
    assert_eq!(
        classes
            .iter()
            .filter(|class| matches!(
                class,
                CheckedStepClass::ProtocolNode {
                    kind: CheckedProtocolStepKind::Event,
                    ..
                }
            ))
            .count(),
        2
    );

    for (omitted, class, name) in [
        (
            "step cend M::Refunds::Refund -> stutter;",
            RowClass::Template,
            "cend M::Refunds::Refund",
        ),
        (
            "step cfail M::Refunds::Refund -> stutter;",
            RowClass::Template,
            "cfail M::Refunds::Refund",
        ),
        (
            "step ctimeout M::Refunds::Refund -> stutter;",
            RowClass::Template,
            "ctimeout M::Refunds::Refund",
        ),
        (
            "step cexpire M::Refunds::Refund -> stutter;",
            RowClass::Template,
            "cexpire M::Refunds::Refund",
        ),
        (
            "step activate M::Refunds -> stutter;",
            RowClass::Trigger,
            "activate M::Refunds",
        ),
        (
            "step M::Refunds::Applied -> stutter;",
            RowClass::Node,
            "M::Refunds::Applied",
        ),
        (
            "step M::Refunds::Committed -> stutter;",
            RowClass::Node,
            "M::Refunds::Committed",
        ),
        (
            "step M::Refunds::Closed -> stutter;",
            RowClass::Node,
            "M::Refunds::Closed",
        ),
    ] {
        let found = refused(&unit(REFUNDS, &without(REFUND_ROWS, omitted)));
        assert_missing_row(only(&found).refinement(), class, name);
    }
}

/// FR-136 "Coverage over a protocol subject": a `cattempt` is covered by the
/// operation's row or by a row naming its template, and an attempt by its
/// operation's row or its node row.
#[trace("TC-541")]
#[test]
fn a_cattempt_is_covered_by_its_operations_row_or_its_templates() {
    // Neither `Tried` nor the template's `cattempt` has a row.
    let rows = without(REFUND_ROWS, "step M::Node::step -> A::Acc::add(self);");
    let found = refused(&unit(REFUNDS, &rows));
    let names: Vec<&RefinementCause> = found.iter().map(Refused::refinement).collect();
    assert_eq!(names.len(), 2);
    assert_missing_row(names[0], RowClass::Node, "M::Refunds::Tried");
    assert_missing_row(names[1], RowClass::Template, "M::Refunds::Refund");
    // The node row and the template row cover them with no operation row.
    let rows =
        format!("{rows}\nstep M::Refunds::Tried -> any;\nstep M::Refunds::Refund -> stutter;");
    let graph = checks(&unit(REFUNDS, &rows));
    let classes: Vec<&CheckedStepClass> = only_refinement(&graph)
        .steps()
        .iter()
        .map(|row| row.class())
        .collect();
    assert!(classes.contains(&&CheckedStepClass::CompensationAttempt("Refund".to_owned())));
    assert!(classes
        .iter()
        .any(|class| matches!(class, CheckedStepClass::AttemptNode(_))));
}

/// A row that names a declaration the clause has no such step of refuses
/// `missing-name` at the name: a `fork` of an attempt, an unknown node.
#[trace("TC-541")]
#[test]
fn a_row_naming_no_class_of_the_clause_refuses_at_its_name() {
    for (extra, at) in [
        ("step fork M::Refunds::Tried -> stutter;", "Tried"),
        ("step M::Refunds::Nowhere -> stutter;", "Nowhere"),
        ("step cend M::Refunds::Tried -> stutter;", "Tried"),
        ("step cfail M::Refunds::Tried -> stutter;", "Tried"),
        ("step ctimeout M::Refunds::Tried -> stutter;", "Tried"),
        ("step cexpire M::Refunds::Tried -> stutter;", "Tried"),
        ("step spawn M::Refunds::Service -> stutter;", "Service"),
        ("step duplicate M::Refunds::Wire -> stutter;", "Wire"),
    ] {
        let rows = format!("{REFUND_ROWS}\n{extra}");
        let found = refused(&unit(REFUNDS, &rows));
        let unresolved = only(&found);
        assert_eq!(
            unresolved.pair(),
            (Code::MissingDeclaration, Some("missing-name")),
            "{extra}"
        );
        assert_eq!(unresolved.at, at, "{extra}");
    }
    // `Refunds` is `on each`; a protocol that is `on origin` has no trigger.
    let on_origin = fill("");
    let rows = format!("{ROWS}\nstep activate M::Fill -> stutter;");
    let found = refused(&unit(&on_origin, &rows));
    assert_eq!(only(&found).at, "Fill");
}

const PAY_MODEL: &str = "example/pay";
const PAY_SPEC: &str = "example/pay-spec";

fn single() -> Multiplicity {
    Multiplicity {
        lower: 1,
        upper: Some(1),
        ordered: false,
        unique: true,
    }
}

/// The model `package`, aliased `alias`: the object type `Acct` with the field
/// `bal: Int[0, 1]`, the population `accounts` of it, the operations
/// `operations`, each modifying its receiver's `bal`, and the record value
/// types `records`, each with its fields.
fn account_model(
    alias: &str,
    package: &str,
    operations: &[&str],
    records: &[(&str, &[(&str, &str)])],
) -> SelectedModel {
    let key = |name: &str| DeclarationKey {
        package: package.to_owned(),
        node: format!("ix://{package}/{name}"),
    };
    let field = |owner: &str, name: &str, value_type: ValueTypeRef| {
        DomainPackageRecord::FieldMember(FieldMemberRecord {
            key: key(&format!("{owner}/{name}")),
            owner: key(owner),
            value_type,
            multiplicity: single(),
            presence: filament_exact::Presence::Required,
            subsets: Vec::new(),
            redefines: None,
            position: 0,
        })
    };
    let mut declared = vec![
        DomainPackageRecord::ScalarType(ScalarTypeRecord {
            key: key("Bal"),
            domain: ScalarValueDomain::Integer { lower: 0, upper: 1 },
        }),
        DomainPackageRecord::ObjectType(ObjectTypeRecord {
            key: key("Acct"),
            interface_features: None,
            abstract_type: false,
            supertypes: Vec::new(),
        }),
        field("Acct", "bal", ValueTypeRef::Package(key("Bal"))),
        DomainPackageRecord::Population(PopulationRecord {
            key: key("accounts"),
            member_types: vec![key("Acct")],
            extent: Extent::Closed,
            symmetric: false,
        }),
    ];
    for operation in operations {
        declared.push(DomainPackageRecord::OperationMember(
            OperationMemberRecord {
                key: key(&format!("Acct/{operation}")),
                owner: key("Acct"),
                parameters: Vec::new(),
                result: None,
                effect: OperationEffect {
                    receiver_modifies: vec![key("Acct/bal")],
                    ..OperationEffect::default()
                },
                requires: Vec::new(),
                ensures: Vec::new(),
                has_body: false,
                redefines: None,
            },
        ));
    }
    for (record, fields) in records {
        declared.push(DomainPackageRecord::RecordValueType(
            RecordValueTypeRecord {
                key: key(record),
                identity_fields: Vec::new(),
                supertypes: Vec::new(),
            },
        ));
        for (name, value_type) in *fields {
            let value_type = match *value_type {
                "Boolean" => ValueTypeRef::Native(NativeValueType::Boolean),
                declared => ValueTypeRef::Package(key(declared)),
            };
            declared.push(field(record, name, value_type));
        }
    }
    let domain = DomainPackage::new(
        DomainPackageRef {
            identity: package.to_owned(),
        },
        declared,
    );
    let NormalizeOutcome::Completed(view) = normalize(
        &domain,
        ModelNormalizationLimits::UNLIMITED,
        crate::check::test_exact::bounds(),
        crate::check::test_exact::storage(),
    )
    else {
        panic!("the account model normalizes");
    };
    SelectedModel {
        alias: alias.to_owned(),
        span: fsl_foundation::Span { start: 0, end: 0 },
        view,
        operation_clauses: Vec::new(),
        type_invariants: Vec::new(),
    }
}

/// FSpec TC-386 SR-16's two models: FSpec TC-380's `M` and the abstract
/// `Spec`, whose `Acct` declares `ask()`.
fn pay_models() -> Vec<SelectedModel> {
    vec![
        account_model(
            "M",
            PAY_MODEL,
            &["charge", "refund"],
            &[
                ("Failure", &[("failed", "Boolean")]),
                ("ChargeEffect", &[]),
                ("RefundAttempt", &[]),
                ("Recovery", &[("bal", "Bal")]),
            ],
        ),
        account_model("Spec", PAY_SPEC, &["ask"], &[]),
    ]
}

/// FSpec TC-386 SR-16's unit with the protocol step rows `rows`: TC-380's
/// contracts and `Pay`, the abstract protocol `Req` (one attempt `Ask`, then
/// a `finish`) and the refinement with its population, object and operation
/// rows. `Pay` departs from TC-380's text where the grammar and the binder
/// rules refuse it: the capture `triggered` is a reserved word (`fired` here),
/// the template's clock needs a timed profile (`tt`, not the protocol's `p`)
/// and the event cannot bind `f` again (`failure`).
fn pay_unit(rows: &str) -> String {
    format!(
        r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile t = "filament.temporal.infinite-trace/v1";
profile tt = "filament.temporal.timed/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "{PAY_MODEL}";
model Spec = "{PAY_SPEC}";
pre ChargePre using v on M::Acct::charge {{ self.bal = 0 }}
post ChargePost using v on M::Acct::charge {{ self.bal = 1 }}
pre RefundPre using v on M::Acct::refund {{ self.bal = 1 }}
post RefundPost using v on M::Acct::refund {{ self.bal = 0 }}
protocol Pay using p over (k: M::Acct) on origin {{
  role w on M;
  compensate Refund for Main::Paid as (fwd: M::ChargeEffect)
      by w on M::Acct::refund using tt clock "c" {{
    activate first (f: M::Failure) when {{ f.failed }} {{
      capture fired: Boolean = f.failed;
    }}
    within [0, 10];
    attempts 1 of M::RefundAttempt;
    retry (e: M::RefundAttempt, l: M::RefundAttempt) {{ false }};
    commit never;
    recover (r: M::Recovery) {{ fired }};
  }}
  run sequence Main {{
    attempt C by w on M::Acct::charge contracts [ChargePre, ChargePost] as (c: M::Acct) {{ true }};
    effect Paid of Main::C as (pd: M::ChargeEffect) {{ true }};
    event Fail by w as (failure: M::Failure) {{ true }};
  }}
  finish Done as (d: M::Acct) {{ true }};
}}
protocol Req using p over (k: Spec::Acct) on origin {{
  role r on Spec::Acct;
  run sequence S {{
    attempt Ask by r on Spec::Acct::ask contracts [] as (asked: Boolean) {{ true }};
  }}
  finish F as (f: Boolean) {{ true }};
}}
refinement R using t abstract Spec::Req concrete M {{
  population Spec::accounts from M::accounts;
  object Spec::Acct from M::Acct {{ bal = self.bal; }}
  step M::Acct::charge -> stutter;
  step M::Acct::refund -> stutter;
  {rows}
}}
"#
    )
}

/// The step rows of the nine protocol classes of an `on origin` `Pay`.
const PAY_ROWS: &str = "step M::Pay::C -> stutter;\n\
    step M::Pay::Paid -> stutter;\n\
    step M::Pay::Fail -> stutter;\n\
    step M::Pay::Done -> stutter;\n\
    step M::Pay::Refund -> stutter;\n\
    step cend M::Pay::Refund -> stutter;\n\
    step cfail M::Pay::Refund -> stutter;\n\
    step ctimeout M::Pay::Refund -> stutter;\n\
    step cexpire M::Pay::Refund -> stutter;";

/// The checked graph has exactly one of each of `Refund`'s `cend`, `cfail`,
/// `ctimeout` and `cexpire` classes.
fn assert_one_class_per_compensation_outcome(graph: &SourceCheckedGraph) {
    let classes: Vec<&CheckedStepClass> = only_refinement(graph)
        .steps()
        .iter()
        .map(|row| row.class())
        .collect();
    let refund = || "Refund".to_owned();
    for class in [
        CheckedStepClass::CompensationEnd(refund()),
        CheckedStepClass::CompensationFail(refund()),
        CheckedStepClass::CompensationTimeout(refund()),
        CheckedStepClass::CompensationExpire(refund()),
    ] {
        assert_eq!(
            classes.iter().filter(|found| ***found == class).count(),
            1,
            "{class:?}"
        );
    }
}

/// `found` is one refusal, the missing `keyword` row of `Refund`.
fn assert_missing_compensation_row(found: &[Refused], keyword: &str) {
    let refusal = only(found);
    assert_eq!(
        refusal.pair(),
        (Code::MissingDeclaration, Some("missing-name")),
        "{keyword}"
    );
    assert_missing_row(
        refusal.refinement(),
        RowClass::Template,
        &format!("{keyword} M::Pay::Refund"),
    );
}

/// FSpec FR-432-AC-25 (FSpec TC-386 SR-16): the complete source over TC-380's
/// `on origin` `Pay`, which has no `activate` class, admits, and removing only
/// the `cfail`, only the `ctimeout` or only the `cexpire` row refuses once,
/// naming that class, with no checked refinement.
#[trace("TC-541", "FR-136-AC-14", "FSpec-TC-386", "FSpec-FR-432-AC-25")]
#[test]
fn each_compensation_outcome_class_needs_its_own_row() {
    let check = |rows: &str| check_over(&pay_unit(rows), pay_models(), None);
    let graph = check(PAY_ROWS).unwrap_or_else(|refusals| panic!("{refusals:?}"));
    assert_one_class_per_compensation_outcome(&graph);
    missing_outcome("cexpire");
}

fn missing_outcome(keyword: &str) {
    let omitted = format!("step {keyword} M::Pay::Refund -> stutter;");
    let source = pay_unit(&without(PAY_ROWS, &omitted));
    assert!(source.contains("step M::Acct::refund -> stutter;"));
    let Err(found) = check_over(&source, pay_models(), None) else {
        panic!("{keyword}: expected a refusal");
    };
    assert_missing_compensation_row(&found, keyword);
}

#[trace("FR-214-AC-8", "FR-136-AC-14")]
#[test]
fn protocol_cfail_without_own_row_is_missing_name_though_operation_row_present() {
    missing_outcome("cfail");
}

#[trace("FR-214-AC-8", "FR-136-AC-14")]
#[test]
fn protocol_ctimeout_without_own_row_is_missing_name_though_operation_row_present() {
    missing_outcome("ctimeout");
}

#[trace("FR-214-AC-8")]
#[test]
fn protocol_attempt_and_cattempt_fall_back_to_operation_row() {
    let source = pay_unit(&without(
        &without(PAY_ROWS, "step M::Pay::C -> stutter;"),
        "step M::Pay::Refund -> stutter;",
    ));
    let graph =
        check_over(&source, pay_models(), None).unwrap_or_else(|refusals| panic!("{refusals:?}"));
    assert_one_class_per_compensation_outcome(&graph);
    assert_eq!(
        only_refinement(&graph)
            .steps()
            .iter()
            .filter(|row| matches!(row.class(), CheckedStepClass::Operation(_)))
            .count(),
        2
    );
}

#[trace("FR-214-AC-8", "FR-214-AC-3")]
#[test]
fn protocol_channel_duplicate_and_lose_rows_are_distinct_keys() {
    let protocol = fill("").replace("role w on M::Node;", "role w on M::Node;
        channel Ch from w to w carries M::Flag ordering unordered delivery unknown capacity 1 overflow reject;
        channel Other from w to w carries M::Flag ordering unordered delivery at-most-once capacity 1 overflow reject;");
    let rows = format!(
        "{ROWS}
        step lose M::Fill::Ch -> any;
        step lose M::Fill::Other -> stutter;"
    );
    let complete = format!("{rows}\nstep duplicate M::Fill::Ch -> stutter;");
    let graph = checks(&unit(&protocol, &complete));
    assert_eq!(only_refinement(&graph).steps().len(), 9);
    let found = refused(&unit(&protocol, &rows));
    assert_eq!(only(&found).pair().1, Some("missing-name"));
    assert_missing_row(
        only(&found).refinement(),
        RowClass::Channel,
        "duplicate M::Fill::Ch",
    );
}

/// A `Pay` over fixture R, `on each` trigger, with a `Refund` template that
/// compensates its effect `Paid` with `undo`.
const PAY_ON_EACH: &str = "protocol Pay using pp over (k: M::Node) \
    on each (opened: M::Tick) when (opened.ready) {\n\
    role w on M::Node;\n\
    compensate Refund for Main::Paid as (fwd: M::Receipt)\n\
    by w on M::Node::undo using e clock \"c\" {\n\
    activate first (f: M::Flag) when { f.ready } { }\n\
    within [0,10]; attempts 1 of M::Attempt;\n\
    retry (earlier: M::Attempt, later: M::Attempt) { false };\n\
    commit never;\n\
    recover (r: M::Receipt) { true };\n\
    }\n\
    run sequence Main {\n\
    attempt C by w on M::Node::step contracts [] as (c: M::Flag) { true };\n\
    effect Paid of Main::C as (pd: M::Receipt) { true };\n\
    event Fail by w as (failed: M::Flag) { true };\n\
    }\n\
    finish Done as (d: M::Receipt) { true };\n\
    }\n";

/// The unit refining the abstract protocol `Req` of the model `A`, one attempt
/// `Ask` and a `finish`, by [`PAY_ON_EACH`] with the step rows `rows`.
fn on_each_unit(rows: &str) -> String {
    header(true)
        + PAY_ON_EACH
        + "protocol Req using pp over (k: A::Acc) on origin {\n\
           role r on A::Acc;\n\
           run sequence S {\n\
           attempt Ask by r on A::Acc::add contracts [] as (asked: Boolean) { true };\n\
           }\n\
           finish F as (f: Boolean) { true };\n\
           }\n"
        + &format!(
            "refinement R using t abstract A::Req concrete M {{\n\
             population A::accs from M::nodes;\n\
             object A::Acc from M::Node {{ total = self.total; }}\n\
             {rows}\n\
             }}\n"
        )
}

/// An `on each` protocol takes its `activate` row beside the same rows, and
/// its template needs each outcome row just as an `on origin` one does.
#[trace("TC-541", "FR-136-AC-14")]
#[test]
fn an_on_each_compensation_template_needs_the_same_outcome_rows() {
    let complete = format!("{PAY_ROWS}\nstep activate M::Pay -> stutter;");
    assert_one_class_per_compensation_outcome(&checks(&on_each_unit(&complete)));
    for keyword in ["cfail", "ctimeout", "cexpire"] {
        let omitted = format!("step {keyword} M::Pay::Refund -> stutter;");
        let found = refused(&on_each_unit(&without(&complete, &omitted)));
        assert_missing_compensation_row(&found, keyword);
    }
}

/// A channel whose delivery
/// is `unknown` has a `duplicate` and a `lose` class, `at-least-once` only
/// the first, `at-most-once` only the second and the exactly-once premise
/// none.
#[trace("TC-659", "FR-214-AC-3")]
#[test]
fn a_channel_needs_a_row_for_each_step_its_delivery_admits() {
    let chatter = |delivery: &str| {
        fill("").replace(
            "role w on M::Node;",
            &format!(
                "role w on M::Node;\n\
                 channel Ch from w to w carries M::Flag ordering unordered \
                 delivery {delivery} capacity 1 overflow reject;"
            ),
        )
    };
    let duplicate = "step duplicate M::Fill::Ch -> stutter;";
    let lose = "step lose M::Fill::Ch -> stutter;";
    let rows = format!("{ROWS}\n{duplicate}\n{lose}");
    let graph = checks(&unit(&chatter("unknown"), &rows));
    assert_eq!(only_refinement(&graph).steps().len(), 8);

    let found = refused(&unit(&chatter("unknown"), &format!("{ROWS}\n{lose}")));
    assert_missing_row(
        only(&found).refinement(),
        RowClass::Channel,
        "duplicate M::Fill::Ch",
    );
    let found = refused(&unit(&chatter("unknown"), &format!("{ROWS}\n{duplicate}")));
    assert_missing_row(
        only(&found).refinement(),
        RowClass::Channel,
        "lose M::Fill::Ch",
    );

    checks(&unit(
        &chatter("at-least-once"),
        &format!("{ROWS}\n{duplicate}"),
    ));
    let found = refused(&unit(&chatter("at-least-once"), &rows));
    assert_eq!(only(&found).pair().1, Some("missing-name"));
    assert_eq!(only(&found).at, "Ch");

    checks(&unit(&chatter("at-most-once"), &format!("{ROWS}\n{lose}")));
    let found = refused(&unit(&chatter("at-most-once"), &rows));
    assert_eq!(only(&found).at, "Ch");

    checks(&unit(&chatter("exactly-once-premise"), ROWS));
    let found = refused(&unit(&chatter("exactly-once-premise"), &rows));
    assert_eq!(found.len(), 2, "{found:?}");
}

/// A replicated role over fixture R: `r` drawn from `nodes` with `lifetime`
/// and an `event Work by r`.
fn workers(lifetime: &str) -> String {
    format!(
        "protocol Workers using pp over (k: M::Node) on origin {{\n\
         capture start: M::Total = k.total;\n\
         role w on M::Node;\n\
         role r each M::Node from nodes max 1 lifetime {lifetime};\n\
         run sequence Main {{\n\
         sequence S {{ event Work by r as (worked: M::Flag) {{ true }}; }}\n\
         check After using v {{ true }};\n\
         }}\n\
         finish Done as (d: M::Receipt) {{ true }};\n\
         }}\n"
    )
}

/// FR-136 "Coverage over a protocol subject": each replicated role needs a
/// `spawn` row, and a role whose lifetime is `until` a `retire` row too.
#[trace("TC-541")]
#[test]
fn a_replicated_role_needs_a_spawn_row_and_an_until_role_a_retire_row() {
    let base = "step M::Workers::Work -> stutter;\n\
                step M::Workers::Done -> stutter;";
    let spawn = "step spawn M::Workers::r -> stutter;";
    let retire = "step retire M::Workers::r -> stutter;";
    let until = workers("until(r.total > 0 and k.total >= start)");

    checks(&unit(&workers("workflow"), &format!("{base}\n{spawn}")));
    let found = refused(&unit(&workers("workflow"), base));
    assert_missing_row(
        only(&found).refinement(),
        RowClass::Role,
        "spawn M::Workers::r",
    );
    // No retire class for a `workflow` role.
    let found = refused(&unit(
        &workers("workflow"),
        &format!("{base}\n{spawn}\n{retire}"),
    ));
    assert_eq!(only(&found).at, "r");

    checks(&unit(&until, &format!("{base}\n{spawn}\n{retire}")));
    let found = refused(&unit(&until, &format!("{base}\n{spawn}")));
    assert_missing_row(
        only(&found).refinement(),
        RowClass::Role,
        "retire M::Workers::r",
    );
    let found = refused(&unit(&until, &format!("{base}\n{retire}")));
    assert_missing_row(
        only(&found).refinement(),
        RowClass::Role,
        "spawn M::Workers::r",
    );
}

/// S3 half of FR-136-AC-10; the check-request half (another memory model
/// selected for a `parallel`) is not built. A `parallel` under `tso` has the
/// memory step `flush`, which needs a `memory flush` row; under `sc`, a
/// `memory flush` row names no kind; one row covers every outermost
/// `parallel`.
#[trace("TC-541", "FR-136-AC-6", "FR-136-AC-10")]
#[test]
fn a_weak_memory_model_needs_a_row_for_each_internal_step() {
    let flush = "step memory flush -> stutter;";
    let tso = fill("memory tso");
    let graph = checks(&unit(&tso, &format!("{ROWS}\n{flush}")));
    assert!(only_refinement(&graph)
        .steps()
        .iter()
        .any(|row| *row.class() == CheckedStepClass::MemoryStep(CheckedMemoryStepKind::Flush)));
    let found = refused(&unit(&tso, ROWS));
    assert_missing_row(only(&found).refinement(), RowClass::Memory, "memory flush");

    // A kind the model lacks, under `tso` and under `sc`.
    let found = refused(&unit(
        &tso,
        &format!("{ROWS}\n{flush}\nstep memory nope -> stutter;"),
    ));
    assert_eq!(only(&found).at, "nope");
    assert_eq!(only(&found).pair().1, Some("missing-name"));
    let found = refused(&unit(&fill(""), &format!("{ROWS}\n{flush}")));
    assert_eq!(only(&found).at, "flush");
    // `ra` has no internal step either.
    let found = refused(&unit(&fill("memory ra"), &format!("{ROWS}\n{flush}")));
    assert_eq!(only(&found).at, "flush");
    checks(&unit(&fill("memory ra"), ROWS));

    // Two outermost `parallel` nodes, one `sc` and one `tso`: one row.
    let two = "protocol Two using pp over (k: M::Node) on origin {\n\
         role w on M::Node;\n\
         run sequence Main {\n\
         parallel First memory sc {\n\
         branch l1 attempt A1 by w on M::Node::step contracts [] as (a1: M::Flag) { true };\n\
         branch r1 attempt B1 by w on M::Node::undo contracts [] as (b1: M::Flag) { true };\n\
         } join all [l1, r1];\n\
         parallel Second memory tso {\n\
         branch l2 attempt A2 by w on M::Node::step contracts [] as (a2: M::Flag) { true };\n\
         branch r2 attempt B2 by w on M::Node::undo contracts [] as (b2: M::Flag) { true };\n\
         } join all [l2, r2];\n\
         }\n\
         finish Done as (d: M::Receipt) { true };\n\
         }\n";
    let rows = "step M::Node::step -> A::Acc::add(self);\n\
                step M::Node::undo -> A::Acc::add(self);\n\
                step fork M::Two::First -> stutter;\n\
                step join M::Two::First -> stutter;\n\
                step fork M::Two::Second -> stutter;\n\
                step join M::Two::Second -> stutter;\n\
                step memory drain -> stutter;\n\
                step M::Two::Done -> stutter;";
    let found = refused(&unit(two, rows));
    assert_missing_row(only(&found).refinement(), RowClass::Memory, "memory flush");
    let graph = checks(&unit(two, &format!("{rows}\n{flush}")));
    let flushes = only_refinement(&graph)
        .steps()
        .iter()
        .filter(|row| *row.class() == CheckedStepClass::MemoryStep(CheckedMemoryStepKind::Flush))
        .count();
    assert_eq!(flushes, 1);
}

/// FR-432-AC-22 (STD-525): `memory drain` is a memory step of every
/// source-default model and nothing defaults, so a `parallel` under `sc`,
/// `ra` or `tso` needs one `step memory drain` row, even under `sc` where the
/// class is a no-op. With no row the refinement refuses
/// `missing_declaration`/`missing-name` naming the `drain` kind, with the
/// code, cause and locus of FR-432-AC-3's missing `flush` row; a second
/// drain row refuses `invalid_model_binding`/`conflicting-binding` naming
/// both. A protocol with no `parallel` has no drain class and needs no row.
#[trace("TC-541", "FSpec-FR-432-AC-22", "FSpec-FR-432-AC-3", "FR-136-AC-6")]
#[test]
fn a_parallel_needs_one_memory_drain_row_under_every_source_default_model() {
    let drain = "step memory drain -> stutter;";
    let flush = "step memory flush -> stutter;";
    for memory in ["", "memory sc", "memory ra", "memory tso"] {
        let protocol = fill(memory);
        let rows = if memory == "memory tso" {
            format!("{ROWS}\n{flush}")
        } else {
            ROWS.to_owned()
        };
        let graph = checks(&unit(&protocol, &rows));
        let drains = only_refinement(&graph)
            .steps()
            .iter()
            .filter(|row| {
                *row.class() == CheckedStepClass::MemoryStep(CheckedMemoryStepKind::Drain)
            })
            .count();
        assert_eq!(drains, 1, "{memory}");

        let found = refused(&unit(&protocol, &without(&rows, drain)));
        let missing_drain = only(&found);
        assert_eq!(
            missing_drain.pair(),
            (Code::MissingDeclaration, Some("missing-name")),
            "{memory}"
        );
        assert_missing_row(missing_drain.refinement(), RowClass::Memory, "memory drain");
        assert_eq!(missing_drain.at, "FillRefinesAcc");
        if memory == "memory tso" {
            let found = refused(&unit(&protocol, &without(&rows, flush)));
            assert_eq!(only(&found).at, missing_drain.at);
            assert_eq!(only(&found).pair(), missing_drain.pair());
        }

        let doubled = format!("{rows}\nstep memory drain -> any;");
        let text = unit(&protocol, &doubled);
        let found = refused(&text);
        let twice = only(&found);
        assert_eq!(
            twice.pair(),
            (Code::InvalidModelBinding, Some("conflicting-binding"))
        );
        assert_eq!(twice.at, "step memory drain -> any;");
        let RefinementCause::Conflicting { name, first } = twice.refinement() else {
            panic!("a conflict: {:?}", twice.refinement());
        };
        assert_eq!(name, "memory drain");
        assert_eq!(text_of(&text, *first), drain);
    }
    // Under `tso` with neither memory row: two refusals, the drain first.
    let found = refused(&unit(&fill("memory tso"), &without(ROWS, drain)));
    let causes: Vec<_> = found.iter().map(Refused::refinement).collect();
    assert_eq!(causes.len(), 2);
    assert_missing_row(causes[0], RowClass::Memory, "memory drain");
    assert_missing_row(causes[1], RowClass::Memory, "memory flush");

    // Two outermost `parallel` nodes, one `sc` and one `tso`: one drain row
    // covers both.
    let two = fill("memory sc").replace(
        "} join all [left, right];\n",
        "} join all [left, right];\n\
         parallel Again memory tso {\n\
         branch l2 attempt A2 by w on M::Node::step contracts [] as (a2: M::Flag) { true };\n\
         branch r2 attempt B2 by w on M::Node::undo contracts [] as (b2: M::Flag) { true };\n\
         } join all [l2, r2];\n",
    );
    let two_rows = format!(
        "{ROWS}\n{flush}\nstep fork M::Fill::Again -> stutter;\nstep join M::Fill::Again -> stutter;"
    );
    let graph = checks(&unit(&two, &two_rows));
    let drains = only_refinement(&graph)
        .steps()
        .iter()
        .filter(|row| *row.class() == CheckedStepClass::MemoryStep(CheckedMemoryStepKind::Drain))
        .count();
    assert_eq!(drains, 1);
    let found = refused(&unit(&two, &without(&two_rows, drain)));
    assert_missing_row(only(&found).refinement(), RowClass::Memory, "memory drain");

    // No `parallel`: no drain class, and no row needed.
    checks(&unit(REFUNDS, REFUND_ROWS));
}

/// An operation row for an operation no attempt uses is admitted
/// (FR-136-AC-6); two attempts with one node name in different scopes make
/// a row naming it ambiguous.
#[trace("TC-541", "FR-136-AC-6")]
#[test]
fn an_unused_operation_row_is_admitted_and_a_repeated_node_name_is_ambiguous() {
    let solo = "protocol Solo using pp over (k: M::Node) on origin {\n\
         role w on M::Node;\n\
         run sequence Main {\n\
         attempt A by w on M::Node::step contracts [] as (a: M::Flag) { true };\n\
         }\n\
         finish Done as (d: M::Receipt) { true };\n\
         }\n";
    let rows = "step M::Node::step -> A::Acc::add(self);\n\
                step M::Node::undo -> A::Acc::add(self);\n\
                step M::Solo::Done -> stutter;";
    assert_eq!(only_refinement(&checks(&unit(solo, rows))).steps().len(), 3);

    let twice = "protocol Twice using pp over (k: M::Node) on origin {\n\
         role w on M::Node;\n\
         run sequence Main {\n\
         sequence S1 { attempt A by w on M::Node::step contracts [] as (a1: M::Flag) { true }; }\n\
         sequence S2 { attempt A by w on M::Node::step contracts [] as (a2: M::Flag) { true }; }\n\
         }\n\
         finish Done as (d: M::Receipt) { true };\n\
         }\n";
    let rows = "step M::Twice::A -> stutter;\n\
                step M::Twice::Done -> stutter;";
    let found = refused(&unit(twice, rows));
    // The row is refused, so neither attempt has a row.
    let [ambiguous, first, second] = &found[..] else {
        panic!("an ambiguity and two missing rows: {found:?}");
    };
    assert_eq!(
        ambiguous.pair(),
        (Code::AmbiguousDeclaration, Some("ambiguous-name"))
    );
    assert_eq!(ambiguous.at, "M::Twice::A");
    for missing_row in [first, second] {
        assert_missing_row(missing_row.refinement(), RowClass::Node, "M::Twice::A");
    }
}

/// A sender and a receiver in the two branches of a `parallel`: the nodes
/// whose steps are ST-3 and ST-4.
const MESSAGES: &str = "protocol Msg using pp over (k: M::Node) on origin {\n\
    role w on M::Node;\n\
    role z on M::Node;\n\
    channel Ch from w to z carries M::Flag ordering unordered \
    delivery exactly-once-premise capacity 1 overflow reject;\n\
    run sequence Main {\n\
    parallel P {\n\
    branch s sequence S { send Tx via Ch as (tx: M::Flag) { true }; }\n\
    branch r sequence R { receive Rx via Ch of Main::P::s::S::Tx \
    as (rx: M::Flag) { true }; }\n\
    } join all [s, r];\n\
    }\n\
    finish Done as (d: M::Receipt) { true };\n\
    }\n";

const MESSAGE_ROWS: &str = "step fork M::Msg::P -> stutter;\n\
    step join M::Msg::P -> stutter;\n\
    step memory drain -> stutter;\n\
    step M::Msg::Tx -> stutter;\n\
    step M::Msg::Rx -> stutter;\n\
    step M::Msg::Done -> stutter;";

/// A `send` and a `receive` each need a node row of the step kind the node
/// has.
#[trace("TC-541")]
#[test]
fn a_send_and_a_receive_need_node_rows() {
    let graph = checks(&unit(MESSAGES, MESSAGE_ROWS));
    let kinds: Vec<CheckedProtocolStepKind> = only_refinement(&graph)
        .steps()
        .iter()
        .filter_map(|row| match row.class() {
            CheckedStepClass::ProtocolNode { kind, .. } => Some(*kind),
            _ => None,
        })
        .collect();
    assert_eq!(
        kinds,
        [
            CheckedProtocolStepKind::Fork,
            CheckedProtocolStepKind::Join,
            CheckedProtocolStepKind::Send,
            CheckedProtocolStepKind::Receive,
            CheckedProtocolStepKind::Finish,
        ]
    );
    for node in ["Tx", "Rx"] {
        let omitted = format!("step M::Msg::{node} -> stutter;\n");
        let found = refused(&unit(MESSAGES, &without(MESSAGE_ROWS, &omitted)));
        assert_missing_row(
            only(&found).refinement(),
            RowClass::Node,
            &format!("M::Msg::{node}"),
        );
    }
}

/// An `await` is the node whose step is the `timeout`, and the event it
/// matches has a step of its own.
#[trace("TC-541")]
#[test]
fn an_await_needs_a_timeout_row_and_its_matched_event_a_row() {
    let waiting = REFUNDS.replace(
        "effect Applied of Main::Tried as (applied: M::Receipt) { true };\n",
        "effect Applied of Main::Tried as (applied: M::Receipt) { true };\n\
         await Wait after Applied using e clock \"ticks\" within [0,1] \
         match event Seen by Service for Refund as (seen: M::Flag) { true }; \
         then sequence Then { } timeout sequence Late { }\n",
    );
    let rows = format!(
        "{REFUND_ROWS}\nstep M::Refunds::Wait -> stutter;\nstep M::Refunds::Seen -> stutter;"
    );
    let graph = checks(&unit(&waiting, &rows));
    let kinds: Vec<CheckedProtocolStepKind> = only_refinement(&graph)
        .steps()
        .iter()
        .filter_map(|row| match row.class() {
            CheckedStepClass::ProtocolNode { kind, .. } => Some(*kind),
            _ => None,
        })
        .collect();
    assert_eq!(
        kinds,
        [
            CheckedProtocolStepKind::Event,
            CheckedProtocolStepKind::Event,
            CheckedProtocolStepKind::Finish,
            CheckedProtocolStepKind::Timeout,
            CheckedProtocolStepKind::Event,
        ]
    );
    for node in ["Wait", "Seen"] {
        let omitted = format!("step M::Refunds::{node} -> stutter;");
        let found = refused(&unit(&waiting, &without(&rows, &omitted)));
        assert_missing_row(
            only(&found).refinement(),
            RowClass::Node,
            &format!("M::Refunds::{node}"),
        );
    }
}

/// FR-136-AC-11 (TC-541): an earlier invariant refusal, a deferred abstract
/// protocol refinement refusal and a second concrete protocol selection are
/// all reported in order without leaking protocol coverage refusals. Once the
/// invariant and second selection are removed, the first refinement's refusal
/// does not prevent the later protocol coverage check.
#[trace("TC-541", "FR-136-AC-11")]
#[test]
fn refinements_keep_ordered_s3_refusals_before_protocol_coverage() {
    let abstract_protocol = "protocol Twice using pp over (c: A::Acc) on origin {\n\
        role w on A::Acc;\n\
        run sequence Main { }\n\
        finish Done as (d: Boolean) { true };\n\
        }\n";
    let abstract_refinement = "refinement CasTwice using t abstract A::Twice concrete M {\n\
        population A::accs from M::nodes;\n\
        population A::accs from M::nodes;\n\
        object A::Acc from M::Node { total = self.total; }\n\
        step M::Node::step -> A::Acc::add(self);\n\
        step M::Node::undo -> A::Acc::add(self);\n\
        }\n";
    let rows = "step M::Node::step -> stutter;\n\
                step M::Node::undo -> stutter;\n\
                step M::Fill::A -> any;\n\
                step M::Other::Done -> stutter;";
    let protocol_refinement = refinement(rows).replace("FillRefinesAcc", "OverRun");
    let other = fill("").replace("protocol Fill", "protocol Other");
    let protocols = format!("{abstract_protocol}{}{other}", fill(""));
    let source = header(true)
        + "invariant Invalid using v on M::Node at current { self.total }\n"
        + &protocols
        + abstract_refinement
        + &protocol_refinement;
    let refusals = refused(&source);
    assert_eq!(
        refusals.iter().map(Refused::pair).collect::<Vec<_>>(),
        [
            (Code::IllTyped, Some("non-boolean-root")),
            (Code::InvalidModelBinding, Some("conflicting-binding")),
            (Code::InvalidModelBinding, Some("conflicting-binding")),
        ],
        "{refusals:?}"
    );
    assert!(
        matches!(
            refusals[1].refinement(),
            RefinementCause::Conflicting { name, .. } if name == "A::accs"
        ),
        "{refusals:?}"
    );
    assert!(matches!(
        refusals[2].refinement(),
        RefinementCause::Conflicting { name, .. } if name == "Other"
    ));
    assert_eq!(refusals[2].at, "step M::Other::Done -> stutter;");
    assert!(refusals
        .iter()
        .skip(1)
        .all(|refusal| { !matches!(refusal.refinement(), RefinementCause::MissingRow { .. }) }));

    let no_invariant = source.replace(
        "invariant Invalid using v on M::Node at current { self.total }\n",
        "",
    );
    let no_second_protocol = no_invariant.replace(
        "step M::Other::Done -> stutter;",
        "step join M::Fill::Both -> stutter;\n\
         step memory drain -> stutter;\n\
         step M::Fill::Done -> stutter;",
    );
    let refusals = refused(&no_second_protocol);
    assert_eq!(
        refusals.iter().map(Refused::pair).collect::<Vec<_>>(),
        [
            (Code::InvalidModelBinding, Some("conflicting-binding")),
            (Code::MissingDeclaration, Some("missing-name")),
        ]
    );
    assert!(matches!(
        refusals[0].refinement(),
        RefinementCause::Conflicting { name, .. } if name == "A::accs"
    ));
    assert_missing_row(
        refusals[1].refinement(),
        RowClass::Node,
        "fork M::Fill::Both",
    );
}

/// Two refinements of one unit, over two protocols, each select their own
/// clause and record its node.
#[trace("TC-541", "FR-136-AC-6")]
#[test]
fn each_refinement_selects_its_own_clause_and_records_its_node() {
    let other = fill("").replace("protocol Fill", "protocol Other");
    let other_rows = ROWS.replace("M::Fill", "M::Other");
    let text = header(true)
        + &fill("")
        + &other
        + &named_refinement("OverFill", ROWS)
        + &named_refinement("OverOther", &other_rows);
    let graph = checks(&text);
    let [over_fill, over_other] = graph.checked().refinements() else {
        panic!("two refinements: {:?}", graph.checked().refinements());
    };
    assert_eq!(over_fill.name(), "OverFill");
    assert_eq!(over_other.name(), "OverOther");
    let (fill_key, other_key) = (
        over_fill.concrete_protocol(),
        over_other.concrete_protocol(),
    );
    assert!(fill_key.is_some() && other_key.is_some());
    assert_ne!(fill_key, other_key);
}

/// Every subset of `Fill`'s candidate rows gives the verdict and the missing
/// rows that a direct statement of the coverage rule gives: an attempt is
/// covered by its node row or its operation's, every other class by its own
/// row, and with no row naming `Fill` the subject is a model subject that
/// needs a row for each of its two operations.
#[trace("TC-541", "FR-136-AC-4")]
#[test]
fn coverage_agrees_with_a_direct_statement_of_the_rule_over_every_subset() {
    let candidates = [
        "step M::Node::step -> A::Acc::add(self);",
        "step M::Node::undo -> A::Acc::add(self);",
        "step M::Fill::A -> stutter;",
        "step M::Fill::B -> any;",
        "step fork M::Fill::Both -> stutter;",
        "step join M::Fill::Both -> stutter;",
        "step M::Fill::Done -> stutter;",
    ];
    let protocol = fill("");
    for chosen in 0_u32..(1 << candidates.len()) {
        let has = |index: usize| chosen & (1 << index) != 0;
        let rows: Vec<&str> = (0..candidates.len())
            .filter(|index| has(*index))
            .map(|index| candidates[index])
            .collect();
        let names_protocol = (2..candidates.len()).any(has);
        // The classes without a row, as a refusal names them.
        let missing_rows: Vec<&str> = if names_protocol {
            [
                (!(has(2) || has(0))).then_some("M::Fill::A"),
                (!(has(3) || has(1))).then_some("M::Fill::B"),
                (!has(4)).then_some("fork M::Fill::Both"),
                (!has(5)).then_some("join M::Fill::Both"),
                (!has(6)).then_some("M::Fill::Done"),
            ]
            .into_iter()
            .flatten()
            .collect()
        } else {
            [
                (!has(0)).then_some("M::Node::step"),
                (!has(1)).then_some("M::Node::undo"),
            ]
            .into_iter()
            .flatten()
            .collect()
        };
        // FR-432-AC-22: the `parallel`'s drain row, required once the rows
        // select `Fill`, is written whenever they do.
        let mut rows = rows;
        if names_protocol {
            rows.push("step memory drain -> stutter;");
        }
        let text = unit(&protocol, &rows.join("\n"));
        match check_text(&text) {
            Ok(_) => assert!(missing_rows.is_empty(), "{rows:?} checks"),
            Err(found) => {
                let mut named: Vec<String> = found
                    .iter()
                    .map(|refused| match refused.refinement() {
                        RefinementCause::MissingRow { name, .. } => name.clone(),
                        other => panic!("{rows:?}: a missing row, got {other:?}"),
                    })
                    .collect();
                let mut expected: Vec<String> =
                    missing_rows.iter().map(|name| (*name).to_owned()).collect();
                named.sort();
                expected.sort();
                assert_eq!(named, expected, "{rows:?}");
            }
        }
    }
}

/// A protocol subject's own refusals are reported with those of another
/// refinement that stops the unit before the clauses are checked, in either
/// order of the two refinements.
#[trace("TC-541", "FR-136-AC-8")]
#[test]
fn a_protocol_subjects_refusals_survive_another_refinements_refusal() {
    let over_fill = named_refinement(
        "OverFill",
        &ROWS.replace(
            "step M::Node::step -> A::Acc::add(self);",
            "step M::Node::step -> A::Acc::add(self, 1);",
        ),
    );
    // A model subject missing its `undo` row.
    let over_model = named_refinement("OverModel", "step M::Node::step -> A::Acc::add(self);");
    for refinements in [
        over_fill.clone() + &over_model,
        over_model.clone() + &over_fill,
    ] {
        let found = refused(&(header(true) + &fill("") + &refinements));
        let pairs: Vec<(Code, Option<&'static str>)> = found.iter().map(Refused::pair).collect();
        assert!(
            pairs.contains(&(Code::IllTyped, Some("operator-ineligible"))),
            "the protocol subject's own refusal: {found:?}"
        );
        assert!(
            found.iter().any(|refused| matches!(
                refused.refinement_or_none(),
                Some(RefinementCause::MissingRow { class: RowClass::Step, name })
                    if name == "M::Node::undo"
            )),
            "the model subject's refusal: {found:?}"
        );
    }
}

/// A right side that names an abstract protocol node is malformed while the
/// abstract side is a model, and an application on a row with no operation
/// is unsupported.
#[trace("TC-541")]
#[test]
fn a_protocol_row_refuses_a_node_target_and_an_application_without_an_operation() {
    let finish = "step M::Fill::Done -> stutter;";
    let node_target = ROWS.replace(finish, "step M::Fill::Done -> node A::P::x;");
    let found = refused(&unit(&fill(""), &node_target));
    assert!(matches!(
        only(&found).refinement(),
        RefinementCause::Malformed { name } if name == "A::P::x"
    ));
    // The node's name, as on an operation row (`a_model_subject_refuses_...`).
    assert_eq!(only(&found).at, "A::P::x");

    let applied = ROWS.replace(finish, "step M::Fill::Done -> A::Acc::add(self);");
    let found = refused(&unit(&fill(""), &applied));
    let [unsupported] = &found[..] else {
        panic!("one refusal: {found:?}");
    };
    assert_eq!(
        unsupported.pair(),
        (Code::UnsupportedConstruct, Some("not-yet-implemented"))
    );
    assert!(matches!(
        unsupported.refinement(),
        RefinementCause::Unsupported {
            feature: UnsupportedFeature::ProtocolStepApplication,
            ..
        }
    ));
    assert_eq!(unsupported.at, "A::Acc::add(self)");
}

/// An application on an attempt-node row or a template's `cattempt` row is
/// typed over the operation the step applies, as an operation row is.
#[trace("TC-541")]
#[test]
fn an_application_on_an_attempt_or_template_row_is_typed_over_its_operation() {
    let rows = "step M::Node::undo -> A::Acc::add(self);\n\
                step M::Fill::A -> A::Acc::addBy(self, _);\n\
                step fork M::Fill::Both -> stutter;\n\
                step join M::Fill::Both -> stutter;\n\
                step memory drain -> stutter;\n\
                step M::Fill::Done -> stutter;";
    let graph = checks(&unit(&fill(""), rows));
    let attempt = only_refinement(&graph)
        .steps()
        .iter()
        .find(|row| matches!(row.class(), CheckedStepClass::AttemptNode(_)))
        .expect("the row of A");
    assert!(matches!(
        observation(attempt),
        RowObservation::Visible { label } if label.open_arguments == [0]
    ));
    // A population-valued argument is in scope on the node row, as on an
    // operation row.
    let counted = rows.replace(
        "addBy(self, _)",
        "addBy(self, count(x in M::nodes where x.total = 0))",
    );
    checks(&unit(&fill(""), &counted));
    // One argument too many is the operation row's refusal.
    let wrong = rows.replace("addBy(self, _)", "add(self, 1)");
    let found = refused(&unit(&fill(""), &wrong));
    assert_eq!(
        only(&found).pair(),
        (Code::IllTyped, Some("operator-ineligible"))
    );

    let template_rows = REFUND_ROWS.replace("step M::Node::step -> A::Acc::add(self);\n", "")
        + "\nstep M::Refunds::Tried -> any;\nstep M::Refunds::Refund -> A::Acc::add(self);";
    let graph = checks(&unit(REFUNDS, &template_rows));
    let template = only_refinement(&graph)
        .steps()
        .iter()
        .find(|row| matches!(row.class(), CheckedStepClass::CompensationAttempt(_)))
        .expect("the row of Refund");
    assert!(matches!(
        observation(template),
        RowObservation::Visible { .. }
    ));
}

/// A model subject keeps FR-136's refusal at the row's span: a keyworded row
/// names no operation, and a name whose type is unknown is no operation's.
#[trace("TC-541")]
#[test]
fn a_model_subject_refuses_a_protocol_shaped_row_at_its_name() {
    let base = "step M::Node::step -> A::Acc::add(self);\n\
                step M::Node::undo -> A::Acc::add(self);";
    for (extra, at) in [
        ("step fork M::Node::step -> stutter;", "M::Node::step"),
        ("step M::Nope::x -> stutter;", "M::Nope::x"),
    ] {
        let found = refused(&(header(true) + &refinement(&format!("{base}\n{extra}"))));
        let unresolved = only(&found);
        assert_eq!(
            unresolved.pair(),
            (Code::MissingDeclaration, Some("missing-name")),
            "{extra}"
        );
        assert_eq!(unresolved.at, at, "{extra}");
    }
}

/// Two clauses of different shape: the refinement is checked against the
/// clause its rows name, whichever the unit declares first.
#[trace("TC-541", "FR-136-AC-6")]
#[test]
fn a_refinement_is_covered_against_the_clause_it_selects() {
    let solo = "protocol Solo using pp over (k: M::Node) on origin {\n\
         role w on M::Node;\n\
         run sequence Main {\n\
         attempt A by w on M::Node::step contracts [] as (a: M::Flag) { true };\n\
         }\n\
         finish Done as (d: M::Receipt) { true };\n\
         }\n";
    let solo_rows = "step M::Node::step -> A::Acc::add(self);\n\
                     step M::Solo::Done -> stutter;";
    for protocols in [fill("") + solo, solo.to_owned() + &fill("")] {
        checks(&(header(true) + &protocols + &named_refinement("OverSolo", solo_rows)));
        checks(&(header(true) + &protocols + &named_refinement("OverFill", ROWS)));
    }
}

/// An abstract protocol `Seq` over `A::Acc`: the attempt `x` of `add` and the
/// `finish` node `F`.
const SEQ: &str = "protocol Seq using pp over (k: A::Acc) on origin {\n\
     role r on A::Acc;\n\
     run sequence S {\n\
     attempt x by r on A::Acc::add contracts [] as (px: Boolean) { true };\n\
     }\n\
     finish F as (f: Boolean) { true };\n\
     }\n";

/// The rows of a refinement of `Seq` by `Fill`: the attempt `A` maps to the
/// abstract node `x`.
const COMBINED_ROWS: &str = "step M::Fill::A -> node A::Seq::x(self);\n\
    step M::Node::undo -> stutter;\n\
    step fork M::Fill::Both -> stutter;\n\
    step join M::Fill::Both -> stutter;\n\
    step memory drain -> stutter;\n\
    step M::Fill::Done -> stutter;";

/// A refinement whose rows select the concrete protocol `Fill` and whose
/// abstract side is the protocol `Seq`.
fn combined_unit(rows: &str) -> String {
    header(true)
        + &fill("")
        + SEQ
        + &format!(
            "refinement FillRefinesSeq using t abstract A::Seq concrete M {{\n\
             population A::accs from M::nodes;\n\
             object A::Acc from M::Node {{ total = self.total; }}\n\
             {rows}\n\
             }}\n"
        )
}

fn internal_list(entry: &str) -> serde_json::Value {
    serde_json::json!([{"refinement": "FillRefinesSeq", "internal": [entry]}])
}

/// FR-214-AC-4 over a concrete protocol subject and an abstract protocol: a
/// node row to an abstract node is `Visible` with that node as its label, and
/// the internal list makes exactly the steps it names internal.
#[trace("TC-659", "FR-214-AC-4")]
#[test]
fn a_concrete_protocol_refines_an_abstract_protocol() {
    let text = combined_unit(COMBINED_ROWS);
    let graph = check_with_internals(&text, None).unwrap_or_else(|found| panic!("{found:?}"));
    let refinement = only_refinement(&graph);
    assert_eq!(
        refinement.abstract_side(),
        &AbstractSide::Protocol {
            clause: "Seq".to_owned(),
            dependency: None,
        }
    );
    assert!(refinement.concrete_protocol().is_some());
    assert!(refinement.abstract_internal().is_empty());
    let observed: Vec<RowObservation> = refinement.steps().iter().map(observation).collect();
    let node = RowObservation::Visible {
        label: StepLabel {
            step: LabelStep::Node {
                protocol: "Seq".to_owned(),
                node: "x".to_owned(),
            },
            open_arguments: Vec::new(),
            binds_result: false,
        },
    };
    assert_eq!(
        observed.iter().filter(|seen| **seen == node).count(),
        1,
        "{observed:?}"
    );
    assert!(observed
        .iter()
        .filter(|seen| **seen != node)
        .all(|seen| *seen == RowObservation::Internal));

    let graph = check_with_internals(&text, Some(internal_list("A::Seq::F")))
        .unwrap_or_else(|found| panic!("{found:?}"));
    let listed = only_refinement(&graph).abstract_internal();
    assert_eq!(listed.len(), 1);
    assert_eq!(listed[0].spelling(), "Seq::F");
}

/// An internal list entry that a step row also maps to a node refuses at the
/// row (FR-147-AC-2).
#[trace("TC-659", "FR-147-AC-2")]
#[test]
fn an_internal_entry_beside_its_node_row_refuses() {
    let found = check_with_internals(
        &combined_unit(COMBINED_ROWS),
        Some(internal_list("A::Seq::x")),
    )
    .expect_err("the entry conflicts with the row");
    assert!(matches!(
        only(&found).refinement(),
        RefinementCause::ListEntryConflict { .. }
    ));
}

/// A node row on a step with no operation has no receiver to type its
/// arguments over: unsupported, as an application is.
#[trace("TC-541")]
#[test]
fn a_node_row_on_a_step_with_no_operation_is_unsupported() {
    let rows = COMBINED_ROWS.replace(
        "step M::Fill::Done -> stutter;",
        "step M::Fill::Done -> node A::Seq::F;",
    );
    let found = check_with_internals(&combined_unit(&rows), None).expect_err("refuses");
    let unsupported = only(&found);
    assert!(matches!(
        unsupported.refinement(),
        RefinementCause::Unsupported {
            feature: UnsupportedFeature::ProtocolStepApplication,
            ..
        }
    ));
    assert_eq!(unsupported.at, "node A::Seq::F");
}

/// The concrete rows are covered against the concrete clause: a missing
/// `join` row refuses.
#[trace("TC-659", "FR-214-AC-2")]
#[test]
fn a_combined_refinement_needs_its_concrete_rows() {
    let rows = COMBINED_ROWS.replace("step join M::Fill::Both -> stutter;\n", "");
    let found = check_with_internals(&combined_unit(&rows), None).expect_err("refuses");
    assert_missing_row(
        only(&found).refinement(),
        RowClass::Node,
        "join M::Fill::Both",
    );
}

/// An abstract protocol clause refused by its own checks reports its own
/// refusals alone: no refinement refusal, whether or not the concrete rows
/// are complete (FR-147 "Abstract side"; FR-147-AC-13).
#[trace("TC-541", "FR-147-AC-13")]
#[test]
fn a_refused_abstract_clause_reports_alone_over_a_concrete_protocol() {
    let refused_seq =
        |rows: &str| combined_unit(rows).replace("role r on A::Acc;", "role r on A::Nope;");
    let missing_join = COMBINED_ROWS.replace("step join M::Fill::Both -> stutter;\n", "");
    for rows in [COMBINED_ROWS, missing_join.as_str()] {
        let found = check_with_internals(&refused_seq(rows), None).expect_err("refuses");
        assert!(!found.is_empty());
        assert!(
            found
                .iter()
                .all(|refused| refused.refinement_or_none().is_none()),
            "the clause's refusals alone: {found:?}"
        );
    }
}

/// FR-375-AC-28 (STD-524): the catalog carries the `effect` node `Applied`
/// and the `commit` node `Committed` as `event`-kind classes spelled by
/// their bare paths, each with its node and binder record, and the template
/// `Refund`'s `cend` on the template node, whose binder types are empty.
///
/// The `cend` assertion cannot yet fail on its own: FSL gives a template's
/// `cattempt` no binder record (FR-432's binder-record table defines none
/// for it; filed on STD-493), so a `cend` sharing the template's record
/// would also be empty. It bites once a template has a record.
#[trace("FSpec-TC-310", "FSpec-FR-375-AC-28")]
#[test]
fn effect_commit_and_cend_classes_are_catalogued() {
    let graph = checks(&unit(REFUNDS, REFUND_ROWS));
    let catalog = only_refinement(&graph)
        .class_catalog()
        .expect("the concrete protocol contributes a catalog");
    let class = |name: &str| {
        catalog
            .concrete()
            .iter()
            .find(|class| class.class() == name)
            .unwrap_or_else(|| panic!("the class {name}"))
    };
    let protocol_node = |name: &str| match class(name).node() {
        Some(RefinementCatalogNode::ProtocolNode { protocol, node }) => {
            assert_eq!(protocol, "Refunds", "{name}");
            *node
        }
        other => panic!("{name}: a protocol node, got {other:?}"),
    };
    let (applied, committed) = (
        protocol_node("Refunds::Applied"),
        protocol_node("Refunds::Committed"),
    );
    assert_ne!(applied, committed);
    assert!(!class("Refunds::Applied").binder_types().is_empty());
    assert!(!class("Refunds::Committed").binder_types().is_empty());
    assert_eq!(
        protocol_node("cend Refunds::Refund"),
        protocol_node("Refunds::Refund")
    );
    assert!(class("cend Refunds::Refund").binder_types().is_empty());
}

/// `check_text` without the test opt-in that tolerates unwritten protocol
/// constructs, so a protocol's clause key is as production resolves it.
fn check_written(text: &str) -> Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>> {
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    let unit = build_unit(&parsed).expect("S2 builds the unit");
    PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        vec![concrete_model(), abstract_model()],
        Vec::new(),
        crate::check::test_exact::bounds(),
        crate::check::test_exact::storage(),
    )
    .unwrap_or_else(|refusal| panic!("{text}: the assembler refuses: {refusal:?}"))
    .with_unwritten_refinements()
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &crate::check::test_support::ZeroRewardEvaluator,
    )
}

/// FR-218-AC-8: a function may refer to a selected protocol even when that
/// protocol contains an `attempt`; the reference checks against its protocol
/// type and adds no checker refusal.
#[trace("TC-1021", "FR-218-AC-8")]
#[test]
fn a_function_reference_to_an_attempt_protocol_checks() {
    let solo = "protocol Solo using pp over (k: M::Node) on origin {\n\
        role w on M::Node;\n\
        run sequence Main {\n\
        attempt A by w on M::Node::step contracts [] as (a: M::Flag) { true };\n\
        }\n\
        finish Done as (d: M::Receipt) { true };\n}\n";
    let rows = "step M::Node::step -> A::Acc::add(self);\n\
        step M::Solo::Done -> stutter;";
    let text = unit(solo, rows);
    check_written(&text).unwrap_or_else(|refusals| panic!("{text}: {refusals:?}"));

    let text = text + "function refers using v(): Boolean pure { protocol Solo }\n";
    check_written(&text).unwrap_or_else(|refusals| panic!("{text}: {refusals:?}"));
}
