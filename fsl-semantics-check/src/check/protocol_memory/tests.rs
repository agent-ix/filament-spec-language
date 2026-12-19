// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-219 and FR-220 at S3: memory defaults, weak joins, fences.

use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::memory::MemoryModelName;
use filament_semantic_value::protocol::AccessOrdering;
use fsl_forms::build_unit;
use fsl_foundation::SourceIdentity;
use ix_trace_rs::trace;

use crate::check::{
    CheckCause, PackageDeclarations, ProtocolAnchorCause, SemanticCheckRefusal, SourceCheckedGraph,
};
use crate::model::accounting::ModelNormalizationLimits;
use crate::model::domain_package::{
    DomainPackage, DomainPackageRecord, Extent, FieldMemberRecord, Multiplicity, NativeValueType,
    ObjectTypeRecord, OperationMemberRecord, OperationParameterRecord, PopulationRecord,
    ValueTypeRef,
};
use crate::model::intake::SelectedModel;
use crate::model::normalize::{normalize, NormalizeOutcome};
use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use filament_checked::model::domain_package::OperationEffect;
use filament_checked::model::protocol::AccessClass;

#[allow(dead_code)]
mod attempt_fixture {
    use crate as semantics;
    include!("../../../tests/fixtures/protocol_attempt.rs");
}
use attempt_fixture::{m_actor_model, HEADER};

fn attempt(name: &str) -> String {
    format!(
        "attempt {name} by Seller on M::Actor::op contracts [] as (b{name}: Boolean) {{ true }};"
    )
}

/// A `parallel` named `name`, with the `memory` clause and join given, whose
/// first branch holds `inner` after an attempt.
fn parallel(name: &str, memory: &str, join: &str, inner: &str) -> String {
    format!(
        "parallel {name} {memory} {{ \
         branch left sequence L{name} {{ {} {inner} }} \
         branch right sequence R{name} {{ }} }} join {join};",
        attempt(&format!("A{name}"))
    )
}

fn protocol(run: &str) -> String {
    format!(
        "protocol Flow using pp over (input: M::Actor) on origin {{\n\
         role Seller on M::Actor;\n\
         run {run}\n\
         finish End as (outcome: Boolean) {{ true }};\n\
         }}"
    )
}

fn assemble(declarations: &str) -> (String, PackageDeclarations) {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = format!("{HEADER}{declarations}\n");
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{text}: {:?}", parsed.diagnostics());
    let unit = build_unit(&parsed).expect("S2 builds the unit");
    let assembled = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        vec![m_actor_model()],
        Vec::new(),
        &crate::check::TestRoute::new().exec(),
    )
    .unwrap_or_else(|refusal| panic!("{declarations}: the assembler refuses: {refusal:?}"));
    (text, assembled)
}

fn checks(declarations: &str) -> SourceCheckedGraph {
    let (_, assembled) = assemble(declarations);
    assembled
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
            &crate::check::TestRoute::new().exec(),
        )
        .unwrap_or_else(|refusals| panic!("{declarations}: {refusals:?}"))
}

/// The one refusal `declarations` checks to: its source text, cause, code
/// and tag.
fn only_refusal(declarations: &str) -> (String, ProtocolAnchorCause, &'static str, String) {
    let (text, assembled) = assemble(declarations);
    let found: Vec<SemanticCheckRefusal> = match assembled.check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &crate::check::test_support::ZeroRewardEvaluator,
        &crate::check::TestRoute::new().exec(),
    ) {
        Err(refusals) => refusals,
        Ok(_) => panic!("{declarations}: checking refuses"),
    };
    let mut found = found;
    assert_eq!(found.len(), 1, "{declarations}: one refusal, got {found:?}");
    let refusal = found.pop().expect("one refusal");
    let code = refusal.cause.code().as_str();
    let tag = refusal.cause.cause().unwrap_or_default().to_owned();
    let CheckCause::ProtocolAnchor(cause) = *refusal.cause else {
        panic!("a ProtocolAnchor cause, got {refusal:?}");
    };
    (text, cause.into_inner(), code, tag)
}

fn located<'t>(text: &'t str, cause: &ProtocolAnchorCause) -> &'t str {
    let span = cause.span();
    &text[span.start..span.end]
}

fn models(graph: &SourceCheckedGraph) -> Vec<MemoryModelName> {
    graph
        .checked()
        .protocol("Flow")
        .expect("the checked protocol")
        .memory()
        .parallels()
        .iter()
        .map(|parallel| parallel.memory())
        .collect()
}

/// A `parallel` with no `memory` clause records `Sc` and one with `memory
/// tso` records `Tso`; a nested `parallel` with no clause or with the
/// outermost default checks, and another default refuses
/// `invalid_model_binding`/`conflicting-binding` at the nested model token,
/// naming both controls.
#[trace("TC-664", "FR-219-AC-1")]
#[test]
fn a_memory_default_is_recorded_and_a_nested_one_must_match_the_outermost() {
    let plain = protocol(&parallel("Both", "", "all [left, right]", ""));
    assert_eq!(models(&checks(&plain)), [MemoryModelName::Sc]);
    let weak = protocol(&parallel("Both", "memory tso", "all [left, right]", ""));
    assert_eq!(models(&checks(&weak)), [MemoryModelName::Tso]);

    let nested = |outer: &str, inner: &str| {
        protocol(&parallel(
            "Both",
            outer,
            "all [left, right]",
            &parallel("Inner", inner, "all [left, right]", ""),
        ))
    };
    let silent = nested("memory tso", "");
    assert_eq!(
        models(&checks(&silent)),
        [MemoryModelName::Tso, MemoryModelName::Sc]
    );
    let same = nested("memory tso", "memory tso");
    assert_eq!(
        models(&checks(&same)),
        [MemoryModelName::Tso, MemoryModelName::Tso]
    );

    for (outer, inner, outer_model, inner_model) in [
        (
            "memory tso",
            "memory ra",
            MemoryModelName::Tso,
            MemoryModelName::Ra,
        ),
        (
            "memory tso",
            "memory sc",
            MemoryModelName::Tso,
            MemoryModelName::Sc,
        ),
        ("", "memory tso", MemoryModelName::Sc, MemoryModelName::Tso),
    ] {
        let (text, cause, code, tag) = only_refusal(&nested(outer, inner));
        assert_eq!(
            (code, tag.as_str()),
            ("invalid_model_binding", "conflicting-binding")
        );
        let ProtocolAnchorCause::MemoryConflict {
            outermost,
            outermost_model: found_outer,
            nested,
            nested_model: found_inner,
            ..
        } = &cause
        else {
            panic!("a MemoryConflict cause, got {cause:?}");
        };
        assert_eq!(
            (
                outermost.as_str(),
                *found_outer,
                nested.as_str(),
                *found_inner
            ),
            ("Both", outer_model, "Inner", inner_model)
        );
        assert_eq!(located(&text, &cause), inner_model.label());
    }
}

/// A weak default on a `parallel` joined `any`, `quorum`, or `all` with an
/// `outstanding` clause refuses `unsupported_construct`/`declaration-form`
/// at the join, naming the policy and the weak default; `sc` and a weak
/// `join all` with no `outstanding` clause check.
#[trace("TC-664", "FR-219-AC-1")]
#[test]
fn a_weak_default_requires_join_all_without_outstanding() {
    checks(&protocol(&parallel(
        "Both",
        "memory ra",
        "all [left, right]",
        "",
    )));
    checks(&protocol(&parallel(
        "Both",
        "memory sc",
        "any [left] outstanding cancel",
        "",
    )));
    checks(&protocol(&parallel(
        "Both",
        "",
        "any [left] outstanding cancel",
        "",
    )));

    for (memory, join, model, policy) in [
        (
            "memory ra",
            "any [left] outstanding cancel",
            MemoryModelName::Ra,
            "any",
        ),
        (
            "memory tso",
            "quorum(1) [left, right] outstanding continue",
            MemoryModelName::Tso,
            "quorum",
        ),
        (
            "memory tso",
            "all [left, right] outstanding continue",
            MemoryModelName::Tso,
            "all outstanding",
        ),
    ] {
        let (text, cause, code, tag) = only_refusal(&protocol(&parallel("Both", memory, join, "")));
        assert_eq!(
            (code, tag.as_str()),
            ("unsupported_construct", "declaration-form")
        );
        let ProtocolAnchorCause::WeakJoin {
            parallel: name,
            model: found_model,
            policy: found_policy,
            ..
        } = &cause
        else {
            panic!("a WeakJoin cause, got {cause:?}");
        };
        assert_eq!(
            (name.as_str(), *found_model, found_policy.as_str()),
            ("Both", model, policy)
        );
        assert!(
            join.starts_with(located(&text, &cause)),
            "{join} locates {:?}",
            located(&text, &cause)
        );
    }
}

/// A weak `parallel` joined `any` with no `outstanding` rule reports both
/// FR-218's missing-rule refusal and FR-219's weak-join refusal at the join.
#[trace("TC-663", "FR-218-AC-40")]
#[test]
fn a_weak_join_with_no_outstanding_rule_reports_both_refusals() {
    let declarations = protocol(&parallel("Both", "memory tso", "any [left]", ""));
    let (_, assembled) = assemble(&declarations);
    let found = assembled
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
            &crate::check::TestRoute::new().exec(),
        )
        .expect_err("checking refuses");
    let mut seen: Vec<(&str, String)> = found
        .iter()
        .map(|refusal| {
            (
                refusal.cause.code().as_str(),
                refusal.cause.cause().unwrap_or_default().to_owned(),
            )
        })
        .collect();
    seen.sort();
    assert_eq!(
        seen,
        [
            ("invalid_package", "invalid-value".to_owned()),
            ("unsupported_construct", "declaration-form".to_owned()),
        ]
    );
}

/// A `fence` records its ordering, whichever of the four it is written
/// with.
#[trace("TC-665", "FR-220-AC-2")]
#[test]
fn each_fence_ordering_is_recorded() {
    let orderings = [
        ("acquire", AccessOrdering::Acquire),
        ("release", AccessOrdering::Release),
        ("acq_rel", AccessOrdering::AcqRel),
        ("seq_cst", AccessOrdering::SeqCst),
    ];
    for (written, expected) in orderings {
        let graph = checks(&protocol(&format!(
            "sequence Main {{ fence Barrier ordering {written}; }}"
        )));
        let memory = &graph.checked().protocol("Flow").expect("checked").memory();
        let [fence] = memory.fences() else {
            panic!("one fence: {memory:?}");
        };
        assert_eq!(fence.ordering(), expected, "{written}");
    }
}

// ---------------------------------------------------------------------------
// FR-220: access classification, orderings and shape over a store-buffering
// model (ADR-025 section 10)
// ---------------------------------------------------------------------------

const PACKAGE: &str = "example/protocol-fixture";

fn key(name: &str) -> DeclarationKey {
    DeclarationKey {
        package: PACKAGE.to_owned(),
        node: format!("ix://{PACKAGE}/{name}"),
    }
}

fn boolean_field(owner: &str, name: &str) -> DomainPackageRecord {
    DomainPackageRecord::FieldMember(FieldMemberRecord {
        key: key(&format!("{owner}/{name}")),
        owner: key(owner),
        value_type: ValueTypeRef::Native(NativeValueType::Boolean),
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
    })
}

/// An operation of `owner` writing the `receiver_modifies` fields of its
/// receiver, over the reference parameters `parameters` (name, type).
fn operation(
    owner: &str,
    name: &str,
    parameters: &[(&str, &str)],
    receiver_modifies: &[&str],
) -> DomainPackageRecord {
    operation_with(owner, name, parameters, receiver_modifies, &[], &[])
}

/// [`operation`] that also writes the fields `modifies` of every object and
/// creates the object types `creates`.
fn operation_with(
    owner: &str,
    name: &str,
    parameters: &[(&str, &str)],
    receiver_modifies: &[&str],
    modifies: &[&str],
    creates: &[&str],
) -> DomainPackageRecord {
    DomainPackageRecord::OperationMember(OperationMemberRecord {
        key: key(&format!("{owner}/{name}")),
        owner: key(owner),
        parameters: parameters
            .iter()
            .map(|(parameter, type_name)| OperationParameterRecord {
                key: key(&format!("{owner}/{name}/{parameter}")),
                value_type: ValueTypeRef::Package(key(type_name)),
                multiplicity: Multiplicity {
                    lower: 1,
                    upper: Some(1),
                    ordered: false,
                    unique: true,
                },
                presence: filament_exact::Presence::Required,
            })
            .collect(),
        result: None,
        effect: OperationEffect {
            receiver_modifies: receiver_modifies
                .iter()
                .map(|field| key(&format!("{owner}/{field}")))
                .collect(),
            modifies: modifies.iter().map(|field| key(field)).collect(),
            creates: creates.iter().map(|created| key(created)).collect(),
            ..OperationEffect::default()
        },
        requires: Vec::new(),
        ensures: Vec::new(),
        has_body: false,
        redefines: None,
    })
}

/// `Cell { v, w }` and `Core { r }`: `Cell::set` stores `v`, `Cell::flip`
/// reads and writes it, `Cell::both` reads and writes `v` and `w`,
/// `Cell::touch` writes nothing, and `Core::read(src: Cell)` reads `src.v`
/// into the receiver's register `r`.
fn store_buffering_model() -> SelectedModel {
    let object = |name: &str| {
        DomainPackageRecord::ObjectType(ObjectTypeRecord {
            key: key(name),
            interface_features: None,
            abstract_type: false,
            supertypes: Vec::new(),
        })
    };
    let package = DomainPackage::new(
        DomainPackageRef {
            identity: PACKAGE.to_owned(),
        },
        vec![
            object("Actor"),
            object("Cell"),
            object("Core"),
            DomainPackageRecord::Population(PopulationRecord {
                key: key("cells"),
                member_types: vec![key("Cell")],
                extent: Extent::Closed,
                symmetric: false,
            }),
            boolean_field("Cell", "v"),
            boolean_field("Cell", "w"),
            boolean_field("Core", "r"),
            boolean_field("Core", "w"),
            operation("Actor", "op", &[], &[]),
            operation("Cell", "set", &[], &["v"]),
            operation("Cell", "flip", &[], &["v"]),
            operation("Cell", "both", &[], &["v", "w"]),
            operation("Cell", "touch", &[], &[]),
            operation("Cell", "peek", &[], &[]),
            operation_with("Cell", "grow", &[], &[], &["Cell/v"], &[]),
            operation_with("Cell", "spawn", &[], &[], &[], &["Cell"]),
            operation("Core", "echo", &[], &["w"]),
            operation("Core", "read", &[("src", "Cell")], &["r"]),
        ],
    );
    let NormalizeOutcome::Completed(view) =
        normalize(&package, ModelNormalizationLimits::UNLIMITED)
    else {
        panic!("the store-buffering model normalizes");
    };
    SelectedModel {
        alias: "M".to_owned(),
        span: fsl_foundation::Span { start: 0, end: 0 },
        view,
        operation_clauses: Vec::new(),
        type_invariants: Vec::new(),
    }
}

const SB_CLAUSES: &str = "pre ReadSrc using v on M::Core::read { src.v }\n\
    pre Peek using v on M::Cell::peek { self.v }\n\
    pre Echo using v on M::Core::echo { self.r }\n\
    post Flip using v on M::Cell::flip { self.v = not pre(self.v) }\n\
    post Both using v on M::Cell::both { self.v = pre(self.w) and self.w = pre(self.v) }\n";

/// A protocol of one `parallel` over `left` and `right`, each a sequence of
/// the given `(name, role, operation, ordering)` attempts.
fn litmus(
    memory: &str,
    left: &[(&str, &str, &str, &str)],
    right: &[(&str, &str, &str, &str)],
) -> String {
    let branch = |attempts: &[(&str, &str, &str, &str)]| {
        attempts
            .iter()
            .map(|(name, role, operation, ordering)| {
                format!(
                    "attempt {name} by {role} on {operation} {ordering} contracts [] \
                     as (b{name}: Boolean) {{ true }};"
                )
            })
            .collect::<Vec<_>>()
            .join(" ")
    };
    format!(
        "{SB_CLAUSES}protocol Flow using pp over (input: M::Actor) on origin {{\n\
         role X on M::Cell;\n\
         role Y on M::Cell;\n\
         role C1 on M::Core;\n\
         role C2 on M::Core;\n\
         run parallel Both {memory} {{ \
         branch left sequence L {{ {} }} \
         branch right sequence R {{ {} }} }} join all [left, right];\n\
         finish End as (outcome: Boolean) {{ true }};\n\
         }}",
        branch(left),
        branch(right)
    )
}

/// The checked classes of the attempts of `source`, by attempt name.
fn classes(source: &str) -> Vec<(String, Option<AccessClass>, Option<AccessOrdering>)> {
    let (_, assembled) = assemble_model(source, store_buffering_model());
    let graph = assembled
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
            &crate::check::TestRoute::new().exec(),
        )
        .unwrap_or_else(|refusals| panic!("{source}: {refusals:?}"));
    let checked = graph
        .checked()
        .protocol("Flow")
        .expect("the checked protocol");
    checked
        .memory()
        .accesses()
        .iter()
        .map(|access| {
            let control = checked
                .controls()
                .control(access.node())
                .expect("in the tree");
            (control.name().to_owned(), access.class(), access.ordering())
        })
        .collect()
}

fn assemble_model(declarations: &str, model: SelectedModel) -> (String, PackageDeclarations) {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = format!("{HEADER}{declarations}\n");
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{text}: {:?}", parsed.diagnostics());
    let unit = build_unit(&parsed).expect("S2 builds the unit");
    let assembled = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        vec![model],
        Vec::new(),
        &crate::check::TestRoute::new().exec(),
    )
    .unwrap_or_else(|refusal| panic!("{declarations}: the assembler refuses: {refusal:?}"));
    (text, assembled)
}

fn refused(source: &str) -> (String, Vec<ProtocolAnchorCause>) {
    let (text, assembled) = assemble_model(source, store_buffering_model());
    let Err(found) = assembled.check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &crate::check::test_support::ZeroRewardEvaluator,
        &crate::check::TestRoute::new().exec(),
    ) else {
        panic!("{source}: checking refuses");
    };
    let causes = found
        .into_iter()
        .map(|refusal| {
            let expected = match refusal.cause.as_ref() {
                CheckCause::ProtocolAnchor(cause) => match cause.as_ref() {
                    ProtocolAnchorCause::AccessOrdering { .. } => {
                        ("ill_typed", Some("operator-ineligible"))
                    }
                    ProtocolAnchorCause::AccessShape { .. } => {
                        ("unsupported_construct", Some("declaration-form"))
                    }
                    other => panic!("an access cause, got {other:?}"),
                },
                other => panic!("a ProtocolAnchor cause, got {other:?}"),
            };
            assert_eq!(
                (refusal.cause.code().as_str(), refusal.cause.cause()),
                expected
            );
            let CheckCause::ProtocolAnchor(cause) = *refusal.cause else {
                unreachable!();
            };
            cause.into_inner()
        })
        .collect();
    (text, causes)
}

const STORE: &str = "M::Cell::set";
const LOAD: &str = "M::Core::read";

/// The attempts of ADR-025 section 10's `SB`: two cells `x` and `y`, a store
/// to each, and a load of the other thread's cell into a per-core register.
fn sb(memory: &str, store_order: &str, load_order: &str) -> String {
    litmus(
        memory,
        &[
            ("Sx", "X", STORE, store_order),
            ("Ly", "C1", LOAD, load_order),
        ],
        &[
            ("Sy", "Y", STORE, store_order),
            ("Lx", "C2", LOAD, load_order),
        ],
    )
}

/// (c) ADR-025 section 10's `SB` checks under `sc`, `tso` and `ra`, with the
/// stores' `release` and the loads' `acquire` recorded and the model
/// recorded. Which of `Cell.v` and `Core.r` is shared is EN-1's decision
/// (MA-1), so S3 fixes no access kind for them.
#[trace("TC-665", "TC-664", "FR-220-AC-9")]
#[test]
fn store_buffering_checks_under_every_memory_model() {
    for (memory, model) in [
        ("", MemoryModelName::Sc),
        ("memory tso", MemoryModelName::Tso),
        ("memory ra", MemoryModelName::Ra),
    ] {
        let source = sb(memory, "ordering release", "ordering acquire");
        let found = classes(&source);
        let orderings: Vec<_> = found.iter().map(|(_, _, ordering)| *ordering).collect();
        assert_eq!(
            orderings,
            [
                Some(AccessOrdering::Release),
                Some(AccessOrdering::Acquire),
                Some(AccessOrdering::Release),
                Some(AccessOrdering::Acquire)
            ],
            "{memory}"
        );
        assert!(
            found.iter().all(|(_, class, _)| class.is_none()),
            "{memory}"
        );
        let (_, assembled) = assemble_model(&source, store_buffering_model());
        let graph = assembled
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &crate::check::test_support::ZeroRewardEvaluator,
                &crate::check::TestRoute::new().exec(),
            )
            .expect("checks");
        assert!(
            graph
                .checked()
                .protocol("Flow")
                .expect("checked")
                .memory()
                .accesses()
                .iter()
                .all(|access| access.ordering().is_some()),
            "{memory}: every attempt is atomic"
        );
        assert_eq!(
            graph
                .checked()
                .protocol("Flow")
                .expect("checked")
                .memory()
                .parallels()[0]
                .memory(),
            model
        );
    }
}

/// (a) Two branches that store the same cell with `ordering relaxed`, and
/// nothing reads it, check under a weak default: whether the cell is shared
/// is not S3's decision.
#[trace("TC-665", "FR-220-AC-7")]
#[test]
fn two_relaxed_stores_of_one_cell_check() {
    for memory in ["", "memory tso", "memory ra"] {
        let source = litmus(
            memory,
            &[("Sa", "X", STORE, "ordering relaxed")],
            &[("Sb", "X", STORE, "ordering relaxed")],
        );
        let found = classes(&source);
        assert_eq!(found.len(), 2, "{memory}");
        assert!(found
            .iter()
            .all(|(_, class, ordering)| class.is_none()
                && *ordering == Some(AccessOrdering::Relaxed)));
    }
}

/// (b) The message-passing and load-buffering shape: a branch loads into its
/// core's register and a later attempt of that branch reads the register
/// again, while the other branch writes its own register. It checks under
/// every model.
#[trace("TC-665", "FR-220-AC-8")]
#[test]
fn a_register_read_again_in_its_own_branch_checks() {
    for memory in ["", "memory tso", "memory ra"] {
        let source = litmus(
            memory,
            &[
                ("Ly", "C1", LOAD, "ordering acquire"),
                ("Ea", "C1", "M::Core::echo", ""),
            ],
            &[("Lx", "C2", LOAD, "ordering acquire")],
        );
        let found = classes(&source);
        assert_eq!(found.len(), 3, "{memory}");
        assert!(
            found.iter().all(|(_, class, _)| class.is_none()),
            "{memory}"
        );
    }
}

/// An ordering refuses `ill_typed`/`operator-ineligible` when no access kind
/// the footprint leaves possible takes it: any ordering on an attempt that
/// touches no data place, `release` on one that writes nothing, `acquire` on
/// one that reads nothing. An attempt that touches no data place records
/// `Local`.
#[trace("TC-665", "FR-220-AC-2")]
#[test]
fn an_ordering_no_possible_access_kind_takes_refuses() {
    let one = |left: (&str, &str, &str, &str)| litmus("", &[left], &[("Sy", "Y", STORE, "")]);
    let cases = [
        (
            one(("Ta", "X", "M::Cell::touch", "ordering relaxed")),
            ("Ta", "relaxed"),
        ),
        (
            one(("Pa", "X", "M::Cell::peek", "ordering release")),
            ("Pa", "release"),
        ),
        (
            one(("Sa", "X", STORE, "ordering acquire")),
            ("Sa", "acquire"),
        ),
    ];
    for (source, (name, at)) in cases {
        let (text, causes) = refused(&source);
        let [ProtocolAnchorCause::AccessOrdering { attempt, span, .. }] = &causes[..] else {
            panic!("one AccessOrdering cause: {causes:?}");
        };
        assert_eq!(attempt, name);
        assert_eq!(&text[span.start..span.end], at);
    }
    let local = classes(&one(("Ta", "X", "M::Cell::touch", "")));
    assert_eq!(local[0].1, Some(AccessClass::Local));
    // Every ordering a possible kind takes checks.
    for (operation, ordering) in [
        (STORE, "ordering relaxed"),
        (STORE, "ordering release"),
        ("M::Cell::peek", "ordering acquire"),
        ("M::Cell::flip", "ordering acq_rel"),
        ("M::Cell::flip", ""),
        (LOAD, "ordering release"),
    ] {
        classes(&one(("Oa", "X", operation, ordering)));
    }
}

/// Under a weak default a written any-object field or population membership
/// refuses `unsupported_construct`/`declaration-form`, naming the location;
/// two fields of the receiver are not decided by the footprint alone, so
/// they check at S3 (EN-1's pre-check decides them); `sc` admits all.
#[trace("TC-665", "FR-220-AC-3")]
#[test]
fn a_wide_write_refuses_under_a_weak_default_only() {
    let pair = |memory: &str, operation: &str| {
        litmus(
            memory,
            &[("Wa", "X", operation, "")],
            &[("Wb", "Y", operation, "")],
        )
    };
    for operation in ["M::Cell::grow", "M::Cell::spawn"] {
        classes(&pair("", operation));
        let (_, causes) = refused(&pair("memory tso", operation));
        assert_eq!(causes.len(), 2, "{operation}: {causes:?}");
        for (cause, named) in causes.iter().zip(["Wa", "Wb"]) {
            let ProtocolAnchorCause::AccessShape {
                attempt,
                model,
                locations,
                ..
            } = cause
            else {
                panic!("an AccessShape cause, got {cause:?}");
            };
            assert_eq!(attempt, named);
            assert_eq!(*model, MemoryModelName::Tso);
            let [location] = &locations[..] else {
                panic!("one location: {locations:?}");
            };
            assert!(
                location.starts_with(&format!("ix://{PACKAGE}/Cell"))
                    || location.starts_with("membership of"),
                "{location}"
            );
        }
    }
    for memory in ["", "memory tso"] {
        let found = classes(&pair(memory, "M::Cell::both"));
        assert_eq!(found.len(), 2, "{memory}");
        assert!(
            found.iter().all(|(_, class, _)| class.is_none()),
            "{memory}"
        );
    }
}

/// MA-1 shares nothing outside a `parallel`, so an attempt there is local
/// and an `ordering` on it refuses `ill_typed`/`operator-ineligible` at the
/// ordering; the same attempt without one checks.
#[trace("TC-665", "FR-220-AC-10")]
#[test]
fn an_ordering_on_an_attempt_outside_every_parallel_refuses() {
    let run = |ordering: &str| {
        protocol(&format!(
            "sequence Main {{ attempt Lone by Seller on M::Actor::op {ordering} contracts [] \
             as (lone: Boolean) {{ true }}; }}"
        ))
    };
    checks(&run(""));
    let (text, cause, code, tag) = only_refusal(&run("ordering seq_cst"));
    assert_eq!((code, tag.as_str()), ("ill_typed", "operator-ineligible"));
    let ProtocolAnchorCause::AccessOrdering { attempt, class, .. } = &cause else {
        panic!("an AccessOrdering cause, got {cause:?}");
    };
    assert_eq!(attempt, "Lone");
    assert_eq!(*class, AccessClass::Local);
    assert_eq!(located(&text, &cause), "seq_cst");
}

/// ADR-025 section 10's `SB` under the source default `sc` checks with each
/// of `Sx`, `Sy`, `Ly` and `Lx` atomic with its ordering and no class; loads
/// without an ordering are non-atomic; an `acq_rel` `flip` is atomic; an
/// attempt touching no data place and carrying no ordering is `Local`.
#[trace("TC-665", "FR-220-AC-1")]
#[test]
fn atomicity_follows_the_written_ordering() {
    let atomic = |source: &str| -> Vec<(String, bool, Option<AccessClass>)> {
        let (_, assembled) = assemble_model(source, store_buffering_model());
        let graph = assembled
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &crate::check::test_support::ZeroRewardEvaluator,
                &crate::check::TestRoute::new().exec(),
            )
            .unwrap_or_else(|refusals| panic!("{source}: {refusals:?}"));
        let checked = graph
            .checked()
            .protocol("Flow")
            .expect("the checked protocol");
        checked
            .memory()
            .accesses()
            .iter()
            .map(|access| {
                let control = checked
                    .controls()
                    .control(access.node())
                    .expect("in the tree");
                (
                    control.name().to_owned(),
                    access.ordering().is_some(),
                    access.class(),
                )
            })
            .collect()
    };
    let ordered = atomic(&sb("", "ordering release", "ordering acquire"));
    let names: Vec<_> = ordered.iter().map(|(name, ..)| name.as_str()).collect();
    assert_eq!(names, ["Sx", "Ly", "Sy", "Lx"]);
    assert!(ordered
        .iter()
        .all(|(_, atomic, class)| *atomic && class.is_none()));

    let unordered = atomic(&sb("", "ordering release", ""));
    for (name, atomic, class) in &unordered {
        assert_eq!(*atomic, name.starts_with('S'), "{name}");
        assert_eq!(*class, None, "{name}");
    }

    let flip = atomic(&litmus(
        "",
        &[("Fa", "X", "M::Cell::flip", "ordering acq_rel")],
        &[("Sy", "Y", STORE, "")],
    ));
    assert_eq!((flip[0].1, flip[0].2), (true, None));
    assert!(!flip[1].1);

    let local = atomic(&litmus(
        "",
        &[("Ta", "X", "M::Cell::touch", "")],
        &[("Sy", "Y", STORE, "")],
    ));
    assert_eq!((local[0].1, local[0].2), (false, Some(AccessClass::Local)));
}

/// A protocol refused at S3, declared ahead of the clean ones, changes no
/// clean protocol's access records.
#[trace("TC-1298", "FR-503-AC-7")]
#[test]
fn a_refused_protocol_leaves_later_protocols_access_records() {
    const BROKEN: &str = "protocol Broken using pp over (input: M::Actor) on origin {\n\
         role X on M::Cell;\n\
         run parallel P { branch a sequence A { } branch b sequence B { } } join all [a, ghost];\n\
         finish End as (outcome: Boolean) { true };\n\
         }\n";
    type Records = Vec<(String, Option<AccessClass>, Option<AccessOrdering>)>;
    let first = sb("", "ordering release", "ordering acquire");
    let (clauses, flow) = first.split_at(first.find("protocol Flow").expect("Flow"));
    let second = sb("", "ordering seq_cst", "ordering relaxed");
    let other = second[clauses.len()..].replace("protocol Flow", "protocol Other");
    let records = |source: &str, name: &str| -> (Records, Vec<String>) {
        let (_, assembled) = assemble_model(source, store_buffering_model());
        let graph = assembled
            .check_with_protocol_results(
                CheckMode::Linked,
                CheckingLimits::default(),
                &crate::check::test_support::ZeroRewardEvaluator,
                &crate::check::TestRoute::new().exec(),
            )
            .unwrap_or_else(|refusals| panic!("{source}: {refusals:?}"));
        let checked = graph.checked().protocol(name).expect("the checked protocol");
        let records = checked
            .memory()
            .accesses()
            .iter()
            .map(|access| {
                let control = checked
                    .controls()
                    .control(access.node())
                    .expect("in the tree");
                (control.name().to_owned(), access.class(), access.ordering())
            })
            .collect();
        let refused = graph
            .protocol_refusals()
            .iter()
            .map(|refusal| refusal.declaration.clone())
            .collect();
        (records, refused)
    };
    let unit = format!("{clauses}{BROKEN}{flow}\n{other}");
    for (name, body) in [("Flow", flow), ("Other", other.as_str())] {
        let (alone, _) = records(&format!("{clauses}{body}"), name);
        assert_eq!(alone.len(), 4, "{name} records its four attempts");
        let (combined, refused) = records(&unit, name);
        assert_eq!(refused, ["Broken"]);
        assert_eq!(combined, alone, "{name}");
    }
}
