// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-318 over real complete-V1 source: S1, S2, the assembler's union
//! registry, then the S3 typer on a function body. Every assertion reads a
//! typed cause, location or checked node, never message text.
//!
//! These tests type a body directly, through the same `Typer` that
//! `PackageDeclarations::check` drives; `tests/keys.rs` checks whole packages
//! and reads the keys lowering gives their union nodes (FR-319).

use filament_checked::node::NodeId;
use filament_checked::node::NodeKind;
use filament_exact::{IllTypedCause, NodeKey, UnionMember, ValueType};
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::declaration::{
    CompositeDeclaration, CompositeShape, TypeEnvironment, UnionMemberDeclaration,
};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use fsl_forms::{build_unit, ClauseKind};
use fsl_foundation::diagnostic::Code;
use fsl_foundation::SourceIdentity;
use ix_trace_rs::trace;

use super::mint_union_member_key;
use crate::check::declaration_copy;
use crate::check::test_exact::{bounds, copied, node_key_of, storage};
use super::{ExhaustivenessObligation, SumCaseCause};
use crate::check::check::{bind_parameters, Scope, Signatures, Typer};
use crate::check::{
    CheckCause, CheckingLimitKind, EnumBinding, PackageDeclarations, QualifiedCandidate,
    SemanticCheckRefusal,
};
use crate::value::enumeration::{mint_union_variant_id, mint_variant_id};
use filament_checked::node::Slot;
use filament_checked::CheckedBody;
use filament_checked::CheckedNode;

const SHAPE: &str = "union Shape { Empty, Circle(Integer), Rect(Integer, Integer) }\n\
                     union Other { X }\n\
                     enum Kind { A, B }\n";

/// A function over a `Shape` parameter `s` (and a second one `t`), with the
/// given result type and body.
fn function(result: &str, body: &str) -> String {
    format!(
        "function f using v(s: Shape, t: Shape, n: Integer, k: Kind): {result} pure {{ {body} }}"
    )
}

struct Unit {
    package: PackageDeclarations,
}

fn unit(declarations: &str) -> Unit {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n{declarations}\n"
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = build_unit(&parsed).expect("S2 builds the unit");
    let package = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        crate::model::intake::SelectedModels::default(),
        Vec::new(),
        bounds(),
        storage(),
    )
    .unwrap_or_else(|refusal| panic!("the unit assembles: {refusal:?}"));
    Unit { package }
}

impl Unit {
    /// The declaration key of the union or enum-free composite `name`.
    fn key(&self, name: &str) -> NodeKey {
        self.package
            .types
            .composites()
            .find(|declaration| declaration.name() == name)
            .unwrap_or_else(|| panic!("the unit declares {name}"))
            .key()
    }

    /// The location the body of function `f` is typed at.
    fn body() -> Location {
        Location::root(Origin::Body {
            function: "f".to_owned(),
            index: 0,
        })
    }

    /// Type function `f`'s body against its declared result under `limits`,
    /// returning the typed body or the first refusal, and the node count the
    /// typer charged.
    fn type_body(
        &self,
        clause: ClauseKind,
        limits: CheckingLimits,
    ) -> (Result<CheckedBody, SemanticCheckRefusal>, u64) {
        self.type_body_in(&self.scope(), clause, limits)
    }

    /// The scope the package's own declarations give.
    fn scope(&self) -> Scope {
        let package = &self.package;
        scope_of_types(
            self,
            package
                .types
                .checked_copy(bounds(), storage())
                .expect("the types copy"),
        )
    }

    /// [`Self::type_body`] over a hand-built `scope`.
    fn type_body_in(
        &self,
        scope: &Scope,
        clause: ClauseKind,
        limits: CheckingLimits,
    ) -> (Result<CheckedBody, SemanticCheckRefusal>, u64) {
        let package = &self.package;
        let (parameters, result) = package
            .resolved_signatures
            .get(0)
            .expect("the assembler resolved f's signature");
        let function = &package.functions[0];
        let signatures = Signatures::default();
        let mut nodes = 0;
        let mut typer = Typer::new(scope, &signatures, limits, &mut nodes, clause);
        let location = Self::body();
        let typed = bind_parameters(&mut typer, parameters, &location)
            .and_then(|()| typer.check_as(&function.body, result, &location));
        drop(typer);
        (typed, nodes)
    }
}

/// `declarations` plus function `f`, typed as a function body.
fn check(result: &str, body: &str) -> (Unit, Result<CheckedBody, SemanticCheckRefusal>) {
    let unit = unit(&format!("{SHAPE}{}", function(result, body)));
    let (typed, _) = unit.type_body(ClauseKind::Body, CheckingLimits::default());
    (unit, typed)
}

fn refused(result: &str, body: &str) -> (Unit, SemanticCheckRefusal) {
    let (unit, typed) = check(result, body);
    match typed {
        Err(refusal) => (unit, refusal),
        Ok(_) => panic!("{body}: the typer refuses"),
    }
}

/// Every `Local` read under `node`, with the type each read has.
fn locals(node: CheckedNode<'_>) -> Vec<(Slot, ValueType)> {
    let mut found = Vec::new();
    let mut stack = vec![node];
    while let Some(node) = stack.pop() {
        if let NodeKind::Local(slot) = node.kind() {
            found.push((*slot, copied(node.value_type())));
        }
        stack.extend(node.children());
    }
    found
}

/// The exhaustiveness refusal `refusal` carries.
fn exhaustiveness(
    refusal: &SemanticCheckRefusal,
) -> (&NodeKey, &[String], ExhaustivenessObligation) {
    let CheckCause::SumCase(cause) = refusal.cause.as_ref() else {
        panic!("a SumCase cause, not {:?}", refusal.cause)
    };
    let SumCaseCause::UnprovedExhaustiveness {
        union,
        arms,
        obligation,
    } = cause.as_ref();
    (union, arms, *obligation)
}

#[trace("FR-318-AC-1", "TC-821")]
#[trace("FSpec-FR-146-AC-11", "FSpec-TC-265")]
#[test]
fn a_case_over_a_union_checks_with_positional_binders_per_arm() {
    let (unit, typed) = check(
        "Integer",
        "case s { Circle(r): r * r * 3; Shape::Rect(w, h): w * h; Empty: 0; }",
    );
    let body = typed.expect("the case checks");
    let root = body.root();
    assert_eq!(root.value_type(), &ValueType::Integer);
    let NodeKind::Case {
        scrutinee,
        declaration,
        arms,
    } = root.kind()
    else {
        panic!("one Case node, not {:?}", root.kind())
    };
    assert_eq!(*declaration, unit.key("Shape"));
    assert_eq!(
        root.at(*scrutinee).value_type(),
        &ValueType::Composite(unit.key("Shape"))
    );
    // One arm per member, in the union's declared order, not source order.
    let shape: Vec<(usize, usize)> = arms
        .iter()
        .map(|arm| (arm.member, arm.binders.len()))
        .collect();
    assert_eq!(shape, [(0, 0), (1, 1), (2, 2)]);
    // Each binder is an Integer read only in its own arm.
    for arm in arms {
        let reads = locals(root.at(arm.body));
        for slot in &arm.binders {
            assert!(
                reads
                    .iter()
                    .any(|(read, ty)| read == slot && ty == &ValueType::Integer),
                "binder {slot:?} is read as an Integer in its arm"
            );
        }
        for other in arms.iter().filter(|other| other.member != arm.member) {
            assert!(
                reads.iter().all(|(read, _)| !other.binders.contains(read)),
                "an arm reads only its own binders"
            );
        }
    }
}

#[trace("FR-318-AC-1", "TC-821")]
#[trace("FSpec-FR-146-AC-11", "FSpec-TC-265")]
#[test]
fn a_binder_is_visible_only_in_its_own_arm_and_a_case_nests() {
    let (_, refusal) = refused(
        "Integer",
        "case s { Circle(r): 0; Shape::Rect(w, h): r; Empty: 0; }",
    );
    assert!(matches!(refusal.cause.as_ref(), CheckCause::MissingName(name) if name == "r"));

    let (_, typed) = check(
        "Integer",
        "case s { Empty: case t { Empty: 0; Circle(a): a; Rect(b, c): b + c; }; \
         Circle(r): r; Rect(w, h): w; }",
    );
    typed.expect("a case in an arm body checks");
}

#[trace("FR-318-AC-2", "TC-821")]
#[trace("FSpec-FR-146-AC-12", "FSpec-TC-398")]
#[test]
fn without_an_expectation_the_arm_bodies_decide_the_result_type() {
    let at = |arm: usize| Unit::body().child(0).child(1 + arm);
    let (_, bad) = refused(
        "Integer",
        "let c = case s { Circle(r): r; Rect(w, h): true; Empty: 0; } in 0",
    );
    assert!(matches!(
        bad.cause.as_ref(),
        CheckCause::IllTyped(IllTypedCause::TypeMismatch)
    ));
    assert_eq!(bad.location, at(1), "at the body `true`");

    // Integer and Int[..] bodies infer Integer; one shared type is kept.
    let (_, typed) = check(
        "Integer",
        "let c = case s { Circle(r): r; Rect(w, h): 3; Empty: 0; } in c",
    );
    typed.expect("integer bodies infer Integer");
    let (_, typed) = check(
        "Boolean",
        "let c = case s { Circle(r): r = 0; Rect(w, h): false; Empty: true; } in c",
    );
    let body = typed.expect("one shared type is kept");
    assert_eq!(body.root().value_type(), &ValueType::Boolean);
}

#[trace("FR-318-AC-3", "TC-822")]
#[trace("FSpec-FR-146-AC-10", "FSpec-TC-264")]
#[test]
fn each_exhaustiveness_obligation_refuses_with_its_union_arm_set_and_locus() {
    let arm = |index: usize| Unit::body().child(1 + index);
    let cases: [(&str, ExhaustivenessObligation, Location, &[&str]); 4] = [
        (
            "case s { Empty: 0; Empty: 1; Circle(r): r; Rect(w, h): w; }",
            ExhaustivenessObligation::DuplicateArm,
            arm(1),
            &["Empty", "Empty", "Circle", "Rect"],
        ),
        (
            "case s { Empty: 0; Other::X: 1; Circle(r): r; Rect(w, h): w; }",
            ExhaustivenessObligation::UnknownMember,
            arm(1),
            &["Empty", "Other::X", "Circle", "Rect"],
        ),
        (
            "case s { Empty: 0; Circle(a, b): a; Rect(w, h): w; }",
            ExhaustivenessObligation::ArmArity,
            arm(1),
            &["Empty", "Circle", "Rect"],
        ),
        (
            "case s { Empty: 0; Circle(r): r; }",
            ExhaustivenessObligation::MissingArm,
            Unit::body(),
            &["Empty", "Circle"],
        ),
    ];
    for (body, obligation, location, names) in cases {
        let (unit, refusal) = refused("Integer", body);
        let (union, arms, found) = exhaustiveness(&refusal);
        assert_eq!(found, obligation, "{body}");
        assert_eq!(*union, unit.key("Shape"), "{body}");
        assert_eq!(arms, names, "{body}");
        assert_eq!(refusal.location, location, "{body}");
        assert_eq!(refusal.cause.code(), Code::UndefinedExpression);
        assert_eq!(refusal.cause.cause(), Some("unproved-exhaustiveness"));
    }
}

#[trace("FR-318-AC-4", "TC-823")]
#[trace("FSpec-FR-146-AC-10", "FSpec-TC-264")]
#[trace("FSpec-FR-146-AC-14", "FSpec-TC-398")]
#[test]
fn a_case_reports_only_its_first_refusal_in_the_fixed_order() {
    let (_, refusal) = refused("Integer", "case s { Empty: 0; Empty: 1; Circle(r): r; }");
    let (_, _, obligation) = exhaustiveness(&refusal);
    assert_eq!(
        obligation,
        ExhaustivenessObligation::DuplicateArm,
        "before missing-arm"
    );

    // An unknown or mis-sized arm's body is not checked.
    let (_, refusal) = refused(
        "Integer",
        "case s { Empty: 0; Other::X: true + 1; Circle(r): r; Rect(w, h): w; }",
    );
    assert_eq!(
        exhaustiveness(&refusal).2,
        ExhaustivenessObligation::UnknownMember
    );
    let (_, refusal) = refused(
        "Integer",
        "case s { Empty: 0; Circle(a, b): z; Rect(w, h): w; }",
    );
    assert_eq!(
        exhaustiveness(&refusal).2,
        ExhaustivenessObligation::ArmArity
    );

    // Typing comes before reachability.
    let (_, bad) = refused("Integer", "case s { Circle(r): true; Empty: 0; }");
    assert!(matches!(
        bad.cause.as_ref(),
        CheckCause::IllTyped(IllTypedCause::TypeMismatch)
    ));
    assert_eq!(bad.location, Unit::body().child(1), "at the body `true`");

    // A scrutinee that is no union ends the builder before any arm.
    for scrutinee in ["n", "k"] {
        let (_, bad) = refused(
            "Integer",
            &format!("case {scrutinee} {{ Missing: 0; Other::X: 1; }}"),
        );
        assert!(matches!(
            bad.cause.as_ref(),
            CheckCause::IllTyped(IllTypedCause::TypeMismatch)
        ));
        assert_eq!(
            bad.location,
            Unit::body().child(0),
            "at the scrutinee {scrutinee}"
        );
    }
}

#[test]
fn a_case_checks_under_the_clause_kind_it_stands_in() {
    let unit = unit(&format!(
        "{SHAPE}{}",
        function(
            "Integer",
            "case s { Circle(r): r; Rect(w, h): w; Empty: 0; }"
        )
    ));
    for clause in [
        ClauseKind::Body,
        ClauseKind::Invariant,
        ClauseKind::Precondition,
        ClauseKind::Postcondition,
    ] {
        let (typed, _) = unit.type_body(clause, CheckingLimits::default());
        assert!(typed.is_ok(), "{clause:?}: {typed:?}");
    }
}

/// `depth` nested cases, each in the `Empty` arm of the one above.
fn nested(depth: usize) -> String {
    let mut body = "0".to_owned();
    for _ in 0..depth {
        body = format!("case s {{ Empty: {body}; Circle(r): r; Rect(w, h): w; }}");
    }
    body
}

#[trace("FR-318-AC-6", "TC-825")]
#[test]
fn nesting_is_bounded_only_by_the_node_ceiling() {
    let unit = unit(&format!("{SHAPE}{}", function("Integer", &nested(1_000))));
    let (typed, needed) = unit.type_body(ClauseKind::Body, CheckingLimits::default());
    typed.expect("1,000 nested cases check under the default ceilings");
    let (typed, _) = unit.type_body(
        ClauseKind::Body,
        CheckingLimits::default().with_nodes(needed - 1),
    );
    let Err(SemanticCheckRefusal { ref cause, .. }) = typed else {
        panic!("one node short is a limit, not {typed:?}")
    };
    let CheckCause::ResourceExhausted(limit) = cause.as_ref() else {
        panic!("one node short is a limit, not {typed:?}")
    };
    assert_eq!(limit.kind, CheckingLimitKind::Nodes);
    assert_eq!(limit.limit, needed - 1);
    let (typed, _) = unit.type_body(
        ClauseKind::Body,
        CheckingLimits::default().with_nodes(needed),
    );
    assert!(typed.is_ok(), "raising the ceiling by one admits it");

    // Through the whole check, the denied node has a region of the source.
    let refusals = unit
        .package
        .check(
            CheckMode::Linked,
            CheckingLimits::default().with_nodes(needed - 1),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .expect_err("one node short");
    let [refusal] = refusals.as_slice() else {
        panic!("one refusal, not {refusals:?}")
    };
    let CheckCause::ResourceExhausted(limit) = refusal.cause.as_ref() else {
        panic!("a node limit, not {refusal:?}")
    };
    assert_eq!(limit.kind, CheckingLimitKind::Nodes);
    assert!(limit.region.is_some(), "the denied node is located");
}

/// A `case` and its exhaustiveness obligation add no claim (FR-057); the
/// scalar applications in its arm bodies are claim sites of the existing
/// walk, found under each arm's payload binders.
#[test]
fn a_case_adds_no_claim_and_its_arm_bodies_are_claim_sites() {
    let (unit, typed) = check(
        "Integer",
        "case s { Circle(r): r * r * 3; Rect(w, h): w * h; Empty: 0; }",
    );
    let body = typed.expect("the case checks");
    let (parameters, _) = unit
        .package
        .resolved_signatures
        .get(0)
        .expect("f's signature");
    let claims = crate::check::claims::claims_of(
        body.root(),
        &parameters,
        &Unit::body(),
        &unit.package.types,
        &crate::check::source_facts::SourceFactsCell::default(),
        u64::MAX,
        crate::check::test_exact::exact(),
    )
    .expect("the claims walk finds the binders of every arm");
    // `r * r`, `(r * r) * 3` and `w * h`; none at the `case` itself.
    assert_eq!(claims.len(), 3);
    assert!(claims
        .iter()
        .all(|claim| claim.site().location() != &Unit::body()));
}

/// A function `f` with the given parameter list over the standard unions and
/// `union F { Measured(Float64[nearest-even]) }`.
fn with_parameters(parameters: &str) -> Unit {
    unit(&format!(
        "{SHAPE}union F {{ Measured(Float64[nearest-even]) }}\n\
         function f using v({parameters}): Integer pure {{ 0 }}"
    ))
}

#[trace("TC-833")]
#[test]
fn collections_of_a_union_are_admitted() {
    let unit = with_parameters(
        "a: Set<Shape>[0, 4], b: Bag<Shape>[0, 4], c: OrderedSet<Shape>[0, 4], \
         d: Sequence<Shape>[0, 4], e: Sequence<F>[0, 4]",
    );
    let (typed, _) = unit.type_body(ClauseKind::Body, CheckingLimits::default());
    typed.expect("the collection types of a union are admitted");
}

#[trace("FR-323-AC-3", "TC-833")]
#[test]
fn keyed_collections_of_an_ieee_bearing_union_are_admitted() {
    for collection in ["Set<F>[0, 4]", "Bag<F>[0, 4]", "OrderedSet<F>[0, 4]"] {
        let unit = with_parameters(&format!("a: {collection}"));
        let (typed, _) = unit.type_body(ClauseKind::Body, CheckingLimits::default());
        typed.expect(collection);
    }
}

/// The payload arguments of a `UnionValue` node, and its member position.
fn union_value(body: &CheckedBody) -> (NodeKey, usize, Vec<(&NodeKind<NodeId>, ValueType)>) {
    let root = body.root();
    let NodeKind::UnionValue {
        declaration,
        member,
        arguments,
    } = root.kind()
    else {
        panic!("one UnionValue node, not {:?}", root.kind())
    };
    let arguments = arguments
        .iter()
        .map(|id| (root.at(*id).kind(), copied(root.at(*id).value_type())))
        .collect();
    (declaration.clone(), *member, arguments)
}

#[trace("FR-317-AC-1", "TC-819", "FSpec-TC-262", "FSpec-FR-143-AC-12")]
#[test]
fn a_union_construction_checks_as_the_member_over_its_union() {
    let (unit, typed) = check("Shape", "Shape::Empty");
    let body = typed.expect("a nullary member checks bare");
    assert_eq!(
        body.root().value_type(),
        &ValueType::Composite(unit.key("Shape"))
    );
    let (declaration, member, arguments) = union_value(&body);
    assert_eq!((declaration, member), (unit.key("Shape"), 0));
    assert!(arguments.is_empty());

    let (unit, typed) = check("Shape", "Shape::Rect(2, 3)");
    let body = typed.expect("a payload member checks with its arguments");
    assert_eq!(
        body.root().value_type(),
        &ValueType::Composite(unit.key("Shape"))
    );
    let (declaration, member, arguments) = union_value(&body);
    assert_eq!((declaration, member), (unit.key("Shape"), 2));
    let types: Vec<ValueType> = arguments.into_iter().map(|(_, ty)| ty).collect();
    assert_eq!(types, [ValueType::Integer, ValueType::Integer]);

    // The member is also the one of the `Other` union when written there.
    let (unit, typed) = check("Other", "Other::X");
    let (declaration, member, _) = union_value(&typed.expect("another union's member"));
    assert_eq!((declaration, member), (unit.key("Other"), 0));

    // A payload is checked against its declared position type.
    let (_, bad) = refused("Shape", "Shape::Rect(2, true)");
    assert!(matches!(
        bad.cause.as_ref(),
        CheckCause::IllTyped(IllTypedCause::TypeMismatch)
    ));
    assert_eq!(bad.location, Unit::body().child(1), "at `true`");
}

#[trace("FR-317-AC-2", "TC-819", "FSpec-TC-262", "FSpec-FR-143-AC-12")]
#[test]
fn a_construction_of_the_wrong_shape_refuses_at_the_construction() {
    for body in [
        "Shape::Square(1)",
        "Shape::Empty(1)",
        "Shape::Circle",
        "Shape::Rect(1)",
    ] {
        let (_, bad) = refused("Shape", body);
        assert!(
            matches!(
                bad.cause.as_ref(),
                CheckCause::IllTyped(IllTypedCause::TypeMismatch)
            ),
            "{body}"
        );
        assert_eq!(bad.location, Unit::body(), "{body}");
    }
    // A union name is a type, so an unknown qualifier is an unresolved name.
    let (_, bad) = refused("Shape", "Missing::Empty");
    assert!(
        matches!(bad.cause.as_ref(), CheckCause::MissingQualifiedName(name) if name.name == "Missing::Empty")
    );
}

/// Type `Shape::Rect(2, 3)` (and the one-argument `Shape::Rect(1)`) as a
/// `decreases` measure, under the clause kind a measure is typed in.
fn measure_unit(measure: &str) -> Unit {
    unit(&format!(
        "{SHAPE}function f using v(): Integer pure decreases({measure}) {{ 0 }}"
    ))
}

fn type_measure(unit: &Unit) -> Result<CheckedBody, SemanticCheckRefusal> {
    let scope = unit.scope();
    let function = &unit.package.functions[0];
    let signatures = Signatures::default();
    let mut nodes = 0;
    let mut typer = Typer::new(
        &scope,
        &signatures,
        CheckingLimits::default(),
        &mut nodes,
        ClauseKind::Body,
    );
    let measure = function.measure.as_ref().expect("f has a measure");
    typer.check_as(measure, &ValueType::Integer, &Unit::body())
}

#[trace("FR-317-AC-4", "TC-819")]
#[test]
fn a_construction_checks_the_same_under_every_clause_kind() {
    let good = unit(&format!(
        "{SHAPE}{}",
        function(
            "Integer",
            "case Shape::Rect(2, 3) { Empty: 0; Circle(r): r; Rect(w, h): w; }"
        )
    ));
    let bad = unit(&format!(
        "{SHAPE}{}",
        function(
            "Integer",
            "case Shape::Rect(1) { Empty: 0; Circle(r): r; Rect(w, h): w; }"
        )
    ));
    for clause in [
        ClauseKind::Body,
        ClauseKind::Invariant,
        ClauseKind::Precondition,
        ClauseKind::Postcondition,
    ] {
        let (typed, _) = good.type_body(clause, CheckingLimits::default());
        assert!(typed.is_ok(), "{clause:?}: {typed:?}");
        let (typed, _) = bad.type_body(clause, CheckingLimits::default());
        let refusal = typed.expect_err("Shape::Rect(1) is refused");
        assert!(
            matches!(
                refusal.cause.as_ref(),
                CheckCause::IllTyped(IllTypedCause::TypeMismatch)
            ),
            "{clause:?}"
        );
        assert_eq!(refusal.location, Unit::body().child(0), "{clause:?}");
    }

    // A `decreases` measure.
    let measure = "case Shape::Rect(2, 3) { Empty: 0; Circle(r): r; Rect(w, h): w; }";
    type_measure(&measure_unit(measure)).expect("the measure checks");
    let measure = "case Shape::Rect(1) { Empty: 0; Circle(r): r; Rect(w, h): w; }";
    let refusal = type_measure(&measure_unit(measure)).expect_err("Shape::Rect(1) is refused");
    assert!(matches!(
        refusal.cause.as_ref(),
        CheckCause::IllTyped(IllTypedCause::TypeMismatch)
    ));
    assert_eq!(refusal.location, Unit::body().child(0));
}

/// A structural key for a second union named `q`, distinguished by `key`.
fn other_union_key(key: u8) -> NodeKey {
    node_key_of(
        "fixture",
        vec![filament_exact::PathSegment::Text(format!("other-q-{key}"))],
        0,
    )
    .expect("a nonempty structural fixture key")
}

/// A union named `q` with the given members, under `key`.
fn union_q(key: u8, members: &[(&str, Vec<ValueType>)]) -> CompositeDeclaration {
    CompositeDeclaration::new(
        other_union_key(key),
        "q",
        CompositeShape::Union(
            members
                .iter()
                .map(|(name, payload)| {
                    UnionMemberDeclaration::resolved(
                        crate::check::test_exact::identifier(name),
                        declaration_copy::value_types(payload, bounds(), storage())
                            .expect("the payload copies"),
                    )
                })
                .collect(),
        ),
    )
}

/// The scope of `unit` with `extra` composites and `enums` added to it.
fn scope_over(unit: &Unit, extra: Vec<CompositeDeclaration>, enums: Vec<EnumBinding>) -> Scope {
    let package = &unit.package;
    let declared: Vec<CompositeDeclaration> = package
        .types
        .composites()
        .map(|declaration| declaration_copy::composite(declaration, bounds(), storage()))
        .chain(extra.into_iter().map(Ok))
        .collect::<Result<_, _>>()
        .expect("the composites copy");
    scope_with(
        unit,
        crate::check::test_exact::type_environment(declared, []),
        enums,
    )
}

const Q: &str = "union q { m(Integer) }\nenum E { m, z }\n";

fn ambiguity(refusal: &SemanticCheckRefusal) -> (&str, &[QualifiedCandidate]) {
    let CheckCause::AmbiguousQualified(ambiguous) = refusal.cause.as_ref() else {
        panic!("an ambiguous qualified reference, not {:?}", refusal.cause)
    };
    (&ambiguous.name, &ambiguous.candidates)
}

#[trace("FR-317-AC-3", "TC-820")]
#[test]
fn a_qualified_member_with_two_candidates_is_ambiguous_and_names_each() {
    for call in ["q::m(1)", "q::m"] {
        let unit = unit(&format!("{Q}function f using v(): q pure {{ {call} }}"));
        let first = unit.key("q");
        let located = |refusal: &SemanticCheckRefusal| {
            assert_eq!(refusal.cause.code(), Code::AmbiguousDeclaration);
            assert_eq!(refusal.cause.cause(), Some("ambiguous-name"));
            assert_eq!(refusal.location, Unit::body(), "{call}");
        };

        // Two unions named `q` that both declare `m`.
        let other = union_q(9, &[("m", vec![ValueType::Integer])]);
        let scope = scope_over(&unit, vec![other], Vec::new());
        let (typed, _) = unit.type_body_in(&scope, ClauseKind::Body, CheckingLimits::default());
        let refusal = typed.expect_err("two unions declare q::m");
        located(&refusal);
        let (name, candidates) = ambiguity(&refusal);
        assert_eq!(name, call.split('(').next().unwrap());
        assert_eq!(candidates.len(), 2, "{call}");
        for key in [first.clone(), other_union_key(9)] {
            assert!(
                candidates.contains(&QualifiedCandidate::Union(key)),
                "{call}: {candidates:?}"
            );
        }

        // A union and an enum named `q` that both declare `m`.
        let mut renamed = unit.package.enums[0].clone();
        renamed.name = "q".to_owned();
        let enum_key = renamed.declaration.key();
        let scope = scope_over(&unit, Vec::new(), vec![renamed]);
        let (typed, _) = unit.type_body_in(&scope, ClauseKind::Body, CheckingLimits::default());
        let refusal = typed.expect_err("a union and an enum declare q::m");
        located(&refusal);
        assert_eq!(
            ambiguity(&refusal).1,
            [
                QualifiedCandidate::Union(first.clone()),
                QualifiedCandidate::Enum(enum_key)
            ],
            "{call}"
        );
    }
}

#[trace("FR-317-AC-3", "TC-820")]
#[test]
fn a_qualified_member_with_one_candidate_resolves_to_it() {
    // Two unions named `q`, only the second declares `m`: it resolves there.
    let unit = unit("union q { n }\nfunction f using v(): q pure { q::n }");
    let first = unit.key("q");
    let other = union_q(9, &[("m", vec![])]);
    let scope = scope_over(&unit, vec![other], Vec::new());
    let (typed, _) = unit.type_body_in(&scope, ClauseKind::Body, CheckingLimits::default());
    let (declaration, member, _) = union_value(&typed.expect("one union declares q::n"));
    assert_eq!((declaration, member), (first, 0));

    // The union `q` alone.
    let (unit, typed) = check("Shape", "Shape::Circle(4)");
    let (declaration, member, _) = union_value(&typed.expect("the union alone"));
    assert_eq!((declaration, member), (unit.key("Shape"), 1));
}

#[trace("FR-317-AC-3", "TC-820")]
#[test]
fn an_enum_member_and_a_tuple_constructor_resolve_as_before_unions() {
    let (_, typed) = check("Kind", "Kind::A");
    let body = typed.expect("an enum member checks");
    assert!(
        matches!(body.root().kind(), NodeKind::Literal(_)),
        "{:?}",
        body.root().kind()
    );

    let unit = unit(&format!(
        "{SHAPE}tuple Pair(Integer, Integer);\n\
         function f using v(): Pair pure {{ Pair(1, 2) }}"
    ));
    let (typed, _) = unit.type_body(ClauseKind::Body, CheckingLimits::default());
    let body = typed.expect("a tuple constructor checks");
    let NodeKind::Tuple {
        declaration,
        arguments,
    } = body.root().kind()
    else {
        panic!("a Tuple node, not {:?}", body.root().kind())
    };
    assert_eq!(*declaration, unit.key("Pair"));
    assert_eq!(arguments.len(), 2);
}

/// The scope of `unit` over `types`.
fn scope_of_types(unit: &Unit, types: TypeEnvironment) -> Scope {
    scope_with(unit, types, Vec::new())
}

/// The scope of `unit` over `types`, with `enums` added to its own.
fn scope_with(unit: &Unit, types: TypeEnvironment, enums: Vec<EnumBinding>) -> Scope {
    let package = &unit.package;
    Scope::new(
        types,
        package
            .operations
            .checked_copy(bounds(), storage())
            .expect("the operations copy"),
        package.enums.iter().cloned().chain(enums).collect(),
        declaration_copy::parameters(&package.aliases, bounds(), storage())
            .expect("the aliases copy"),
        package.model_operations.clone(),
        package.ieee_profile.clone(),
        Vec::new(),
        bounds(),
        storage(),
    )
    .expect("the scope fits the roomy context")
}

/// `unit`'s types with every union sealed under the final key `final_key`
/// gives it, each member bound to the key `mint_union_member_key` mints over
/// that final key. The final declaration key of a union is the checked node
/// id of its type node (FR-319), which lowering owns; a test chooses one.
fn sealed_types(unit: &Unit, final_key: impl Fn(NodeKey) -> NodeKey) -> TypeEnvironment {
    let mut types = unit
        .package
        .types
        .checked_copy(bounds(), storage())
        .expect("the types copy");
    let unions: Vec<(NodeKey, Vec<String>)> = types
        .composites()
        .filter_map(|declaration| match declaration.shape() {
            CompositeShape::Union(members) => Some((
                declaration.key(),
                members
                    .iter()
                    .map(|member| member.identifier().to_owned())
                    .collect(),
            )),
            CompositeShape::Record(_) | CompositeShape::Tuple(_) => None,
        })
        .collect();
    for (handle, members) in unions {
        let key = final_key(handle.clone());
        let bindings = members
            .into_iter()
            .map(|member| UnionMember::construct(key.clone(), member, bounds(), storage()))
            .collect::<Result<Vec<_>, _>>()
            .expect("nonempty member names");
        types
            .seal_union_verified(handle, key, bindings, bounds(), storage())
            .expect("the union seals under its final key");
    }
    types
}

#[trace("FR-319-AC-2", "TC-826")]
#[test]
fn a_union_member_variant_id_is_its_member_key_and_selects_only_its_union() {
    let unit = unit(
        "union A { X }\nunion B { X }\nenum E { X }\n\
         union Shape { Empty, Circle(Integer), Rect(Integer, Integer) }\n\
         function f using v(): Integer pure { 0 }",
    );
    // A final key distinct from the handle, so a test cannot confuse them.
    let final_of = |handle: NodeKey| {
        let mut path: Vec<filament_exact::PathSegment> = handle
            .view()
            .path()
            .map(|segment| match segment {
                filament_exact::PathSegmentView::Text(text) => {
                    filament_exact::PathSegment::Text(text.to_owned())
                }
                filament_exact::PathSegmentView::Node(_) => panic!("fixture paths are text"),
            })
            .collect();
        path.push(filament_exact::PathSegment::Text("final".to_owned()));
        node_key_of(handle.package(), path, 0).expect("a structural final key")
    };
    let types = sealed_types(&unit, final_of);

    // Each member's `VariantId` selects its member of the sealed union, at
    // the declared position, and its member key sits under the union.
    let shape = final_of(unit.key("Shape"));
    for (position, member) in ["Empty", "Circle", "Rect"].into_iter().enumerate() {
        let variant = mint_union_variant_id(shape.clone(), member, bounds(), storage()).expect("a member name");
        let member_key = mint_union_member_key(&shape, member, bounds(), storage()).expect("a member key");
        assert_eq!(
            matches!(
                member_key.view().path().last(),
                Some(filament_exact::PathSegmentView::Text(text)) if text == member
            ),
            true,
            "{member}"
        );
        let (found, declared) = types
            .union_member(&unit.key("Shape"), &variant, bounds())
            .expect("the lookup completes")
            .expect("the sealed union resolves its member");
        assert_eq!(found, position);
        assert_eq!(declared.identifier(), member);
    }

    // `A::X`, `B::X` and an enum `E::X` are three different identities.
    let (a, b) = (final_of(unit.key("A")), final_of(unit.key("B")));
    let enum_key = unit.package.enums[0].declaration.key();
    let ids = [
        mint_union_variant_id(a, "X", bounds(), storage()).expect("a member name"),
        mint_union_variant_id(b, "X", bounds(), storage()).expect("a member name"),
        mint_variant_id(enum_key, "X", bounds(), storage()).expect("a case name"),
    ];
    assert!(ids[0] != ids[1] && ids[0] != ids[2] && ids[1] != ids[2]);

    // A `VariantId` selects only its own union's member.
    assert!(
        types
            .union_member(&unit.key("A"), &ids[0], bounds())
            .expect("the lookup completes")
            .is_some()
    );
    assert!(
        types
            .union_member(&unit.key("A"), &ids[1], bounds())
            .expect("the lookup completes")
            .is_none()
    );
    assert!(
        types
            .union_member(&unit.key("A"), &ids[2], bounds())
            .expect("the lookup completes")
            .is_none()
    );
    assert!(
        types
            .union_member(&unit.key("B"), &ids[0], bounds())
            .expect("the lookup completes")
            .is_none()
    );
}

#[trace("FR-319-AC-3", "TC-826")]
#[test]
fn union_equality_compares_one_union_and_refuses_two() {
    for body in [
        "Shape::Rect(2, 3) = Shape::Rect(2, 3)",
        "Shape::Rect(2, 3) = Shape::Rect(3, 2)",
        "Shape::Empty = Shape::Circle(0)",
    ] {
        let unit = unit(&format!(
            "{SHAPE}function f using v(): Boolean pure {{ {body} }}"
        ));
        let scope = scope_of_types(&unit, sealed_types(&unit, |handle| handle));
        let (typed, _) = unit.type_body_in(&scope, ClauseKind::Body, CheckingLimits::default());
        let typed = typed.unwrap_or_else(|refusal| panic!("{body}: {refusal:?}"));
        assert!(
            matches!(typed.root().kind(), NodeKind::Equality(..)),
            "{body}: {:?}",
            typed.root().kind()
        );
    }

    // Two unions of the same member name are different types.
    let unit = unit(
        "union A { X(Integer) }\nunion B { X(Integer) }\n\
         function f using v(): Boolean pure { A::X(1) = B::X(1) }",
    );
    let scope = scope_of_types(&unit, sealed_types(&unit, |handle| handle));
    let (typed, _) = unit.type_body_in(&scope, ClauseKind::Body, CheckingLimits::default());
    let refusal = typed.expect_err("A::X(1) = B::X(1) is refused");
    assert!(matches!(
        refusal.cause.as_ref(),
        CheckCause::IllTyped(IllTypedCause::TypeMismatch)
    ));
    assert_eq!(refusal.location, Unit::body());
}

mod keys;

/// `declarations` plus a function `f` over `s: Shape` and `parameters`, typed
/// as a function body of result type `result`.
fn check_over(
    parameters: &str,
    result: &str,
    body: &str,
) -> (Unit, Result<CheckedBody, SemanticCheckRefusal>) {
    let unit = unit(&format!(
        "{SHAPE}function f using v(s: Shape{parameters}): {result} pure {{ {body} }}"
    ));
    let (typed, _) = unit.type_body(ClauseKind::Body, CheckingLimits::default());
    (unit, typed)
}

fn refused_over(parameters: &str, result: &str, body: &str) -> SemanticCheckRefusal {
    match check_over(parameters, result, body).1 {
        Err(refusal) => refusal,
        Ok(_) => panic!("{body}: the typer refuses"),
    }
}

/// FSpec FR-146-AC-12 (TC-398): the result type of a `case` is the declared
/// type under an expectation and otherwise the type its arm bodies agree on;
/// disagreeing bodies and an arm body that needs an expected type are refused
/// at the offending body.
#[trace("FSpec-FR-146-AC-12", "FSpec-TC-398")]
#[test]
fn a_case_result_type_follows_the_expectation_then_the_arm_bodies() {
    let arm = |index: usize| Unit::body().child(0).child(1 + index);
    let int = |lower: i64, upper: i64| {
        ValueType::Int(
            crate::check::test_exact::exact()
                .interval(lower.into(), upper.into())
                .unwrap(),
        )
    };

    // An expectation `Int[0, 100]` is the result type.
    let (_, typed) = check_over(
        ", w: Int[0, 9]",
        "Int[0, 100]",
        "case s { Empty: 0; Circle(r): w; Rect(a, b): w; }",
    );
    assert_eq!(typed.expect("checks").root().value_type(), &int(0, 100));

    // Arms of two different `Int` ranges infer `Integer`.
    let (_, typed) = check_over(
        ", r: Int[0, 9], w: Int[0, 99]",
        "Integer",
        "let c = case s { Empty: r; Circle(a): w; Rect(a, b): r; } in c",
    );
    // The root `let` takes the declared type, so the case's own inferred type
    // is read from the let-bound value: `Integer`, not an arm's `Int[..]` or
    // the hull `Int[0, 99]`.
    let body = typed.expect("checks");
    let NodeKind::Let { value, .. } = body.root().kind() else {
        panic!("the body is a let");
    };
    assert!(matches!(body.node(*value).kind(), NodeKind::Case { .. }));
    assert_eq!(body.node(*value).value_type(), &ValueType::Integer);

    // Arms of one `Text` type keep that type.
    let (_, typed) = check_over(
        ", p: Text[0, 8; nfc], q: Text[0, 8; nfc]",
        "Text[0, 8; nfc]",
        "let c = case s { Empty: p; Circle(a): q; Rect(a, b): p; } in c",
    );
    let text = typed.expect("text arms of one type check");
    assert!(matches!(text.root().value_type(), ValueType::Text(_)));

    // `0` then `"none"` is refused at the `"none"` body, and the reverse at
    // the `0` body.
    for (body, at) in [
        (
            "let c = case s { Empty: 0; Circle(a): \"none\"; Rect(a, b): 0; } in 0",
            arm(1),
        ),
        (
            "let c = case s { Empty: \"none\"; Circle(a): 0; Rect(a, b): \"none\"; } in 0",
            arm(1),
        ),
    ] {
        let refusal = refused_over("", "Integer", body);
        assert!(
            matches!(
                refusal.cause.as_ref(),
                CheckCause::IllTyped(IllTypedCause::TypeMismatch)
            ),
            "{body}"
        );
        assert_eq!(refusal.location, at, "{body}");
    }

    // An empty collection literal body has no expected type to fix it.
    let refusal = refused_over(
        "",
        "Integer",
        "let c = case s { Empty: sequence[]; Circle(a): sequence[]; Rect(a, b): sequence[]; } in 0",
    );
    assert!(matches!(
        refusal.cause.as_ref(),
        CheckCause::IllTyped(IllTypedCause::AmbiguousLiteral)
    ));
}
