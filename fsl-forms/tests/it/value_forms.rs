// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-091: the `Value` family's S2 production, run on real complete-V1
//! source through `fsl_cst::parse` and `build_unit`.

use filament_exact::CollectionKind;
use fsl_cst::{CstElement, LosslessCst, ParsedSource, Production};
use fsl_forms::IntegerLiteral;
use fsl_forms::{
    build_unit, Accumulation, BinaryOperator, BinderQuery, BuiltinType, DecimalSpellingKind,
    DeclarationForm, DeclarationKind, ExactNumberKind, ExprNode, ExprRef, Expression,
    FieldInitializer, FormsCause, FunctionDeclaration, ParsedUnit, TermOperator, TypeFormHead,
};
use fsl_foundation::{Code, SourceIdentity, Span, SyntaxLimit};
use ix_trace_rs::trace;

const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n";

fn parse(declarations: &str) -> (String, ParsedSource) {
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
    (text, parsed)
}

fn admissible(declarations: &str) -> (String, ParsedSource) {
    let (text, parsed) = parse(declarations);
    assert!(
        parsed.is_admissible(),
        "{declarations}: {:?}",
        parsed.diagnostics()
    );
    (text, parsed)
}

fn build(declarations: &str) -> (String, ParsedUnit) {
    let (text, parsed) = admissible(declarations);
    let unit = build_unit(&parsed).unwrap_or_else(|failure| panic!("{declarations}: {failure:?}"));
    (text, unit)
}

fn function(form: &DeclarationForm) -> &FunctionDeclaration {
    match form {
        DeclarationForm::Function(function) => function,
        DeclarationForm::Alias(_)
        | DeclarationForm::Record(_)
        | DeclarationForm::Object(_)
        | DeclarationForm::Tuple(_)
        | DeclarationForm::Enum(_)
        | DeclarationForm::Union(_)
        | DeclarationForm::Dimension(_)
        | DeclarationForm::DimensionEquivalence(_)
        | DeclarationForm::Unit(_)
        | DeclarationForm::Abstraction(_)
        | DeclarationForm::Guarantee(_)
        | DeclarationForm::Induction(_)
        | DeclarationForm::Composition(_)
        | DeclarationForm::StateClause(_)
        | DeclarationForm::OperationBody(_)
        | DeclarationForm::PopulationBound(_)
        | DeclarationForm::Protocol(_)
        | DeclarationForm::Temporal(_)
        | DeclarationForm::Terminal(_)
        | DeclarationForm::Refinement(_)
        | DeclarationForm::TimeSource(_)
        | DeclarationForm::TimeInvariant(_)
        | DeclarationForm::Urgent(_)
        | DeclarationForm::Taskset(_)
        | DeclarationForm::Schedulable(_)
        | DeclarationForm::Response(_)
        | DeclarationForm::Release(_)
        | DeclarationForm::ModeSwitch(_)
        | DeclarationForm::HyperBehaviours(_)
        | DeclarationForm::HyperFinite(_)
        | DeclarationForm::ModelRelation(_)
        | DeclarationForm::Random(_)
        | DeclarationForm::Reward(_)
        | DeclarationForm::Delay(_)
        | DeclarationForm::Workload(_)
        | DeclarationForm::Probabilistic(_)
        | DeclarationForm::StateGraphClaim(_)
        | DeclarationForm::Hybrid(_)
        | DeclarationForm::Synthesis(_)
        | DeclarationForm::VerificationPlan(_)
        | DeclarationForm::Extension(_) => panic!("a function form, not {form:?}"),
    }
}

/// FR-980-AC-1: S2 preserves a `let` annotation as a syntactic type form and
/// leaves the unannotated form unchanged.
#[trace("TC-2770", "FR-980-AC-1")]
#[test]
fn let_annotations_build_as_type_forms() {
    let (_, annotated) = body("let x: Int[0,3] = y + 1 in x");
    let ExprNode::Let {
        annotation: Some(annotation),
        ..
    } = annotated.body.root_node()
    else {
        panic!("an annotated let must keep its declared type");
    };
    assert_eq!(annotation.head, TypeFormHead::Builtin(BuiltinType::Int));
    assert_eq!(annotation.bounds, ["0", "3"]);

    let (_, unannotated) = body("let x = y + 1 in x");
    let ExprNode::Let {
        annotation: None, ..
    } = unannotated.body.root_node()
    else {
        panic!("an unannotated let must have no declared type");
    };
}

/// The body of `function f using v(): Boolean pure { <body> }`.
fn body(body: &str) -> (String, FunctionDeclaration) {
    let (text, unit) = build(&format!("function f using v(): Boolean pure {{ {body} }}"));
    (text, function(unit.forms()[0].form()).clone())
}

/// Provenance: QSL-2006.
#[trace("TC-113", "FR-035-AC-7")]
#[test]
fn collection_constructor_names_are_ordinary_names_in_the_forms_tree() {
    for name in ["set", "bag", "orderedSet"] {
        for declaration in [
            format!("function f using v({name}: Integer): Boolean pure {{ true }}"),
            format!("function f using v(x: Integer): Boolean pure {{ let {name} = x in true }}"),
        ] {
            // QSL-2683: the lowercase constructor spellings are in neither reserved
            // inventory, so they parse as ordinary names and S2 maps them.
            let (text, parsed) = parse(&declaration);
            assert!(parsed.is_admissible(), "{text}: {:?}", parsed.diagnostics());
            let unit = build_unit(&parsed).expect("an admitted name builds a forms tree");
            assert!(!unit.forms().is_empty(), "{text}");
        }
    }

    // The name is usable as a value too: the corpus case `fn-param-named-set-2006`.
    let (_, unit) = build("function f using v(set: Int[0, 9]): Int[0, 9] pure { set }");
    assert!(!unit.forms().is_empty());

    for declaration in [
        "function f using v(n: Integer, setting: Integer): Boolean pure { let ok = n in set[ok, setting] }",
        "record R { values: Set<Integer>; }",
    ] {
        let (_, unit) = build(declaration);
        assert!(!unit.forms().is_empty(), "{declaration}");
    }
}

/// The first `len` bytes of a span.
trait Prefix {
    fn prefix(self, len: usize) -> Span;
}

impl Prefix for Span {
    fn prefix(self, len: usize) -> Span {
        Span {
            start: self.start,
            end: self.start + len,
        }
    }
}

fn span_of(text: &str, needle: &str) -> Span {
    let start = text.rfind(needle).expect("the needle is in the unit");
    Span {
        start,
        end: start + needle.len(),
    }
}

/// A compact rendering of an expression tree, operands in order.
fn show(expression: ExprRef<'_>) -> String {
    let children: Vec<String> = expression.children().into_iter().map(show).collect();
    let head = match expression.node() {
        ExprNode::Boolean(value) => format!("{value}"),
        ExprNode::Absent => "absent".into(),
        ExprNode::Null => "null".into(),
        ExprNode::Integer(value) => format!("{value}"),
        ExprNode::Float32(bits) => format!("float32({bits:08x})"),
        ExprNode::Float64(bits) => format!("float64({bits:016x})"),
        ExprNode::Rational(n, d) => format!("rational({n},{d})"),
        ExprNode::DecimalValue {
            coefficient, scale, ..
        } => format!("decimal({coefficient},{scale})"),
        ExprNode::Quantity(quantity) => {
            format!(
                "quantity({} {})",
                quantity.magnitude.first, quantity.unit.name
            )
        }
        ExprNode::String(literal) => format!("string({:?})", literal.text()),
        ExprNode::ReferenceLiteral { type_name, key, .. } => {
            format!("ReferenceLiteral[{}, {:?}]", type_name.name, key.text())
        }
        ExprNode::Name(spelling) => spelling.name.clone(),
        ExprNode::Let { name, .. } => format!("Let[{name}]"),
        ExprNode::If { .. } => "If".into(),
        ExprNode::Case(_) => "Case".into(),
        ExprNode::Binary { operator, .. } => format!("{operator:?}"),
        ExprNode::Negate(_) => "Negate".into(),
        ExprNode::Power { exponent, .. } => format!("Power[{exponent}]"),
        ExprNode::Not(_) => "Not".into(),
        ExprNode::Field { field, .. } => format!("Field[{field}]"),
        ExprNode::Index { .. } => "Index".into(),
        ExprNode::Present(_) => "Present".into(),
        ExprNode::Value(_) => "Value".into(),
        ExprNode::Deref(_) => "Deref".into(),
        ExprNode::Call { name, .. } => format!("Call[{}]", name.name),
        ExprNode::Record { name, fields } => {
            let fields: Vec<String> = fields
                .iter()
                .map(|(field, initializer)| match initializer {
                    FieldInitializer::Value(_) => field.clone(),
                    FieldInitializer::Null => format!("{field}=null"),
                })
                .collect();
            format!("Record[{};{}]", name.name, fields.join(","))
        }
        ExprNode::Collection { kind, .. } => format!("Collection[{kind:?}]"),
        ExprNode::Map { .. } => "Map".into(),
        ExprNode::Convert { target, .. } => format!("Convert[{:?}]", target.head),
        ExprNode::Query { query, binder, .. } => format!("Query[{query:?},{binder}]"),
        ExprNode::Flatten(_) => "Flatten".into(),
        ExprNode::DropFirst(_) => "DropFirst".into(),
        ExprNode::RemoveOne { .. } => "RemoveOne".into(),
        ExprNode::Accumulate {
            form,
            accumulator_type,
            accumulator,
            binder,
            ..
        } => format!("Accumulate[{form:?},{accumulator_type},{accumulator},{binder}]"),
        ExprNode::Count {
            result_type,
            binder,
            ..
        } => format!("Count[{result_type},{binder}]"),
        ExprNode::Sum {
            result_type,
            binder,
            ..
        } => format!("Sum[{},{binder}]", result_type.as_deref().unwrap_or("")),
        ExprNode::Population {
            form,
            binder,
            population,
            ..
        } => format!("Population[{form:?},{binder},{population}]"),
        ExprNode::Seq { binder, .. } => format!("Seq[{binder}]"),
        ExprNode::Size { .. } => "Size".into(),
        ExprNode::Contains { .. } => "Contains".into(),
        ExprNode::AllInstances { target, .. } => match &target.head {
            TypeFormHead::Name(name) => format!("AllInstances[Name({:?})]", name.name),
            head => format!("AllInstances[{head:?}]"),
        },
        ExprNode::Lookup { .. } => "Lookup".into(),
        ExprNode::Dispatch { .. } => "Dispatch".into(),
        ExprNode::Pre(_) => "Pre".into(),
        ExprNode::SelfRef => "SelfRef".into(),
        ExprNode::Result => "Result".into(),
        ExprNode::Reaches { edge, .. } => format!("Reaches[{edge}]"),
        ExprNode::ProtocolReference { target } => format!("ProtocolReference[{target}]"),
        ExprNode::Indexed { trace, .. } => format!("Indexed[{trace}]"),
        ExprNode::StepLabel { trace, label } => format!("StepLabel[{trace},{label:?}]"),
        ExprNode::Stutter => "Stutter".into(),
        ExprNode::Ref(_) => "Ref".into(),
        ExprNode::Select { .. } => "Select".into(),
    };
    if children.is_empty() {
        head
    } else {
        format!("{head}({})", children.join(", "))
    }
}

#[trace("TC-1821", "FR-680-AC-2")]
#[test]
fn tuple_and_map_index_forms_preserve_operand_and_index() {
    for expression in ["p[0]", "m[k]"] {
        let (text, function) = body(expression);
        let root = function.body.root();
        let ExprNode::Index { operand, index } = root.node() else {
            panic!("{expression} did not build as an index: {:?}", root.node());
        };
        let ExprNode::Name(operand_name) = root.at(*operand).node() else {
            panic!("{expression} operand is not a name");
        };
        assert_eq!(
            operand_name.name,
            if expression == "p[0]" { "p" } else { "m" }
        );
        assert!(matches!(
            root.at(*index).node(),
            ExprNode::Integer(_) | ExprNode::Name(_)
        ));
        assert!(text.contains(expression));
    }
}

/// The spans of the unit's `Declaration` nodes and its `Profile` node.
fn declaration_spans(cst: &LosslessCst, production: Production) -> Vec<Span> {
    cst.root()
        .children()
        .iter()
        .filter_map(|child| match child {
            CstElement::Node(index) => cst.nodes().get(*index),
            CstElement::Token(_) => None,
        })
        .filter(|node| node.production() == production)
        .map(|node| node.span())
        .collect()
}

#[trace("FR-091-AC-1", "TC-392")]
#[test]
fn a_unit_builds_one_form_per_declaration_in_source_order() {
    let (_, parsed) = admissible(
        "type Digit = Int[0, 9];\n\
         function inc using v(x: Digit): Int[0, 10] pure { x + 1 }\n\
         record Point { x: Int[0, 9]; }\n\
         tuple Pair(Int[0, 9], Int[0, 9]);",
    );
    let unit = build_unit(&parsed).expect("the unit builds");
    let kinds: Vec<&str> = unit
        .forms()
        .iter()
        .map(|form| match form.form() {
            DeclarationForm::Alias(_) => "alias",
            DeclarationForm::Function(_) => "function",
            DeclarationForm::Record(_) => "record",
            DeclarationForm::Tuple(_) => "tuple",
            DeclarationForm::Enum(_) => "enum",
            DeclarationForm::Union(_) => "union",
            DeclarationForm::Dimension(_) => "dimension",
            DeclarationForm::DimensionEquivalence(_) => "dimension_equivalence",
            DeclarationForm::Unit(_) => "unit",
            DeclarationForm::Abstraction(_) => "abstraction",
            DeclarationForm::Guarantee(_) => "guarantee",
            DeclarationForm::Induction(_) => "induction",
            DeclarationForm::Composition(_) => "composition",
            DeclarationForm::StateClause(_) => "state_clause",
            DeclarationForm::OperationBody(_) => "operation_body",
            DeclarationForm::PopulationBound(_) => "population_bound",
            DeclarationForm::Protocol(_) => "protocol",
            DeclarationForm::Temporal(_) => "temporal",
            DeclarationForm::Terminal(_) => "terminal",
            DeclarationForm::Refinement(_) => "refinement",
            DeclarationForm::TimeSource(_) => "time",
            DeclarationForm::TimeInvariant(_) => "time invariant",
            DeclarationForm::Urgent(_) => "urgent",
            DeclarationForm::Taskset(_) => "taskset",
            DeclarationForm::Schedulable(_) => "schedulable",
            DeclarationForm::Response(_) => "response",
            DeclarationForm::Release(_) => "release",
            DeclarationForm::ModeSwitch(_) => "mode",
            DeclarationForm::HyperBehaviours(_) => "hyper_behaviours",
            DeclarationForm::HyperFinite(_) => "hyper_finite",
            DeclarationForm::ModelRelation(_) => "model_relation",
            DeclarationForm::Random(_) => "random",
            DeclarationForm::Reward(_) => "reward",
            DeclarationForm::Delay(_) => "delay",
            DeclarationForm::Workload(_) => "workload",
            DeclarationForm::Probabilistic(_) => "probabilistic",
            DeclarationForm::StateGraphClaim(_) => "state-graph",
            DeclarationForm::Hybrid(_) => "hybrid",
            DeclarationForm::Synthesis(_) => "synthesis",
            DeclarationForm::VerificationPlan(_) => "verification_plan",
            DeclarationForm::Object(_) => "object",
            DeclarationForm::Extension(_) => "extension",
        })
        .collect();
    assert_eq!(kinds, ["alias", "function", "record", "tuple"]);
    let spans: Vec<Span> = unit.forms().iter().map(|form| form.span()).collect();
    assert_eq!(
        spans,
        declaration_spans(parsed.cst(), Production::Declaration)
    );
    assert_eq!(unit.edition(), Some("1-draft"));
    for form in unit.forms() {
        assert_eq!(form.edition(), Some("1-draft"));
    }
    let selections = unit.selections();
    assert_eq!(selections.profiles.len(), 1);
    assert!(selections.imports.is_empty());
    assert!(selections.models.is_empty());
    let profile = &selections.profiles[0];
    assert_eq!(profile.selection.alias, "v");
    assert_eq!(profile.selection.identity, "filament.value.complete/v1");
    assert_eq!(
        vec![profile.span],
        declaration_spans(parsed.cst(), Production::Profile)
    );
}

#[trace("FR-091-AC-2", "TC-393")]
#[test]
fn a_function_form_carries_its_signature_as_syntax() {
    let (text, unit) = build(
        "function inc using v(x: Int[0, 9], y: Digit): Int[0, 10] pure decreases(x) { x + 1 }",
    );
    let inc = function(unit.forms()[0].form());
    assert_eq!(inc.name, "inc");
    let using = inc.using().expect("the using alias is carried");
    assert_eq!(using.alias, "v");
    assert_eq!(&text[using.span.start..using.span.end], "v");
    assert_eq!(using.span, span_of(&text, "v(x").start_and(1));
    let [(x, x_type), (y, y_type)] = inc.parameters.as_slice() else {
        panic!("two parameters");
    };
    assert_eq!((x.as_str(), y.as_str()), ("x", "y"));
    assert!(matches!(
        x_type.head,
        TypeFormHead::Builtin(BuiltinType::Int)
    ));
    assert_eq!(x_type.bounds, ["0", "9"]);
    assert!(matches!(&y_type.head, TypeFormHead::Name(name) if name.name == "Digit"));
    assert!(matches!(
        inc.result.head,
        TypeFormHead::Builtin(BuiltinType::Int)
    ));
    assert_eq!(inc.result.bounds, ["0", "10"]);
    assert!(
        matches!(inc.measure.as_ref().map(Expression::root_node), Some(ExprNode::Name(name)) if name.name == "x")
    );
    assert_eq!(show(inc.body.root()), "Add(x, 1)");
}

/// A span's first `length` bytes.
trait StartAnd {
    fn start_and(self, length: usize) -> Span;
}

impl StartAnd for Span {
    fn start_and(self, length: usize) -> Span {
        Span {
            start: self.start,
            end: self.start + length,
        }
    }
}

#[trace("TC-1820", "FR-680-AC-1")]
#[test]
fn a_bare_index_builds_a_form() {
    let (_text, function) = body("s[0]");
    assert_eq!(show(function.body.root()), "Index(s, 0)");
}

#[trace("FR-091-AC-3", "TC-394")]
#[trace("TC-456", "FR-102-AC-3")]
#[trace("FSpec-FR-144-AC-35")]
#[test]
fn each_expression_construct_maps_to_its_variant() {
    let cases = [
        ("true", "true"),
        ("false", "false"),
        ("none", "absent"),
        ("42", "42"),
        ("rational(1, -2)", "rational(1,-2)"),
        ("a", "a"),
        ("M::a", "M::a"),
        ("E::m", "E::m"),
        ("let x = a in b", "Let[x](a, b)"),
        ("if a then b else c", "If(a, b, c)"),
        ("a implies b", "Implies(a, b)"),
        ("a or b", "Or(a, b)"),
        ("a and b", "And(a, b)"),
        ("a = b", "Equal(a, b)"),
        ("a != b", "NotEqual(a, b)"),
        ("a < b", "Less(a, b)"),
        ("a <= b", "LessOrEqual(a, b)"),
        ("a > b", "Greater(a, b)"),
        ("a >= b", "GreaterOrEqual(a, b)"),
        ("a + b", "Add(a, b)"),
        ("a - b", "Subtract(a, b)"),
        ("a * b", "Multiply(a, b)"),
        ("a / b", "Divide(a, b)"),
        ("a div b", "IntegerDiv(a, b)"),
        ("a rem b", "IntegerRem(a, b)"),
        ("a mod b", "IntegerMod(a, b)"),
        ("not a", "Not(a)"),
        ("-a", "Negate(a)"),
        ("a.f", "Field[f](a)"),
        ("a.f.g", "Field[g](Field[f](a))"),
        ("present(a)", "Present(a)"),
        ("value(a)", "Value(a)"),
        ("f(a, b)", "Call[f](a, b)"),
        ("f()", "Call[f]"),
        ("M::Q(a, b)", "Call[M::Q](a, b)"),
        ("R { f: a, g: null }", "Record[R;f,g=null](a)"),
        ("sequence[a, b]", "Collection[Sequence](a, b)"),
        ("set[a]", "Collection[Set](a)"),
        ("bag[a]", "Collection[Bag](a)"),
        ("orderedSet[a]", "Collection[OrderedSet](a)"),
        ("map[a -> b, c -> d]", "Map(a, b, c, d)"),
        ("map(x in c: x)", "Query[Map,x](c, x)"),
        ("collect(x in c: x)", "Query[Map,x](c, x)"),
        ("filter(x in c: a)", "Query[Filter,x](c, a)"),
        ("flatMap(x in c: a)", "Query[FlatMap,x](c, a)"),
        ("forall(x in c: a)", "Query[Forall,x](c, a)"),
        ("exists(x in c: a)", "Query[Exists,x](c, a)"),
        ("flatten(c)", "Flatten(c)"),
        ("dropFirst(c)", "DropFirst(c)"),
        ("removeOne(c, a)", "RemoveOne(c, a)"),
        (
            "fold<A>(acc, x in c: a, identity: b)",
            "Accumulate[Fold,A,acc,x](c, a, b)",
        ),
        (
            "reduce<A>(acc, x in c: a)",
            "Accumulate[Reduce,A,acc,x](c, a)",
        ),
        ("count<N>(x in c: a)", "Count[N,x](c, a)"),
        ("sum<N>(x in c: a)", "Sum[N,x](c, a)"),
        ("size(c)", "Size(c)"),
        ("contains(c, a)", "Contains(c, a)"),
        ("convert<Int[0, 9]>(a)", "Convert[Builtin(Int)](a)"),
        ("deref(a)", "Deref(a)"),
        ("pre(a)", "Pre(a)"),
        ("allInstances<M::T>(p)", "AllInstances[Name(\"M::T\")](p)"),
        ("(a)", "a"),
        // FR-102 (TC-456): `self`, `result` and a single-segment
        // `reaches` edge build as expressions instead of refusing.
        ("self", "SelfRef"),
        ("result", "Result"),
        ("reaches(a, b, e)", "Reaches[e](a, b)"),
        ("not reaches(a, a, e)", "Not(Reaches[e](a, a))"),
    ];
    for (source, expected) in cases {
        let (_, declaration) = body(source);
        assert_eq!(show(declaration.body.root()), expected, "{source}");
    }
    let (_, declaration) = body("R { f: a, g: null }");
    let ExprNode::Record { fields, .. } = declaration.body.root_node() else {
        panic!("a record value");
    };
    assert!(matches!(fields[1], (ref g, FieldInitializer::Null) if g == "g"));
    let (_, declaration) = body("rational(1, -2)");
    assert!(matches!(
        declaration.body.root_node(),
        ExprNode::Rational(n, d) if *n == IntegerLiteral::from(1_i64) && *d == IntegerLiteral::from(-2_i64)
    ));
    let (_, declaration) = body("sequence[a]");
    assert!(matches!(
        declaration.body.root_node(),
        ExprNode::Collection {
            kind: CollectionKind::Sequence,
            ..
        }
    ));
    let (_, declaration) = body("fold<A>(acc, x in c: a)");
    assert!(matches!(
        declaration.body.root_node(),
        ExprNode::Accumulate {
            form: Accumulation::Fold,
            identity: None,
            ..
        }
    ));
    let (_, declaration) = body("map(x in c: x)");
    assert!(matches!(
        declaration.body.root_node(),
        ExprNode::Query {
            query: BinderQuery::Map,
            ..
        }
    ));
    let (_, declaration) = body("a + b");
    assert!(matches!(
        declaration.body.root_node(),
        ExprNode::Binary {
            operator: BinaryOperator::Add,
            ..
        }
    ));
}

#[trace("FR-091-AC-3", "TC-394")]
#[test]
fn grouping_and_associativity_come_from_the_cst() {
    let cases = [
        ("a or b and c", "Or(a, And(b, c))"),
        ("a - b - c", "Subtract(Subtract(a, b), c)"),
        ("a implies b implies c", "Implies(a, Implies(b, c))"),
        ("(a + b) * c", "Multiply(Add(a, b), c)"),
        ("a + b * c - d", "Subtract(Add(a, Multiply(b, c)), d)"),
        ("1 + a div b * 2", "Add(1, Multiply(IntegerDiv(a, b), 2))"),
        (
            "if true then 1 else a mod b",
            "If(true, 1, IntegerMod(a, b))",
        ),
        ("a + b + c + d", "Add(Add(Add(a, b), c), d)"),
        ("not not a", "Not(Not(a))"),
    ];
    for (source, expected) in cases {
        let (_, declaration) = body(source);
        assert_eq!(show(declaration.body.root()), expected, "{source}");
    }
}

#[trace("FR-091-AC-39", "TC-394", "FSpec-TC-192", "FSpec-FR-147-AC-11")]
#[test]
fn integer_operator_forms_retain_operand_spans_in_dead_branches() {
    for (source, operator) in [
        ("a div b", BinaryOperator::IntegerDiv),
        ("a rem b", BinaryOperator::IntegerRem),
        ("a mod b", BinaryOperator::IntegerMod),
    ] {
        let (text, declaration) = body(&format!("if true then 1 else {source}"));
        let spans = &declaration.spans().unwrap().body;
        assert_eq!(spans.at(&[2]), Some(span_of(&text, source)));
        assert_eq!(spans.at(&[2, 0]), Some(span_of(&text, "a")));
        assert_eq!(spans.at(&[2, 1]), Some(span_of(&text, "b")));
        let ExprNode::If { otherwise, .. } = declaration.body.root_node() else {
            panic!("the outer conditional");
        };
        assert!(matches!(
            declaration.body.at(*otherwise).node(),
            ExprNode::Binary { operator: actual, .. } if *actual == operator
        ));
    }
}

#[trace("FR-091-AC-4", "FR-091-AC-5", "FR-091-AC-6", "TC-395")]
#[test]
fn s2_refuses_inadmissible_input_and_undispatched_declarations() {
    let (_, recovering) = parse("function f using v(): Boolean pure { true ");
    assert!(!recovering.cst().recoveries().is_empty());
    match build_unit(&recovering) {
        Err(refusal) => {
            assert_eq!(refusal.cause, FormsCause::RecoveringCst);
            assert_eq!(refusal.cause.catalog_code(), Code::InvalidSyntax);
        }
        other => panic!("RecoveringCst, not {other:?}"),
    }

    let (_, mut diagnosed) = admissible("function f using v(): Boolean pure { true }");
    let (_, recovering_diagnostic) = parse("function f using v(): Boolean pure { true ");
    let mut prepended = recovering_diagnostic.diagnostics()[0].clone();
    prepended.code = Code::UnknownProfile;
    diagnosed.prepend_diagnostic(prepended);
    assert!(diagnosed.cst().recoveries().is_empty());
    match build_unit(&diagnosed) {
        Err(refusal) => {
            assert_eq!(
                refusal.cause,
                FormsCause::DiagnosedSource(Code::UnknownProfile)
            );
            assert_eq!(refusal.cause.catalog_code(), Code::UnknownProfile);
        }
        other => panic!("the diagnosed-source cause, not {other:?}"),
    }

    // Every declaration spelling admitted by the current grammar has a
    // dispatch entry. The no-entry branch is exercised with a fixture CST in
    // `dispatch`'s unit tests; synthesis and verify now build (FR-753/FR-754).
}

#[trace("FR-091-AC-7", "TC-396")]
#[trace("TC-2214", "FR-091-AC-7")]
#[trace("FR-680-AC-1", "FR-981-AC-1")]
#[trace("TC-2156", "TC-2157", "FR-763-AC-2", "FR-763-AC-3")]
#[test]
fn formerly_unrepresented_value_constructs_build_with_their_spans() {
    for source in ["xs[0]", "size<Int[0, 1]>(c)"] {
        let (text, function) = body(source);
        let root = function.body.root();
        assert_eq!(
            function.spans().expect("source spans").body.at(&[]),
            Some(span_of(&text, source))
        );
        match root.node() {
            ExprNode::Index { operand, index } => {
                assert_eq!(show(root.at(*operand)), "xs");
                assert_eq!(show(root.at(*index)), "0");
            }
            ExprNode::Size {
                operand,
                type_argument: Some(result),
            } => {
                assert_eq!(show(root.at(*operand)), "c");
                assert_eq!(result.head, TypeFormHead::Builtin(BuiltinType::Int));
                assert_eq!(result.bounds, ["0", "1"]);
            }
            other => panic!("{source}: expected an index or typed size, got {other:?}"),
        }
    }
}

#[trace("TC-396", "TC-2214", "FR-091-AC-7", "FR-102-AC-3")]
#[test]
fn a_qualified_edge_in_a_function_builds_with_its_name_and_span() {
    let (text, unit) = build("function f using v(): Boolean pure { reaches(a, b, M::R) }");
    let form = function(unit.forms()[0].form());
    let ExprNode::Reaches {
        edge, edge_span, ..
    } = form.body.root_node()
    else {
        panic!("a reaches form");
    };
    assert_eq!(edge, "M::R");
    assert_eq!(*edge_span, span_of(&text, "M::R"));
    assert_eq!(show(form.body.root()), "Reaches[M::R](a, b)");
}

#[trace("TC-2214", "FSpec-FR-143-AC-20", "FSpec-FR-986-AC-1")]
#[trace("TC-2156", "FR-763-AC-2")]
#[test]
fn null_expression_builds_as_its_own_form() {
    let (_, unit) = build("function f using v(): Boolean pure { null }");
    assert!(matches!(
        function(unit.forms()[0].form()).body.root_node(),
        ExprNode::Null
    ));
}

#[trace("TC-2157", "FR-763-AC-3", "FR-981-AC-1")]
#[test]
fn size_with_a_type_argument_builds_with_its_type_and_span() {
    let source = "size<Int[0, 1]>(c)";
    let (text, function) = body(source);
    let root = function.body.root();
    let ExprNode::Size {
        operand,
        type_argument: Some(result),
    } = root.node()
    else {
        panic!("typed size form");
    };
    assert_eq!(show(root.at(*operand)), "c");
    assert_eq!(result.head, TypeFormHead::Builtin(BuiltinType::Int));
    assert_eq!(result.bounds, ["0", "1"]);
    assert_eq!(
        function.spans().expect("source spans").body.at(&[]),
        Some(span_of(&text, source))
    );
}

#[trace("TC-2157", "FR-763-AC-3", "FR-091-AC-10")]
#[test]
fn size_and_index_forms_retain_their_nested_spans() {
    let (text, function) = body("size(xs) + xs[1]");
    let root = function.body.root();
    let ExprNode::Binary {
        operator: BinaryOperator::Add,
        left,
        right,
    } = root.node()
    else {
        panic!("sum form");
    };
    assert!(matches!(
        root.at(*left).node(),
        ExprNode::Size {
            type_argument: None,
            ..
        }
    ));
    assert!(matches!(root.at(*right).node(), ExprNode::Index { .. }));
    let spans = &function.spans().expect("source spans").body;
    assert_eq!(spans.at(&[0]), Some(span_of(&text, "size(xs)")));
    assert_eq!(spans.at(&[1]), Some(span_of(&text, "xs[1]")));
}

/// FR-397-AC-20: bit-pattern literals retain their exact width and bits.
#[trace("FR-397-AC-20", "TC-1091")]
#[test]
fn ieee_bit_literals_build_with_exact_bits() {
    let (_, function) = body("float32(bits: 0x80000000) + float32(bits: 0x00000000)");
    let children = function.body.root().children();
    assert!(matches!(function.body.root_node(), ExprNode::Binary { .. }));
    assert!(matches!(children[0].node(), ExprNode::Float32(0x8000_0000)));
    assert!(matches!(children[1].node(), ExprNode::Float32(0)));

    let (_, function) = body("float64(bits: 0x7ff8000000000001)");
    assert!(matches!(
        function.body.root_node(),
        ExprNode::Float64(0x7ff8_0000_0000_0001)
    ));
}

#[trace("FR-091-AC-8", "TC-396")]
#[test]
fn nested_constructs_of_other_families_are_built_where_written() {
    for (source, expected) in [
        ("deref(x)", "Deref(x)"),
        ("allInstances<M::T>(x)", "AllInstances[Name(\"M::T\")](x)"),
        ("pre(x)", "Pre(x)"),
    ] {
        let (_, unit) = build(&format!(
            "function f using v(x: Int[0, 9]): Boolean pure {{ {source} }}"
        ));
        assert_eq!(show(function(unit.forms()[0].form()).body.root()), expected);
    }
    let (_, unit) =
        build("function g using v(x: Int[0, 9]): Boolean pure decreases(pre(x)) { true }");
    let measure = function(unit.forms()[0].form())
        .measure
        .as_ref()
        .expect("the measure is carried");
    assert_eq!(show(measure.root()), "Pre(x)");
}

fn nots(count: usize) -> String {
    format!("{}a", "not ".repeat(count))
}

/// The depth of an expression tree: one forward loop over its arena, each
/// node one deeper than its deepest child.
fn depth(tree: &Expression) -> usize {
    let mut depths: Vec<usize> = Vec::with_capacity(tree.len());
    for node in tree.iter() {
        let deepest = node
            .node()
            .children()
            .into_iter()
            .map(|child| depths[child.index()])
            .max()
            .unwrap_or(0);
        depths.push(deepest + 1);
    }
    depths.last().copied().unwrap_or(0)
}

#[trace("FR-091-AC-9", "TC-397")]
#[test]
fn deep_not_chains_build_with_no_s2_limit() {
    for count in [8, 20, 129] {
        let (_, unit) = build(&format!(
            "function f using v(a: Boolean): Boolean pure {{ {} }}",
            nots(count)
        ));
        let body = &function(unit.forms()[0].form()).body;
        assert_eq!(depth(body), count + 1, "{count}");
    }
}

/// FR-096-AC-3: S1 over a body of eight `not`s with its node ceiling one
/// below the unit's node count refuses naming the node ceiling at the
/// region its diagnostic names; S2 over the same body, parsed at the
/// default S1 limits, builds its form.
///
/// Partial for FR-096-AC-3: the count reached, the setting `s1.nodes` and
/// the region under `RawSourceRef` are slice B5's, with FR-255.
#[trace("FR-096-AC-3", "TC-427")]
#[test]
fn s1_bounds_the_body_and_s2_builds_it() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let declaration = format!(
        "function f using v(a: Boolean): Boolean pure {{ {} }}",
        nots(8)
    );
    let (_, parsed) = admissible(&declaration);
    let nodes = parsed.cst().nodes().len();
    let text = format!("{HEADER}{declaration}\n");
    let refusal = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default().with_nodes(nodes - 1),
    )
    .expect_err("one node below the unit's count refuses");
    assert_eq!(
        refusal.limit(),
        Some(SyntaxLimit::Nodes { bound: nodes - 1 })
    );
    assert!(refusal.byte_span().is_some(), "{refusal:?}");
    let unit = build_unit(&parsed).expect("S2 builds the body");
    assert_eq!(depth(&function(unit.forms()[0].form()).body), 9);
}

#[trace("FR-091-AC-10", "TC-403")]
#[test]
fn every_expression_node_carries_its_span() {
    let (text, declaration) = body("if a then b else c + d");
    let spans = declaration.spans().expect("the form carries its spans");
    let at = |path: &[usize]| {
        let span = spans.body.at(path).expect("the path names a node");
        &text[span.start..span.end]
    };
    assert_eq!(at(&[]), "if a then b else c + d");
    assert_eq!(at(&[2]), "c + d");
    assert_eq!(at(&[2, 0]), "c");
    assert_eq!(at(&[2, 1]), "d");
    let (text, declaration) = body("(a + b) * c");
    let spans = declaration.spans().expect("the form carries its spans");
    let at = |path: &[usize]| {
        let span = spans.body.at(path).expect("the path names a node");
        &text[span.start..span.end]
    };
    assert_eq!(at(&[]), "(a + b) * c");
    assert_eq!(at(&[0]), "a + b");
    assert_eq!(at(&[1]), "c");
    let declaration_span = spans.declaration;
    assert!(text[declaration_span.start..declaration_span.end].starts_with("function f"));
}

/// TC-403 step 3: every `Expression` node's span lies inside its parent's.
#[trace("FR-091-AC-10", "TC-403")]
#[test]
fn every_expression_span_lies_inside_its_parents() {
    fn walk(
        spans: &fsl_forms::ExpressionSpans,
        path: &mut Vec<usize>,
        parent: (usize, usize),
        seen: &mut usize,
    ) {
        let mut index = 0;
        while let Some(span) = spans.at(&{
            let mut child = path.clone();
            child.push(index);
            child
        }) {
            assert!(
                span.start >= parent.0 && span.end <= parent.1,
                "child {path:?}/{index} {span:?} escapes its parent {parent:?}"
            );
            *seen += 1;
            path.push(index);
            walk(spans, path, (span.start, span.end), seen);
            path.pop();
            index += 1;
        }
    }
    let mut seen = 0;
    for source in ["if a then b else c + d", "(a + b) * c"] {
        let (_, declaration) = body(source);
        let spans = declaration.spans().expect("the form carries its spans");
        let root = spans.body.at(&[]).expect("the body has a span");
        walk(
            &spans.body,
            &mut Vec::new(),
            (root.start, root.end),
            &mut seen,
        );
    }
    assert_eq!(seen, 9, "every non-root node of both bodies carries a span");
}

#[trace("FR-091-AC-1")]
#[test]
fn record_and_tuple_forms_carry_their_names_and_members() {
    let (text, unit) = build(
        "record Point { x: Int[0, 9]; y: Option<Point>?; }\n\
         tuple Pair(Int[0, 9], Reference<M::T>);",
    );
    let DeclarationForm::Record(record) = unit.forms()[0].form() else {
        panic!("a record");
    };
    assert_eq!(record.name.name, "Point");
    assert_eq!(&text[record.name.span.start..record.name.span.end], "Point");
    assert_eq!(record.fields.len(), 2);
    assert!(!record.fields[0].optional);
    assert!(record.fields[1].optional);
    assert!(matches!(
        record.fields[1].type_form.head,
        TypeFormHead::Builtin(BuiltinType::Option)
    ));
    assert!(matches!(
        &record.fields[1].type_form.arguments[0].head,
        TypeFormHead::Name(name) if name.name == "Point"
    ));
    let DeclarationForm::Tuple(tuple) = unit.forms()[1].form() else {
        panic!("a tuple");
    };
    assert_eq!(tuple.name.name, "Pair");
    assert_eq!(tuple.elements.len(), 2);
    assert!(matches!(
        &tuple.elements[1].arguments[0].head,
        TypeFormHead::Name(name) if name.name == "M::T"
    ));
}

/// FR-091-AC-44: S1 parses `d: Quantity<ms>` and S2 builds a `Quantity`
/// type form over the qualified name `ms`.
#[trace("FR-091-AC-44", "TC-483")]
#[test]
fn a_quantity_type_form_names_its_unit() {
    let (text, unit) = build("function f using v(d: Quantity<ms>): Boolean pure { true }");
    let DeclarationForm::Function(function) = unit.forms()[0].form() else {
        panic!("a function");
    };
    let form = &function.parameters[0].1;
    assert!(matches!(
        form.head,
        TypeFormHead::Builtin(BuiltinType::Quantity)
    ));
    let [unit_name] = form.arguments.as_slice() else {
        panic!("one argument")
    };
    assert!(matches!(&unit_name.head, TypeFormHead::Name(name) if name.name == "ms"));
    assert_eq!(&text[unit_name.span.start..unit_name.span.end], "ms");
}

/// FR-497-AC-1/3 (TC-1287): S2 retains the unit and bounded carrier as
/// separate type-form arguments, including an optional Int rounding mode.
#[trace("FR-497-AC-1", "FR-497-AC-3", "TC-1287")]
#[test]
fn carried_quantity_type_forms_preserve_bounded_carriers() {
    let (text, unit) = build(
        "function f using v(a: Quantity<m, Int[-2, 2]>, b: Quantity<m, Int[-2, 2; nearest-even]>, c: Quantity<m, Decimal[0, 1; 0, 4; nearest-even]>): Boolean pure { true }",
    );
    let DeclarationForm::Function(function) = unit.forms()[0].form() else {
        panic!("a function");
    };
    let [(_, integer_exact), (_, integer_rounded), (_, decimal)] = function.parameters.as_slice()
    else {
        panic!("three parameters");
    };
    for form in [integer_exact, integer_rounded, decimal] {
        assert!(matches!(
            form.head,
            TypeFormHead::Builtin(BuiltinType::Quantity)
        ));
        assert_eq!(form.arguments.len(), 2);
        assert!(matches!(
            &form.arguments[0].head,
            TypeFormHead::Name(name) if name.name == "m"
        ));
    }
    assert!(matches!(
        integer_exact.arguments[1].head,
        TypeFormHead::Builtin(BuiltinType::Int)
    ));
    assert_eq!(integer_exact.arguments[1].bounds, ["-2", "2"]);
    assert_eq!(
        integer_rounded.arguments[1].bounds,
        ["-2", "2", "nearest-even"]
    );
    assert_eq!(
        decimal.arguments[1].bounds,
        ["0", "1", "0", "4", "nearest-even"]
    );
    assert_eq!(
        &text[decimal.arguments[1].span.start..decimal.arguments[1].span.end],
        "Decimal[0, 1; 0, 4; nearest-even]"
    );
}

#[trace("FR-091-AC-23", "TC-405")]
#[test]
fn a_bare_float_type_is_admitted_and_builds_with_no_rounding_mode() {
    let (_, unit) = build(
        "function h using v(x: Float64, y: Float32[exact], z: Float32): Boolean pure { true }",
    );
    let h = function(unit.forms()[0].form());
    let [(_, x), (_, y), (_, z)] = h.parameters.as_slice() else {
        panic!("three parameters");
    };
    assert!(matches!(
        x.head,
        TypeFormHead::Builtin(BuiltinType::Float64)
    ));
    assert!(x.bounds.is_empty());
    assert!(matches!(
        y.head,
        TypeFormHead::Builtin(BuiltinType::Float32)
    ));
    assert_eq!(y.bounds, ["exact"]);
    assert!(matches!(
        z.head,
        TypeFormHead::Builtin(BuiltinType::Float32)
    ));
    assert!(z.bounds.is_empty());
}

/// TC-395 step 4: each declaration builds one form and is not refused with
/// `NoDispatchEntry`.
#[trace("FR-091-AC-6", "TC-395")]
#[test]
fn enum_predicate_dimension_and_unit_declarations_build_forms() {
    for declaration in [
        "enum Color { RED }",
        "ordered enum Level { LOW }",
        "predicate P using v(x: Boolean): Boolean { x }",
        "dimension Length;",
        "dimension Length;\nunit m : Length = rational(1, 1);",
    ] {
        let (_, unit) = build(declaration);
        assert_eq!(
            unit.forms().len(),
            declaration.lines().count(),
            "{declaration}"
        );
    }
}

/// TC-395 step 5: only the `Value` family form builder names the
/// declaration productions it owns.
#[trace("FR-091-AC-6", "TC-395")]
#[test]
fn only_the_value_builder_names_the_enum_dimension_unit_and_predicate_productions() {
    use syn::visit::Visit;

    struct Names(Vec<String>);
    impl<'ast> Visit<'ast> for Names {
        fn visit_path(&mut self, path: &'ast syn::Path) {
            let segments: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
            if let [head, production] = segments.as_slice() {
                if head == "Production" {
                    self.0.push(production.clone());
                }
            }
            syn::visit::visit_path(self, path);
        }
    }

    let src = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let owned = [
        "EnumDeclaration",
        "EnumMember",
        "Predicate",
        "DimensionDeclaration",
        "UnitDeclaration",
    ];
    let mut owners = Vec::new();
    for entry in std::fs::read_dir(&src).expect("the crate's src directory") {
        let path = entry.expect("a directory entry").path();
        let source = std::fs::read_to_string(&path).expect("a source file");
        let file = syn::parse_file(&source).expect("the file parses");
        let mut names = Names(Vec::new());
        names.visit_file(&file);
        if names.0.iter().any(|name| owned.contains(&name.as_str())) {
            owners.push(path.file_name().expect("a file name").to_owned());
        }
    }
    assert_eq!(owners, [std::ffi::OsString::from("value.rs")]);
}

#[trace("FR-091-AC-25", "TC-480")]
#[test]
fn s2_builds_enum_forms_with_members_in_source_order_and_display_strings() {
    let (text, unit) = build("ordered enum Level { LOW, HIGH = \"High\", }");
    let [form] = unit.forms() else {
        panic!("one form")
    };
    let DeclarationForm::Enum(level) = form.form() else {
        panic!("an enum form");
    };
    assert_eq!(level.name.name, "Level");
    assert_eq!(level.name.span, span_of(&text, "Level"));
    assert!(level.ordered);
    let [low, high] = level.members.as_slice() else {
        panic!("two members")
    };
    assert_eq!(low.case.name, "LOW");
    assert_eq!(low.case.span, span_of(&text, "LOW"));
    assert_eq!(low.display, None);
    assert_eq!(high.case.name, "HIGH");
    assert_eq!(high.case.span, span_of(&text, "HIGH"));
    assert_eq!(
        high.display,
        Some(("\"High\"".to_owned(), span_of(&text, "\"High\"")))
    );

    let (_, unit) = build("enum Color { RED, BLUE }");
    let DeclarationForm::Enum(color) = unit.forms()[0].form() else {
        panic!("an enum form");
    };
    assert!(!color.ordered);
    let cases: Vec<&str> = color.members.iter().map(|m| m.case.name.as_str()).collect();
    assert_eq!(cases, ["RED", "BLUE"]);
}

#[trace("FR-091-AC-26", "TC-480")]
#[test]
fn s2_builds_a_predicate_as_a_function_declaration_of_kind_predicate() {
    let (text, unit) = build("predicate Positive using v(x: Int[0, 9]): Boolean { x > 0 }");
    let predicate = function(unit.forms()[0].form());
    assert_eq!(predicate.kind(), DeclarationKind::Predicate);
    assert_eq!(predicate.name, "Positive");
    let using = predicate.using().expect("a using alias");
    assert_eq!(using.alias, "v");
    let at = span_of(&text, "v(x").start;
    assert_eq!(
        using.span,
        Span {
            start: at,
            end: at + 1
        }
    );
    let [(parameter, form)] = predicate.parameters.as_slice() else {
        panic!("one parameter")
    };
    assert_eq!(parameter, "x");
    assert!(matches!(form.head, TypeFormHead::Builtin(BuiltinType::Int)));
    assert_eq!(form.bounds, ["0", "9"]);
    assert!(matches!(
        predicate.result.head,
        TypeFormHead::Builtin(BuiltinType::Boolean)
    ));
    assert_eq!(predicate.result.span, span_of(&text, "Boolean"));
    assert!(predicate.measure.is_none());
    assert_eq!(show(predicate.body.root()), "Greater(x, 0)");

    let (_, unit) = build(
        "predicate Even using v(x: Int[0, 9]): Boolean decreases(x) { if x > 0 then Even(x - 1) else true }",
    );
    let even = function(unit.forms()[0].form());
    assert_eq!(even.kind(), DeclarationKind::Predicate);
    let measure = even.measure.as_ref().expect("the measure is carried");
    assert_eq!(show(measure.root()), "x");

    let (_, unit) = build("function inc using v(x: Int[0, 9]): Int[0, 10] pure { x + 1 }");
    assert_eq!(
        function(unit.forms()[0].form()).kind(),
        DeclarationKind::Function
    );
}

#[trace("FR-091-AC-31", "TC-482")]
#[test]
fn s2_builds_dimension_and_unit_forms_as_written() {
    let (_, unit) = build("dimension Length;");
    let DeclarationForm::Dimension(length) = unit.forms()[0].form() else {
        panic!("a dimension form");
    };
    assert_eq!(length.name.name, "Length");
    assert!(length.terms.is_empty());

    let (text, unit) = build("dimension Accel = Length * Time^-2 / Mass;");
    let DeclarationForm::Dimension(accel) = unit.forms()[0].form() else {
        panic!("a dimension form");
    };
    let shown: Vec<_> = accel
        .terms
        .iter()
        .map(|term| (term.operator, term.name.name.as_str(), term.name.span))
        .collect();
    assert_eq!(
        shown,
        [
            (None, "Length", span_of(&text, "Length *")),
            (
                Some(TermOperator::Multiply),
                "Time",
                span_of(&text, "Time^")
            ),
            (Some(TermOperator::Divide), "Mass", span_of(&text, "Mass")),
        ]
        .map(|(operator, name, span)| (
            operator,
            name,
            Span {
                start: span.start,
                end: span.start + name.len()
            }
        ))
    );
    assert_eq!(accel.terms[0].exponent, None);
    assert_eq!(
        accel.terms[1].exponent,
        Some((IntegerLiteral::from(-2_i64), span_of(&text, "-2")))
    );
    assert_eq!(accel.terms[2].exponent, None);

    let (text, unit) = build("unit C : Temperature = rational(1, 1) * K + decimal(27315, 2);");
    let DeclarationForm::Unit(celsius) = unit.forms()[0].form() else {
        panic!("a unit form");
    };
    assert_eq!(celsius.name.name, "C");
    let at = |needle: &str, skip: usize| {
        let start = span_of(&text, needle).start + skip;
        Span {
            start,
            end: start + 1,
        }
    };
    assert_eq!(celsius.name.span, at("unit C", 5));
    assert_eq!(celsius.dimension.name, "Temperature");
    assert_eq!(celsius.dimension.span, span_of(&text, "Temperature"));
    assert_eq!(celsius.scale.kind, ExactNumberKind::Rational);
    assert_eq!(celsius.scale.first, IntegerLiteral::from(1_i64));
    assert_eq!(celsius.scale.second, IntegerLiteral::from(1_i64));
    assert_eq!(celsius.scale.span, span_of(&text, "rational(1, 1)"));
    let target = celsius.target.as_ref().expect("a target");
    assert_eq!(target.name, "K");
    assert_eq!(target.span, at("* K", 2));
    let offset = celsius.offset.as_ref().expect("an offset");
    assert_eq!(offset.kind, ExactNumberKind::Decimal);
    assert_eq!(offset.first, IntegerLiteral::from(27315_i64));
    assert_eq!(offset.second, IntegerLiteral::from(2_i64));
    assert_eq!(offset.span, span_of(&text, "decimal(27315, 2)"));

    let (_, unit) = build("unit m : Length = rational(1, 1);");
    let DeclarationForm::Unit(metre) = unit.forms()[0].form() else {
        panic!("a unit form");
    };
    assert!(metre.target.is_none() && metre.offset.is_none());
}

/// TC-722's function bodies, each 100,000 levels deep, with the depth of
/// the form tree S2 builds for each: brackets group without a node of
/// their own, so the bracket nest's tree is its one literal.
fn deep_bodies() -> [(String, usize); 5] {
    const DEPTH: usize = 100_000;
    [
        (format!("{}1{}", "(".repeat(DEPTH), ")".repeat(DEPTH)), 1),
        (format!("{}a", "not ".repeat(DEPTH)), DEPTH + 1),
        (vec!["x"; DEPTH].join(" + "), DEPTH),
        (format!("{}x", "if a then x else ".repeat(DEPTH)), DEPTH + 1),
        (format!("{}x", "let v = x in ".repeat(DEPTH)), DEPTH + 1),
    ]
}

/// S2 builds each of TC-722's 100,000-deep function bodies on a 512 KiB
/// stack, parsed under S1 limits raised to fit it; the built unit clones,
/// compares equal to its clone, formats for debug and drops there too.
#[trace("TC-724", "FR-257-AC-1")]
#[test]
fn deep_bodies_build_clone_compare_format_and_drop_on_a_small_stack() {
    for (body, expected_depth) in deep_bodies() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(move || {
                let qsl3309_parser_context = fsl_cst::ParserContext::new();
                let text = format!(
                    "{HEADER}function f using v(a: Boolean, x: Integer): Integer pure {{ {body} }}\n"
                );
                let parsed = fsl_cst::parse(&qsl3309_parser_context,
                    SourceIdentity::new("a", "u"),
                    "unit.native",
                    text.as_bytes(),
                    fsl_cst::SyntaxLimits::default()
                        .with_source_bytes(usize::MAX)
                        .with_tokens(usize::MAX)
                        .with_nodes(usize::MAX),
                )
                .expect("S1 reads the body under raised limits");
                assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
                let unit = build_unit(&parsed).expect("S2 builds the body");
                let built = function(unit.forms()[0].form());
                assert_eq!(depth(&built.body), expected_depth);
                let copy = unit.clone();
                assert_eq!(function(copy.forms()[0].form()).body, built.body);
                assert!(!format!("{unit:?}").is_empty());
                drop(copy);
                drop(unit);
            })
            .expect("spawn a 512 KiB thread")
            .join()
            .expect("S2 and the built unit's traits do not overflow a 512 KiB stack");
    }
}

/// A parameter type nested 100,000 `Option`s deep builds on a 512 KiB
/// stack under raised S1 limits, and its type form clones, compares equal
/// to its clone, formats for debug and drops there too.
#[trace("TC-724", "FR-257-AC-1")]
#[test]
fn a_deep_parameter_type_builds_clones_compares_formats_and_drops_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let qsl3309_parser_context = fsl_cst::ParserContext::new();
            const DEPTH: usize = 100_000;
            let text = format!(
                "{HEADER}function f using v(p: {}Boolean{}): Boolean pure {{ true }}\n",
                "Option<".repeat(DEPTH),
                ">".repeat(DEPTH)
            );
            let parsed = fsl_cst::parse(
                &qsl3309_parser_context,
                SourceIdentity::new("a", "u"),
                "unit.native",
                text.as_bytes(),
                fsl_cst::SyntaxLimits::default()
                    .with_source_bytes(usize::MAX)
                    .with_tokens(usize::MAX)
                    .with_nodes(usize::MAX),
            )
            .expect("S1 reads the type under raised limits");
            assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
            let unit = build_unit(&parsed).expect("S2 builds the type");
            let parameter = &function(unit.forms()[0].form()).parameters[0].1;
            let mut levels = 0;
            let mut form = parameter;
            while let [argument] = form.arguments.as_slice() {
                levels += 1;
                form = argument;
            }
            assert_eq!(levels, DEPTH);
            assert_eq!(form.head, TypeFormHead::Builtin(BuiltinType::Boolean));
            let copy = parameter.clone();
            assert_eq!(&copy, parameter);
            let rendered = format!("{copy:?}");
            assert_eq!(rendered.matches("TypeForm {").count(), DEPTH + 1);
            drop(copy);
            drop(unit);
        })
        .expect("spawn a 512 KiB thread")
        .join()
        .expect("S2 and the type form's traits do not overflow a 512 KiB stack");
}

/// The root expression of the body `text`, as the S2 form.
fn body_root(text: &str) -> ExprNode {
    let (_, function) = body(text);
    function.body.root_node().clone()
}

/// FR-091-AC-41, TC-1052 step 1: a quoted literal builds one
/// `ExprNode::String` holding the decoded scalar sequence, exactly.
#[trace("FR-091-AC-41", "TC-1052")]
#[test]
fn a_quoted_literal_builds_one_string_form_with_the_decoded_scalars() {
    for (source, expected) in [
        (r#""abc""#, "abc"),
        (r#""""#, ""),
        (r#""é""#, "\u{e9}"),
        ("\"\u{e9}\"", "\u{e9}"),
        (r#""é""#, "e\u{301}"),
        (r#""a\nb""#, "a\nb"),
        (r#""😀""#, "\u{1f600}"),
        (r#""\u0000""#, "\u{0}"),
        (r#""a\"b\\c\/d""#, "a\"b\\c/d"),
    ] {
        assert_eq!(
            string_parts(&body_root(source)),
            (expected, source),
            "{source}"
        );
    }
    assert_ne!(body_root(r#""é""#), body_root(r#""é""#), "no normalization");
}

/// FR-091-AC-70: two spellings of one text build forms that are equal (the
/// form compares by its decoded text) and still hold their own spelling.
#[trace("FR-091-AC-70", "TC-1052")]
#[test]
fn two_spellings_of_one_text_build_equal_forms_that_keep_their_spelling() {
    let raw = body_root("\"\u{e9}\"");
    let escaped = body_root(r#""\u00e9""#);
    assert_eq!(raw, escaped);
    assert_eq!(string_parts(&raw), ("\u{e9}", "\"\u{e9}\""));
    assert_eq!(string_parts(&escaped), ("\u{e9}", r#""\u00e9""#));
    assert_ne!(raw, body_root(r#""e\u0301""#));
}

/// The decoded text and the quoted spelling of a `String` form.
fn string_parts(node: &ExprNode) -> (&str, &str) {
    let ExprNode::String(literal) = node else {
        panic!("a String form, not {node:?}");
    };
    (literal.text(), literal.spelling())
}

/// FR-091-AC-41, TC-1052 step 1: `UUID("...")` and `Timestamp(n)` build the
/// ordinary `Call` and add no expression kind.
#[trace("FR-091-AC-41", "TC-1052")]
#[test]
fn uuid_and_timestamp_literals_build_ordinary_calls() {
    let (_, function) = body(r#"UUID("00112233-4455-6677-8899-aabbccddeeff")"#);
    let ExprNode::Call { name, arguments } = function.body.root_node() else {
        panic!("a call");
    };
    assert_eq!(name.name, "UUID");
    assert_eq!(
        string_parts(function.body.at(arguments[0]).node()),
        (
            "00112233-4455-6677-8899-aabbccddeeff",
            "\"00112233-4455-6677-8899-aabbccddeeff\""
        )
    );
    let (_, function) = body("Timestamp(-1)");
    let ExprNode::Call { name, arguments } = function.body.root_node() else {
        panic!("a call");
    };
    assert_eq!(name.name, "Timestamp");
    let ExprNode::Negate(operand) = function.body.at(arguments[0]).node() else {
        panic!("a negated count");
    };
    assert_eq!(
        function.body.at(*operand).node(),
        &ExprNode::Integer(IntegerLiteral::from(1_i64))
    );
}

/// QSL-1461, FR-091-AC-69, TC-1052 step 7: `Text("abc")` and
/// `Text("e\u0301")` build an ordinary `Call` of the name `Text` with one
/// `ExprNode::String` argument holding the decoded scalars; `Text("\ud800")`
/// refuses `invalid_syntax`/`invalid-escape` with no form.
#[trace("FR-091-AC-69", "TC-1052")]
#[test]
fn text_calls_build_ordinary_calls_with_one_string_argument() {
    for (source, expected, spelling) in [
        (r#"Text("abc")"#, "abc", r#""abc""#),
        (r#"Text("e\u0301")"#, "e\u{301}", r#""e\u0301""#),
        (r#"Text("é")"#, "\u{e9}", "\"\u{e9}\""),
        (r#"Text("\u00e9")"#, "\u{e9}", r#""\u00e9""#),
    ] {
        let (_, function) = body(source);
        let ExprNode::Call { name, arguments } = function.body.root_node() else {
            panic!("{source}: a call");
        };
        assert_eq!(name.name, "Text", "{source}");
        assert!(!name.is_qualified(), "{source}");
        assert_eq!(arguments.len(), 1, "{source}");
        assert_eq!(
            string_parts(function.body.at(arguments[0]).node()),
            (expected, spelling),
            "{source}"
        );
    }
    let (_, parsed) = parse(r#"function f using v(): Boolean pure { Text("\ud800") }"#);
    let first = parsed.diagnostics().first().expect("a diagnostic");
    assert_eq!(
        (first.code, first.cause),
        (
            fsl_cst::CompleteCode::InvalidSyntax,
            fsl_cst::CompleteCause::InvalidEscape
        )
    );
}

/// FR-091-AC-42, TC-1052 step 2: a malformed escape is `invalid-escape`; an
/// unterminated literal, a raw line feed and a leading-zero count are
/// `invalid-token`, all `invalid_syntax`, with no form.
#[trace("FR-091-AC-42", "TC-1052")]
#[test]
fn malformed_literals_refuse_at_the_lexer() {
    use fsl_cst::{CompleteCause, CompleteCode};
    for (body, cause) in [
        (r#""\ud800""#, CompleteCause::InvalidEscape),
        (r#""\q""#, CompleteCause::InvalidEscape),
        (r#""abc"#, CompleteCause::InvalidToken),
        ("\"a\nb\"", CompleteCause::InvalidToken),
        ("Timestamp(007)", CompleteCause::InvalidToken),
    ] {
        let (_, parsed) = parse(&format!("function f using v(): Boolean pure {{ {body} }}"));
        let first = parsed.diagnostics().first().expect("a diagnostic");
        assert_eq!(
            (first.code, first.cause),
            (CompleteCode::InvalidSyntax, cause),
            "{body}"
        );
    }
}

/// FR-091-AC-59 (TC-482): S2 builds a dimension-equivalence form with its
/// two names and two ratio terms as written, each with its span, and refuses
/// a malformed one `invalid_syntax` at the offending token.
#[trace("FR-091-AC-59", "TC-482")]
#[test]
fn s2_builds_dimension_equivalence_forms_as_written() {
    use fsl_forms::{DimensionEquivalenceForm, RatioNumberKind};
    let only = |form: &DeclarationForm| -> DimensionEquivalenceForm {
        match form {
            DeclarationForm::DimensionEquivalence(equivalence) => (**equivalence).clone(),
            other => panic!("a dimension-equivalence form: {other:?}"),
        }
    };
    let (text, unit) = build("dimension Distance ~ Length by 1 dist = 1 km;");
    let [form] = unit.forms() else {
        panic!("one form");
    };
    let equivalence = only(form.form());
    let names: Vec<_> = equivalence
        .dimensions
        .iter()
        .map(|name| (name.name.as_str(), name.span))
        .collect();
    assert_eq!(
        names,
        [
            ("Distance", span_of(&text, "Distance")),
            ("Length", span_of(&text, "Length"))
        ]
    );
    let terms: Vec<_> = equivalence
        .ratio
        .iter()
        .map(|term| {
            (
                term.number.kind,
                term.number.first.clone(),
                term.number.second.clone(),
                term.number.span,
                term.unit.name.as_str(),
                term.unit.span,
                term.span,
            )
        })
        .collect();
    assert_eq!(
        terms,
        [
            (
                RatioNumberKind::Integer,
                IntegerLiteral::from(1_u8),
                IntegerLiteral::from(1_u8),
                span_of(&text, "1 dist =").prefix(1),
                "dist",
                span_of(&text, "dist"),
                span_of(&text, "1 dist"),
            ),
            (
                RatioNumberKind::Integer,
                IntegerLiteral::from(1_u8),
                IntegerLiteral::from(1_u8),
                span_of(&text, "1 km;").prefix(1),
                "km",
                span_of(&text, "km"),
                span_of(&text, "1 km"),
            ),
        ]
    );
    assert_eq!(
        equivalence.span,
        span_of(&text, "dimension Distance ~ Length by 1 dist = 1 km;")
    );

    let (text, unit) = build("dimension R::Time ~ F::Time by 1 R::s = rational(1, 1000) F::ms;");
    let equivalence = only(unit.forms()[0].form());
    assert_eq!(equivalence.dimensions[0].name, "R::Time");
    assert_eq!(equivalence.dimensions[0].span, span_of(&text, "R::Time"));
    assert_eq!(equivalence.dimensions[1].name, "F::Time");
    assert_eq!(equivalence.ratio[0].unit.name, "R::s");
    assert_eq!(equivalence.ratio[0].unit.span, span_of(&text, "R::s"));
    assert_eq!(equivalence.ratio[1].unit.name, "F::ms");
    assert_eq!(
        (
            equivalence.ratio[1].number.kind,
            equivalence.ratio[1].number.first.clone(),
            equivalence.ratio[1].number.second.clone()
        ),
        (
            RatioNumberKind::Rational,
            IntegerLiteral::from(1_u8),
            IntegerLiteral::from(1000_i64)
        )
    );

    let (_, unit) = build("dimension A ~ B by decimal(5, 1) u = 1 v;");
    let number = &only(unit.forms()[0].form()).ratio[0].number;
    assert_eq!(
        (number.kind, number.first.clone(), number.second.clone()),
        (
            RatioNumberKind::Decimal,
            IntegerLiteral::from(5_i64),
            IntegerLiteral::from(1_u8)
        )
    );

    let (_, unit) = build(
        "dimension R::Time ~ F::Time by 1 R::s = 1 F::s;\n\
         dimension F::Time ~ R::Time by 1 F::s = 1 R::s;",
    );
    let firsts: Vec<_> = unit
        .forms()
        .iter()
        .map(|form| only(form.form()).dimensions[0].name.clone())
        .collect();
    assert_eq!(firsts, ["R::Time", "F::Time"]);

    for written in [
        "dimension Length;",
        "dimension Accel = Length * Time^-2 / Mass;",
    ] {
        let (_, unit) = build(written);
        assert!(
            matches!(unit.forms()[0].form(), DeclarationForm::Dimension(_)),
            "{written}"
        );
    }

    for (written, offending) in [
        ("dimension R::Time;", ";"),
        ("dimension A ~ B ~ C;", "~ C"),
        ("dimension A ~;", ";"),
        ("dimension A ~ B = C;", "= C"),
        ("dimension A ~ B;", ";"),
        ("dimension A ~ B by 1 u;", ";"),
        ("dimension A ~ B by u = 1 v;", "u ="),
        ("dimension A ~ B by 1 u = 1;", ";"),
        ("dimension A ~ B by 1 u = 1 v w;", "w;"),
    ] {
        let (text, parsed) = parse(written);
        assert!(!parsed.is_admissible(), "{written}");
        let diagnostic = &parsed.diagnostics()[0];
        assert_eq!(diagnostic.code, Code::InvalidSyntax, "{written}");
        let at = diagnostic.byte_span().expect("located").start;
        assert_eq!(at, text.rfind(offending).expect("in the unit"), "{written}");
        assert!(build_unit(&parsed).is_err(), "{written}");
    }
}

/// FR-091-AC-57, TC-1232 step 1: a value-position `decimal(c, s)` builds one
/// `DecimalValue` holding the coefficient and the scale exactly as written,
/// reduced not at all, and no longer refuses with `UnrepresentedConstruct`.
#[trace("FR-091-AC-57", "TC-1232")]
#[test]
fn a_decimal_constructor_builds_one_decimal_value_as_written() {
    for (source, coefficient, scale) in [
        ("decimal(125, 2)", 125_i64, 2_u32),
        ("decimal(-5, 0)", -5, 0),
        ("decimal(0, 3)", 0, 3),
        ("decimal(1, 4294967295)", 1, u32::MAX),
        ("decimal(100, 2)", 100, 2),
    ] {
        let (text, function) = body(source);
        let root = function.body.root_node();
        assert_eq!(
            root,
            &ExprNode::DecimalValue {
                coefficient: IntegerLiteral::from(coefficient),
                scale,
                spelling: fsl_forms::DecimalSpellingKind::DecimalConstructor,
            },
            "{source}"
        );
        assert_eq!(function.body.root().children().len(), 0, "{source}");
        let _ = text;
    }
}

/// FR-091-OQ-15, TC-1336: `e ^ n` maps to one `Power` node over its base with
/// the exponent exactly as written; the power binds tighter than the prefix
/// `-` and than `*`, a quantity literal is its base, and the exponent keeps
/// any magnitude.
#[trace("FR-093-AC-58", "TC-1336", "FR-091-AC-3")]
#[test]
fn an_integer_power_maps_to_one_power_node_with_the_exponent_as_written() {
    let cases = [
        ("a ^ 2", "Power[2](a)"),
        ("a ^ -1", "Power[-1](a)"),
        ("a ^ 0", "Power[0](a)"),
        ("2 m ^ 2", "Power[2](quantity(2 m))"),
        ("-1 m ^ 2", "Negate(Power[2](quantity(1 m)))"),
        ("a * b ^ 3", "Multiply(a, Power[3](b))"),
        ("a.f ^ 2", "Power[2](Field[f](a))"),
        ("f(a) ^ 2", "Power[2](Call[f](a))"),
        ("(a + b) ^ 2", "Power[2](Add(a, b))"),
        ("not a ^ 2", "Not(Power[2](a))"),
        ("a ^ 18446744073709551616", "Power[18446744073709551616](a)"),
        (
            "a ^ 340282366920938463463374607431768211456",
            "Power[340282366920938463463374607431768211456](a)",
        ),
    ];
    for (source, expected) in cases {
        let (_, declaration) = body(source);
        assert_eq!(show(declaration.body.root()), expected, "{source}");
    }
}

/// FR-091-OQ-15, FR-093-AC-58: `^` takes one signed integer literal. A name,
/// a parenthesized expression, a constructor and a second `^` each refuse
/// `invalid_syntax` at the first token that is not part of the power.
#[trace("FR-093-AC-58", "TC-1336")]
#[test]
fn a_power_exponent_other_than_one_signed_integer_literal_refuses_at_that_token() {
    for (written, offending) in [
        ("d ^ k", "k"),
        ("d ^ (2)", "(2)"),
        ("d ^ 2 ^ 3", "^ 3"),
        ("d ^ rational(1, 2)", "rational"),
    ] {
        let text = format!("function p using v(d: Int[0, 1]): Boolean pure {{ {written} }}");
        let (text, parsed) = parse(&text);
        assert!(!parsed.is_admissible(), "{written}");
        let diagnostic = &parsed.diagnostics()[0];
        assert_eq!(diagnostic.code, Code::InvalidSyntax, "{written}");
        assert_eq!(diagnostic.cause.as_str(), "unexpected-token", "{written}");
        let at = diagnostic.byte_span().expect("located").start;
        let caret = text.find('^').expect("a power");
        let expected = caret + text[caret..].find(offending).expect("in the unit");
        assert_eq!(at, expected, "{written}");
    }
}

#[trace("TC-483", "FR-091-AC-74")]
#[test]
fn compound_quantity_type_forms_retain_named_factors_exponents_and_spans() {
    let (text, unit) =
        build("function f using v(q: Quantity<kg*m^2*s^-2>): Quantity<kg*m^2*s^-2> pure { q }");
    let declaration = function(unit.forms()[0].form());
    for form in [&declaration.parameters[0].1, &declaration.result] {
        assert_eq!(form.head, TypeFormHead::Builtin(BuiltinType::Quantity));
        let [argument] = form.arguments.as_slice() else {
            panic!("one unit argument")
        };
        let TypeFormHead::UnitExpression(terms) = &argument.head else {
            panic!("typed unit expression: {argument:?}")
        };
        assert_eq!(terms.len(), 3);
        for (term, name, exponent) in [
            (&terms[0], "kg", None),
            (&terms[1], "m", Some("2")),
            (&terms[2], "s", Some("-2")),
        ] {
            assert_eq!(term.name.name, name);
            assert_eq!(&text[term.name.span.start..term.name.span.end], name);
            assert_eq!(
                term.exponent
                    .as_ref()
                    .map(|(n, _)| n.to_string())
                    .as_deref(),
                exponent
            );
            if let Some((value, span)) = &term.exponent {
                assert_eq!(&text[span.start..span.end], value.to_string());
            }
        }
        assert_eq!(argument.clone(), *argument);
        assert!(format!("{argument:?}").contains("UnitExpression"));
    }
    let (_, unit) =
        build("function f using v(q: Quantity<M::kg^1, Int[0, 10]>): Quantity<kg> pure { q }");
    let declaration = function(unit.forms()[0].form());
    assert_eq!(declaration.parameters[0].1.arguments.len(), 2);
    assert!(
        matches!(&declaration.parameters[0].1.arguments[0].head, TypeFormHead::UnitExpression(terms) if terms[0].name.name == "M::kg" && terms[0].exponent.as_ref().unwrap().0 == IntegerLiteral::from(1_i64))
    );
    assert!(
        matches!(&declaration.result.arguments[0].head, TypeFormHead::Name(name) if name.name == "kg")
    );
}

#[trace("TC-483", "FR-091-AC-75")]
#[test]
fn malformed_compound_quantity_type_expressions_refuse_as_syntax() {
    for expression in [
        "",
        "kg*",
        "kg**m",
        "m^",
        "m^n",
        "m^1.5",
        "m/ s",
        "(m)",
        "m^^2",
        "m^-",
        "m^2*",
        "m,",
        "m^2, Int[0, 10], Boolean",
    ] {
        let (_, parsed) = parse(&format!("type Q = Quantity<{expression}>;"));
        assert!(!parsed.is_admissible(), "{expression}");
        assert!(
            parsed
                .diagnostics()
                .iter()
                .any(|diagnostic| diagnostic.code == Code::InvalidSyntax),
            "{expression}: {:?}",
            parsed.diagnostics()
        );
    }
}

#[trace("TC-483", "FR-091-AC-75")]
#[test]
fn compound_quantity_type_products_remain_subject_to_the_existing_syntax_node_ceiling() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let declaration = format!("type Q = Quantity<{}>;", vec!["m^2"; 64].join("*"));
    let (text, parsed) = admissible(&declaration);
    let nodes = parsed.cst().nodes().len();
    let refusal = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default().with_nodes(nodes - 1),
    )
    .expect_err("no partial compound type at the node ceiling");
    assert_eq!(
        refusal.limit(),
        Some(SyntaxLimit::Nodes { bound: nodes - 1 })
    );
    let unit = build_unit(&parsed).expect("the product builds at the admitted ceiling");
    let DeclarationForm::Alias(alias) = unit.forms()[0].form() else {
        panic!("alias")
    };
    assert!(
        matches!(&alias.target.arguments[0].head, TypeFormHead::UnitExpression(terms) if terms.len() == 64)
    );
}

/// FR-091-AC-7 (second half), FR-230 "Selection", and FR-680: clock-place
/// bracket selectors and ordinary indexed reads build as `Index` nodes.
#[trace("FR-091-AC-7", "FR-680-AC-2")]
#[test]
fn a_selector_of_a_clock_place_expression_builds() {
    let clauses = "post A using v on M::Call::bump { self.ts[1].x = 0 ms }\n\
         post B using v on M::Call::bump { self.m[k].x = 0 ms }\n\
         post C using v on M::Call::bump { self.m[k] = Timer { x: 0 ms, n: 1 } }\n\
         pre D using v on M::Call::bump { ref(self.q[0]) = ref(self.q[1]) }\n";
    let (_, parsed) = admissible(clauses);
    let unit = build_unit(&parsed).expect("S2 builds the three place expressions");
    let indexes = unit
        .forms()
        .iter()
        .filter_map(|declaration| match declaration.form() {
            DeclarationForm::StateClause(clause) => Some(clause),
            _ => None,
        })
        .flat_map(|clause| clause.body.iter().collect::<Vec<_>>())
        .filter(|node| matches!(node.node(), ExprNode::Index { .. }))
        .count();
    assert_eq!(indexes, 5);

    let with_function = format!("{clauses}function f using v(): Boolean pure {{ xs[0] }}\n");
    let (_, built) = build(&with_function);
    let indexed_function = built
        .forms()
        .iter()
        .find_map(|form| match form.form() {
            DeclarationForm::Function(function) => Some(function),
            _ => None,
        })
        .expect("the function form builds");
    assert!(matches!(
        indexed_function.body.root_node(),
        ExprNode::Index { .. }
    ));
}

/// FR-680: indexing after a call also builds as an `Index` node.
#[trace("FR-680-AC-2")]
#[test]
fn a_selector_after_a_call_builds_as_an_index() {
    let (_, function) = body("self.ts[0].n()[1]");
    let root = function.body.root();
    let ExprNode::Index { operand, .. } = root.node() else {
        panic!("index after a call builds as Index: {:?}", root.node());
    };
    assert!(matches!(
        root.at(*operand).node(),
        ExprNode::Dispatch { .. }
    ));
}

/// FR-764-AC-2: a bare decimal literal builds the `DecimalValue` of the
/// `decimal(c, s)` it spells, unreduced.
#[trace("TC-2161", "FR-764-AC-2")]
#[test]
fn a_bare_decimal_literal_builds_the_decimal_value_it_spells() {
    for (source, coefficient, scale) in [("0.9", 9_i64, 1_u32), ("5.0", 50, 1), ("0.90", 90, 2)] {
        let (text, function) = body(source);
        let literal_span = span_of(&text, source);
        let spans = function.spans().expect("the form carries expression spans");
        assert_eq!(
            spans.body.at(&[]),
            Some(literal_span),
            "the S2 expression span equals the `{source}` literal span"
        );
        assert_eq!(
            &text[literal_span.start..literal_span.end],
            source,
            "the S2 expression span names the exact literal"
        );
        assert_eq!(
            function.body.root_node().clone(),
            ExprNode::DecimalValue {
                coefficient: IntegerLiteral::from(coefficient),
                scale,
                spelling: DecimalSpellingKind::DecimalLiteral,
            },
            "{source}"
        );
    }
}
