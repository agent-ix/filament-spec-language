// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-325: the `TemporalTrace` family's S2 production -- temporal
//! operators with an optional interval -- run on real complete-V1 source
//! through `fsl_cst::parse` and `build_unit` (TC-835).

use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
use filament_semantic_value::temporal::{TemporalNodeId, TemporalOperator};
use fsl_forms::{
    build_unit, ActivationForm, AggregateComparison, AggregateKindForm, BuiltinType,
    DeclarationForm, IntervalForm, IntervalUpper, OperatorInterval, ParsedUnit, TemporalClauseForm,
    TemporalFormulaForm, TemporalNodeForm, TemporalOperatorForm, TypeFormHead,
};
use fsl_foundation::{SourceIdentity, Span};
use ix_trace_rs::trace;

/// The header selecting the temporal profile `profile`, with the model's
/// `version` padded so every profile identity gives the header the same
/// byte length.
fn header(profile: &str, padding: usize) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile t = \"{profile}\";\n\
         model Config = \"example/config-version{}\";\n",
        "v".repeat(padding)
    )
}

const INFINITE: &str = "filament.temporal.infinite-trace/v1";
const EVENT_POSITION: &str = "filament.temporal.event-position.false-extension/v1";

fn clause_source(header: &str, formula: &str) -> String {
    format!(
        "{header}temporal C using t over (p: Config::ConfigVersion) clock \"steps\" on origin \
         {{ {formula} }}\n"
    )
}

fn parse(text: &str) -> fsl_cst::ParsedSource {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit")
}

fn build(text: &str) -> ParsedUnit {
    let parsed = parse(text);
    assert!(parsed.is_admissible(), "{text}: {:?}", parsed.diagnostics());
    build_unit(&parsed).unwrap_or_else(|failure| panic!("{text}: {failure:?}"))
}

fn clause(unit: &ParsedUnit) -> &TemporalClauseForm {
    let [form] = unit.forms() else {
        panic!("one declaration: {:?}", unit.forms());
    };
    let DeclarationForm::Temporal(clause) = form.form() else {
        panic!("a temporal clause: {:?}", form.form());
    };
    clause
}

/// The unit of `formula` under the infinite-trace profile, built.
fn formula_unit(formula: &str) -> (String, ParsedUnit) {
    let text = clause_source(&header(INFINITE, 0), formula);
    let unit = build(&text);
    (text, unit)
}

/// FR-194-AC-7/9 (TC-629): aggregate atoms retain their complete parsed
/// shape and the omitted min_count so S3 can apply the specified default.
#[trace("TC-629", "FR-194-AC-7", "FR-194-AC-9")]
#[test]
fn aggregate_atoms_parse_each_kind_window_and_optional_terms() {
    let cases = [
        ("count over past[0,9] >= 1", "count"),
        ("sum of e.x over past[0,9] min_count 0 <= 4", "sum"),
        ("min of e.x over past[0,9] <= 4", "min"),
        ("max of e.x where holds(e.x > 0) over past[0,9] <= 4", "max"),
        ("fraction holds(e.x > 0) over past[0,9] >= 1/2", "fraction"),
        ("quantile 0.5 of e.x over past[0,9] <= 4", "quantile"),
    ];
    for (source, expected_kind) in cases {
        let (_, unit) = formula_unit(source);
        let node = clause(&unit).formula.node(clause(&unit).formula.root());
        let Some(TemporalNodeForm::AggregateAtom(atom)) = node else {
            panic!("aggregate atom root for {source}: {node:?}");
        };
        let kind = match atom.term.kind {
            AggregateKindForm::Count => "count",
            AggregateKindForm::Sum => "sum",
            AggregateKindForm::Min => "min",
            AggregateKindForm::Max => "max",
            AggregateKindForm::Fraction(_) => "fraction",
            AggregateKindForm::Quantile(_) => "quantile",
        };
        assert_eq!(kind, expected_kind, "{source}");
        assert_eq!(
            atom.comparison,
            if source.contains(">=") {
                AggregateComparison::GreaterEqual
            } else if source.contains("<=") {
                AggregateComparison::LessEqual
            } else {
                panic!("comparison in {source}")
            }
        );
        if source.contains("min_count 0") {
            assert_eq!(atom.term.min_count.as_ref().map(|n| n.value), Some(0));
        } else {
            assert_eq!(atom.term.min_count, None);
        }
    }
}

fn operator(formula: &TemporalFormulaForm, id: TemporalNodeId) -> &TemporalOperatorForm {
    match formula.node(id) {
        Some(TemporalNodeForm::Operator(operator)) => operator,
        other => panic!("an operator node, not {other:?}"),
    }
}

fn sole_operand(formula: &TemporalFormulaForm, id: TemporalNodeId) -> TemporalNodeId {
    let [operand] = operator(formula, id).operands[..] else {
        panic!("one operand: {:?}", operator(formula, id));
    };
    operand
}

fn slice(text: &str, span: Span) -> &str {
    &text[span.start..span.end]
}

fn interval(
    lower: u64,
    upper: IntervalUpper,
    text: &str,
    written: &str,
) -> (u64, IntervalUpper, Span) {
    let start = text.find(written).expect("the interval is in the source");
    (
        lower,
        upper,
        Span {
            start,
            end: start + written.len(),
        },
    )
}

/// The step interval an operator holds, `None` when it holds none; a timed
/// interval fails the test, since every clause here writes step intervals.
fn steps(interval: &Option<OperatorInterval>) -> Option<IntervalForm> {
    interval.as_ref().map(|interval| match interval {
        OperatorInterval::Steps(steps) => *steps,
        OperatorInterval::Timed(timed) => panic!("a step interval, not {timed:?}"),
    })
}

fn written(interval: &Option<OperatorInterval>) -> Option<(u64, IntervalUpper, Span)> {
    steps(interval).map(|interval| (interval.lower, interval.upper, interval.span))
}

/// FR-325-AC-1 (TC-835 step 1): the recovery-stability clause holds `None`
/// on the outer `always` and on `eventually`, and `Some{0, Finite(10)}` on
/// the inner `always`, each operator with its own span.
#[trace("TC-835", "FR-325-AC-1")]
#[test]
fn an_unbounded_operator_over_a_bounded_one_keeps_each_operators_interval() {
    let formula = "always (holds(not s.healthy) implies eventually always[0,10] holds(s.healthy))";
    let (text, unit) = formula_unit(formula);
    let form = &clause(&unit).formula;

    let outer = operator(form, form.root());
    assert_eq!(outer.operator, TemporalOperator::Always);
    assert_eq!(outer.interval, None);
    assert_eq!(slice(&text, outer.span), formula);
    assert_eq!(slice(&text, outer.operator_span), "always");

    let implication = sole_operand(form, form.root());
    assert_eq!(
        operator(form, implication).operator,
        TemporalOperator::Implies
    );
    let [premise, conclusion] = operator(form, implication).operands[..] else {
        panic!("two operands: {:?}", operator(form, implication));
    };
    assert!(matches!(
        form.node(premise),
        Some(TemporalNodeForm::Holds { span, .. }) if slice(&text, *span) == "holds(not s.healthy)"
    ));

    let eventually = operator(form, conclusion);
    assert_eq!(eventually.operator, TemporalOperator::Eventually);
    assert_eq!(eventually.interval, None);
    assert_eq!(
        slice(&text, eventually.span),
        "eventually always[0,10] holds(s.healthy)"
    );
    assert_eq!(slice(&text, eventually.operator_span), "eventually");

    let inner = operator(form, sole_operand(form, conclusion));
    assert_eq!(inner.operator, TemporalOperator::Always);
    assert_eq!(
        written(&inner.interval),
        Some(interval(0, IntervalUpper::Finite(10), &text, "[0,10]"))
    );
    assert_eq!(slice(&text, inner.span), "always[0,10] holds(s.healthy)");
    assert_eq!(slice(&text, inner.operator_span), "always");
    assert_ne!(outer.span, eventually.span);
    assert_ne!(eventually.span, inner.span);
}

/// FR-325-AC-2 (TC-835 step 2): an operator written with no interval, with
/// `[a, b]` and with `[a, *]` holds `None`, `Some{a, Finite(b)}` and
/// `Some{a, Open}`; `[5, 3]` is built as written with no diagnostic.
#[trace("TC-835", "FR-325-AC-2")]
#[test]
fn binary_and_unary_operators_build_none_closed_open_and_inverted_intervals() {
    let (_, unit) = formula_unit("holds(p) until holds(q)");
    let form = &clause(&unit).formula;
    assert_eq!(
        operator(form, form.root()).operator,
        TemporalOperator::Until
    );
    assert_eq!(operator(form, form.root()).interval, None);

    let (text_since, unit) = formula_unit("holds(p) since[2,4] holds(q)");
    let form = &clause(&unit).formula;
    let since = operator(form, form.root());
    assert_eq!(since.operator, TemporalOperator::Since);
    assert_eq!(
        written(&since.interval),
        Some(interval(2, IntervalUpper::Finite(4), &text_since, "[2,4]"))
    );
    assert_eq!(since.operands.len(), 2);
    assert_eq!(slice(&text_since, since.operator_span), "since");

    let (text_open, unit) = formula_unit("eventually[3,*] holds(p)");
    let form = &clause(&unit).formula;
    assert_eq!(
        written(&operator(form, form.root()).interval),
        Some(interval(3, IntervalUpper::Open, &text_open, "[3,*]"))
    );

    let (text_inverted, unit) = formula_unit("eventually[5,3] holds(p)");
    let form = &clause(&unit).formula;
    assert_eq!(
        written(&operator(form, form.root()).interval),
        Some(interval(
            5,
            IntervalUpper::Finite(3),
            &text_inverted,
            "[5,3]"
        ))
    );
}

/// FR-325-AC-2 and "Nesting SHALL be free": every unary and binary
/// operator builds with each of the three interval shapes, and an operator
/// with an interval and one without nest in either operand position.
#[trace("TC-835", "FR-325-AC-2")]
#[test]
fn every_temporal_operator_takes_each_interval_shape_and_nests_freely() {
    let unary = [
        ("eventually", TemporalOperator::Eventually),
        ("always", TemporalOperator::Always),
        ("once", TemporalOperator::Once),
        ("historically", TemporalOperator::Historically),
    ];
    let binary = [
        ("until", TemporalOperator::Until),
        ("release", TemporalOperator::Release),
        ("since", TemporalOperator::Since),
        ("triggered", TemporalOperator::Triggered),
    ];
    let shapes = [
        ("", None),
        ("[1,2]", Some((1, IntervalUpper::Finite(2)))),
        ("[1,*]", Some((1, IntervalUpper::Open))),
    ];
    for (keyword, expected) in unary {
        for (spelling, shape) in shapes {
            let (_, unit) = formula_unit(&format!("{keyword}{spelling} holds(p)"));
            let form = &clause(&unit).formula;
            let built = operator(form, form.root());
            assert_eq!(built.operator, expected, "{keyword}{spelling}");
            assert_eq!(
                steps(&built.interval).map(|i| (i.lower, i.upper)),
                shape,
                "{keyword}{spelling}"
            );
        }
    }
    for (keyword, expected) in binary {
        for (spelling, shape) in shapes {
            let (_, unit) = formula_unit(&format!("holds(p) {keyword}{spelling} holds(q)"));
            let form = &clause(&unit).formula;
            let built = operator(form, form.root());
            assert_eq!(built.operator, expected, "{keyword}{spelling}");
            assert_eq!(
                steps(&built.interval).map(|i| (i.lower, i.upper)),
                shape,
                "{keyword}{spelling}"
            );
        }
    }

    let (_, unit) = formula_unit("(holds(p) until[0,2] holds(q)) release eventually[1,*] holds(r)");
    let form = &clause(&unit).formula;
    let release = operator(form, form.root());
    assert_eq!(release.operator, TemporalOperator::Release);
    assert_eq!(release.interval, None);
    let [left, right] = release.operands[..] else {
        panic!("two operands: {release:?}");
    };
    assert_eq!(operator(form, left).operator, TemporalOperator::Until);
    assert!(operator(form, left).interval.is_some());
    assert_eq!(operator(form, right).operator, TemporalOperator::Eventually);
    assert!(operator(form, right).interval.is_some());
}

/// FR-325-AC-3 (TC-835 step 3): `eventually[0,x] holds(p)` fails at S1
/// with a parse diagnostic located at `x`, a bound beyond `u64` fails at
/// that bound, and no S2 form is built for either.
#[trace("TC-835", "FR-325-AC-3")]
#[test]
fn a_bound_that_is_not_a_u64_fails_at_s1_at_the_bound() {
    let too_large = "18446744073709551616";
    for (formula, bound) in [
        ("eventually[0,x] holds(p)", "x"),
        (&format!("eventually[0,{too_large}] holds(p)"), too_large),
        (&format!("eventually[{too_large},*] holds(p)"), too_large),
    ] {
        let text = clause_source(&header(INFINITE, 0), formula);
        let parsed = parse(&text);
        assert!(!parsed.is_admissible(), "{formula}");
        let start = text.rfind(formula).expect("the formula is in the source")
            + formula.find(bound).expect("the bound is in the formula");
        assert_eq!(
            parsed.diagnostics()[0].byte_span(),
            Some(Span {
                start,
                end: start + bound.len()
            }),
            "{formula}"
        );
        assert!(build_unit(&parsed).is_err(), "{formula}: no form is built");
    }
    let (_, unit) = formula_unit("eventually[0,18446744073709551615] holds(p)");
    let form = &clause(&unit).formula;
    assert_eq!(
        steps(&operator(form, form.root()).interval).map(|i| i.upper),
        Some(IntervalUpper::Finite(u64::MAX))
    );
}

/// FR-325-AC-4 (TC-835 step 4): two units that differ only in the selected
/// profile identity, with equal-length headers, build equal clause forms,
/// compared by `PartialEq` and by their `Debug` rendering.
#[trace("TC-835", "FR-325-AC-4")]
#[test]
fn the_clause_forms_are_the_same_under_every_profile_selection() {
    let padding = EVENT_POSITION.len() - INFINITE.len();
    let source = |header: &str| {
        format!(
            "{header}temporal C using t over (p: Config::ConfigVersion) clock \"steps\" \
             on each (q: Config::ConfigVersion) when (q.value = 1) {{ \
             eventually[0,5] holds(p.value = 3) and always[1,*] holds(true) }}\n"
        )
    };
    let infinite_text = source(&header(INFINITE, padding));
    let event_position_text = source(&header(EVENT_POSITION, 0));
    assert_eq!(
        infinite_text.find("temporal C"),
        event_position_text.find("temporal C")
    );
    let infinite = build(&infinite_text);
    let event_position = build(&event_position_text);

    assert_eq!(clause(&infinite), clause(&event_position));
    assert_eq!(
        format!("{:?}", clause(&infinite)),
        format!("{:?}", clause(&event_position))
    );

    let built = clause(&infinite);
    assert_eq!(built.profile.alias, "t");
    assert_eq!(built.over.name.name, "p");
    assert_eq!(built.clock.as_ref().expect("a clock member").text, "steps");
    assert_eq!(
        slice(
            &infinite_text,
            built.clock.as_ref().expect("a clock member").span
        ),
        "\"steps\""
    );
    let ActivationForm::Each { parameter, when } = &built.activation else {
        panic!("an `on each` activation: {:?}", built.activation);
    };
    assert_eq!(parameter.name.name, "q");
    assert!(when.is_some());
    let form = &built.formula;
    let conjunction = operator(form, form.root());
    assert_eq!(conjunction.operator, TemporalOperator::And);
    assert_eq!(
        conjunction
            .operands
            .iter()
            .map(|id| steps(&operator(form, *id).interval).map(|i| i.upper))
            .collect::<Vec<_>>(),
        [Some(IntervalUpper::Finite(5)), Some(IntervalUpper::Open)]
    );
}

/// FR-325-AC-5 (TC-835 step 5): three fairness constraints before the
/// formula build three fairness forms in source order, each with the span
/// of its own constraint.
#[trace("TC-835", "FR-325-AC-5")]
#[test]
fn fairness_constraints_build_their_kind_granularity_operation_and_span() {
    let constraints = [
        "fair Config::ConfigVersion::attemptUpdate;",
        "fair strong each Config::ConfigVersion::reset;",
        "fair weak whole Config::ConfigVersion::tick;",
    ];
    let (text, unit) = formula_unit(&format!("{} holds(p)", constraints.join(" ")));
    let fairness: Vec<_> = clause(&unit)
        .fairness
        .iter()
        .map(|constraint| {
            (
                constraint.kind,
                constraint.granularity,
                constraint.operation.name.as_str(),
                slice(&text, constraint.span),
            )
        })
        .collect();
    assert_eq!(
        fairness,
        [
            (
                None,
                None,
                "Config::ConfigVersion::attemptUpdate",
                constraints[0]
            ),
            (
                Some(FairnessKind::Strong),
                Some(FairnessGranularity::Each),
                "Config::ConfigVersion::reset",
                constraints[1]
            ),
            (
                Some(FairnessKind::Weak),
                Some(FairnessGranularity::Whole),
                "Config::ConfigVersion::tick",
                constraints[2]
            ),
        ]
    );
}

/// One node of a formula without its spans: the operator, the interval
/// bounds and the operand ids, or the constant or `holds` expression.
fn assert_same_without_spans(left: &TemporalFormulaForm, right: &TemporalFormulaForm) {
    assert_eq!(left.root(), right.root());
    assert_eq!(left.nodes().len(), right.nodes().len());
    for (left, right) in left.nodes().iter().zip(right.nodes()) {
        match (left, right) {
            (
                TemporalNodeForm::Constant { value: left, .. },
                TemporalNodeForm::Constant { value: right, .. },
            ) => assert_eq!(left, right),
            (
                TemporalNodeForm::Holds {
                    condition: left, ..
                },
                TemporalNodeForm::Holds {
                    condition: right, ..
                },
            ) => assert!(left.expression.root().same_tree(right.expression.root())),
            (TemporalNodeForm::Operator(left), TemporalNodeForm::Operator(right)) => {
                assert_eq!(left.operator, right.operator);
                assert_eq!(
                    steps(&left.interval).map(|interval| (interval.lower, interval.upper)),
                    steps(&right.interval).map(|interval| (interval.lower, interval.upper))
                );
                assert_eq!(left.operands, right.operands);
            }
            _ => panic!("formula node kinds differ: {left:?} and {right:?}"),
        }
    }
}

/// FR-325-AC-6 (TC-835 step 6): captures after the fairness constraints
/// build capture forms in source order with their declared type, value and
/// own span, and leave the formula form unchanged up to spans.
#[trace("TC-835", "FR-325-AC-6")]
#[test]
fn captures_build_their_type_value_and_span_beside_an_unchanged_formula() {
    let fair = "fair Config::ConfigVersion::tick;";
    let before = "capture before: Int[0, 1000] = p.value;";
    let parent = "capture parent: Config::ConfigVersion = p.parent;";
    let formula = "always (holds(p.value = 1) implies eventually[0,3] holds(p.value = 2))";
    let (text, unit) = formula_unit(&format!("{fair} {before} {parent} {formula}"));
    let (_, bare) = formula_unit(&format!("{fair} {formula}"));
    let built = clause(&unit);

    assert_eq!(built.fairness.len(), 1);
    let [first, second] = &built.captures[..] else {
        panic!("two captures: {:?}", built.captures);
    };
    assert_eq!(first.parameter.name.name, "before");
    assert_eq!(slice(&text, first.span), before);
    assert_eq!(slice(&text, first.parameter.name.span), "before");
    assert_eq!(second.parameter.name.name, "parent");
    assert_eq!(slice(&text, second.span), parent);
    assert_eq!(slice(&text, second.parameter.name.span), "parent");
    assert!(matches!(
        first.parameter.value_type.head,
        TypeFormHead::Builtin(BuiltinType::Int)
    ));
    assert_eq!(first.parameter.value_type.bounds, ["0", "1000"]);
    assert_eq!(
        second.parameter.value_type.head,
        TypeFormHead::Name("Config::ConfigVersion".into())
    );
    assert_eq!(
        slice(
            &text,
            first
                .value
                .spans
                .span(first.value.spans.root())
                .expect("a root span")
        ),
        "p.value"
    );
    assert_eq!(
        slice(
            &text,
            second
                .value
                .spans
                .span(second.value.spans.root())
                .expect("a root span")
        ),
        "p.parent"
    );
    assert_ne!(first.value.expression, second.value.expression);

    assert!(clause(&bare).captures.is_empty());
    assert_eq!(built.fairness.len(), clause(&bare).fairness.len());
    assert_same_without_spans(&built.formula, &clause(&bare).formula);
}

/// FR-325-AC-7 (TC-835): the clause keeps its `clock` string, decoded, and
/// the span of the literal as written, for FR-233, FR-326 and FR-337.
#[trace("TC-835", "FR-325-AC-7")]
#[test]
fn the_clock_string_and_its_span_are_built() {
    for (written, value) in [
        ("model-steps", "model-steps"),
        ("model-time", "model-time"),
        ("wall", "wall"),
        (r"model\u002dsteps", "model-steps"),
    ] {
        let text = format!(
            "{}temporal C using t over (p: Config::ConfigVersion) clock \"{written}\" \
             on each (q: Config::ConfigVersion) {{ always holds(true) }}\n",
            header(INFINITE, 0)
        );
        let unit = build(&text);
        let built = clause(&unit);
        let clock = built.clock.as_ref().expect("a clock member");
        assert_eq!(clock.text, value);
        assert_eq!(slice(&text, clock.span), format!("\"{written}\""));
        assert_eq!(
            clock.span.start,
            text.find("clock ").expect("the clock keyword") + "clock ".len()
        );
    }
}
