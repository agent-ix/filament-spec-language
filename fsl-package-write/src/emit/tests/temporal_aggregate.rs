// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-337-AC-15 (TC-1267 step 8): a clause with a window aggregate atom
//! emits the atom as a `temporal`/`formula` node applying
//! `filament.op.temporal.aggregate`, whose one argument is FSpec FR-370's
//! "Window aggregate atom" aggregate of bindings. FSL's locked Contract IR
//! reader admits no such operation yet, so these tests read the emitted wire
//! and compare it with the accepted arguments of FSpec's
//! `temporal-aggregate-vectors.json`, read in place from `$pinned FSpec fixture view`.

use super::temporal_clause::{
    clause_node, compile, document, emit_selected, formula_root, node_key, parameter_named,
    prepared_graph, reaches, target, unit, EVENT,
};
use super::*;
use filament_semantic_value::checking::CheckMode;

const TIMESTAMPED: &str = "filament.temporal.timestamped-event.finite-window/v1";

/// A unit whose clause `Window` over `e: Sample` under the event-position
/// profile has the formula `formula`.
fn sampled(formula: &str) -> String {
    unit(
        EVENT,
        &format!(
            "record Sample {{ v: Int[0, 9]; w: Int[0, 9]; }}\n\
             temporal Window using t over (e: Sample) clock \"events\" on origin \
             {{ {formula} }}"
        ),
    )
}

/// A unit whose clause `Window` over `e: Quantity<ms>` under the
/// timestamped-event profile has the formula `formula`.
fn timestamped(formula: &str) -> String {
    unit(
        TIMESTAMPED,
        &format!(
            "dimension Time;\n\
             unit s : Time = rational(1, 1);\n\
             unit ms : Time = rational(1, 1000) * s;\n\
             temporal Window using t over (e: Quantity<ms>) clock \"events\" on origin \
             {{ {formula} }}"
        ),
    )
}

/// A timestamped-event clock whose timestamps are in the unit `unit`.
fn clock_in(unit: &str) -> filament_contract_model::ClockConfiguration {
    filament_contract_model::ClockConfiguration::TimestampedEvent {
        timestamp_unit: unit.into(),
    }
}

/// The one aggregate formula node of `wire`.
fn aggregate(wire: &Value) -> &Value {
    let found: Vec<&Value> = nodes(wire)
        .iter()
        .filter(|node| node["body"]["operation"]["identity"] == "filament.op.temporal.aggregate")
        .collect();
    let [node] = found[..] else {
        panic!("one aggregate node: {found:#?}");
    };
    assert_eq!(node["node_tag"], "temporal");
    assert_eq!(node["semantic_form"], "formula");
    assert_eq!(node["body"]["operator"], "temporal_formula");
    assert_eq!(node["body"]["operation"]["member"], Value::Null);
    node
}

/// The one `aggregate` argument of the aggregate node `node`.
fn argument(node: &Value) -> &Value {
    let arguments = node["body"]["arguments"].as_array().expect("arguments");
    let [argument] = &arguments[..] else {
        panic!("one argument: {node:#}");
    };
    assert_eq!(argument["term"], "aggregate", "{argument}");
    argument
}

/// The value bound to `name` in the aggregate node's argument.
fn bound<'n>(node: &'n Value, name: &str) -> &'n Value {
    argument(node)["members"]
        .as_array()
        .expect("members")
        .iter()
        .find(|member| member["name"] == name)
        .map(|member| &member["value"])
        .unwrap_or_else(|| panic!("a binding {name}: {node:#}"))
}

/// The package-free shape of an aggregate argument: each binding's name
/// and its literal (`value_kind`, `value` and the type's path) or
/// `reference`.
fn shape(argument: &Value) -> Vec<(String, String)> {
    argument["members"]
        .as_array()
        .expect("members")
        .iter()
        .map(|member| {
            assert_eq!(member["term"], "binding", "{member}");
            let value = &member["value"];
            let spelled = match value["term"].as_str() {
                Some("literal") => format!(
                    "{} {} {}",
                    value["value_kind"].as_str().expect("a value kind"),
                    value["value"].as_str().expect("a value"),
                    value["type"]["path"]
                ),
                Some("reference") => "reference".to_owned(),
                _ => panic!("a literal or a reference: {value}"),
            };
            (member["name"].as_str().expect("a name").to_owned(), spelled)
        })
        .collect()
}

/// The accepted argument of FSpec's window aggregate vector `id`.
fn vector(id: &str) -> Value {
    let vectors: Value = serde_json::from_slice(
        filament_specification::published_file(
            "proposals/checked-package-v2/temporal-aggregate-vectors.json",
        )
        .expect("pinned FSpec publishes temporal-aggregate vectors"),
    )
    .unwrap();
    vectors["positive"]
        .as_array()
        .expect("positive vectors")
        .iter()
        .find(|case| case["id"] == id)
        .map(|case| case["argument"].clone())
        .unwrap_or_else(|| panic!("a positive vector {id}"))
}

/// FR-337-AC-15 (TC-1267 step 8): each aggregate kind emits its own
/// `filament.op.temporal.aggregate` node whose one argument binds, in FSpec
/// FR-370's order, exactly the members of FSpec's accepted vector over the
/// same inputs; its value, predicate and filter references read the
/// clause's `over` parameter, and the clause's `always` reads the node as
/// its operand.
#[trace("TC-1267", "FR-337-AC-15")]
#[test]
fn each_aggregate_kind_emits_the_fspec_vector_argument() {
    let cases = [
        (
            "count where holds(e.v > 1) over past[0,9] <= 2",
            "AG-01-count",
        ),
        ("sum of e.v over past[0,2] <= 15", "AG-02-sum"),
        ("min of e.v over past[0,9] >= 1", "AG-03-min"),
        ("max of e.v over past[0,9] < 10", "AG-04-max"),
        (
            "fraction holds(e.w = 0) over past[0,3] >= 1/2",
            "AG-05-fraction",
        ),
        ("quantile 0.5 of e.v over past[0,9] = 4", "AG-06-quantile"),
        (
            "count where holds(e.v > 1) over past[0,9] min_count 0 <= 2",
            "AG-08-count-min-count-0",
        ),
        (
            "sum of e.v where holds(e.v > 1) over past[0,9] min_count 0 = 0",
            "AG-09-sum-min-count-0",
        ),
    ];
    for (atom, id) in cases {
        let compiled = compile(&sampled(&format!("always[0,3] ({atom})")));
        let wire = &compiled.wire;
        let node = aggregate(wire);
        let expected = shape(&vector(id));
        assert_eq!(shape(argument(node)), expected, "{atom}");
        let over = &parameter_named(wire, "e")["node_id"];
        for read in ["predicate", "value", "filter"] {
            if expected.iter().any(|(name, _)| name == read) {
                assert!(reaches(wire, bound(node, read), over), "{atom}: {read}");
            }
        }
        let always = formula_root(wire, clause_node(wire));
        assert_eq!(
            always["body"]["operation"]["identity"],
            "filament.op.temporal.always"
        );
        assert_eq!(target(&always["body"]["arguments"][0]), &node["node_id"]);
    }
}

/// FR-337-AC-15 (TC-1267 step 8): an omitted `min_count` and an explicit
/// `min_count 1` emit one node and one clause, reformatting the source
/// changes no node, and changing the window, `min_count`, value, filter,
/// comparison, threshold or kind changes the aggregate node, the clause
/// node and the package's node set.
#[trace("TC-1267", "FR-337-AC-15")]
#[test]
fn the_aggregate_bindings_decide_the_node_identity() {
    let identity = |formula: &str| {
        let compiled = compile(&sampled(formula));
        let wire = &compiled.wire;
        let [clause] = &compiled.clauses[..] else {
            panic!("one clause");
        };
        (
            aggregate(wire)["body"].clone(),
            clause.identity().clone(),
            wire["semantic_graph"].clone(),
        )
    };
    let base = identity("always[0,3] (sum of e.v over past[0,2] <= 15)");
    let explicit = identity("always[0,3] (sum of e.v over past[0,2] min_count 1 <= 15)");
    assert_eq!(base, explicit, "an omitted min_count is min_count 1");
    let reformatted = identity("always[0,3](  sum   of e.v\n over past[ 0 , 2 ]<=15 )");
    assert_eq!(base, reformatted, "spans enter no identity");

    for mutated in [
        "always[0,3] (sum of e.v over past[0,3] <= 15)",
        "always[0,3] (sum of e.v over past[1,2] <= 15)",
        "always[0,3] (sum of e.v over past[0,2] min_count 2 <= 15)",
        "always[0,3] (sum of e.v + 1 over past[0,2] <= 15)",
        "always[0,3] (sum of e.v over past[0,2] < 15)",
        "always[0,3] (sum of e.v over past[0,2] <= 14)",
        "always[0,3] (sum of e.v where holds(e.w = 0) over past[0,2] <= 15)",
        "always[0,3] (max of e.v over past[0,2] <= 15)",
    ] {
        let (body, clause, graph) = identity(mutated);
        assert_ne!(body, base.0, "{mutated}");
        assert_ne!(clause, base.1, "{mutated}");
        assert_ne!(graph, base.2, "{mutated}");
    }
}

/// A repeated bound value remains in its aggregate operand position.
#[trace("TC-1267", "FR-337-AC-15")]
#[test]
fn repeated_window_operands_keep_identity_when_reordered() {
    let declarations = [
        "temporal First using t over (e: Sample) clock \"events\" on origin \
         { always[0,3] (sum of e.v over past[0,2] min_count 0 <= 15) }",
        "temporal Second using t over (e: Sample) clock \"events\" on origin \
         { always[0,3] (sum of e.v over past[0,2] min_count 2 <= 15) }",
    ];
    let emit = |order: [usize; 2]| {
        let compiled = compile(&unit(
            EVENT,
            &format!(
                "record Sample {{ v: Int[0, 9]; }}\n{}\n{}",
                declarations[order[0]], declarations[order[1]]
            ),
        ));
        let mut ids: Vec<_> = nodes(&compiled.wire)
            .iter()
            .filter(|node| {
                node["body"]["operation"]["identity"] == "filament.op.temporal.aggregate"
            })
            .map(|node| {
                (
                    bound(node, "min_count")["value"].clone(),
                    node["node_id"].clone(),
                )
            })
            .collect();
        ids.sort_by_key(|(count, _)| count.to_string());
        assert_eq!(ids.len(), 2, "both aggregate bodies are retained");
        ids
    };
    let forward = emit([0, 1]);
    let reversed = emit([1, 0]);
    assert_ne!(
        forward[0].1, forward[1].1,
        "distinct aggregates retain distinct keys"
    );
    assert_eq!(
        forward, reversed,
        "each aggregate retains its structural key"
    );
}

/// FR-337 "Aggregate formula emission": FSpec FR-370 writes a `duration`
/// window's bounds as quantities of the `scalar_type`/`unit` node the
/// selected `timestamp_unit` names (FR-965). S3 here had no clock and kept the
/// window in `ms`, so under a clock in `s` the bounds are not of the clock
/// unit node and the emission refuses with no package.
#[trace("TC-1267", "FR-337-AC-15")]
#[test]
fn a_duration_window_outside_the_clock_unit_node_refuses() {
    let (graph, owner) = prepared_graph(
        &timestamped("always[0,3] (quantile 0.5 of e over past[0 ms, 300 s] <= 5 ms)"),
        EmitLimits::fixture(),
        &filament_exact::Cancel::new(),
    )
    .expect("source preparation is admitted");
    let selections: Vec<_> = graph
        .checked()
        .temporal_clauses()
        .iter()
        .map(|temporal| {
            crate::emit::temporal_clock_selection(
                graph.source().clone(),
                crate::emit::tests::temporal_span(&graph, temporal),
                clock_in("s"),
            )
        })
        .collect();
    let refusal = emit_selected(
        &crate::link_prepared(graph, owner).expect("source owner links"),
        &selections,
        crate::EmitLimits::fixture(),
    )
    .expect_err("the bounds are in `ms`, not the clock unit `s`");
    assert!(
        matches!(
            refusal,
            EmitRefusal::InvalidTemporalClockValue {
                field: "timestamp_unit",
                ..
            }
        ),
        "{refusal:?}"
    );
}

/// FR-337-AC-15 (TC-1267 step 8): the aggregate node is located at the
/// aggregate atom and each of its expressions at its own expression tree;
/// a literal threshold is bound inline.
#[trace("TC-1267", "FR-337-AC-15")]
#[test]
fn the_aggregate_spans_resolve_through_the_source_map() {
    let (bounds, storage) = crate::emit::tests::execution();
    let atom = "sum of e.v where holds(e.w = 0) over past[0,2] <= 15";
    let text = sampled(&format!("always[0,3] ({atom})"));
    let compiled = compile(&text);
    let wire = &compiled.wire;
    let node = aggregate(wire);
    assert_eq!(bound(node, "threshold")["term"], "literal");
    assert_eq!(bound(node, "threshold")["value"], "15");

    let packages = crate::emit::tests::model_input([document()]).unwrap();
    let declarations = assemble_with_models(text.as_bytes(), &packages).expect("assembles");
    let regions = declarations.regions();
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    let located = |id: &Value| -> Vec<(u64, u64)> {
        let sought = node_key(wire, id);
        graph
            .occurrences(&bounds, &storage)
            .expect("an uncancelled occurrence walk")
            .filter(|(key, origin, _)| key == &sought && origin.role().as_str() == "expression")
            .map(|(_, _, location)| {
                let region = regions.region(location).expect("a region");
                (region.start(), region.end())
            })
            .collect()
    };
    let span = |needle: &str| {
        let start = u64::try_from(text.find(needle).expect("in the text")).unwrap();
        (start, start + u64::try_from(needle.len()).unwrap())
    };
    assert_eq!(located(&node["node_id"]), [span(atom)]);
    assert!(located(target(bound(node, "filter"))).contains(&span("e.w = 0")));
    assert!(located(target(bound(node, "value"))).contains(&span("e.v")));
}

/// The `example/config-version` package's time unit `unit` as the clock's
/// `timestamp_unit`: its FCD identity, the last segment of its node path.
pub(super) fn package_unit(unit: &str) -> String {
    format!("ix://example/config-version/unit/{unit}")
}

/// A unit selecting `example/config-version` (base dimension `Time`, units
/// `s` and `ms`) as `Config`, whose timestamped-event clause `Window` over
/// `e: Sample` has `count over {window} >= 1` under `always[0,3]`, after
/// `declarations`.
pub(super) fn package_window(declarations: &str, window: &str) -> String {
    unit(
        TIMESTAMPED,
        &format!(
            "{declarations}record Sample {{ v: Int[0, 9]; }}\n\
             temporal Window using t over (e: Sample) clock \"events\" on origin \
             {{ always[0,3] (count over {window} >= 1) }}"
        ),
    )
}

/// A timestamped unit selecting `example/config-version` as `Config` with the
/// record `Sample` and `clauses` over it.
pub(super) fn sample_clauses(clauses: &str) -> String {
    unit(
        TIMESTAMPED,
        &format!("record Sample {{ v: Int[0, 9]; }}\n{clauses}"),
    )
}

/// `text` checked with each clause's clock in `timestamp_unit`, given to S3 as
/// the spine gives it, then emitted with those clocks selected.
pub(super) fn emit_with_clock(
    text: &str,
    timestamp_unit: &str,
) -> Result<Result<Value, EmitRefusal>, Vec<fsl_semantics::check::SemanticCheckRefusal>> {
    let document = super::timed_source::package_units_document();
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let assembled =
        || assemble_with_models(text.as_bytes(), &packages).expect("the unit assembles");
    let probe = assembled()
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the clause checks without a clock: {refusals:?}"));
    let spans: Vec<_> = probe
        .checked()
        .temporal_clauses()
        .iter()
        .map(|temporal| crate::emit::tests::temporal_span(&probe, temporal))
        .collect();
    assert!(!spans.is_empty(), "the unit has a clause");
    let declarations = assembled().with_clock_units(
        spans
            .iter()
            .map(|span| fsl_semantics::check::ClockUnitSelection {
                declaration_span: *span,
                clock: (&clock_in(timestamp_unit)).into(),
            })
            .collect(),
    );
    let mut owner =
        crate::UseEmissionBudget::new(EmitLimits::fixture(), &filament_exact::Cancel::new());
    let graph = owner
        .check_source(
            declarations,
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            false,
        )
        .map_err(|refusal| match refusal {
            fsl_semantics::check::SourcePreparedCheckRefusal::Check(refusals) => refusals,
            fsl_semantics::check::SourcePreparedCheckRefusal::Source(refusal) => {
                panic!("fixture source preparation is funded: {refusal:?}")
            }
        })?;
    let selections: Vec<_> = spans
        .iter()
        .map(|span| {
            crate::emit::temporal_clock_selection(
                graph.source().clone(),
                *span,
                clock_in(timestamp_unit),
            )
        })
        .collect();
    Ok(emit_selected(
        &crate::link_prepared(graph, owner).expect("source owner links"),
        &selections,
        crate::EmitLimits::fixture(),
    )
    .map(|emission| wire(&emission)))
}

/// FR-337 "Aggregate formula emission" item 7, FSpec FR-370: a `duration`
/// window's `lower` and `upper` are quantity literals of the clause's clock
/// unit node, `["scalar_type", "unit", T]` with `T` the selected
/// `timestamp_unit`, both bounds converted exactly to it whatever units they
/// are written in; the model-owned clock unit node is written with an empty
/// body, its model owner and a `generated` occurrence.
#[trace("TC-1267", "FR-337-AC-15")]
#[test]
fn a_duration_window_converts_both_bounds_to_the_selected_clock_unit() {
    let cases = [
        ("past[0 Config::s, 300000 Config::ms]", "ms", "0", "300000"),
        ("past[0 Config::s, 300000 Config::ms]", "s", "0", "300"),
        ("past[0 Config::ms, 300 Config::s]", "ms", "0", "300000"),
        ("past[1 Config::ms, 1 Config::s]", "s", "1/1000", "1"),
    ];
    for (window, clock, lower, upper) in cases {
        let clock_unit = package_unit(clock);
        let wire = emit_with_clock(&package_window("", window), &clock_unit)
            .unwrap_or_else(|refusals| panic!("{window}: {refusals:?}"))
            .unwrap_or_else(|refusal| panic!("{window} under {clock}: {refusal:?}"));
        let node = aggregate(&wire);
        let path = json!(["scalar_type", "unit", clock_unit]);
        for (name, expected) in [("lower", lower), ("upper", upper)] {
            let bound = bound(node, name);
            assert_eq!(bound["value_kind"], "quantity", "{window} {name}");
            assert_eq!(bound["value"], expected, "{window} under {clock}: {name}");
            assert_eq!(
                bound["type"]["path"], path,
                "{window} under {clock}: {name}"
            );
        }
        // The clock unit's model-owned closure: the unit itself, its `Time`
        // dimension and, for `ms`, the `s` it is defined over.
        let time = "ix://example/config-version/dimension/Time";
        let mut closure = vec![("unit", clock_unit.clone()), ("dimension", time.to_owned())];
        if clock == "ms" {
            closure.push(("unit", package_unit("s")));
        }
        for (form, identity) in closure {
            let path = json!(["scalar_type", form, identity]);
            let [written] = nodes(&wire)
                .iter()
                .filter(|candidate| candidate["node_id"]["path"] == path)
                .collect::<Vec<_>>()[..]
            else {
                panic!("{window} under {clock}: one {form} node {identity}");
            };
            assert_eq!(written["semantic_form"], form, "{identity}");
            assert_eq!(written["owner"]["kind"], "model", "{identity}");
            assert_eq!(written["owner"]["node"], identity.as_str());
            assert_eq!(
                written["body"],
                json!({"term": "aggregate", "members": []}),
                "{identity}"
            );
            assert_eq!(written["occurrences"][0]["role"], "generated", "{identity}");
        }
    }
}

/// FR-194, FSpec FR-370: a `duration` bound that does not convert to the
/// selected clock unit is no duration of the clause's clock: a source
/// `Time` unit under a clock in the model package's `Time` (another
/// dimension, no equivalence) refuses `ill_typed`/`unit-mismatch` at S3.
#[trace("TC-629", "FR-194-AC-7")]
#[test]
fn a_duration_bound_of_another_time_dimension_than_the_clock_refuses() {
    let text = package_window(
        "dimension Time;\nunit s : Time = rational(1, 1);\n",
        "past[0 s, 1 s]",
    );
    let refusals = emit_with_clock(&text, &package_unit("ms"))
        .expect_err("a source second is no duration of the package clock");
    let [refusal] = &refusals[..] else {
        panic!("one refusal: {refusals:?}");
    };
    assert_eq!(refusal.cause.code(), fsl_foundation::Code::IllTyped);
    assert_eq!(refusal.cause.cause(), Some("unit-mismatch"));
    // At the lower bound's unit `s`.
    let start = text.find("past[0 s").expect("the window") + "past[0 ".len();
    let fsl_semantics::check::CheckCause::Temporal(cause) = &*refusal.cause else {
        panic!("a temporal refusal: {refusal:?}");
    };
    let fsl_semantics::check::TemporalCause::AggregateWindowKindMismatch { span } = &**cause else {
        panic!("the unit mismatch is an aggregate window-kind cause: {cause:?}");
    };
    assert_eq!(span.start, start);
    assert_eq!(span.end, start + 1);
}

/// The node id path of the one source-owned `scalar_type`/`unit` node of
/// `wire` declared as `name`.
fn source_unit_path(wire: &Value, name: &str) -> Value {
    let found: Vec<&Value> = nodes(wire)
        .iter()
        .filter(|node| {
            node["semantic_form"] == "unit"
                && node["owner"]["kind"] == "source"
                && node["declaration"]["qualified_name"] == json!([name])
        })
        .collect();
    let [node] = found[..] else {
        panic!("one source unit node {name}: {found:#?}");
    };
    node["node_id"]["path"].clone()
}

/// FR-965-AC-1, FR-965-AC-3: a `timestamp_unit` naming a unit the clause's
/// own source declares makes that source-owned unit node the clock unit, so
/// `past[0 ms, 300 s]` emits both bounds typed by it, and no
/// `["scalar_type", "unit", T]` node is written; beside a selected domain
/// package, its FCD identity still selects the model-owned node.
#[trace("TC-2720", "FR-965-AC-1")]
#[trace("TC-2720", "FR-965-AC-3")]
#[test]
fn a_source_declared_time_unit_is_the_clock_unit() {
    let text = timestamped("always[0,3] (quantile 0.5 of e over past[0 ms, 300 s] <= 5 ms)");
    for (clock, lower, upper) in [("ms", "0", "300000"), ("s", "0", "300")] {
        let wire = emit_with_clock(&text, clock)
            .unwrap_or_else(|refusals| panic!("under {clock}: {refusals:?}"))
            .unwrap_or_else(|refusal| panic!("under {clock}: {refusal:?}"));
        let path = source_unit_path(&wire, clock);
        let node = aggregate(&wire);
        for (name, expected) in [("lower", lower), ("upper", upper)] {
            let bound = bound(node, name);
            assert_eq!(bound["value_kind"], "quantity", "{clock} {name}");
            assert_eq!(bound["value"], expected, "{clock} {name}");
            assert_eq!(bound["type"]["path"], path, "{clock} {name}");
        }
        assert!(
            nodes(&wire)
                .iter()
                .all(|node| node["node_id"]["path"] != json!(["scalar_type", "unit", clock])),
            "no second node stands for the clock unit {clock}"
        );
    }

    // Beside a selected domain package: the source name selects the source
    // node, the FCD identity the model-owned one.
    let sources = "dimension Time;\nunit s : Time = rational(1, 1);\n\
                   unit ms : Time = rational(1, 1000) * s;\n";
    let wire = emit_with_clock(&package_window(sources, "past[0 ms, 300 s]"), "ms")
        .expect("checks")
        .expect("emits under the source ms");
    let path = source_unit_path(&wire, "ms");
    assert_eq!(bound(aggregate(&wire), "upper")["type"]["path"], path);
    let model = package_unit("ms");
    let wire = emit_with_clock(
        &package_window(sources, "past[0 Config::ms, 300 Config::s]"),
        &model,
    )
    .expect("checks")
    .expect("emits under the model ms");
    assert_eq!(
        bound(aggregate(&wire), "upper")["type"]["path"],
        json!(["scalar_type", "unit", model])
    );
}

/// FR-965-AC-2: a `timestamp_unit` naming no unit, or a unit of a dimension
/// other than `Time`, refuses with FR-933's cause `unknown-clock-unit` or
/// `clock-unit-dimension`, naming the clock and the unit, with no package.
#[trace("TC-2720", "FR-965-AC-2")]
#[test]
fn a_timestamp_unit_naming_no_time_unit_refuses() {
    let formula = "always[0,3] (quantile 0.5 of e over past[0 ms, 300 s] <= 5 ms)";
    let length = timestamped(formula).replace(
        "dimension Time;\n",
        "dimension Time;\ndimension Length;\nunit m : Length = rational(1, 1);\n",
    );
    for (text, clock, cause) in [
        (timestamped(formula), "us", "unknown-clock-unit"),
        (length, "m", "clock-unit-dimension"),
    ] {
        let refused = match emit_with_clock(&text, clock) {
            Ok(Ok(_)) => panic!("{clock}: no clock unit node, no package"),
            Ok(Err(refusal)) => format!("{refusal:?}"),
            // The refusal's FR-933 cause tag, the clock it names and the
            // unit its fault carries.
            Err(refusals) => refusals
                .iter()
                .map(|refusal| match &*refusal.cause {
                    fsl_semantics::check::CheckCause::Temporal(temporal) => match &**temporal {
                        fsl_semantics::check::TemporalCause::ClockSelection {
                            fault,
                            clock,
                            ..
                        } => format!("{} {clock} {fault:?}", fault.tag()),
                        other => format!("{other:?}"),
                    },
                    other => format!("{other:?}"),
                })
                .collect::<Vec<_>>()
                .join("; "),
        };
        assert!(refused.contains(cause), "{clock}: {refused}");
        assert!(refused.contains("events"), "names the clock: {refused}");
        assert!(refused.contains(clock), "{clock}: {refused}");
    }
}
