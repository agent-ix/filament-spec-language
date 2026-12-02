// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-230: S3 checks a timed model's clocks, guards, resets, time
//! invariants and urgency. The fixture is ADR-026 §11's `Rpc` call, as a
//! domain package object type `Call` whose clocks are package fields typed
//! `ix://filament/native/Clock`, with the guards and resets written as the
//! unit's own state clauses.

use filament_checked::node::NodeKind;
use filament_exact::{Integer, Rational, ValueType};
use filament_semantic_value::checking::CheckMode;
use fsl_foundation::diagnostic::Code;
use fsl_semantics::check::{
    AggregateTerm, BodyTerm, CheckCause, CheckedNode, CheckingLimitKind, ClockOp,
    MeasureObligation, SemanticCheckRefusal, StatePredicate, TemporalCause, TimeSourceKind,
    TimedModel,
};
use fsl_semantics::model::intake::meaning;
use fsl_semantics::CheckedGraph;
use ix_trace_rs::trace;
use serde_json::{json, Value};

mod behavior_boundaries;
mod recursive_readings;

use crate::model_operations::{
    admit_and_assemble_with_profiles, config_unit_with_profiles, operation,
    version_number_value_type, wire_construct, wire_envelope, wire_field, wire_type,
};

pub(super) const PACKAGE: &str = "example/config-version";
pub(super) const TEMPORAL: &str = "profile t = \"filament.temporal.complete/v1\";\n";
pub(super) const UNITS: &str = "dimension Time;\nunit s : Time = rational(1, 1);\n\
                     unit ms : Time = rational(1, 1000) * s;\n";

pub(super) fn call(member: &str) -> String {
    format!("ix://{PACKAGE}/Call/{member}")
}

/// A field of `Call`; a clock is typed `Clock` and, as FCD admits it,
/// non-unique.
pub(super) fn field(name: &str, type_ref: &str) -> Value {
    let mut field = wire_field(&call(name), name, type_ref, "required", 1);
    if type_ref == "ix://filament/native/Clock" {
        field["multiplicity"]["unique"] = json!(false);
    }
    field
}

/// An operation of `Call` writing `modifies`.
pub(super) fn call_operation(name: &str, modifies: &[&str]) -> Value {
    let mut operation = operation(
        name,
        json!([]),
        None,
        json!({
            "modifies": modifies.iter().map(|field| call(field)).collect::<Vec<_>>(),
            "creates": [],
            "deletes": [],
        }),
    );
    operation["identity"] = json!(call(name));
    operation
}

/// `Call` with Boolean `waiting`, `inflight`, `late` and `ready`, the bound
/// integer `n`, the clocks `clocks`, and the operations `send` (writing
/// `waiting`, `inflight`, `late` and `x`), `reply`, `timeout` and `bump`
/// (writing `n` and `x`), over the population `calls`.
pub(super) fn rpc_document(clocks: &[&str]) -> Vec<u8> {
    rpc_document_with(clocks, false)
}

/// [`rpc_document`], with a record value type `Probe` holding a Boolean
/// `x` when `probe` holds.
pub(super) fn rpc_document_with(clocks: &[&str], probe: bool) -> Vec<u8> {
    let (number_construct, number_type, number) = version_number_value_type();
    let boolean = "ix://filament/native/Boolean";
    let mut fields = vec![
        field("waiting", boolean),
        field("inflight", boolean),
        field("late", boolean),
        field("ready", boolean),
        field("n", &number),
    ];
    fields.extend(
        clocks
            .iter()
            .map(|clock| field(clock, "ix://filament/native/Clock")),
    );
    let call_type = format!("ix://{PACKAGE}/Call");
    let mut types = json!([
        number_type,
        wire_type(
            &call_type,
            "object_type",
            json!({
                "supertypes": [],
                "fields": fields,
                "operations": [
                    call_operation("send", &["waiting", "inflight", "late", "x"]),
                    call_operation("reply", &["inflight", "late", "waiting"]),
                    call_operation("timeout", &["waiting"]),
                    call_operation("bump", &["n", "x"]),
                ],
                "relationships": [],
            }),
        ),
    ]);
    if probe {
        let probe_type = format!("ix://{PACKAGE}/Probe");
        let x = format!("{probe_type}/x");
        types.as_array_mut().expect("types").push(wire_type(
            &probe_type,
            "value_record",
            json!({"fields": [wire_field(&x, "x", boolean, "required", 1)]}),
        ));
    }
    let population = format!("ix://{PACKAGE}/calls");
    let populations = json!([{
        "identity": population.clone(),
        "displayName": population.clone(),
        "kind": {"module": PACKAGE, "name": "population"},
        "members": [call_type],
        "extent": "closed",
        "origin": {
            "generated": {
                "generatorIdentity": population.clone(),
                "generatorVersion": "1.0.0",
                "inputIdentities": [population],
            }
        },
    }]);
    let mut constructs = json!([
        wire_construct("object_type", meaning::OBJECT_TYPE, json!({})),
        wire_construct("population", meaning::POPULATION, json!({})),
        number_construct,
    ]);
    if probe {
        constructs
            .as_array_mut()
            .expect("constructs")
            .push(wire_construct(
                "value_record",
                meaning::RECORD_VALUE_TYPE,
                json!({}),
            ));
    }
    wire_envelope(constructs, types, populations)
        .to_string()
        .into_bytes()
}

/// `rpc_document` with a second checked object type and population, to exercise
/// explicit timed-root selection without narrowing the selected model.
fn rpc_with_server_document(clocks: &[&str]) -> Vec<u8> {
    let mut document: Value =
        serde_json::from_slice(&rpc_document(clocks)).expect("RPC model JSON");
    let server = format!("ix://{PACKAGE}/Server");
    let servers = format!("ix://{PACKAGE}/servers");
    let mut server_send = call_operation("send", &[]);
    server_send["identity"] = json!(format!("{server}/send"));
    document["types"]
        .as_array_mut()
        .expect("types")
        .push(wire_type(
            &server,
            "object_type",
            json!({
                "supertypes": [],
                "fields": [wire_field(&format!("{server}/ready"), "ready", "ix://filament/native/Boolean", "required", 1)],
                "operations": [server_send],
                "relationships": [],
            }),
        ));
    document["populations"]
        .as_array_mut()
        .expect("populations")
        .push(json!({
            "identity": servers.clone(),
            "displayName": servers.clone(),
            "kind": {"module": PACKAGE, "name": "population"},
            "members": [server],
            "extent": "closed",
            "origin": {"generated": {
                "generatorIdentity": servers.clone(),
                "generatorVersion": "1.0.0",
                "inputIdentities": [servers],
            }},
        }));
    serde_json::to_vec(&document).expect("serializes")
}

/// ADR-026 §11's `Rpc` members, in the unit's own spelling, under `time`.
fn rpc(time: &str) -> String {
    format!(
        "{UNITS}{time}\n\
         pre SendIdle using v on Config::Call::send {{ not self.waiting }}\n\
         post Send using v on Config::Call::send {{ \
             self.waiting and self.inflight and not self.late and self.x = 0 ms }}\n\
         pre Reply using v on Config::Call::reply {{ self.inflight and self.x >= 1 ms }}\n\
         pre Timeout using v on Config::Call::timeout {{ self.waiting and self.x >= 3 ms }}\n\
         time invariant ServerDeadline when {{ self.inflight }} {{ self.x <= 3 ms }}\n\
         time invariant ClientDeadline when {{ self.waiting }} {{ self.x <= 3 ms }}\n"
    )
}

pub(super) fn check(
    document: &[u8],
    body: &str,
) -> Result<CheckedGraph, Vec<SemanticCheckRefusal>> {
    admit_and_assemble_with_profiles(document, TEMPORAL, body)
        .expect("S2 builds every timed form")
        .with_unwritten_timed_members()
        .check(
            CheckMode::Linked,
            filament_semantic_value::checking::CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
}

pub(super) fn timed(graph: &CheckedGraph) -> &TimedModel {
    graph.timed_model("Config").expect("a timed model")
}

/// FSpec FR-415's explicit owner selects the timed root while retaining the
/// rest of the selected package, and names errors at the owner segment.
#[trace(
    "FSpec-FR-415-AC-29",
    "FSpec-FR-415-AC-30",
    "FSpec-FR-415-AC-31",
    "FR-230-AC-73",
    "FR-230-AC-74",
    "FR-230-AC-75",
    "FR-230-AC-76"
)]
#[test]
fn explicit_timed_owner_selects_root_and_checks_owner_context() {
    let document = rpc_with_server_document(&["x"]);
    let body = format!(
        "{UNITS}time Config::Call dense unit ms;\n\
         time invariant Bounded when {{ true }} {{ self.x <= 3 ms }}\n"
    );
    let graph = check(&document, &body)
        .unwrap_or_else(|refusals| panic!("the explicit object root checks: {refusals:?}"));
    let model = timed(&graph);
    assert_eq!(graph.time_sources()[0].model_node, *model.model_node());
    assert_eq!(model.invariants().len(), 1);

    for (time, expected_code, expected_tag, expected_text) in [
        (
            "time Config dense unit ms;",
            Code::AmbiguousDeclaration,
            "ambiguous-name",
            "Config",
        ),
        (
            "time Config::Missing dense unit ms;",
            Code::MissingDeclaration,
            "missing-name",
            "Missing",
        ),
        (
            "time Config::VersionNumber dense unit ms;",
            Code::IllTyped,
            "type-mismatch",
            "VersionNumber",
        ),
    ] {
        let (cause, located) = refused(&document, &format!("{UNITS}{time}\n"));
        assert_eq!(
            (cause.code(), cause.tag(), located.as_str()),
            (expected_code, expected_tag, expected_text),
            "{time}"
        );
    }

    let (foreign_text, foreign_checked) =
        check_with_other(&format!("{UNITS}time Config::Server dense unit ms;\n"));
    assert_eq!(
        located(&foreign_text, foreign_checked),
        (Code::IllTyped, "type-mismatch", "Server".to_owned()),
        "an object type in another selected model cannot own Config's timed root"
    );

    let tick_document = String::from_utf8(rpc_with_server_document(&["x"]))
        .expect("the tick fixture is UTF-8")
        .replace("ix://filament/native/Clock", "ix://filament/native/Boolean")
        .into_bytes();
    let tick = format!("{UNITS}time Config::Call tick Config::Call::send period 1 ms unit ms;\n");
    let tick_graph = check(&tick_document, &tick).unwrap_or_else(|refusals| {
        panic!("the explicit root's tick operation resolves: {refusals:?}")
    });
    assert_eq!(
        tick_graph.time_sources()[0].model_node,
        *timed(&tick_graph).model_node()
    );
    assert!(tick_graph.time_sources()[0].tick_operation_anchor.is_some());
    assert!(matches!(
        &tick_graph.time_sources()[0].source,
        TimeSourceKind::Tick { .. }
    ));

    let wrong_owner =
        format!("{UNITS}time Config::Call tick Config::Server::send period 1 ms unit ms;\n");
    let (cause, located) = refused(&tick_document, &wrong_owner);
    assert_eq!(
        (cause.code(), cause.tag(), located.as_str()),
        (
            Code::MissingDeclaration,
            "missing-name",
            "Config::Server::send"
        )
    );
}

pub(super) fn exact(numerator: i64, denominator: i64) -> Rational {
    Rational::new(Integer::from(numerator), Integer::from(denominator)).expect("a rational")
}

/// The one timed refusal of `body` over `document`, with the text it is
/// located at.
pub(super) fn refused(document: &[u8], body: &str) -> (TemporalCause, String) {
    let refusals = check(document, body).expect_err("the timed member is refused");
    let [refusal] = refusals.as_slice() else {
        panic!("one refusal expected: {refusals:?}");
    };
    let CheckCause::Temporal(cause) = refusal.cause.as_ref() else {
        panic!("a timed refusal expected: {refusal:?}");
    };
    let (text, _) = config_unit_with_profiles(document, TEMPORAL, body);
    let span = cause.span();
    ((**cause).clone(), text[span.start..span.end].to_owned())
}

/// The model attributes `node` reads, by name, in ascending order.
fn attributes(node: CheckedNode<'_>) -> Vec<String> {
    let mut names = Vec::new();
    let mut pending = vec![node];
    while let Some(node) = pending.pop() {
        if let NodeKind::Attribute { field, .. } = node.kind() {
            names.push(field.name.clone());
        }
        pending.extend(node.children());
    }
    names.sort();
    names.dedup();
    names
}

/// Part of FR-230-AC-1 and of FR-230-AC-8 (TC-685): `Rpc` under `time dense
/// unit ms` checks, from a unit whose header selects the temporal layer, to
/// a dense source, the one clock `Call.x`, the two time invariants bounding
/// `x` by 3, `send`'s reset of `x` to 0 and `reply`'s guard with its one
/// convex part `x >= 1` beside the data predicate `self.inflight`, which no
/// longer reads the clock. Not covered: AC-1's S2 forms and the `s` unit's
/// package identity (S4); AC-8's E3 resolution and AC-7's refusals for the
/// unit with no header.
#[trace("TC-685")]
#[test]
fn rpc_checks_to_its_clocks_guards_resets_and_invariants() {
    let graph = check(&rpc_document(&["x"]), &rpc("time Config dense unit ms;"))
        .expect("Rpc checks under the timed facet");
    assert!(matches!(
        graph.time_sources()[0].source,
        TimeSourceKind::Dense
    ));
    assert_eq!(graph.time_sources()[0].unit, "ms");
    let model = timed(&graph);
    let names: Vec<&str> = model.clocks().iter().map(|clock| clock.name()).collect();
    assert_eq!(names, ["x"]);
    let x = model.clocks()[0].clone();

    let invariants: Vec<_> = model
        .invariants()
        .iter()
        .map(|invariant| {
            let [bound] = invariant.bounds() else {
                panic!("one bound");
            };
            (
                invariant.name(),
                model.clock(bound.clock()).expect("a clock").name(),
                bound.op(),
                bound.bound().clone(),
            )
        })
        .collect();
    assert_eq!(
        invariants,
        [
            ("ServerDeadline", "x", ClockOp::LessOrEqual, exact(3, 1)),
            ("ClientDeadline", "x", ClockOp::LessOrEqual, exact(3, 1)),
        ]
    );

    let [send] = model.resets() else {
        panic!("one postcondition resets a clock");
    };
    assert_eq!(send.clause(), "Send");
    assert_eq!(send.operation().declaration.name(), "send");
    let [reset] = send.resets() else {
        panic!("send resets one clock");
    };
    assert_eq!(model.clock(reset.clock()), Some(&x));
    assert_eq!(reset.value(), &exact(0, 1));

    let guards: Vec<_> = model
        .guards()
        .iter()
        .map(|guard| (guard.clause(), guard.operation().declaration.name()))
        .collect();
    assert_eq!(guards, [("Reply", "reply"), ("Timeout", "timeout")]);
    let [part] = model.guards()[0].parts() else {
        panic!("reply's guard has one convex part");
    };
    assert_eq!(
        attributes(
            part.data()
                .expect("the part keeps `self.inflight`")
                .body()
                .expect("the checked source guard retains its body")
        ),
        ["inflight"]
    );
    let [constraint] = part.clocks() else {
        panic!("one clock constraint");
    };
    assert_eq!(
        (constraint.op(), constraint.bound()),
        (ClockOp::GreaterOrEqual, &exact(1, 1))
    );
    // The data reading of the clause no longer reads the clock.
    assert_eq!(
        attributes(graph.state_clause("Reply").expect("Reply checks").body()),
        ["inflight"]
    );
}

/// The nodes of `node` and below, in pre-order.
fn descendants(node: CheckedNode<'_>) -> Vec<CheckedNode<'_>> {
    let mut out = vec![node];
    for child in node.children() {
        out.extend(descendants(child));
    }
    out
}

/// A second model alias `Other` of the unit, selecting a package that
/// declares the population `jobs`: the unit text and its check.
fn check_with_other(body: &str) -> (String, Result<CheckedGraph, Vec<SemanticCheckRefusal>>) {
    let config = rpc_document(&["x"]);
    // The `Call` package under another identity, with its population named
    // `jobs` and no clock, so that `Other` needs no time source.
    let mut jobs: Value = serde_json::from_str(
        &String::from_utf8(rpc_with_server_document(&[]))
            .expect("JSON")
            .replace("example/config-version", "example/jobs")
            .replace("/calls", "/jobs"),
    )
    .expect("JSON");
    for operation in jobs["types"][1]["operations"]
        .as_array_mut()
        .expect("operations")
    {
        operation["frame"]["modifies"]
            .as_array_mut()
            .expect("modifies")
            .retain(|field| !field.as_str().is_some_and(|field| field.ends_with("/x")));
    }
    let jobs = jobs.to_string().into_bytes();
    let packages =
        fsl_semantics::model::intake::package_input([config.as_slice(), jobs.as_slice()])
            .expect("both packages admit");
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         {TEMPORAL}\
         model Config = {PACKAGE:?};\n\
         model Other = \"example/jobs\";\n\
         {body}\n"
    );
    let built = crate::model_operations::parse_and_build(&unit);
    let models = fsl_semantics::model::intake::admit_unit(
        &built.selections().models,
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
    )
    .expect("I1 admits both packages")
    .with_parsed_operation_clauses(|text| {
        fsl_forms::parse_clause_text(
            &fsl_cst::ParserContext::new(),
            text,
            fsl_cst::Limits::default(),
        )
    })
    .expect("kept clauses parse");
    let raw = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("test", "tc-1334"),
        "unit.native",
        unit.as_bytes(),
        fsl_cst::Limits::default(),
    )
    .expect("S1 admits the unit")
    .source()
    .reference()
    .clone();
    let checked = fsl_semantics::check::PackageDeclarations::assemble(
        raw,
        crate::TEST_PACKAGE_NAME.to_owned(),
        built,
        models,
        Vec::new(),
    )
    .expect("the unit assembles")
    .with_unwritten_timed_members()
    .check(
        CheckMode::Linked,
        filament_semantic_value::checking::CheckingLimits::default(),
        &crate::reward_evaluator::ZeroRewardEvaluator,
    );
    (unit, checked)
}

/// The code, tag and located text of the one refusal of `checked`.
fn located(
    unit: &str,
    checked: Result<CheckedGraph, Vec<SemanticCheckRefusal>>,
) -> (Code, &'static str, String) {
    let refusals = checked.expect_err("refused, so no TimedModel");
    let [refusal] = refusals.as_slice() else {
        panic!("one refusal expected: {refusals:?}");
    };
    let CheckCause::Temporal(cause) = refusal.cause.as_ref() else {
        panic!("a timed refusal expected: {refusal:?}");
    };
    let span = cause.span();
    (
        cause.code(),
        cause.tag(),
        unit[span.start..span.end].to_owned(),
    )
}

/// FR-230-AC-58 / TC-1334: a time invariant or `urgent when` predicate names
/// the timed model's own population, typed `Population<Call>` with a
/// `Set<Reference<Call>>` domain, read at `current`, with `calls` its only
/// population domain; another alias's population, a population as an
/// operand and a population-quantified time invariant body refuse.
#[trace("TC-1334", "FR-230-AC-58")]
#[test]
fn timed_predicates_name_the_models_own_population() {
    for predicate in [
        "time invariant HasCalls when { forall(c in Config::calls : c.inflight) } { self.x <= 1 ms }\n",
        "urgent CallsExist when { exists(c in Config::calls : c.waiting) };\n",
        "time invariant AllCalls when { \
         exists(c in allInstances<Config::Call>(Config::calls) : c.inflight) } { self.x <= 1 ms }\n",
        "urgent Known when { present(lookup<Config::Call>(Config::calls, self) absent empty) };\n",
        "time invariant Counted when { count(c in Config::calls where c.waiting) < 2 } { self.x <= 1 ms }\n",
        "urgent Summed when { sum(c in Config::calls : c.n) > 0 };\n",
        "urgent Both when { exists(c in Config::calls : c.waiting) and \
         present(lookup<Config::Call>(Config::calls, self) absent empty) };\n",
    ] {
        let body = format!("{}{}", rpc("time Config dense unit ms;"), predicate);
        let graph = check(&rpc_document(&["x"]), &body)
            .unwrap_or_else(|refusals| panic!("`{predicate}` checks: {refusals:?}"));
        let model = timed(&graph);
        let alternatives = if predicate.starts_with("urgent") {
            match model.urgency().last() {
                Some(fsl_semantics::check::Urgency::When { alternatives, .. }) => alternatives,
                other => panic!("an `urgent when`: {other:?}"),
            }
        } else {
            model.invariants().last().expect("an invariant").alternatives()
        };
        let [alternative] = alternatives else {
            panic!("one alternative");
        };
        let nodes = descendants(alternative.predicate().body()
            .expect("the checked source alternative retains its body"));
        let reads: Vec<_> = nodes
            .iter()
            .filter_map(|node| match node.kind() {
                NodeKind::NamedPopulation { population, .. } => {
                    Some((population.node.clone(), node.value_type().clone()))
                }
                _ => None,
            })
            .collect();
        assert!(!reads.is_empty(), "`{predicate}` reads the population");
        for (population, value_type) in &reads {
            assert!(population.ends_with("/calls"), "{population}");
            assert!(
                matches!(value_type, ValueType::Population(_)),
                "the operand is a Population<Call>: {value_type:?}"
            );
        }
        for node in &nodes {
            if let ValueType::Collection(collection) = node.value_type() {
                if matches!(node.kind(), NodeKind::AllInstances { .. }) {
                    assert!(
                        matches!(collection.element(), ValueType::Reference(_)),
                        "allInstances is a Set<Reference<Call>>"
                    );
                }
            }
        }
    }

    let (text, checked) = check_with_other(&format!(
        "{}urgent Elsewhere when {{ exists(j in Other::jobs : true) }};\n",
        rpc("time Config dense unit ms;")
    ));
    assert_eq!(
        located(&text, checked),
        (Code::MissingDeclaration, "missing-name", "jobs".to_owned()),
        "another alias's population is missing at its second segment"
    );

    for (predicate, expected) in [
        (
            "urgent Missing when { exists(c in Config::nothing : true) };\n",
            (Code::MissingDeclaration, "missing-name", "nothing"),
        ),
        (
            "urgent Operand when { Config::calls = Config::calls };\n",
            (Code::IllTyped, "operator-ineligible", "Config::calls"),
        ),
        (
            "time invariant Body when { true } { forall(c in Config::calls : c.x <= 3 ms) }\n",
            (Code::InvalidTimedModel, "time-invariant-shape", ""),
        ),
    ] {
        let body = format!("{}{}", rpc("time Config dense unit ms;"), predicate);
        let (text, _) = config_unit_with_profiles(&rpc_document(&["x"]), TEMPORAL, &body);
        let refusals = check(&rpc_document(&["x"]), &body).expect_err("refused, no TimedModel");
        let [refusal] = refusals.as_slice() else {
            panic!("one refusal expected for `{predicate}`: {refusals:?}");
        };
        let CheckCause::Temporal(cause) = refusal.cause.as_ref() else {
            panic!("a timed refusal expected: {refusal:?}");
        };
        let (code, tag) = (cause.code(), cause.tag());
        let span = cause.span();
        let first = text[span.start..span.end].to_owned();
        assert_eq!((code, tag), (expected.0, expected.1), "`{predicate}`");
        if !expected.2.is_empty() {
            assert_eq!(first, expected.2, "`{predicate}` is located at its name");
        }
    }

    // Self-only predicates and a population-reading precondition still check.
    let body = format!(
        "{}{}{}",
        rpc("time Config dense unit ms;"),
        "time invariant SelfOnly when { self.inflight } { self.x <= 3 ms }\n\
         urgent SelfUrgent when { self.waiting };\n",
        "pre UsesCalls using v on Config::Call::reply { forall(c in Config::calls : true) }\n"
    );
    let graph = check(&rpc_document(&["x"]), &body)
        .expect("self-only timed predicates and a population-reading precondition check");
    let model = timed(&graph);
    assert_eq!(model.invariants().len(), 3);
    assert_eq!(model.urgency().len(), 1);
}

/// FR-230-AC-61 / TC-1334: a time invariant or `urgent when` in a model
/// whose populations cover no object type refuses `missing-name`, and one
/// covering `Call` by two populations or two object types refuses
/// `ambiguous-name`, at the declaration whether or not it names a
/// population.
#[trace("TC-1334", "FR-230-AC-61")]
#[test]
fn a_timed_model_without_exactly_one_population_refuses() {
    let boolean = "ix://filament/native/Boolean";
    let archive = format!("ix://{PACKAGE}/archive");
    let server = format!("ix://{PACKAGE}/Server");
    let servers = format!("ix://{PACKAGE}/servers");
    let variants = |document: Vec<u8>| {
        let json: Value = serde_json::from_slice(&document).expect("JSON");
        let mut none = json.clone();
        none["populations"] = json!([]);
        let mut two_populations = json.clone();
        let mut second = json["populations"][0].clone();
        second["identity"] = json!(archive);
        second["displayName"] = json!(archive);
        second["origin"]["generated"]["generatorIdentity"] = json!(archive);
        second["origin"]["generated"]["inputIdentities"] = json!([archive]);
        two_populations["populations"]
            .as_array_mut()
            .expect("populations")
            .push(second);
        let mut two_types = json;
        let mut population = two_types["populations"][0].clone();
        population["identity"] = json!(servers);
        population["displayName"] = json!(servers);
        population["members"] = json!([server]);
        population["origin"]["generated"]["generatorIdentity"] = json!(servers);
        population["origin"]["generated"]["inputIdentities"] = json!([servers]);
        two_types["populations"]
            .as_array_mut()
            .expect("populations")
            .push(population);
        two_types["types"]
            .as_array_mut()
            .expect("types")
            .push(wire_type(
                &server,
                "object_type",
                json!({
                    "supertypes": [],
                    "fields": [wire_field(&format!("{server}/x"), "x", boolean, "required", 1)],
                    "operations": [],
                    "relationships": [],
                }),
            ));
        [
            ("none", none, Code::MissingDeclaration, "missing-name"),
            (
                "two populations",
                two_populations,
                Code::AmbiguousDeclaration,
                "ambiguous-name",
            ),
            (
                "two object types",
                two_types,
                Code::AmbiguousDeclaration,
                "ambiguous-name",
            ),
        ]
    };
    for declaration in [
        "time invariant D when { true } { self.x <= 1 ms }",
        "urgent D when { exists(c in Config::calls : true) };",
    ] {
        let body = format!("{UNITS}time Config dense unit ms;\n{declaration}\n");
        let (text, _) = config_unit_with_profiles(&rpc_document(&["x"]), TEMPORAL, &body);
        for (case, document, code, tag) in variants(rpc_document(&["x"])) {
            let refusals = check(&document.to_string().into_bytes(), &body)
                .expect_err("refused, so no TimedModel");
            let [refusal] = refusals.as_slice() else {
                panic!("one refusal for {case}: {refusals:?}");
            };
            let CheckCause::Temporal(cause) = refusal.cause.as_ref() else {
                panic!("a timed refusal for {case}: {refusal:?}");
            };
            let span = cause.span();
            assert_eq!(
                (cause.code(), cause.tag()),
                (code, tag),
                "{case}: `{declaration}`"
            );
            // Two object types are refused earlier, at the model's `time`
            // declaration, which names an ambiguous timed model.
            let expected = if case == "two object types" {
                "Config"
            } else {
                declaration
            };
            assert_eq!(
                &text[span.start..span.end],
                expected,
                "{case}: `{declaration}`"
            );
        }
    }
}

/// Part of FR-230-AC-1 (TC-685): under `time dense unit s`, `reply`'s bound
/// `1 ms` converts to `1/1000`. Not covered: the `s` unit's package identity
/// differing from `ms`'s, which S4 emits.
#[trace("TC-685")]
#[test]
fn a_bound_converts_exactly_to_the_model_unit() {
    let graph = check(&rpc_document(&["x"]), &rpc("time Config dense unit s;"))
        .expect("Rpc checks in seconds");
    let model = timed(&graph);
    let [part] = model.guards()[0].parts() else {
        panic!("one convex part");
    };
    assert_eq!(part.clocks()[0].bound(), &exact(1, 1000));
    assert_eq!(model.resets()[0].resets()[0].value(), &exact(0, 1));
}

/// FR-230-AC-4's S3 half (TC-685 step 4): `(x < 1 or x > 2) and
/// self.ready` is two convex parts, `x < 1` and `x > 2`, each with the data
/// predicate `self.ready`. The S2 forms are `fsl-forms`' `time_forms` test
/// and the 6,400 clock places with the `10^40 ms` constant `fsl-eval`'s
/// `timed_subject` test.
#[trace("TC-685", "FR-230-AC-4")]
#[test]
fn a_disjunctive_guard_splits_into_convex_parts() {
    let body = format!(
        "{UNITS}time Config dense unit ms;\n\
         pre Bump using v on Config::Call::bump {{ \
             (self.x < 1 ms or self.x > 2 ms) and self.ready }}\n"
    );
    let graph = check(&rpc_document(&["x"]), &body).expect("the guard checks");
    let [guard] = timed(&graph).guards() else {
        panic!("one guard");
    };
    let parts: Vec<_> = guard
        .parts()
        .iter()
        .map(|part| {
            let [constraint] = part.clocks() else {
                panic!("one constraint per part");
            };
            (
                attributes(
                    part.data()
                        .expect("a data predicate")
                        .body()
                        .expect("the checked source predicate retains its body"),
                ),
                constraint.op(),
                constraint.bound().clone(),
            )
        })
        .collect();
    assert_eq!(
        parts,
        [
            (vec!["ready".to_owned()], ClockOp::Less, exact(1, 1)),
            (vec!["ready".to_owned()], ClockOp::Greater, exact(2, 1)),
        ]
    );
}

/// FR-230-AC-4 (TC-685 step 4): 64 package clock fields are 64 clocks of
/// `Call`, and a `10^40 ms` constant checks exactly. The 6,400 places over
/// 100 objects are `fsl-eval`'s `timed_subject` test.
#[trace("TC-685", "FR-230-AC-4")]
#[test]
fn many_clocks_and_a_huge_constant_check() {
    let names: Vec<String> = (0..64).map(|index| format!("c{index:02}")).collect();
    let mut clocks: Vec<&str> = names.iter().map(String::as_str).collect();
    clocks.push("x");
    let huge = format!("1{} ms", "0".repeat(40));
    let body = format!(
        "{UNITS}time Config dense unit ms;\n\
         pre Bump using v on Config::Call::bump {{ self.x <= {huge} }}\n"
    );
    let graph = check(&rpc_document(&clocks), &body).expect("the constant checks");
    let model = timed(&graph);
    assert_eq!(model.clocks().len(), 65);
    let bound = model.guards()[0].parts()[0].clocks()[0].bound().clone();
    let expected = format!("1{}", "0".repeat(40));
    assert_eq!(bound.numerator().to_string(), expected);
}

/// FR-230-AC-4's negative (TC-685 step 4): a guard shape AC-4 admits refuses
/// with a typed cause once one operand is outside it. The exact `10^40 ms`
/// constant negated is a negative constant at its quantity, and a disjunct
/// comparing the clock with another clock is a clock comparison at that
/// comparison.
#[trace("TC-685", "FR-230-AC-4")]
#[test]
fn a_disjunctive_guard_with_an_inadmissible_operand_refuses() {
    let document = rpc_document(&["x", "y"]);
    let huge = format!("1{} ms", "0".repeat(40));
    for (guard, tag, at) in [
        (
            format!("(self.x < 1 ms or self.x > -{huge}) and self.ready"),
            "negative-clock-constant",
            format!("-{huge}"),
        ),
        (
            "(self.x < 1 ms or self.x > self.y) and self.ready".to_owned(),
            "clock-comparison",
            "self.x > self.y".to_owned(),
        ),
    ] {
        let body = format!(
            "{UNITS}time Config dense unit ms;\n\
             pre Bump using v on Config::Call::bump {{ {guard} }}\n"
        );
        let (cause, text) = refused(&document, &body);
        assert_eq!(
            (cause.code(), cause.tag(), text.as_str()),
            (Code::InvalidTimedModel, tag, at.as_str()),
            "{guard}"
        );
    }
}

/// Part of FR-230-AC-2 (TC-685): each ill-formed clock use refuses at its
/// span, a clock read through a path other than `self` and a clock write
/// nested under `implies` among them. Not covered: the duplicate-source,
/// `unit m` and untimed-`urgent when` vectors (other TC-685 tests), and the
/// `time-invariant-shape` vector the grammar does not admit (STD-493).
#[trace("TC-685")]
#[test]
fn ill_formed_clock_uses_refuse_at_their_span() {
    let document = rpc_document(&["x", "y"]);
    let dense = format!("{UNITS}time Config dense unit ms;\n");
    for (clause, tag, at) in [
        (
            "post P using v on Config::Call::bump { self.n = self.x }",
            "clock-read-outside-constraint",
            "self.x",
        ),
        (
            "pre P using v on Config::Call::bump { self.x <= self.y }",
            "clock-comparison",
            "self.x <= self.y",
        ),
        (
            "pre P using v on Config::Call::bump { self.x >= -1 ms }",
            "negative-clock-constant",
            "-1 ms",
        ),
        (
            "post P using v on Config::Call::bump { self.x = self.x + 1 ms }",
            "clock-write",
            "self.x = self.x + 1 ms",
        ),
        (
            "post P using v on Config::Call::bump { self.ready implies self.x = 0 ms }",
            "clock-write",
            "self.x = 0 ms",
        ),
        (
            "pre P using v on Config::Call::bump { \
             forall(o in allInstances<Config::Call>(Config::calls) : o.x <= 1 ms) }",
            "clock-read-outside-constraint",
            "o.x",
        ),
    ] {
        let (cause, text) = refused(&document, &format!("{dense}{clause}\n"));
        assert_eq!(
            (cause.code(), cause.tag(), text.as_str()),
            (Code::InvalidTimedModel, tag, at),
            "{clause}"
        );
    }
}

/// FR-230: a clock read through a binder over `allInstances<Call>` is
/// found on `Call` itself, though another type, the record `Probe`,
/// declares a Boolean field of the same name `x`.
#[trace("TC-685")]
#[test]
fn a_clock_read_is_found_on_its_operands_type() {
    let document = rpc_document_with(&["x"], true);
    let (cause, text) = refused(
        &document,
        &format!(
            "{UNITS}time Config dense unit ms;\n\
             pre P using v on Config::Call::bump {{ \
             forall(o in allInstances<Config::Call>(Config::calls) : o.x <= 1 ms) }}\n"
        ),
    );
    assert_eq!(
        (cause.code(), cause.tag(), text.as_str()),
        (
            Code::InvalidTimedModel,
            "clock-read-outside-constraint",
            "o.x"
        )
    );
}

/// Part of FR-230-AC-2 (TC-685): a clock field under a tick source refuses
/// `clock-without-dense-time` at the time declaration. Not covered: the
/// field's own span, which a package field does not have (STD-493).
#[trace("TC-685")]
#[test]
fn a_clock_under_tick_time_refuses() {
    let body = format!("{UNITS}time Config tick Config::Call::bump period 1 ms unit ms;\n");
    let (cause, text) = refused(&rpc_document(&["x"]), &body);
    assert_eq!(
        (cause.code(), cause.tag(), text.as_str()),
        (
            Code::InvalidTimedModel,
            "clock-without-dense-time",
            "time Config tick Config::Call::bump period 1 ms unit ms;"
        )
    );
}

/// Part of FR-230-AC-2 (TC-685): `urgent` on an operation whose guard reads
/// a clock refuses `urgent-guard-reads-clock` at the declaration; on one
/// whose guard reads none it checks.
#[trace("TC-685")]
#[test]
fn urgency_on_a_clock_guarded_operation_refuses() {
    let document = rpc_document(&["x"]);
    let urgent = "urgent Prompt Config::Call::reply;";
    let (cause, text) = refused(
        &document,
        &format!("{}{urgent}\n", rpc("time Config dense unit ms;")),
    );
    assert_eq!(
        (cause.code(), cause.tag(), text.as_str()),
        (Code::InvalidTimedModel, "urgent-guard-reads-clock", urgent)
    );
    let graph = check(
        &document,
        &format!(
            "{}urgent Eager Config::Call::send;\nurgent Busy when {{ self.inflight }};\n",
            rpc("time Config dense unit ms;")
        ),
    )
    .expect("urgency on an unguarded operation and on a predicate checks");
    assert_eq!(timed(&graph).urgency().len(), 2);
}

/// FR-230 "Clocks and resets": a package clock field of a model with no
/// `time` member that no clause reads refuses `clock-without-dense-time` at
/// the model's declaration, rather than dropping out of the package.
#[trace("TC-685")]
#[test]
fn an_unread_clock_of_an_untimed_model_refuses_at_the_model() {
    let (cause, text) = refused(&rpc_document(&["x"]), UNITS);
    assert_eq!(
        (cause.code(), cause.tag()),
        (Code::InvalidTimedModel, "clock-without-dense-time")
    );
    assert!(text.starts_with("model Config"), "{text}");
}

/// The declared names of the checked package's semantic nodes.
pub(super) fn declared_names(graph: &CheckedGraph) -> Vec<String> {
    graph
        .semantic_graph()
        .nodes()
        .filter_map(|node| {
            let names = node.declaration()?;
            Some(
                names
                    .iter()
                    .map(|name| name.as_str())
                    .collect::<Vec<_>>()
                    .join("::"),
            )
        })
        .collect()
}

/// One constraint of a convex part: its clock's name, comparison and bound.
pub(super) type Bound = (String, ClockOp, Rational);

/// Each convex part of `guard` as its data literals' model attributes, each
/// constraint as its clock's name, comparison and bound.
fn parts(model: &TimedModel, guard: usize) -> Vec<(Vec<String>, Vec<Bound>)> {
    model.guards()[guard]
        .parts()
        .iter()
        .map(|part| {
            (
                part.data()
                    .map(|data| {
                        attributes(
                            data.body()
                                .expect("the checked source predicate retains its body"),
                        )
                    })
                    .unwrap_or_default(),
                part.clocks()
                    .iter()
                    .map(|constraint| {
                        (
                            model
                                .clock(constraint.clock())
                                .expect("a clock")
                                .name()
                                .to_owned(),
                            constraint.op(),
                            constraint.bound().clone(),
                        )
                    })
                    .collect(),
            )
        })
        .collect()
}

const WITHIN: &str = "predicate near using v(c: Clock, b: Quantity<ms>): Boolean { c <= b }\n";

/// Part of FR-230-AC-9 (TC-685 step 11): the clock-reading predicate
/// `near(c: Clock, b: Quantity<ms>)` expands where a precondition calls it:
/// `near(self.x, 3 ms)` is the one constraint `x <= 3` on `Call.x`, and
/// `near(self.x, 3 ms) and near(self.y, 1 ms)` two constraints; the
/// checked package holds no node for `near`. Not covered: the time
/// invariant body `near(self.x, 3 ms)`, which the time invariant grammar
/// (a list of clock bounds) does not admit, and AC-9's name `within`, a
/// reserved word (STD-493).
#[trace("TC-685")]
#[test]
fn a_clock_reading_predicate_expands_in_a_precondition() {
    let body = format!(
        "{UNITS}time Config dense unit ms;\n{WITHIN}\
         pre Near using v on Config::Call::bump {{ near(self.x, 3 ms) }}\n\
         pre Both using v on Config::Call::send {{ near(self.x, 3 ms) and near(self.y, 1 ms) }}\n"
    );
    let graph = check(&rpc_document(&["x", "y"]), &body).expect("the calls expand");
    let model = timed(&graph);
    assert_eq!(
        parts(model, 0),
        [(
            Vec::new(),
            vec![("x".to_owned(), ClockOp::LessOrEqual, exact(3, 1))]
        )]
    );
    assert_eq!(
        parts(model, 1),
        [(
            Vec::new(),
            vec![
                ("x".to_owned(), ClockOp::LessOrEqual, exact(3, 1)),
                ("y".to_owned(), ClockOp::LessOrEqual, exact(1, 1)),
            ]
        )]
    );
    assert!(
        !declared_names(&graph).iter().any(|name| name == "near"),
        "{:?}",
        declared_names(&graph)
    );
}

/// Part of FR-230-AC-9's refusals (TC-685 step 11), each at its span:
/// `near(self.x, self.n)` refuses `clock-bound-not-constant` at the
/// argument; `near(5, 3 ms)` `ill_typed`/`type-mismatch` at `5`; a body
/// `self.n = c` for a clock parameter `c` and `n: Int`
/// `clock-read-outside-constraint` at the clock read; `near(self.x, 3 ms)`
/// in an `invariant` clause `clock-read-outside-constraint` at the call. Not
/// covered: a body that resets `c`, which a predicate body cannot write
/// (STD-493).
#[trace("TC-685")]
#[test]
fn clock_reading_misuses_refuse_at_their_span() {
    let document = rpc_document(&["x", "y"]);
    let dense = format!("{UNITS}time Config dense unit ms;\n{WITHIN}");
    for (declarations, code, tag, at) in [
        (
            "pre P using v on Config::Call::bump { near(self.x, self.n) }",
            Code::InvalidTimedModel,
            "clock-bound-not-constant",
            "self.n",
        ),
        (
            "pre P using v on Config::Call::bump { near(5, 3 ms) }",
            Code::IllTyped,
            "type-mismatch",
            "5",
        ),
        (
            "predicate copies using v(c: Clock): Boolean { self.n = c }",
            Code::InvalidTimedModel,
            "clock-read-outside-constraint",
            "c",
        ),
        (
            "invariant I using v on Config::Call at current { near(self.x, 3 ms) }",
            Code::InvalidTimedModel,
            "clock-read-outside-constraint",
            "near(self.x, 3 ms)",
        ),
    ] {
        let (cause, text) = refused(&document, &format!("{dense}{declarations}\n"));
        assert_eq!(
            (cause.code(), cause.tag(), text.as_str()),
            (code, tag, at),
            "{declarations}"
        );
    }
}

/// Part of FR-230-AC-10 (TC-685 step 12): with `function pick(a: Clock, b:
/// Clock, left: Boolean): Clock { if left then a else b }`, the guard
/// `pick(self.x, self.y, self.ready) >= 1 ms` checks to two convex parts,
/// `x >= 1` with the data predicate `self.ready` and `y >= 1` with
/// `not self.ready`; `function g(): Clock { 0 }` refuses `ill_typed`/
/// `type-mismatch` at the body. `peer_clock(o: Call): Clock { o.peer.x }`
/// is `clock_places::a_clock_through_a_reference_field_is_the_referenced_objects`
/// at S3 and `fsl-eval`'s `a_peer_clock_is_the_clock_of_the_referenced_object`
/// over a universe.
#[trace("TC-685")]
#[test]
fn a_clock_result_function_selects_its_place_by_data() {
    let document = rpc_document(&["x", "y"]);
    let dense = format!("{UNITS}time Config dense unit ms;\n");
    let body = format!(
        "{dense}function pick using v(a: Clock, b: Clock, left: Boolean): Clock pure {{ \
             if left then a else b }}\n\
         pre Picked using v on Config::Call::bump {{ pick(self.x, self.y, self.ready) >= 1 ms }}\n"
    );
    let graph = check(&document, &body).expect("the place expression expands");
    assert_eq!(
        shown_parts(timed(&graph), 0),
        [
            (
                Some("ready".to_owned()),
                vec![("x".to_owned(), ClockOp::GreaterOrEqual, exact(1, 1))]
            ),
            (
                Some("not ready".to_owned()),
                vec![("y".to_owned(), ClockOp::GreaterOrEqual, exact(1, 1))]
            ),
        ]
    );
    let (cause, text) = refused(
        &document,
        &format!("{dense}function g using v(): Clock pure {{ 0 }}\n"),
    );
    assert_eq!(
        (cause.code(), cause.tag(), text.as_str()),
        (Code::IllTyped, "type-mismatch", "0")
    );
}

/// Part of FR-230-AC-14 (TC-685 step 16): in a dense model's unit, a
/// function `f(c: Clock)`, a function `g(): Clock { self.x }`, a record with
/// a `Clock` field, `type Alias = Clock;`, `Option<Clock>` and
/// `Sequence<Clock>` raise no refusal of their own; the record's checked node
/// lists its data field only, and none of the others has a node. Not
/// covered: the package fields `t: Timer` and `ts: Sequence<Timer>` under a
/// tick source or no time source, which need package records with clock
/// fields.
#[trace("TC-685")]
#[test]
fn clock_typed_declarations_raise_no_refusal_of_their_own() {
    let body = format!(
        "{UNITS}time Config dense unit ms;\n\
         predicate f using v(c: Clock): Boolean {{ true }}\n\
         function g using v(): Clock pure {{ self.x }}\n\
         record Timer {{ x: Clock; n: Integer; }}\n\
         type Alias = Clock;\n\
         type Maybe = Option<Clock>;\n\
         type Clocks = Sequence<Clock>;\n"
    );
    let graph = check(&rpc_document(&["x"]), &body).expect("the declarations check");
    let names = declared_names(&graph);
    assert!(names.iter().any(|name| name == "Timer"), "{names:?}");
    for absent in ["f", "g", "Alias", "Maybe", "Clocks"] {
        assert!(
            !names.iter().any(|name| name == absent),
            "{absent}: {names:?}"
        );
    }
    let timer = graph
        .semantic_graph()
        .nodes()
        .find(|node| {
            node.declaration()
                .is_some_and(|path| path.len() == 1 && path[0].as_str() == "Timer")
        })
        .expect("the Timer record node");
    let BodyTerm::Aggregate(AggregateTerm { members, .. }) = timer.body() else {
        panic!("Timer's body is an aggregate: {:?}", timer.body());
    };
    assert_eq!(
        members.len(),
        1,
        "Timer lists its data field n only: {members:?}"
    );
}

/// `node`, a data predicate, written out: each attribute by name, each
/// connective, comparison and arithmetic operator by its variant.
pub(super) fn shown(node: CheckedNode<'_>) -> String {
    let children = node.children();
    let child = |index: usize| children.get(index).copied().map_or_else(String::new, shown);
    match node.kind() {
        NodeKind::Not(_) => format!("not {}", child(0)),
        NodeKind::Connective(connective, ..) => {
            format!("({} {connective:?} {})", child(0), child(1))
        }
        NodeKind::Order(operator, ..) => format!("({} {operator:?} {})", child(0), child(1)),
        NodeKind::Arithmetic(operator, ..) => {
            format!("({} {operator:?} {})", child(0), child(1))
        }
        NodeKind::Attribute { field, .. } => field.name.clone(),
        NodeKind::Field { field, .. } => format!("{}.{}", child(0), field.name()),
        NodeKind::Coerce(..) => child(0),
        NodeKind::Literal(literal) => format!("{literal:?}")
            .chars()
            .filter(char::is_ascii_digit)
            .collect(),
        other => format!("{other:?}")
            .chars()
            .take_while(|c| c.is_alphanumeric())
            .collect(),
    }
}

/// Each convex part of `guard` with its data predicate written out.
pub(super) fn shown_parts(model: &TimedModel, guard: usize) -> Vec<(Option<String>, Vec<Bound>)> {
    model.guards()[guard]
        .parts()
        .iter()
        .map(|part| {
            (
                part.data().map(|data| {
                    shown(
                        data.body()
                            .expect("the checked source predicate retains its body"),
                    )
                }),
                part.clocks()
                    .iter()
                    .map(|constraint| {
                        (
                            model
                                .clock(constraint.clock())
                                .expect("a clock")
                                .name()
                                .to_owned(),
                            constraint.op(),
                            constraint.bound().clone(),
                        )
                    })
                    .collect(),
            )
        })
        .collect()
}

/// FR-230 "Clock-reading declarations" and "Parameters" (TC-685): a
/// clock-reading body expands at its call with each data predicate read at
/// the call site, its parameters replaced by their arguments: `n > 0` of
/// `p(self.x, self.n)` is `self.n > 0` beside `x <= 3`; a nested call's data
/// argument `n + 1` is `self.n + 1`, and `self.ready` in a body is the
/// caller's; an `if` over a data comparison selects `x` under `self.n > 2`
/// and `y` under its negation; and the place path `o.y` of an object
/// parameter `o` called with `self` is the receiver's clock `y`.
#[trace("TC-685")]
#[test]
fn clock_reading_bodies_read_their_data_at_the_call() {
    let body = format!(
        "{UNITS}time Config dense unit ms;\n\
         predicate p using v(c: Clock, n: Integer): Boolean {{ n > 0 and c <= 3 ms }}\n\
         predicate q using v(c: Clock, n: Integer): Boolean {{ p(c, n + 1) or self.ready }}\n\
         function sel using v(a: Clock, b: Clock, n: Integer): Clock pure {{ \
             if n > 2 then a else b }}\n\
         function own using v(o: Config::Call): Clock pure {{ o.y }}\n\
         pre P using v on Config::Call::bump {{ p(self.x, self.n) }}\n\
         pre Q using v on Config::Call::send {{ q(self.x, self.n) }}\n\
         pre S using v on Config::Call::reply {{ sel(self.x, self.y, self.n) >= 1 ms }}\n\
         pre O using v on Config::Call::timeout {{ own(self) < 2 ms }}\n"
    );
    let graph = check(&rpc_document(&["x", "y"]), &body).expect("the calls expand");
    let model = timed(&graph);
    let bound = |clock: &str, op, value| vec![(clock.to_owned(), op, exact(value, 1))];
    assert_eq!(
        shown_parts(model, 0),
        [(
            Some("(n Greater 0)".to_owned()),
            bound("x", ClockOp::LessOrEqual, 3)
        )]
    );
    assert_eq!(
        shown_parts(model, 1),
        [
            (
                Some("((n Add 1) Greater 0)".to_owned()),
                bound("x", ClockOp::LessOrEqual, 3)
            ),
            (Some("ready".to_owned()), Vec::new()),
        ]
    );
    assert_eq!(
        shown_parts(model, 2),
        [
            (
                Some("(n Greater 2)".to_owned()),
                bound("x", ClockOp::GreaterOrEqual, 1)
            ),
            (
                Some("not (n Greater 2)".to_owned()),
                bound("y", ClockOp::GreaterOrEqual, 1)
            ),
        ]
    );
    assert_eq!(
        shown_parts(model, 3),
        [(None, bound("y", ClockOp::Less, 2))]
    );
}

/// FR-230 "Clock-reading declarations" (TC-685): a call of a clock-reading
/// declaration outside an operation precondition, a time invariant body or
/// another clock-reading body refuses `invalid_timed_model`/
/// `clock-read-outside-constraint`: in a value function, a temporal clause,
/// an operation body and a state clause of a model with no `time` member.
#[trace("TC-685")]
#[test]
fn a_clock_reading_call_elsewhere_reads_a_clock_outside_a_constraint() {
    let g = "function g using v(): Clock pure { self.x }\n";
    let timed = format!("{UNITS}time Config dense unit ms;\n{g}");
    let profiles = format!("{TEMPORAL}profile tt = \"filament.temporal.timed/v1\";\n");
    for (document, body) in [
        (
            rpc_document(&["x"]),
            format!("{timed}function f using v(n: Integer): Boolean pure {{ g() >= 1 ms }}\n"),
        ),
        (
            rpc_document(&["x"]),
            format!(
                "{timed}temporal T using tt over (c: Config::Call) clock \"model-time\" \
                 on origin {{ always holds(g() >= 1 ms) }}\n"
            ),
        ),
        (
            rpc_document(&["x"]),
            format!("{timed}body B using v on Config::Call::bump() {{ g() >= 1 ms }}\n"),
        ),
        (
            crate::model_operations::config_version_document(
                crate::model_operations::attempt_update_modifies_version_number(),
                Vec::new(),
                Vec::new(),
                json!([]),
            ),
            format!(
                "{UNITS}predicate p using v(c: Clock): Boolean {{ c <= 3 ms }}\n\
                 invariant I using v on Config::ConfigVersion at current {{ \
                 p(self.versionNumber) }}\n"
            ),
        ),
    ] {
        let refusals = admit_and_assemble_with_profiles(&document, &profiles, &body)
            .expect("S2 builds every form")
            .with_unwritten_timed_members()
            .check(
                CheckMode::Linked,
                filament_semantic_value::checking::CheckingLimits::default(),
                &crate::reward_evaluator::ZeroRewardEvaluator,
            )
            .expect_err("the call is refused");
        let [refusal] = refusals.as_slice() else {
            panic!("one refusal expected: {refusals:?}");
        };
        assert_eq!(
            (
                refusal.cause.code(),
                refusal.cause.cause().map(|cause| cause.to_string())
            ),
            (
                Code::InvalidTimedModel,
                Some("clock-read-outside-constraint".to_owned())
            ),
            "{body}"
        );
    }
}

/// FR-230 "Parameters" (TC-685): an `if` whose condition reads a clock is no
/// data condition, so a place it selects refuses `clock-read-outside-
/// constraint` at the condition; a recursive clock-reading declaration
/// with no `decreases` refuses `missing-measure` (FR-091-AC-30), and a
/// measured one whose unfolding does not end is stopped by the work budget.
#[trace("TC-685")]
#[test]
fn a_place_selected_by_a_clock_or_a_recursive_expansion_refuses() {
    let document = rpc_document(&["x", "y"]);
    let dense = format!(
        "{UNITS}time Config dense unit ms;\n\
         predicate near using v(c: Clock): Boolean {{ c <= 3 ms }}\n"
    );
    let (cause, text) = refused(
        &document,
        &format!(
            "{dense}function sel using v(a: Clock, b: Clock): Clock pure {{ \
                 if near(a) then a else b }}\n\
             pre S using v on Config::Call::reply {{ sel(self.x, self.y) >= 1 ms }}\n"
        ),
    );
    assert_eq!(
        (cause.code(), cause.tag(), text.as_str()),
        (
            Code::InvalidTimedModel,
            "clock-read-outside-constraint",
            "near(a)"
        )
    );
    // A recursive declaration written without `decreases` refuses FR-146
    // `missing-measure` (FR-091-AC-30), located at the declaration.
    let unmeasured = format!(
        "{dense}predicate loop using v(c: Clock): Boolean {{ loop(c) }}\n\
         pre L using v on Config::Call::reply {{ loop(self.x) }}\n"
    );
    let declarations = admit_and_assemble_with_profiles(&document, TEMPORAL, &unmeasured)
        .expect("S2 builds every form")
        .with_unwritten_timed_members();
    let regions = declarations.regions();
    let refusals = declarations
        .check(
            CheckMode::Linked,
            filament_semantic_value::checking::CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect_err("a recursive declaration needs a measure");
    let [refusal] = refusals.as_slice() else {
        panic!("one refusal: {refusals:?}");
    };
    assert_eq!(
        refusal.cause.as_ref(),
        &CheckCause::UnprovedDecrease {
            cycle: vec!["loop".to_owned(), "loop".to_owned()],
            obligation: MeasureObligation::MissingMeasure,
        }
    );
    let region = regions.refusal_region(refusal).expect("a region");
    let (text, _) = config_unit_with_profiles(&document, TEMPORAL, &unmeasured);
    assert!(
        text[region.start() as usize..region.end() as usize].starts_with("predicate loop"),
        "{region:?}"
    );
    // A measured declaration whose unfolding never reaches a base case is
    // stopped by the work budget at its call, not by the stack.
    let unbounded = format!(
        "{dense}function loop using v(c: Clock, n: Integer): Boolean pure decreases(n) {{ \
             loop(c, n - 1) }}\n\
         pre L using v on Config::Call::reply {{ loop(self.x, 3) }}\n"
    );
    let admitted = admit_and_assemble_with_profiles(&document, TEMPORAL, &unbounded)
        .expect("S2 builds every form")
        .with_unwritten_timed_members();
    let regions = admitted.regions();
    let refusals = admitted
        .check(
            CheckMode::Linked,
            filament_semantic_value::checking::CheckingLimits::default().with_work_budget(1000),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect_err("the unfolding does not end");
    let [refusal] = refusals.as_slice() else {
        panic!("one refusal: {refusals:?}");
    };
    let CheckCause::ResourceExhausted(limit) = refusal.cause.as_ref() else {
        panic!("a stage limit: {refusal:?}");
    };
    assert_eq!(limit.kind, CheckingLimitKind::WorkBudget);
    let region = regions.refusal_region(refusal).expect("a region");
    let (text, _) = config_unit_with_profiles(&document, TEMPORAL, &unbounded);
    assert_eq!(
        &text[region.start() as usize..region.end() as usize],
        "loop(self.x, 3)"
    );
}

/// FR-480-AC-17 (QSL-1613): a timed predicate names a type through its own
/// unit's model alias. Unit `b` alone selects `Config`, and its time
/// invariant and `urgent when` read `convert<Config::Call>(self)`; the
/// canonically first unit `a`, which binds no `Config`, is not the unit
/// they resolve through.
#[trace("FR-480-AC-17")]
#[test]
fn a_later_units_timed_predicate_names_types_through_its_own_alias() {
    use filament_exact::Cancel;
    use fsl_semantics::check::{AssemblyLimits, PackageDeclarations};
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::intake::{admit_units_with_cancel, package_input};

    let unit = |identity: &str, declarations: &str| {
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.model.complete/v1\";\n{TEMPORAL}{declarations}\n"
        );
        let parsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            fsl_foundation::SourceIdentity::new("test", identity),
            "unit.native",
            source.as_bytes(),
            fsl_cst::Limits::default(),
        )
        .expect("S1 reads the source unit");
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the source unit");
        (parsed.source().reference().clone(), unit)
    };
    let all_live = "convert<Config::Call>(self) = self";
    let declarations = format!(
        "model Config = {PACKAGE:?};\n{}\
         time invariant Live when {{ self.inflight and {all_live} }} {{ self.x <= 3 ms }}\n\
         urgent Hurry when {{ self.waiting and {all_live} }};\n",
        rpc("time Config dense unit ms;")
    );
    let units = vec![unit("a", "type Pad = Integer;"), unit("b", &declarations)];
    let packages = package_input([rpc_document(&["x"]).as_slice()]).expect("the package admits");
    let selections: Vec<_> = units
        .iter()
        .map(|(_, unit)| unit.selections().models.as_slice())
        .collect();
    let selected = admit_units_with_cancel(
        &selections,
        &packages,
        ModelNormalizationLimits::default(),
        &Cancel::new(),
    )
    .expect("b's model selection admits");
    let graph = PackageDeclarations::assemble_units(
        crate::TEST_PACKAGE_NAME.to_owned(),
        units,
        selected,
        Vec::new(),
        AssemblyLimits::default(),
        &Cancel::new(),
    )
    .unwrap_or_else(|refusal| panic!("both units assemble: {refusal:?}"))
    .with_unwritten_timed_members()
    .check(
        CheckMode::Linked,
        filament_semantic_value::checking::CheckingLimits::default(),
        &crate::reward_evaluator::ZeroRewardEvaluator,
    )
    .unwrap_or_else(|refusals| panic!("b's Config::Call resolves through b: {refusals:?}"));
    let model = timed(&graph);
    assert!(
        model
            .invariants()
            .iter()
            .any(|invariant| invariant.name() == "Live"),
        "{:?}",
        model.invariants()
    );
    assert_eq!(model.urgency().len(), 1, "{:?}", model.urgency());
}

/// FR-480 "Selections and imports" (QSL-1638): a clock-reading
/// declaration's object parameter type `Config::Call` names the package its
/// own unit binds `Config` to. Unit `a` binds `Config` to a copy of the
/// package whose `x` is no clock, and is admitted first; unit `b` binds
/// `Config` to the timed package, so its `own(o: Config::Call)`'s body
/// `o.x` is a clock place, never a data field of `a`'s `Call`.
#[trace("FR-480")]
#[test]
fn a_clock_reading_parameter_names_its_own_units_package() {
    use filament_exact::Cancel;
    use fsl_semantics::check::{AssemblyLimits, PackageDeclarations};
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::intake::{admit_units_with_cancel, package_input};

    const CLOCKLESS: &str = "example/clockless-config-version";
    let unit = |identity: &str, declarations: &str| {
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.model.complete/v1\";\n{TEMPORAL}{declarations}\n"
        );
        let parsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            fsl_foundation::SourceIdentity::new("test", identity),
            "unit.native",
            source.as_bytes(),
            fsl_cst::Limits::default(),
        )
        .expect("S1 reads the source unit");
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the source unit");
        (parsed.source().reference().clone(), unit)
    };
    let declarations = format!(
        "model Config = {PACKAGE:?};\n{UNITS}time Config dense unit ms;\n\
         function own using v(o: Config::Call): Clock pure {{ o.x }}\n"
    );
    let units = vec![
        unit(
            "a",
            &format!("model Config = {CLOCKLESS:?};\ntype Pad = Integer;"),
        ),
        unit("b", &declarations),
    ];
    // The package with its clock `x` a Boolean field.
    let clockless = String::from_utf8(rpc_document(&["x"]))
        .expect("the document is UTF-8")
        .replace("ix://filament/native/Clock", "ix://filament/native/Boolean")
        .replace(PACKAGE, CLOCKLESS);
    let packages = package_input([rpc_document(&["x"]).as_slice(), clockless.as_bytes()])
        .expect("both packages admit");
    let selections: Vec<_> = units
        .iter()
        .map(|(_, unit)| unit.selections().models.as_slice())
        .collect();
    let selected = admit_units_with_cancel(
        &selections,
        &packages,
        ModelNormalizationLimits::default(),
        &Cancel::new(),
    )
    .expect("each unit's model selection admits");
    let graph = PackageDeclarations::assemble_units(
        crate::TEST_PACKAGE_NAME.to_owned(),
        units,
        selected,
        Vec::new(),
        AssemblyLimits::default(),
        &Cancel::new(),
    )
    .unwrap_or_else(|refusal| panic!("both units assemble: {refusal:?}"))
    .with_unwritten_timed_members()
    .check(
        CheckMode::Linked,
        filament_semantic_value::checking::CheckingLimits::default(),
        &crate::reward_evaluator::ZeroRewardEvaluator,
    )
    .unwrap_or_else(|refusals| panic!("b's o.x is a clock of b's package: {refusals:?}"));
    // QSL-1650: b's `time Config` times b's package, whose `x` is a clock,
    // never a's package of the same alias, which declares none.
    let [source] = graph.time_sources() else {
        panic!("one time source: {:?}", graph.time_sources());
    };
    let model = timed(&graph);
    assert_eq!(&source.model_node, model.model_node());
    let clocks: Vec<&str> = model.clocks().iter().map(|clock| clock.name()).collect();
    assert_eq!(clocks, ["x"]);
}

/// `units`, each a source identity and its declarations under the model and
/// temporal profiles, assembled over the packages `documents` and checked.
fn check_units(
    units: &[(&str, &str)],
    documents: &[&[u8]],
) -> Result<CheckedGraph, Vec<SemanticCheckRefusal>> {
    let texts: Vec<String> = units
        .iter()
        .map(|(_, declarations)| {
            format!("profile v = \"filament.model.complete/v1\";\n{TEMPORAL}{declarations}")
        })
        .collect();
    let units: Vec<(&str, &str)> = units
        .iter()
        .zip(&texts)
        .map(|((identity, _), text)| (*identity, text.as_str()))
        .collect();
    crate::model_operations::assemble_units(&units, documents)
        .with_unwritten_timed_members()
        .check(
            CheckMode::Linked,
            filament_semantic_value::checking::CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
}

/// FR-480 "Selections and imports" (QSL-1650): two units bind `Config` to
/// two packages and each writes `time Config`. Each time source times its
/// own unit's package: neither is a duplicate of the other, and each timed
/// model is the one of its own package, with that package's clock.
#[trace("FR-480")]
#[test]
fn each_units_time_source_times_its_own_units_package() {
    const OTHER: &str = "example/other-config-version";
    // `OTHER`'s copy of the package has the further clock `y`.
    let other = String::from_utf8(rpc_document(&["x", "y"]))
        .expect("the document is UTF-8")
        .replace(PACKAGE, OTHER);
    let a = format!("model Config = {PACKAGE:?};\n{UNITS}time Config dense unit ms;\n");
    let b = format!("model Config = {OTHER:?};\ntime Config dense unit ms;\n");
    let graph = check_units(
        &[("a", &a), ("b", &b)],
        &[rpc_document(&["x"]).as_slice(), other.as_bytes()],
    )
    .unwrap_or_else(|refusals| panic!("each unit times its own package: {refusals:?}"));
    let [first, second] = graph.time_sources() else {
        panic!("two time sources: {:?}", graph.time_sources());
    };
    assert_ne!(first.model_node, second.model_node);
    // The sources are in source position order, which interleaves units.
    let mut clocks: Vec<Vec<&str>> = [first, second]
        .into_iter()
        .map(|source| {
            let model = graph
                .timed_models()
                .iter()
                .find(|model| model.is_timed_by(source))
                .expect("each time source has its timed model");
            model.clocks().iter().map(|clock| clock.name()).collect()
        })
        .collect();
    clocks.sort();
    assert_eq!(clocks, [vec!["x"], vec!["x", "y"]]);
}

/// FR-230: the common layout, both units binding `Config` to one package
/// and each writing `time Config`, still gives that model two time sources,
/// and the second refuses as its duplicate.
#[trace("FR-230")]
#[test]
fn two_units_timing_one_package_under_one_alias_is_a_duplicate() {
    let a = format!("model Config = {PACKAGE:?};\n{UNITS}time Config dense unit ms;\n");
    let b = format!("model Config = {PACKAGE:?};\ntime Config dense unit ms;\n");
    let refusals = check_units(&[("a", &a), ("b", &b)], &[rpc_document(&["x"]).as_slice()])
        .expect_err("the second time source is a duplicate");
    assert!(
        matches!(
            refusals.as_slice(),
            [refusal] if matches!(refusal.cause.as_ref(), CheckCause::Temporal(cause) if matches!(cause.as_ref(), TemporalCause::DuplicateTimeSource { .. }))
        ),
        "{refusals:?}"
    );
}

/// FR-230 (FND-003): two units bind two different aliases to one package and
/// each writes `time` over its alias. The package is one state model with at
/// most one `time` member, so the second refuses as a duplicate.
#[trace("FR-230")]
#[test]
fn two_aliases_of_one_package_timed_twice_are_a_duplicate() {
    let a = format!("model Config = {PACKAGE:?};\n{UNITS}time Config dense unit ms;\n");
    let b = format!("model Other = {PACKAGE:?};\ntime Other dense unit ms;\n");
    let refusals = check_units(&[("a", &a), ("b", &b)], &[rpc_document(&["x"]).as_slice()])
        .expect_err("the second time source is a duplicate");
    assert!(
        matches!(
            refusals.as_slice(),
            [refusal] if matches!(refusal.cause.as_ref(), CheckCause::Temporal(cause) if matches!(cause.as_ref(), TemporalCause::DuplicateTimeSource { .. }))
        ),
        "{refusals:?}"
    );
}

/// The package `rpc_document(&["x"])` with `x` a Boolean field, which a
/// `tick` time source admits, and a copy of it under the identity `other`.
fn clockless_pair(other: &str) -> (String, String) {
    let first = String::from_utf8(rpc_document(&["x"]))
        .expect("the document is UTF-8")
        .replace("ix://filament/native/Clock", "ix://filament/native/Boolean");
    let second = first.replace(PACKAGE, other);
    (first, second)
}

/// FR-480 "Selections and imports" (QSL-1638): two units bind `Config` to
/// two packages and each writes a `tick` time source over its own package's
/// `Config::Call::bump`. Each source's operation anchor resolves through the
/// package its own unit binds, never the first model of the shared alias.
#[trace("FR-480")]
#[test]
fn each_units_tick_anchor_is_its_own_packages_operation() {
    const OTHER: &str = "example/other-config-version";
    let (first, other) = clockless_pair(OTHER);
    let tick = "time Config tick Config::Call::bump period 1 ms unit ms;\n";
    let a = format!("model Config = {PACKAGE:?};\n{UNITS}{tick}");
    let b = format!("model Config = {OTHER:?};\n{tick}");
    let graph = check_units(
        &[("a", &a), ("b", &b)],
        &[first.as_bytes(), other.as_bytes()],
    )
    .unwrap_or_else(|refusals| panic!("each unit anchors its own package: {refusals:?}"));
    let [first, second] = graph.time_sources() else {
        panic!("two time sources: {:?}", graph.time_sources());
    };
    let (Some(first_anchor), Some(second_anchor)) =
        (&first.tick_operation_anchor, &second.tick_operation_anchor)
    else {
        panic!(
            "every tick source has its operation anchor: {:?}",
            graph.time_sources()
        );
    };
    assert_ne!(first_anchor, second_anchor);
}

/// FR-230-AC-68 "Recursive clock readings": a measured recursive
/// clock-reading declaration unfolds at a call whose data arguments are
/// constants into the one atomic constraint, a call whose data argument is
/// not a constant reads a clock outside a constraint naming the cycle, and
/// each unfolding is one unit of the checker's work budget.
#[trace("TC-2392", "FR-230-AC-68")]
#[test]
fn a_measured_recursive_clock_reading_unfolds() {
    let document = rpc_document(&["x", "y"]);
    let declarations = |call: &str| {
        format!(
            "{UNITS}time Config dense unit ms;\n\
             function loop using v(c: Clock, n: Integer): Boolean pure decreases(n) {{ \
                 if n = 0 then c <= 3 ms else loop(c, n - 1) }}\n\
             pre L using v on Config::Call::reply {{ {call} }}\n"
        )
    };
    let graph = check(&document, &declarations("loop(self.x, 3)"))
        .unwrap_or_else(|refusals| panic!("the constant call unfolds: {refusals:?}"));
    let [guard] = timed(&graph).guards() else {
        panic!("one guard");
    };
    let [part] = guard.parts() else {
        panic!("one convex part");
    };
    assert!(
        part.data().is_none(),
        "no data literal beside the constraint"
    );
    let [constraint] = part.clocks() else {
        panic!("one atomic constraint");
    };
    assert_eq!(
        (constraint.op(), constraint.bound().clone()),
        (ClockOp::LessOrEqual, exact(3, 1))
    );
    let (cause, text) = refused(&document, &declarations("loop(self.x, self.n)"));
    assert_eq!(
        (cause.code(), cause.tag(), text.as_str()),
        (
            Code::InvalidTimedModel,
            "clock-read-outside-constraint",
            "loop(self.x, self.n)"
        )
    );
    assert!(
        matches!(&cause, TemporalCause::ClockReadingCycle { cycle, .. }
            if cycle == &["loop".to_owned(), "loop".to_owned()]),
        "{cause:?}"
    );
    // Each unfolding is one work unit, charged as it is read: the smallest
    // budget that admits a call grows by one for each level of its
    // argument, a budget short of the unfoldings refuses at the call, and
    // one unit short of the whole check's work refuses where it runs out.
    let run = |call: &str, budget: u64| {
        let unit = declarations(call);
        let admitted = admit_and_assemble_with_profiles(&document, TEMPORAL, &unit)
            .expect("S2 builds every timed form")
            .with_unwritten_timed_members();
        let regions = admitted.regions();
        let result = admitted.check(
            CheckMode::Linked,
            filament_semantic_value::checking::CheckingLimits::default().with_work_budget(budget),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        );
        (result, regions, unit)
    };
    let smallest = |call: &str| {
        let (mut low, mut high) = (0_u64, 1_u64 << 24);
        while low + 1 < high {
            let middle = low + (high - low) / 2;
            if run(call, middle).0.is_ok() {
                high = middle;
            } else {
                low = middle;
            }
        }
        high
    };
    let used = smallest("loop(self.x, 3)");
    assert_eq!(used, smallest("loop(self.x, 0)") + 3);
    let work_budget_refusal = |budget: u64| {
        let (result, regions, unit) = run("loop(self.x, 3)", budget);
        let refusals = result.expect_err("a short budget refuses");
        let [refusal] = refusals.as_slice() else {
            panic!("one refusal: {refusals:?}");
        };
        let CheckCause::ResourceExhausted(limit) = refusal.cause.as_ref() else {
            panic!("a stage limit: {refusal:?}");
        };
        assert_eq!(limit.kind, CheckingLimitKind::WorkBudget);
        let (text, _) = config_unit_with_profiles(&document, TEMPORAL, &unit);
        regions
            .refusal_region(refusal)
            .map(|region| text[region.start() as usize..region.end() as usize].to_owned())
    };
    assert_eq!(work_budget_refusal(3).as_deref(), Some("loop(self.x, 3)"));
    work_budget_refusal(used - 1);
}
