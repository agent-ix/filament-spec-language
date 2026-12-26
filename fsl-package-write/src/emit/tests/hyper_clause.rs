// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-488 (TC-1266): a checked hyper clause over `behaviours` emits as FSpec
//! FR-402's `claim`/`hyperproperty` node with its body wrapper and slot
//! nodes, FSL's I2 read admits it through strict wire validation and the
//! structural stage, and the I2 lookup returns each declaration's identity
//! triple. The subject is the ConfigVersion domain package, whose one
//! operation is `attemptUpdate`.

use filament_semantic_value::checking::CheckMode;
use fsl_semantics::check::{
    CheckCause, CheckingLimitKind, MatchPart, SemanticCheckRefusal, TemporalCause,
};

use super::admission_corpus::config_version_unit;
use super::*;
use crate::read::{ClauseRoot, ClauseRootUnresolved, HyperRoot, HyperRootUnresolved};
use filament_semantic_value::catalog::InternalFault;

fn hyper_roots(
    package: &filament_contract_model::CheckedPackageV2,
) -> Result<Vec<HyperRoot>, InternalFault> {
    let (bounds, storage) = execution();
    crate::read::hyper_roots(package, &bounds, &storage).expect("the read does not stop")
}

fn resolve_hyper_root(
    package: &filament_contract_model::CheckedPackageV2,
    root: &OccurrenceKey,
) -> Result<HyperRoot, HyperRootUnresolved> {
    let (bounds, storage) = execution();
    crate::read::resolve_hyper_root(package, root, &bounds, &storage)
        .expect("the read does not stop")
}

fn clause_roots(
    package: &filament_contract_model::CheckedPackageV2,
) -> Result<Vec<ClauseRoot>, InternalFault> {
    let (bounds, storage) = execution();
    crate::read::clause_roots(package, &bounds, &storage).expect("the read does not stop")
}

fn resolve_clause_root(
    package: &filament_contract_model::CheckedPackageV2,
    root: &OccurrenceKey,
) -> Result<ClauseRoot, ClauseRootUnresolved> {
    let (bounds, storage) = execution();
    crate::read::resolve_clause_root(package, root, &bounds, &storage)
        .expect("the read does not stop")
}

/// The `role` occurrence at `ordinal`.
fn origin(role: &str, ordinal: u64) -> filament_exact::Origin {
    let (bounds, storage) = execution();
    let role = filament_exact::Role::construct(role.to_owned(), &bounds, &storage)
        .expect("an admissible role");
    filament_exact::Origin::construct(role, ordinal, &bounds, &storage)
        .expect("an admissible occurrence")
}

const INFINITE: &str = "filament.temporal.infinite-trace/v1";
const EVENT: &str = "filament.temporal.event-position.false-extension/v1";
const FINITE_DET: &str = "hyper Det using t over t in Obs bounded 3 forall trace a forall trace b \
    { (a.inp = b.inp) implies (a.res = b.res) }";

/// `a` and `b` read the same version number.
const READ_A_B: &str = "always holds(c.versionNumber @ a = c.versionNumber @ b)";

fn document() -> &'static [u8] {
    config_version_unit::DOMAIN_PACKAGE.as_bytes()
}

/// A unit selecting the ConfigVersion model, then `declarations`.
fn unit(profile: &str, declarations: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile t = \"{profile}\";\n\
         model Config = \"example/config-version\";\n\
         {declarations}\n"
    )
}

/// A hyper clause `name` over two traces; `quantifiers` follows `forall trace
/// a of Config` and `match_block` is the whole `match { .. }` text or empty.
fn hyper(name: &str, fair_a: &str, fair_b: &str, match_block: &str, body: &str) -> String {
    format!(
        "hyper {name} using t over behaviours (c: Config::ConfigVersion) \
         forall trace a of Config {fair_a} forall trace b of Config {fair_b} \
         {match_block} {{ {body} }}"
    )
}

fn non_interference() -> String {
    hyper(
        "NonInterference",
        "",
        "",
        "match { a.step.op = b.step.op }",
        READ_A_B,
    )
}

/// A checked hyper clause and the facts the checker keeps beside it.
type HyperCheck<'a> = (
    &'a filament_checked::model::hyper::CheckedHyperClause,
    &'a fsl_semantics::source::HyperClauseFacts,
);

/// Every checked hyper clause of `graph` with its facts, index-aligned.
fn hyper_checks(package: &crate::CheckedPackage) -> Vec<HyperCheck<'_>> {
    let graph = package.checker_record();
    graph
        .checked()
        .hyper_clauses()
        .iter()
        .zip(graph.hyper_clause_facts())
        .collect()
}

struct Compiled {
    package: crate::CheckedPackage,
    emission: Emission,
    wire: Value,
}

fn compile(unit: &str) -> Compiled {
    compile_as(unit, "test:spine-model")
}

fn compile_as(unit: &str, source_identity: &str) -> Compiled {
    let packages = crate::emit::tests::model_input([document()]).unwrap();
    let (graph, owner) = check_prepared(
        assemble_with_models_as(unit.as_bytes(), &packages, source_identity)
            .expect("the unit assembles"),
        CheckMode::Linked,
        CheckingLimits::default(),
    )
    .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    let package = crate::link_prepared(graph, owner).expect("the original source owner links");
    let emission = emit_checked(&package).expect("the package emits");
    assert_eq!(emission.omitted(), []);
    let wire = wire(&emission);
    Compiled {
        package,
        emission,
        wire,
    }
}

fn compile_as_with_event_clock(unit: &str, source_identity: &str) -> Compiled {
    let packages = crate::emit::tests::model_input([document()]).unwrap();
    let (graph, owner) = check_prepared(
        assemble_with_models_as(unit.as_bytes(), &packages, source_identity)
            .expect("the unit assembles"),
        CheckMode::Linked,
        CheckingLimits::default(),
    )
    .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    let selections = graph
        .checked()
        .hyper_clauses()
        .iter()
        .zip(graph.hyper_clause_facts())
        .filter(|(clause, _)| {
            clause.profile()
                == filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension
        })
        .flat_map(|(clause, facts)| {
            clause.quantifiers().iter().map(|quantifier| {
                let mut selection = crate::emit::temporal_clock_selection(
                    graph.source().clone(),
                    facts.span(),
                    filament_contract_model::ClockConfiguration::EventPosition {
                        sequence_authority: "test-hyper-events".into(),
                    },
                );
                selection.trace = Some(quantifier.variable().into());
                selection
            })
        })
        .collect::<Vec<_>>();
    let package = crate::link_prepared(graph, owner).expect("the original source owner links");
    let emission =
        super::temporal_clause::emit_selected(&package, &selections, crate::EmitLimits::fixture())
            .expect("the package emits");
    assert_eq!(emission.omitted(), []);
    let wire = wire(&emission);
    Compiled {
        package,
        emission,
        wire,
    }
}

/// FR-898-AC-1: S4 emits the finite trace population domain and source-order
/// quantifiers as one admitted hyperproperty node.
#[trace("TC-2534", "FR-898-AC-1")]
#[test]
fn a_finite_trace_set_hyperproperty_emits_its_finite_domain() {
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile t = \"{EVENT}\";\n\
         record Obs {{ inp: Int[0, 3]; res: Int[0, 3]; }}\n\
        {FINITE_DET}"
    );
    let emission = emit_finite(&source, std::iter::empty::<&[u8]>());
    let wire = wire(&emission);
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    crate::read::read_checked_package_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    )
    .unwrap_or_else(|failure| panic!("the I2 reader admits the finite clause: {failure:?}"));
    let clause = hyper_node(&wire);
    let body = &clause["body"];
    assert_eq!(
        body["temporal_profile"],
        json!({"authority": "agent-ix", "identity": EVENT})
    );
    let domain = node_via(&wire, binding(body, "domain"));
    assert_eq!(domain["node_tag"], "bounded_domain");
    assert_eq!(domain["semantic_form"], "finite_trace_population");
    assert_eq!(target(binding(body, "domain")), &domain["node_id"]);
    assert_eq!(domain["body"]["members"][0]["name"], "bound");
    assert_eq!(domain["body"]["members"][0]["value"]["value"], "3");
    assert_eq!(
        node_with(&wire, &domain["semantic_type"])["semantic_form"],
        "record"
    );
    for member in ["subjects", "parameters", "match", "align_skip"] {
        assert_eq!(binding(body, member)["members"], json!([]));
    }
    let quantifiers = binding(body, "quantifiers")["members"].as_array().unwrap();
    assert_eq!(quantifiers.len(), 2);
    for (group, variable) in quantifiers.iter().zip(["a", "b"]) {
        assert_eq!(group["members"][0]["name"], "variable");
        assert_eq!(text(&group["members"][0]["value"]), variable);
        assert_eq!(group["members"][1]["name"], "quantifier");
        assert_eq!(text(&group["members"][1]["value"]), "forall");
    }
    let expression = node_via(&wire, binding(body, "body"));
    assert_eq!(expression["node_tag"], "expression");
}

/// Check `source` (one finite hyper clause, with the selected model
/// `documents`) and emit it with an event-position clock for the clause.
fn emit_finite<'a>(source: &str, documents: impl IntoIterator<Item = &'a [u8]>) -> Emission {
    emit_finite_with_clock(
        source,
        documents,
        filament_contract_model::ClockConfiguration::EventPosition {
            sequence_authority: "test-hyper-events".into(),
        },
    )
}

fn emit_finite_with_clock<'a>(
    source: &str,
    documents: impl IntoIterator<Item = &'a [u8]>,
    clock: filament_contract_model::ClockConfiguration,
) -> Emission {
    let packages = crate::emit::tests::model_input(documents).expect("selected model packages");
    let (graph, owner) = check_prepared(
        assemble_with_models(source.as_bytes(), &packages).expect("the finite unit assembles"),
        CheckMode::Linked,
        CheckingLimits::default(),
    )
    .unwrap_or_else(|refusals| panic!("the finite clause checks: {refusals:?}\n{source}"));
    assert_eq!(graph.finite_hyper_clauses().len(), 1);
    let selections = graph
        .finite_hyper_clauses()
        .iter()
        .map(|clause| {
            crate::emit::temporal_clock_selection(
                graph.source().clone(),
                clause.span(),
                clock.clone(),
            )
        })
        .collect::<Vec<_>>();
    let package = crate::link_prepared(graph, owner).expect("the original source owner links");
    let emission =
        super::temporal_clause::emit_selected(&package, &selections, crate::EmitLimits::fixture())
            .expect("the finite clause emits");
    assert!(emission.omitted().is_empty());
    emission
}

/// IR-1586: the finite hyper body names the profile of its own `using`
/// clause, the second of two lock selections, never the first.
#[trace("FSpec-TC-2028", "FSpec-FR-322-AC-464")]
#[test]
fn a_finite_hyperproperty_names_its_own_profile_not_the_first_lock_selection() {
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile u = \"{INFINITE}\";\n\
         profile t = \"{EVENT}\";\n\
         model Config = \"example/config-version\";\n\
         record Obs {{ inp: Int[0, 3]; res: Int[0, 3]; }}\n\
         temporal Free using u over (c: Config::ConfigVersion) on origin \
         {{ always eventually holds(c.versionNumber = 2) }}\n\
         {FINITE_DET}"
    );
    let emission = emit_finite(&source, [document()]);
    let wire = wire(&emission);
    crate::read::read_checked_package_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence(&wire),
    )
    .unwrap_or_else(|failure| {
        panic!("the I2 reader admits the two-selection package: {failure:?}")
    });
    let selected = |identity: &str| {
        json!({"role": "temporal_profile", "definition": {
            "authority": "agent-ix", "identity": identity}})
    };
    assert_eq!(
        wire["lock"]["profile_selections"],
        json!([selected(INFINITE), selected(EVENT)])
    );
    assert_eq!(
        hyper_node(&wire)["body"]["temporal_profile"],
        json!({"authority": "agent-ix", "identity": EVENT})
    );
}

/// The refusals of `unit`'s check.
fn refusals(unit: &str) -> Vec<fsl_semantics::check::SemanticCheckRefusal> {
    let packages = crate::emit::tests::model_input([document()]).unwrap();
    assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .expect_err("the unit is refused")
}

fn evidence(wire: &Value) -> CheckedPackageEvidence {
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    evidence
        .insert_domain_package_document(package_identity(document()), document().to_vec())
        .expect("a fresh evidence key");
    evidence
}

/// FSL's full I2 read of `compiled`: strict wire validation, the structural
/// stage and every later stage of IR's reader.
fn admit(compiled: &Compiled) -> std::sync::Arc<filament_contract_model::CheckedPackageV2> {
    crate::read::read_checked_package_v2(
        compiled.emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence(&compiled.wire),
    )
    .unwrap_or_else(|failure| panic!("the I2 read admits the package: {failure:?}"))
    .into_value()
    .admitted
}

fn node_with<'w>(wire: &'w Value, key: &Value) -> &'w Value {
    nodes(wire)
        .iter()
        .find(|node| &node["node_id"] == key)
        .unwrap_or_else(|| panic!("a node {key}"))
}

/// The node `term` references. `wire` is the resolved form, so every operand
/// slot was already resolved against its own node's row (an out-of-range slot
/// refuses there) and a reference names its node by graph position.
fn node_via<'w>(wire: &'w Value, term: &Value) -> &'w Value {
    node_with(wire, target(term))
}

fn target(term: &Value) -> &Value {
    assert_eq!(term["term"], "reference", "{term}");
    &term["target"]
}

/// The member of the aggregate `body` bound to `name`.
fn binding<'v>(body: &'v Value, name: &str) -> &'v Value {
    body["members"]
        .as_array()
        .expect("an aggregate")
        .iter()
        .find(|member| member["name"] == name)
        .map(|member| &member["value"])
        .unwrap_or_else(|| panic!("a binding {name} in {body}"))
}

fn hyper_node(wire: &Value) -> &Value {
    only_node(wire, "hyperproperty")
}

fn text(term: &Value) -> &str {
    assert_eq!(term["value_kind"], "text", "{term}");
    term["value"].as_str().expect("text")
}

/// The slot parameter nodes of `wire`, by name.
fn slots(wire: &Value) -> BTreeMap<String, &Value> {
    nodes(wire)
        .iter()
        .filter(|node| node["semantic_form"] == "parameter")
        .map(|node| (text(binding(&node["body"], "name")).to_owned(), node))
        .collect()
}

/// FR-488-AC-1, AC-2, AC-3, AC-6: `NonInterference` emits one
/// `claim`/`hyperproperty` node whose body binds the seven FR-402 members in
/// order, with the `quantifiers` Tuple of Groups.
/// FR-322-AC-466: a hyper clause's body wrapper has no
/// `temporal_clause_names` row; the clause has one `claim_names` row, on its
/// `hyperproperty` node, at the clause's assembled `claim` occurrence and
/// carrying the declared name.
#[trace("TC-233", "FSpec-FR-322-AC-466")]
#[test]
fn a_hyper_clause_has_one_name_row_on_its_hyperproperty_node() {
    let compiled = compile(&unit(INFINITE, &non_interference()));
    let [(clause, _)] = hyper_checks(&compiled.package)[..] else {
        panic!("one hyper clause");
    };
    let occurrence = clause.occurrence().expect("assembled");
    let hyper = hyper_node(&compiled.wire);
    let wrapper = target(binding(&hyper["body"], "body")).clone();
    assert_ne!(wrapper, hyper["node_id"]);
    let wrapper_rows: Vec<&Value> = compiled.wire["temporal_clause_names"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|row| row["declaration"] == wrapper)
        .collect();
    assert!(wrapper_rows.is_empty(), "{wrapper_rows:?}");
    let names = compiled.wire["claim_names"].as_array().expect("names");
    let [row] = names.as_slice() else {
        panic!("one name row: {names:?}");
    };
    assert_eq!(row["declaration"], hyper["node_id"]);
    assert_eq!(
        row["occurrence"]["ordinal"].as_u64(),
        Some(occurrence.origin().ordinal())
    );
    assert_eq!(row["name"], clause.name());
    assert_eq!(row["name"], "NonInterference");
    admit(&compiled);
}

#[trace("TC-1266", "FR-488-AC-1", "FR-488-AC-2", "FR-488-AC-3")]
#[test]
fn a_hyper_clause_emits_the_hyperproperty_node_with_its_seven_bindings() {
    let compiled = compile(&unit(INFINITE, &non_interference()));
    let node = hyper_node(&compiled.wire);
    assert_eq!(node["node_tag"], "claim");
    let names: Vec<&str> = node["body"]["members"]
        .as_array()
        .unwrap()
        .iter()
        .map(|member| member["name"].as_str().unwrap())
        .collect();
    assert_eq!(
        names,
        [
            "domain",
            "subjects",
            "parameters",
            "quantifiers",
            "match",
            "align_skip",
            "body"
        ]
    );
    let body = &node["body"];
    assert_eq!(text(binding(body, "domain")), "behaviours");
    let subjects = binding(body, "subjects")["members"].as_array().unwrap();
    assert_eq!(subjects.len(), 1);
    assert_eq!(subjects[0]["name"], "Config");
    let parameters = binding(body, "parameters")["members"].as_array().unwrap();
    assert_eq!(parameters.len(), 1);
    assert_eq!(parameters[0]["name"], "c");
    // FR-488-AC-2: the subject is the package's `model_root` node, not the
    // parameter's object type node.
    let subject = node_via(&compiled.wire, &subjects[0]["value"]);
    assert_eq!(subject["node_tag"], "model");
    assert_eq!(subject["semantic_form"], "model_root");
    assert_eq!(
        target(&subjects[0]["value"]),
        &only_node(&compiled.wire, "model_root")["node_id"],
        "the subject is the package's one model_root node"
    );
    assert_ne!(
        target(&subjects[0]["value"]),
        target(&parameters[0]["value"])
    );
    let quantifiers = binding(body, "quantifiers")["members"].as_array().unwrap();
    assert_eq!(quantifiers.len(), 2);
    for (group, variable) in quantifiers.iter().zip(["a", "b"]) {
        let members = &group["members"];
        let field = |name: &str| {
            text(
                members
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|member| member["name"] == name)
                    .map(|member| &member["value"])
                    .unwrap(),
            )
        };
        let order: Vec<&str> = members
            .as_array()
            .unwrap()
            .iter()
            .map(|member| member["name"].as_str().unwrap())
            .collect();
        assert_eq!(order, ["variable", "quantifier", "alias"]);
        assert_eq!(field("variable"), variable);
        assert_eq!(field("quantifier"), "forall");
        assert_eq!(field("alias"), "Config");
    }
    assert_eq!(
        binding(body, "match")["members"].as_array().unwrap().len(),
        1
    );
    assert_eq!(binding(body, "align_skip")["members"], json!([]));
}

/// FR-631-AC-4: a temporal whose body reads no object slots still emits a
/// hyperproperty, anchored to its selected model subject.
#[trace("TC-1591", "FR-631-AC-4")]
#[test]
fn an_object_free_hyper_temporal_emits() {
    let declaration = "hyper Whole using t over behaviours \
                       forall trace a of Config forall trace b of Config \
                       { always holds(true) }";
    let compiled = compile(&unit(INFINITE, declaration));
    let node = hyper_node(&compiled.wire);
    assert_eq!(text(binding(&node["body"], "domain")), "behaviours");
    assert!(binding(&node["body"], "parameters")["members"]
        .as_array()
        .unwrap()
        .is_empty());
    assert_eq!(
        binding(&node["body"], "subjects")["members"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    admit(&compiled);
}

/// FR-488-AC-4, AC-5: the `body` binding references a
/// `temporal`/`temporal_clause` wrapper over the slot-0 node, and the slot
/// nodes are named by FR-488 "Slot node names" at their index as level.
#[trace("TC-1266", "FR-488-AC-4", "FR-488-AC-5", "FR-488-AC-23")]
#[test]
fn the_body_wrapper_reads_slot_zero_and_slots_are_named_identifier_safe() {
    let compiled = compile(&unit(INFINITE, &non_interference()));
    let wire = &compiled.wire;
    let node = hyper_node(wire);
    let wrapper = node_via(wire, binding(&node["body"], "body"));
    assert_eq!(wrapper["semantic_form"], "temporal_clause");
    let arguments = &wrapper["body"]["arguments"];
    assert_eq!(
        wrapper["body"]["operation"]["identity"],
        "filament.op.temporal.clause"
    );
    assert_eq!(text(&arguments[1]), "model-steps");
    assert_eq!(arguments[3]["members"], json!([]));
    assert_eq!(arguments[4]["members"], json!([]));
    let slots = slots(wire);
    let over = node_via(wire, &arguments[0]);
    assert_eq!(text(binding(&over["body"], "name")), "slot_sc_sa");
    assert_eq!(binding(&over["body"], "level")["value"], "0");
    let other = slots.get("slot_sc_sb").expect("the slot c@b");
    assert_eq!(binding(&other["body"], "level")["value"], "1");
    for name in slots.keys() {
        assert!(
            name.bytes()
                .next()
                .is_some_and(|first| first.is_ascii_alphabetic())
                && name
                    .bytes()
                    .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_'),
            "{name}"
        );
    }
    // The conjunct's `op` reads of `a` and `b`.
    assert!(slots.contains_key("op_sa") && slots.contains_key("op_sb"));
}

/// FR-488-AC-22: every emitted shape is admitted by the I2 read, which runs
/// strict wire validation first: no `malformed_wire`, no `InvalidSemanticGraph`.
#[trace("TC-1266", "FR-488-AC-22")]
#[test]
fn every_emitted_hyper_shape_is_admitted_by_the_i2_read() {
    let cases = [
        unit(INFINITE, &non_interference()),
        unit(
            INFINITE,
            &hyper(
                "Fair",
                "fair weak each Config::ConfigVersion::attemptUpdate;",
                "fair Config::ConfigVersion::attemptUpdate;",
                "",
                READ_A_B,
            ),
        ),
        unit(
            INFINITE,
            &hyper(
                "Skip",
                "",
                "",
                "align skip { Config::ConfigVersion::attemptUpdate } match { a.step.op = b.step.op }",
                READ_A_B,
            ),
        ),
        unit(
            INFINITE,
            &hyper(
                "Receivers",
                "",
                "",
                "match { a.step.receiver = b.step.receiver }",
                READ_A_B,
            ),
        ),
    ];
    for case in cases {
        let compiled = compile(&case);
        admit(&compiled);
    }
}

/// FR-488-AC-13: the fairness Groups follow their quantifier, with the
/// resolved kind and granularity (unmarked is `weak` and `whole`).
#[trace("TC-1266", "FR-488-AC-13")]
#[test]
fn fairness_constraints_follow_their_quantifier_as_resolved() {
    let compiled = compile(&unit(
        INFINITE,
        &hyper(
            "Fair",
            "fair weak Config::ConfigVersion::attemptUpdate;",
            "fair strong each Config::ConfigVersion::attemptUpdate;",
            "",
            READ_A_B,
        ),
    ));
    let node = hyper_node(&compiled.wire);
    let groups = binding(&node["body"], "quantifiers")["members"]
        .as_array()
        .unwrap();
    // One Group per quantifier; each ends in references to its fairness nodes.
    assert_eq!(groups.len(), 2);
    let references = |group: &Value| -> Vec<Value> {
        group["members"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|member| member["term"] == "reference")
            .cloned()
            .collect()
    };
    for (group, variable) in groups.iter().zip(["a", "b"]) {
        assert_eq!(group["members"][0]["name"], "variable");
        assert_eq!(text(&group["members"][0]["value"]), variable);
        assert_eq!(references(group).len(), 1);
    }
    let fairness_of = |group: &Value| {
        let reference = &references(group)[0];
        let node = node_via(&compiled.wire, reference);
        assert_eq!(node["node_tag"], "temporal");
        assert_eq!(node["semantic_form"], "fairness");
        node["body"]["operation"]["member"].clone()
    };
    let weak = fairness_of(&groups[0]);
    let strong = fairness_of(&groups[1]);
    assert_eq!(weak["fairness_kind"], "weak");
    assert_eq!(weak["granularity"], "whole");
    assert_eq!(weak["target"]["kind"], "operation");
    assert_eq!(weak["target"]["name"], "attemptUpdate");
    assert_eq!(strong["fairness_kind"], "strong");
    assert_eq!(strong["granularity"], "each");
    admit(&compiled);
}

/// FR-488-AC-13: a written `weak whole` constraint emits the fairness member
/// and clause NodeId of the unmarked one, and `weak each` a different member
/// and, beside it in one package, a second fairness node.
#[trace("TC-1266", "FR-488-AC-13")]
#[test]
fn fairness_granularity_spellings_resolve_to_one_node() {
    let emit = |constraint: &str| {
        let compiled = compile(&unit(
            INFINITE,
            &hyper("Fair", constraint, "", "", READ_A_B),
        ));
        let fairness = only_node(&compiled.wire, "fairness")["body"]["operation"]["member"].clone();
        (fairness, hyper_node(&compiled.wire)["node_id"].clone())
    };
    let unmarked = emit("fair weak Config::ConfigVersion::attemptUpdate;");
    let whole = emit("fair weak whole Config::ConfigVersion::attemptUpdate;");
    let each = emit("fair weak each Config::ConfigVersion::attemptUpdate;");
    assert_eq!(unmarked, whole);
    assert_eq!(each.0["granularity"], "each");
    assert_ne!(unmarked.0, each.0);

    let both = compile(&unit(
        INFINITE,
        &hyper(
            "Fair",
            "fair weak Config::ConfigVersion::attemptUpdate;",
            "fair weak each Config::ConfigVersion::attemptUpdate;",
            "",
            READ_A_B,
        ),
    ));
    let ids: std::collections::BTreeSet<String> = nodes(&both.wire)
        .iter()
        .filter(|node| node["semantic_form"] == "fairness")
        .map(|node| node["node_id"].to_string())
        .collect();
    assert_eq!(ids.len(), 2);
}

/// FR-488-AC-10: an `align skip` operation is the `operation_anchor` node a
/// state clause naming it shares.
#[trace("TC-1266", "FR-488-AC-10")]
#[test]
fn an_align_skip_operation_shares_the_state_clause_anchor() {
    let declarations = format!(
        "post VersionUnchanged using v on Config::ConfigVersion::attemptUpdate {{ \
         self.versionNumber = pre(self.versionNumber) }}\n{}",
        hyper(
            "Skip",
            "",
            "",
            "align skip { Config::ConfigVersion::attemptUpdate } match { a.step.op = b.step.op }",
            READ_A_B,
        )
    );
    let compiled = compile(&unit(INFINITE, &declarations));
    let node = hyper_node(&compiled.wire);
    let skipped = binding(&node["body"], "align_skip")["members"]
        .as_array()
        .unwrap();
    assert_eq!(skipped.len(), 1);
    let anchor = node_via(&compiled.wire, &skipped[0]);
    assert_eq!(anchor["semantic_form"], "operation_anchor");
    assert_eq!(
        nodes(&compiled.wire)
            .iter()
            .filter(|node| node["semantic_form"] == "operation_anchor")
            .count(),
        1
    );
    admit(&compiled);
}

/// FR-488-AC-12: equivalent renamed declarations share one node with
/// distinct `claim` ordinals.
#[trace("TC-1266", "FR-488-AC-11", "FR-488-AC-12")]
#[test]
fn equal_clauses_share_a_node_and_differing_ones_do_not() {
    let twice = compile(&unit(
        INFINITE,
        &format!(
            "{}\n{}",
            non_interference(),
            non_interference().replace("NonInterference", "Other")
        ),
    ));
    let hyper_nodes: Vec<_> = nodes(&twice.wire)
        .iter()
        .filter(|node| node["semantic_form"] == "hyperproperty")
        .collect();
    assert_eq!(hyper_nodes.len(), 1);
    let ordinals: Vec<u64> = hyper_nodes[0]["occurrences"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|occurrence| occurrence["role"] == "claim")
        .map(|occurrence| occurrence["ordinal"].as_u64().unwrap())
        .collect();
    assert_eq!(ordinals, [0, 1]);
}

/// FR-488-AC-14, AC-15: the checked clause's `occurrence()` equals the I2
/// reader's triple; an unknown or non-hyper node is `hyper-root-unresolved`;
/// the body wrapper is no temporal clause root.
#[trace("TC-1266", "FR-488-AC-14", "FR-488-AC-15")]
#[test]
fn the_occurrence_round_trips_and_the_wrapper_is_no_clause_root() {
    let compiled = compile(&unit(INFINITE, &non_interference()));
    let admitted = admit(&compiled);
    let roots = hyper_roots(&admitted).expect("the roots read");
    assert_eq!(roots.len(), 1);
    let [(clause, _)] = hyper_checks(&compiled.package)[..] else {
        panic!("one clause");
    };
    assert_eq!(clause.occurrence(), Some(roots[0].occurrence()));
    let occurrence = clause.occurrence().expect("an assembled clause");
    let resolved = resolve_hyper_root(&admitted, occurrence).expect("resolves");
    assert_eq!(&resolved, &roots[0]);

    let wrapper = roots[0].body().expect("a body wrapper").clone();
    let wrapper_triple = origin("claim", 0);
    let wrapper_key = OccurrenceKey::new(wrapper.clone(), wrapper_triple.clone());
    assert_eq!(
        resolve_hyper_root(&admitted, &wrapper_key),
        Err(HyperRootUnresolved {
            root: wrapper_key.clone()
        })
    );
    assert_eq!(HyperRootUnresolved::TAG, "hyper-root-unresolved");
    let wrong_ordinal =
        OccurrenceKey::new(roots[0].occurrence().node().clone(), origin("claim", 7));
    assert!(resolve_hyper_root(&admitted, &wrong_ordinal).is_err());

    assert_eq!(clause_roots(&admitted).expect("reads"), []);
    assert!(resolve_clause_root(&admitted, &wrapper_key).is_err());
}

/// FR-488-AC-18, AC-19: a fairness set under a bounded profile is refused
/// `unsupported_construct`/`not-yet-implemented` as not emitted.
#[trace("TC-1266", "FR-488-AC-20")]
#[test]
fn a_fairness_set_under_a_bounded_profile_is_not_emitted() {
    let declarations = hyper(
        "Bounded",
        "fair weak Config::ConfigVersion::attemptUpdate;",
        "",
        "",
        "eventually [0, 2] holds(c.versionNumber @ a = c.versionNumber @ b)",
    );
    let refusals = refusals(&unit(EVENT, &declarations));
    assert!(
        refusals.iter().any(|refusal| matches!(
            refusal.cause.as_ref(),
            CheckCause::Temporal(cause) if matches!(**cause, TemporalCause::NotEmitted { .. })
        )),
        "{refusals:?}"
    );
}

// ---------------------------------------------------------------------
// Models with operations that take parameters, and several aliases.
// ---------------------------------------------------------------------

/// The ConfigVersion domain package under `identity`, with `step(i)` and
/// `mix()` added to `ConfigVersion` (ADR-023 §8's vault shape).
fn vault(identity: &str) -> Vec<u8> {
    let mut document: Value = serde_json::from_str(config_version_unit::DOMAIN_PACKAGE).unwrap();
    let attempt = document["types"][1]["operations"][0].clone();
    let operation = |name: &str, params: Value| {
        let mut operation = attempt.clone();
        operation["name"] = json!(name);
        operation["identity"] = json!(format!("ix://example/config-version/ConfigVersion/{name}"));
        operation["params"] = params;
        operation["frame"] = json!({"modifies": [], "creates": [], "deletes": []});
        operation
    };
    let parameter = json!({
        "identity": "ix://example/config-version/ConfigVersion/step/i",
        "name": "i",
        "typeRef": "ix://example/config-version/VersionNumber",
        "presence": "required",
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"generated": {
            "generatorIdentity": "ix://example/config-version/ConfigVersion/step/i",
            "generatorVersion": "1.0.0",
            "inputIdentities": ["ix://example/config-version/ConfigVersion/step/i"],
        }},
    });
    let step = operation("step", json!([parameter]));
    let mix = operation("mix", json!([]));
    document["types"][1]["operations"] = json!([attempt, step, mix]);
    serde_json::to_string(&document)
        .unwrap()
        .replace("example/config-version", identity)
        .into_bytes()
}

fn alias_identity(alias: &str) -> &'static str {
    match alias {
        "V" => "example/config-version",
        "S" => "example/device-saving",
        "N" => "example/device-normal",
        other => panic!("no model {other}"),
    }
}

/// A unit over the models `aliases` under `profile`, then `declarations`.
fn world_unit(profile: &str, aliases: &[&str], declarations: &str) -> (String, Vec<Vec<u8>>) {
    let mut text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile t = \"{profile}\";\n"
    );
    let mut documents = Vec::new();
    for alias in aliases {
        let identity = alias_identity(alias);
        let document = vault(identity);
        text.push_str(&format!("model {alias} = \"{identity}\";\n"));
        documents.push(document);
    }
    text.push_str(declarations);
    text.push('\n');
    (text, documents)
}

fn packages_of(documents: &[Vec<u8>]) -> fsl_semantics::model::intake::ModelPackageInput {
    crate::emit::tests::model_input(documents.iter().map(Vec::as_slice)).unwrap()
}

/// A built world: the checked clauses, the emission, the wire and the
/// documents it was admitted against.
struct Built {
    package: crate::CheckedPackage,
    emission: Emission,
    wire: Value,
    documents: Vec<Vec<u8>>,
}

impl Built {
    fn types(&self) -> &TypeEnvironment {
        self.package.checker_record().scope().types()
    }
}

/// A linked package as the owner of its checked type environment.
#[derive(Debug)]
struct TypesOf(crate::CheckedPackage);

impl filament_semantic_value::relationship_extent::TypeEnvironmentOwner for TypesOf {
    fn type_environment(&self) -> &TypeEnvironment {
        self.0.checker_record().scope().types()
    }
}

fn build(profile: &str, aliases: &[&str], declarations: &str) -> Built {
    let (text, documents) = world_unit(profile, aliases, declarations);
    let (graph, owner) = check_prepared(
        assemble_with_models(text.as_bytes(), &packages_of(&documents))
            .expect("the unit assembles"),
        CheckMode::Linked,
        CheckingLimits::default(),
    )
    .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}\n{text}"));
    let mut selections = graph
        .checked()
        .temporal_clauses()
        .iter()
        .filter(|temporal| {
            temporal.clause().profile()
                == filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension
        })
        .map(|temporal| {
            crate::emit::temporal_clock_selection(
                graph.source().clone(),
                crate::emit::tests::temporal_span(&graph, temporal),
                filament_contract_model::ClockConfiguration::EventPosition {
                    sequence_authority: "test-hyper-events".into(),
                },
            )
        })
        .collect::<Vec<_>>();
    selections.extend(
        graph
            .checked().hyper_clauses()
            .iter()
            .zip(graph.hyper_clause_facts())
            .filter(|(hyper, _)| {
                hyper.profile()
                    == filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension
            })
            .flat_map(|(hyper, facts)| {
                hyper.quantifiers().iter().map(|quantifier| {
                    let mut selection = crate::emit::temporal_clock_selection(
                        graph.source().clone(),
                        facts.span(),
                        filament_contract_model::ClockConfiguration::EventPosition {
                            sequence_authority: "test-hyper-events".into(),
                        },
                    );
                    selection.trace = Some(quantifier.variable().into());
                    selection
                })
            }),
    );
    let package = crate::link_prepared(graph, owner).expect("the original source owner links");
    let emission =
        super::temporal_clause::emit_selected(&package, &selections, crate::EmitLimits::fixture())
            .expect("the package emits");
    assert_eq!(emission.omitted(), []);
    let wire = wire(&emission);
    Built {
        package,
        emission,
        wire,
        documents,
    }
}

const PACKAGE_EQUAL: &str = "hyper Equal using t over behaviours (c: V::ConfigVersion) \
    forall trace a of V forall trace b of V \
    { always holds(c.versionNumber @ a <= 3 and c.versionNumber @ b <= 3) }";

fn supplied_hyper(
    built: &Built,
    admitted: &filament_contract_model::CheckedPackageV2,
    run: impl FnOnce(crate::BarePackage<'_>),
) {
    let (bounds, storage) = crate::emit::tests::execution();
    let identities =
        crate::emit::identity_rows::identity_rows(
            &built.emission,
            admitted,
            &bounds,
            &storage,
        )
            .expect("the producer identity rows admit");
    let equality =
        crate::emit::equality_reader::equality_witness(
            &built.emission,
            admitted,
            &bounds,
            &storage,
        )
            .expect("the producer equality rows admit");
    let bare = crate::BarePackage::new(admitted)
        .with_supply(
            crate::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &bounds,
            &storage,
        )
        .expect("identity supply joins");
    run(bare);
}

/// Function calls retain trace-variable reads in the package normal form,
/// matching the source checker when corresponding values from two traces
/// flow through the same pure function.
#[trace("FR-940-AC-20", "TC-3126")]
#[test]
fn a_package_hyper_form_preserves_copy_groups_through_function_calls() {
    let declarations = "function f using v(x: Integer): Integer pure { x }\n\
        hyper Called using t over behaviours (c: V::ConfigVersion) \
        forall trace a of V forall trace b of V \
        { always holds(f(c.versionNumber @ a) = f(c.versionNumber @ b)) }";
    let built = build(INFINITE, &["V"], declarations);
    let (source, _) = hyper_checks(&built.package)[0];
    assert_eq!(
        source.copy_group().classes(),
        [vec!["a".to_owned(), "b".to_owned()]]
    );

    let admitted = admitted(&built);
    let root = hyper_roots(&admitted).expect("hyper roots").remove(0);
    supplied_hyper(&built, &admitted, |bare| {
        let form = bare
            .hyper_clause_form(root.occurrence(), &execution().0, &execution().1)
            .expect("package hyper form");
        let (rebuilt, _) = fsl_semantics::source::package_hyper_clause(
            form,
            built.types(),
            1_000_000,
            &execution().0,
            &execution().1,
        )
        .expect("package form rebuilds");
        assert_eq!(rebuilt.copy_group(), source.copy_group());
        assert_eq!(
            rebuilt.copy_group().classes(),
            [vec!["a".to_owned(), "b".to_owned()]]
        );
    });
}

/// gives swaps to the universal variables of a form with no
/// existential one. A symmetric `forall exists` body therefore rebuilds with
/// no copy group, as the source route classifies it, although the package
/// normal form is symmetric under the swap.
#[trace("FR-940-AC-17", "FR-940-AC-16")]
#[test]
fn a_forall_exists_package_hyper_form_rebuilds_the_source_copy_group() {
    let declaration = "hyper Matched using t over behaviours (c: V::ConfigVersion) \
        forall trace a of V exists trace b of V \
        { always holds(c.versionNumber @ a = c.versionNumber @ b) }";
    let built = build(INFINITE, &["V"], declaration);
    let (source, _) = hyper_checks(&built.package)[0];
    assert!(source.copy_group().classes().is_empty());
    assert!(source.copy_group().generators().is_empty());

    let admitted = admitted(&built);
    let root = hyper_roots(&admitted).expect("hyper roots").remove(0);
    supplied_hyper(&built, &admitted, |bare| {
        let form = bare
            .hyper_clause_form(root.occurrence(), &execution().0, &execution().1)
            .expect("package hyper form");
        assert!(
            !form.copy_group.classes().is_empty(),
            "the fixture's package facts hold a swap to leave out"
        );
        let (rebuilt, _) = fsl_semantics::source::package_hyper_clause(
            form,
            built.types(),
            1_000_000,
            &execution().0,
            &execution().1,
        )
        .expect("package form rebuilds");
        assert_eq!(rebuilt.form(), source.form());
        assert_eq!(rebuilt.copy_group(), source.copy_group());
    });
}

/// FR-940's hyper-form contract: real emitted Equal facts rebuild without
/// a source expression, preserving the two traces and their copy swap.
#[trace("FR-940-AC-16")]
#[test]
fn a_universal_package_hyper_form_rebuilds_equal_from_emitted_facts() {
    let built = build(INFINITE, &["V"], PACKAGE_EQUAL);
    let admitted = admitted(&built);
    let roots = hyper_roots(&admitted).expect("hyper roots");
    let [root] = roots.as_slice() else {
        panic!("one emitted Equal");
    };
    supplied_hyper(&built, &admitted, |bare| {
        let mut form = bare
            .hyper_clause_form(root.occurrence(), &execution().0, &execution().1)
            .expect("Equal package facts");
        // The populations that overlap each parameter's type come from the
        // supplied domain packages, as the analysis entry reads them.
        let selections = crate::AnalysisView::model_selections(&bare);
        let packages = packages_of(&built.documents);
        let inputs = fsl_semantics::model::observation::ModelSelections::new(&selections, &[]);
        let owners = fsl_semantics::model::state::StateModel::prepare_normalized_models(
            inputs,
            &packages,
            fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
            &execution().0,
            &execution().1,
        )
        .expect("the selected packages re-admit");
        let model = fsl_package_read::bare::state_model_with_population_domains_and_type_owner(
            inputs,
            std::sync::Arc::new(TypesOf(build(INFINITE, &["V"], PACKAGE_EQUAL).package)),
            &owners,
        )
        .expect("the selected packages build a model");
        form.bind_populations(&model, &execution().0, &execution().1)
            .expect("the populations bind");
        assert_eq!(form.name, "Equal");
        assert_eq!(
            form.profile,
            filament_checked::model::temporal::TemporalProfile::InfiniteTrace
        );
        assert_eq!(form.aliases, ["V"]);
        assert_eq!(
            form.quantifiers
                .iter()
                .map(|q| q.variable.as_str())
                .collect::<Vec<_>>(),
            ["a", "b"]
        );
        assert_eq!(
            form.atom_slots,
            [
                filament_checked::construct::atom_slot(0, 0),
                filament_checked::construct::atom_slot(1, 0)
            ]
        );
        assert_eq!(form.atoms.len(), 1);
        assert_eq!(form.atoms[0].2, 2);
        let (rebuilt, rebuilt_facts) = fsl_semantics::source::package_hyper_clause(
            form,
            built.types(),
            1_000_000,
            &execution().0,
            &execution().1,
        )
        .expect("the admitted facts rebuild");
        let (source, source_facts) = hyper_checks(&built.package)[0];
        assert_eq!(rebuilt.name(), source.name());
        assert_eq!(rebuilt_facts.span(), source_facts.span());
        let holds_spans: Vec<_> = (0..rebuilt.formula().nodes().len())
            .filter_map(|index| rebuilt_facts.atom_span(index))
            .collect();
        assert_eq!(holds_spans, [rebuilt_facts.span()]);
        let aliases_of = |clause: &filament_checked::model::hyper::CheckedHyperClause| {
            (
                clause
                    .parameters()
                    .iter()
                    .map(|parameter| parameter.alias().to_owned())
                    .collect::<Vec<_>>(),
                clause
                    .quantifiers()
                    .iter()
                    .map(|quantifier| quantifier.model_alias().to_owned())
                    .collect::<Vec<_>>(),
            )
        };
        assert_eq!(aliases_of(&rebuilt), aliases_of(source));
        assert_eq!(rebuilt.parameters(), source.parameters());
        for index in 0..source.parameters().len() {
            assert!(!source_facts.parameter_populations(index).is_empty());
            assert_eq!(
                rebuilt_facts.parameter_populations(index),
                source_facts.parameter_populations(index)
            );
        }
        assert_eq!(rebuilt.quantifiers(), source.quantifiers());
        assert_eq!(rebuilt.formula().nodes(), source.formula().nodes());
        assert_eq!(rebuilt_facts.operators(), source_facts.operators());
        assert_eq!(
            rebuilt.form(),
            Some(filament_checked::model::hyper::HyperForm::Universal)
        );
        assert_eq!(rebuilt.copy_group(), source.copy_group());
        assert_eq!(
            rebuilt.copy_group().classes(),
            [vec!["a".to_owned(), "b".to_owned()]]
        );
        assert_eq!(rebuilt.copy_group().generators()[0].atoms(), [0]);
        assert_eq!(rebuilt.occurrence(), Some(root.occurrence()));
        for (index, node) in rebuilt.formula().nodes().iter().enumerate() {
            if matches!(node, filament_checked::model::temporal::FormulaNode::Holds) {
                let atom =
                    filament_checked::model::temporal::FormulaNodeId::from_arena_index(index);
                assert!(rebuilt.condition(atom).is_none());
                let (_, slots) = rebuilt
                    .package_atoms()
                    .get(&index)
                    .expect("package atom identity");
                assert_eq!(*slots, 2);
            }
        }
    });
}

/// FR-400-AC-70 (package route): a clause rebuilt from its emitted facts
/// returns the fairness-preserving copy group recorded here. Each route
/// numbers atoms in its own formula order, so the permutations are the
/// route's own; the classes are the source clause's. These fixtures have
/// no fairness set, so the group is the clause's
/// copy group.
#[trace("FR-400-AC-70")]
#[test]
fn a_package_hyper_clause_has_the_recorded_fairness_preserving_copy_group() {
    let header = "hyper H using t over behaviours (v: V::ConfigVersion)";
    let three = format!(
        "{header} forall trace a of V forall trace b of V forall trace c of V \
         {{ always (holds(v.versionNumber @ a = v.versionNumber @ b) \
         and holds(v.versionNumber @ b = v.versionNumber @ c) \
         and holds(v.versionNumber @ a = v.versionNumber @ c)) }}"
    );
    let two_classes = format!(
        "{header} forall trace a of V forall trace b of V \
         forall trace c of V forall trace d of V \
         {{ always (holds(v.versionNumber @ a = v.versionNumber @ b) \
         and holds(v.versionNumber @ c = v.versionNumber @ d)) }}"
    );
    let forall_exists = format!(
        "{header} forall trace a of V exists trace b of V \
         {{ always holds(v.versionNumber @ a = v.versionNumber @ b) }}"
    );
    let corpus = [
        ("pair", PACKAGE_EQUAL, r#"[["a", "b"]] [(0, 1, [0])]"#),
        ("forall exists", forall_exists.as_str(), "[] []"),
        (
            "three",
            three.as_str(),
            r#"[["a", "b", "c"]] [(0, 1, [0, 2, 1]), (1, 2, [2, 1, 0])]"#,
        ),
        (
            "two classes",
            two_classes.as_str(),
            r#"[["a", "b"], ["c", "d"]] [(0, 1, [0, 1]), (2, 3, [0, 1])]"#,
        ),
    ];
    for (name, declaration, recorded) in corpus {
        let built = build(INFINITE, &["V"], declaration);
        let (source, _) = hyper_checks(&built.package)[0];
        let admitted = admitted(&built);
        let root = hyper_roots(&admitted).expect("hyper roots").remove(0);
        supplied_hyper(&built, &admitted, |bare| {
            let form = bare
                .hyper_clause_form(root.occurrence(), &execution().0, &execution().1)
                .expect("package hyper form");
            let (rebuilt, _) = fsl_semantics::source::package_hyper_clause(
                form,
                built.types(),
                1_000_000,
                &execution().0,
                &execution().1,
            )
            .expect("package form rebuilds");
            let kept = rebuilt.fairness_preserving_copy_group();
            let generators: Vec<_> = kept
                .generators()
                .iter()
                .map(|generator| {
                    (
                        generator.first(),
                        generator.second(),
                        generator.atoms().to_vec(),
                    )
                })
                .collect();
            assert_eq!(
                format!("{:?} {generators:?}", kept.classes()),
                recorded,
                "{name}"
            );
            assert_eq!(kept, rebuilt.copy_group(), "{name}");
            assert_eq!(
                kept.classes(),
                source.fairness_preserving_copy_group().classes(),
                "{name}"
            );
        });
    }
}

/// The form refuses an unknown trace after strict admission. The pinned
/// reader itself refuses duplicate slot levels before a form can be read.
#[trace("FR-940-AC-19")]
#[test]
fn a_package_hyper_form_refuses_unknown_traces_and_the_reader_refuses_duplicate_levels() {
    for defect in ["unknown-trace", "duplicate-level"] {
        let built = build(INFINITE, &["V"], PACKAGE_EQUAL);
        let mut changed = built.wire.clone();
        let nodes = changed["semantic_graph"]["nodes"]
            .as_array_mut()
            .expect("nodes");
        let zero_level = binding(
            &nodes
                .iter()
                .find(|node| {
                    node["semantic_form"] == "parameter"
                        && text(binding(&node["body"], "name")) == "slot_sc_sa"
                })
                .expect("a slot")["body"],
            "level",
        )
        .clone();
        let target = nodes
            .iter_mut()
            .find(|node| {
                node["semantic_form"] == "parameter"
                    && text(binding(&node["body"], "name")) == "slot_sc_sb"
            })
            .expect("b slot");
        let field = if defect == "unknown-trace" {
            "name"
        } else {
            "level"
        };
        let member = target["body"]["members"]
            .as_array_mut()
            .expect("parameter members")
            .iter_mut()
            .find(|member| member["name"] == field)
            .expect("slot member");
        if defect == "unknown-trace" {
            member["value"]["value"] = json!("slot_sc_sz");
        } else {
            // Keep the integer literal's admitted type as well as its value.
            member["value"] = zero_level;
        }
        if defect == "duplicate-level" {
            assert_eq!(
                strict_verdict(&built, &changed),
                Some((
                    "InvalidSemanticGraph".to_owned(),
                    "/semantic_graph/nodes/11/body/members/1".to_owned(),
                ))
            );
            continue;
        }
        assert_eq!(strict_verdict(&built, &changed), None);
        let mut evidence = read_evidence(&built.emission);
        for document in &built.documents {
            evidence
                .insert_domain_package_document(package_identity(document), document.clone())
                .expect("model evidence");
        }
        let read = crate::read::read_checked_package_v2(
            &jcs(&changed),
            library(),
            V2ReadLimits::fixture(),
            &evidence,
        )
        .expect("strict FSL reader admits")
        .into_value();
        let admitted = read.admitted;
        let root = hyper_roots(&admitted).expect("hyper roots").remove(0);
        supplied_hyper(&built, &admitted, |bare| {
            assert!(matches!(
                bare.project_hyper_holds(root.occurrence(), 1, &execution().0, &execution().1),
                Err(crate::BareClauseRefusal::Selection(
                    crate::bare_slot::BareSelectionFailure::Slot(
                        crate::protocol_selection::SlotSelectionFailure::MalformedNode(node)
                    )
                )) if &node == root.occurrence().node()
            ));
            let error = bare
                .hyper_clause_form(root.occurrence(), &execution().0, &execution().1)
                .expect_err("malformed package hyper slot");
            let crate::BareClauseRefusal::Selection(crate::bare_slot::BareSelectionFailure::Slot(
                crate::protocol_selection::SlotSelectionFailure::MalformedNode(node),
            )) = error
            else {
                panic!("typed malformed-node refusal: {error:?}");
            };
            assert_eq!(&node, root.occurrence().node());
        });
    }
}

/// An otherwise typed function call can carry two trace roots into a model
/// read. Admission retains it, but projection must refuse ambiguous ownership.
#[trace("FR-940-AC-19")]
#[test]
fn a_package_hyper_atom_refuses_an_admitted_mixed_component_receiver() {
    let declarations = "function choose_ref using v(x: Reference<V::ConfigVersion>, \
        y: Reference<V::ConfigVersion>): Reference<V::ConfigVersion> pure { x }\n\
        hyper Equal using t over behaviours (c: V::ConfigVersion) \
        forall trace a of V forall trace b of V \
        { always holds(deref(choose_ref(c, c)).versionNumber @ a <= 3 and c.versionNumber @ b <= 3) }";
    let built = build(INFINITE, &["V"], declarations);
    let original = admitted(&built);
    let root = hyper_roots(&original).expect("hyper roots").remove(0);
    supplied_hyper(&built, &original, |bare| {
        let form = bare
            .hyper_clause_form(root.occurrence(), &execution().0, &execution().1)
            .expect("unmodified form");
        assert!(bare
            .project_hyper_holds(
                root.occurrence(),
                form.atoms[0].0,
                &execution().0,
                &execution().1
            )
            .is_ok());
    });
    let mut changed = built.wire.clone();
    let slot_b = slots(&changed)["slot_sc_sb"]["node_id"].clone();
    let call = changed["semantic_graph"]["nodes"]
        .as_array_mut()
        .expect("nodes")
        .iter_mut()
        .find(|node| node["body"]["operation"]["identity"] == "filament.op.function.call")
        .expect("the receiver's pure function call");
    call["body"]["arguments"][2]["target"] = slot_b.clone();
    let graph =
        fsl_package_read::internal::read::wire_graph(&original, &execution().0, &execution().1)
            .expect("structural keys");
    let dependencies = call["dependencies"]
        .as_array_mut()
        .expect("call dependencies");
    dependencies.push(slot_b);
    dependencies.sort_by_key(|dependency| {
        graph
            .key_of_value(dependency, &execution().0, &execution().1)
            .expect("dependency key")
    });
    assert_eq!(strict_verdict(&built, &changed), None);
    let mut evidence = read_evidence(&built.emission);
    for document in &built.documents {
        evidence
            .insert_domain_package_document(package_identity(document), document.clone())
            .expect("model evidence");
    }
    let admitted = crate::read::read_checked_package_v2(
        &jcs(&changed),
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    )
    .expect("strict FSL reader admits")
    .into_value()
    .admitted;
    let root = hyper_roots(&admitted).expect("hyper roots").remove(0);
    supplied_hyper(&built, &admitted, |bare| {
        assert!(
            matches!(bare.project_hyper_holds(root.occurrence(), 1, &execution().0, &execution().1),
            Err(crate::BareClauseRefusal::Selection(crate::bare_slot::BareSelectionFailure::Slot(
                crate::protocol_selection::SlotSelectionFailure::MalformedNode(node))))
                if &node == root.occurrence().node())
        );
    });
}

/// A model read in a separate function context has no admitted atom-slot
/// owner and cannot silently observe the first trace component.
#[test]
fn a_package_hyper_atom_refuses_unowned_function_body_reads() {
    let declarations = "function read_ref using v(x: Reference<V::ConfigVersion>): Integer \
        pure { deref(x).versionNumber }\n\
        hyper Equal using t over behaviours (c: V::ConfigVersion) \
        forall trace a of V forall trace b of V \
        { always holds(read_ref(c) @ a <= 3 and c.versionNumber @ b <= 3) }";
    let built = build(INFINITE, &["V"], declarations);
    let admitted = admitted(&built);
    let root = hyper_roots(&admitted).expect("hyper roots").remove(0);
    supplied_hyper(&built, &admitted, |bare| {
        let form = bare
            .hyper_clause_form(root.occurrence(), &execution().0, &execution().1)
            .expect("the package form");
        assert!(
            matches!(bare.project_hyper_holds(root.occurrence(), form.atoms[0].0, &execution().0, &execution().1),
            Err(crate::BareClauseRefusal::Selection(crate::bare_slot::BareSelectionFailure::Slot(
                crate::protocol_selection::SlotSelectionFailure::MalformedNode(node))))
                if &node == root.occurrence().node())
        );
    });
}

/// A constructor rejects inconsistent atoms rather than granting a checked
/// clause with a missing predicate or a foreign slot count.
#[trace("FR-940-AC-16")]
#[test]
fn a_package_hyper_constructor_refuses_inconsistent_atom_facts() {
    let built = build(INFINITE, &["V"], PACKAGE_EQUAL);
    let admitted = admitted(&built);
    let root = hyper_roots(&admitted).expect("hyper roots").remove(0);
    supplied_hyper(&built, &admitted, |bare| {
        for defect in 0..3 {
            let mut changed = bare
                .hyper_clause_form(root.occurrence(), &execution().0, &execution().1)
                .expect("Equal facts");
            match defect {
                0 => changed.atoms.clear(),
                1 => changed.atoms[0].2 = 1,
                2 => {
                    changed.atom_slots[0] =
                        filament_checked::construct::atom_slot(2, changed.atom_slots[0].parameter())
                }
                _ => unreachable!(),
            }
            assert!(matches!(
                fsl_semantics::source::package_hyper_clause(
                    changed,
                    built.types(),
                    1_000_000,
                    &execution().0,
                    &execution().1
                ),
                Err(fsl_semantics::source::PackageClauseRefusal::Shape)
            ));
        }
    });
}

/// The declared symmetry classes and the executable swaps describe one group.
#[trace("FR-940-AC-16")]
#[test]
fn a_package_hyper_constructor_refuses_inconsistent_copy_classes() {
    let built = build(INFINITE, &["V"], PACKAGE_EQUAL);
    let admitted = admitted(&built);
    let root = hyper_roots(&admitted).expect("hyper roots").remove(0);
    supplied_hyper(&built, &admitted, |bare| {
        for defect in [
            "ghost",
            "overlap",
            "missing",
            "reversed",
            "extra",
            "cross-alias",
        ] {
            let mut changed = bare
                .hyper_clause_form(root.occurrence(), &execution().0, &execution().1)
                .expect("Equal facts");
            let mut classes = changed.copy_group.classes().to_vec();
            let mut generators = changed.copy_group.generators().to_vec();
            match defect {
                "ghost" => classes[0][1] = "ghost".to_owned(),
                "overlap" => classes.push(vec!["a".to_owned(), "b".to_owned()]),
                "missing" => generators.clear(),
                "reversed" => classes[0].reverse(),
                "extra" => classes.clear(),
                "cross-alias" => {
                    changed.aliases.push("W".to_owned());
                    changed.quantifiers[1].alias = "W".to_owned();
                    // Remove slots so this variant reaches group validation.
                    changed.atom_slots.clear();
                    changed.atoms[0].2 = 0;
                }
                _ => unreachable!(),
            }
            changed.copy_group = filament_checked::construct::copy_group(classes, generators);
            assert!(
                matches!(
                    fsl_semantics::source::package_hyper_clause(
                        changed,
                        built.types(),
                        1_000_000,
                        &execution().0,
                        &execution().1
                    ),
                    Err(fsl_semantics::source::PackageClauseRefusal::Shape)
                ),
                "{defect}"
            );
        }
    });
}

/// Expression provenance can move without changing any package hyper fact.
#[trace("FR-940-AC-16")]
#[test]
fn package_hyper_spans_use_only_the_claim_declaration_region() {
    let built = build(INFINITE, &["V"], PACKAGE_EQUAL);
    let original = admitted(&built);
    let root = hyper_roots(&original).expect("hyper roots").remove(0);
    let mut expected = None;
    supplied_hyper(&built, &original, |bare| {
        expected = Some(
            bare.hyper_clause_form(root.occurrence(), &execution().0, &execution().1)
                .expect("Equal facts"),
        );
    });
    let expected = expected.expect("form");
    let mut changed = built.wire.clone();
    let holds = nodes(&changed)
        .iter()
        .find(|node| node["body"]["operation"]["identity"] == "filament.op.temporal.holds")
        .expect("holds node")["node_id"]
        .clone();
    let source = changed["source_map"]
        .as_array_mut()
        .expect("source map")
        .iter_mut()
        .find(|source| source["node_id"] == holds && source["role"] == "expression")
        .expect("holds expression region");
    let ordinal = source["ordinal"].clone();
    let region = &mut source["regions"][0];
    let old_region = region.clone();
    let old_start = region["start"].as_u64().expect("start");
    let end = region["end"].as_u64().expect("end");
    assert!(old_start + 1 < end);
    region["start"] = json!(old_start + 1);
    let new_region = region.clone();
    let names = changed["claim_names"].as_array().expect("claim names");
    let [claim] = names.as_slice() else {
        panic!("one owning hyper claim: {names:?}");
    };
    assert_eq!(claim["name"], "Equal");
    let declaration = claim["declaration"].clone();
    let occurrence = claim["occurrence"]["ordinal"].clone();
    let uses = changed["checked_term_data"]["use_locations"]
        .as_array_mut()
        .expect("the emitted hyper clause retains consuming uses");
    let selected = uses
        .iter_mut()
        .filter(|row| {
            row["application"] == holds
                && row["occurrence"]["role"] == "expression"
                && row["occurrence"]["ordinal"] == ordinal
                && row["region"] == old_region
        })
        .collect::<Vec<_>>();
    let [selected] = selected.try_into().expect("one original holds use");
    assert_eq!(selected["root"]["declaration"], declaration);
    assert_eq!(selected["root"]["occurrence"], occurrence);
    assert_eq!(selected["root"]["slot"]["kind"], "formula");
    assert_eq!(selected["visit"], 1);
    selected["region"] = new_region;
    assert_eq!(strict_verdict(&built, &changed), None);
    let mut evidence = read_evidence(&built.emission);
    for document in &built.documents {
        evidence
            .insert_domain_package_document(package_identity(document), document.clone())
            .expect("model evidence");
    }
    let changed = crate::read::read_checked_package_v2(
        &jcs(&changed),
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    )
    .expect("changed provenance admits")
    .into_value()
    .admitted;
    supplied_hyper(&built, &changed, |bare| {
        let actual = bare
            .hyper_clause_form(root.occurrence(), &execution().0, &execution().1)
            .expect("same facts");
        assert_eq!(actual.formula, expected.formula);
        assert_eq!(actual.atoms, expected.atoms);
        assert_eq!(actual.copy_group, expected.copy_group);
        assert_eq!(actual.normal_body, expected.normal_body);
        assert_eq!(actual.span, expected.span);
        let spans: Vec<_> = actual
            .formula
            .iter()
            .filter_map(|node| match node {
                fsl_semantics::check::PackageFormulaNode::Holds { span } => Some(*span),
                _ => None,
            })
            .collect();
        assert_eq!(spans, [actual.span]);
    });
}

/// FSpec FR-322-AC-453 / FR-640-AC-12: a hyperproperty's event-position
/// rows are keyed by its node, occurrence and quantifier alias, and the I2
/// reader rejects a row whose trace does not name that hyperproperty's group.
#[trace("TC-483", "FSpec-FR-322-AC-453", "FR-640-AC-12")]
#[test]
fn hyper_clock_rows_are_trace_keyed_and_reader_rejects_an_unknown_trace() {
    let declaration = "hyper Saves using t over behaviours \
         (d: V::ConfigVersion, e: N::ConfigVersion) \
         forall trace s of V forall trace n of N \
         { always[0,3] holds(d.versionNumber @ s = e.versionNumber @ n) }";
    let built = build(EVENT, &["V", "N"], declaration);
    let rows = built.wire["temporal_bindings"]
        .as_array()
        .expect("temporal binding rows");
    let hyper_id = &hyper_node(&built.wire)["node_id"];
    assert_eq!(rows.len(), 2, "one row per quantified trace: {rows:?}");
    assert_eq!(
        rows.iter()
            .map(|row| row["trace"].as_str().unwrap())
            .collect::<Vec<_>>(),
        ["s", "n"]
    );
    assert!(rows.iter().all(|row| &row["declaration"] == hyper_id));
    assert!(rows.iter().all(|row| row["clock_name"] == "model-steps"));
    assert_eq!(rows[0]["clock"]["sequence_authority"], "test-hyper-events");
    let package = admitted(&built);
    assert_eq!(
        package.temporal_bindings().expect("admitted rows"),
        rows.iter()
            .map(|row| serde_json::from_value(row.clone()).expect("binding row"))
            .collect::<Vec<filament_contract_model::TemporalBinding>>()
    );

    let mut invalid_wire = built.wire.clone();
    invalid_wire["temporal_bindings"][0]["trace"] = "unknown".into();
    let invalid_bytes = crate::emit::tests::wire_bytes(&invalid_wire).expect("wire bytes");
    let mut evidence = CheckedPackageEvidence::new();
    for feature in invalid_wire["lock"]["required_features"]
        .as_array()
        .unwrap()
    {
        evidence.support_feature(feature.as_str().unwrap());
    }
    for document in &built.documents {
        evidence
            .insert_domain_package_document(package_identity(document), document.clone())
            .expect("a fresh evidence key");
    }
    let refusal = crate::read::read_checked_package_v2(
        &invalid_bytes,
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    );
    let Err(fsl_foundation::diagnostic::StageFailure::Refused(refusal)) = refusal else {
        panic!("the I2 reader refuses the unknown trace");
    };
    let crate::read::V2ReadRefusal::Envelope { refusal, .. } = &refusal else {
        panic!("IR's reader refuses the unknown trace: {refusal:?}");
    };
    assert_eq!(
        refusal.code,
        filament_contract_model::CheckedPackageRefusalCode::InvalidPackage
    );
    assert_eq!(
        refusal.loci[0]
            .path
            .as_ref()
            .map(|pointer| pointer.as_str()),
        Some("/temporal_bindings/0/trace")
    );
}

/// The refusals of the world, with the unit text.
fn refused(
    profile: &str,
    aliases: &[&str],
    declarations: &str,
) -> (String, Vec<SemanticCheckRefusal>) {
    let (text, documents) = world_unit(profile, aliases, declarations);
    let refusals = assemble_with_models(text.as_bytes(), &packages_of(&documents))
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .expect_err("the unit is refused");
    (text, refusals)
}

/// FSL's full I2 read of `built`.
fn admitted(built: &Built) -> std::sync::Arc<filament_contract_model::CheckedPackageV2> {
    let mut evidence = CheckedPackageEvidence::new();
    for feature in built.wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    for document in &built.documents {
        evidence
            .insert_domain_package_document(package_identity(&document.clone()), document.clone())
            .expect("a fresh evidence key");
    }
    crate::read::read_checked_package_v2(
        built.emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    )
    .unwrap_or_else(|failure| panic!("the I2 read admits the package: {failure:?}"))
    .into_value()
    .admitted
}

/// The text a not-emitted refusal's span covers in `text`.
fn not_emitted_text<'t>(text: &'t str, refusals: &[SemanticCheckRefusal]) -> &'t str {
    let [SemanticCheckRefusal { cause, .. }] = refusals else {
        panic!("one temporal refusal: {refusals:?}");
    };
    let CheckCause::Temporal(cause) = cause.as_ref() else {
        panic!("one temporal refusal: {refusals:?}");
    };
    let TemporalCause::NotEmitted { span, .. } = &**cause else {
        panic!("not emitted: {cause:?}");
    };
    &text[span.start..span.end]
}

/// FR-488-AC-6: `SavesPower` over two aliases lists its subjects in order of
/// first naming, its parameters, and its slots by object parameter and trace.
#[trace("TC-1266", "FR-488-AC-6")]
#[test]
fn two_aliases_list_their_subjects_parameters_and_slots() {
    let declarations = "hyper SavesPower using t over behaviours \
         (d: S::ConfigVersion, e: N::ConfigVersion) forall trace s of S forall trace n of N \
         match { s.step.ConfigVersion::step.i = n.step.ConfigVersion::step.i } \
         { always holds(d.versionNumber @ s <= e.versionNumber @ n) }";
    let built = build(INFINITE, &["S", "N"], declarations);
    let body = &hyper_node(&built.wire)["body"];
    let subjects = binding(body, "subjects")["members"].as_array().unwrap();
    let names: Vec<_> = subjects
        .iter()
        .map(|m| m["name"].as_str().unwrap())
        .collect();
    assert_eq!(names, ["S", "N"]);
    assert_ne!(target(&subjects[0]["value"]), target(&subjects[1]["value"]));
    for subject in subjects {
        let root = node_via(&built.wire, &subject["value"]);
        assert_eq!(root["semantic_form"], "model_root");
    }
    let parameters = binding(body, "parameters")["members"].as_array().unwrap();
    let names: Vec<_> = parameters
        .iter()
        .map(|m| m["name"].as_str().unwrap())
        .collect();
    assert_eq!(names, ["d", "e"]);
    let slots = slots(&built.wire);
    assert!(slots.contains_key("slot_sd_ss") && slots.contains_key("slot_se_sn"));
    admitted(&built);
}

/// The `(name, level)` of every slot parameter node of `wire`.
fn slot_levels(wire: &Value) -> Vec<(String, String)> {
    let mut levels: Vec<(String, String)> = nodes(wire)
        .iter()
        .filter(|node| node["semantic_form"] == "parameter")
        .map(|node| {
            (
                text(binding(&node["body"], "name")).to_owned(),
                binding(&node["body"], "level")["value"]
                    .as_str()
                    .unwrap()
                    .to_owned(),
            )
        })
        .collect();
    levels.sort();
    levels
}

fn clause_over(name: &str, quantifiers: &str, match_block: &str) -> String {
    format!(
        "hyper {name} using t over behaviours (c: V::ConfigVersion) {quantifiers} \
         {match_block} {{ always holds(c.versionNumber @ a = c.versionNumber @ b) }}"
    )
}

/// FR-488-AC-30 (TC-3000): wrapper scope follows first body read, while slot
/// levels follow canonical names and do not depend on quantifier order.
#[trace("TC-3000", "FR-488-AC-30")]
#[test]
fn shared_hyper_wrappers_keep_canonical_slots_and_first_read_scope() {
    let body = "always holds(v.versionNumber @ a = v.versionNumber @ b)";
    let declaration = format!(
        "hyper Fwd using t over behaviours (v: V::ConfigVersion) \
         forall trace a of V forall trace b of V {{ {body} }}\n\
         hyper Rev using t over behaviours (v: V::ConfigVersion) \
         forall trace b of V forall trace a of V {{ {body} }}"
    );
    let both = build(INFINITE, &["V"], &declaration);
    let named_hyper = |name: &str| {
        let row = both.wire["claim_names"]
            .as_array()
            .expect("claim names")
            .iter()
            .find(|row| row["name"] == name)
            .unwrap_or_else(|| panic!("the {name} claim name"));
        node_with(&both.wire, &row["declaration"])
    };
    let fwd = named_hyper("Fwd");
    let rev = named_hyper("Rev");
    let fwd_wrapper_ref = binding(&fwd["body"], "body");
    let rev_wrapper_ref = binding(&rev["body"], "body");
    assert_eq!(target(fwd_wrapper_ref), target(rev_wrapper_ref));
    let wrapper = node_via(&both.wire, fwd_wrapper_ref);
    let wrapper_slots = slots(&both.wire);
    for (name, level) in [("slot_sv_sa", "0"), ("slot_sv_sb", "1")] {
        let slot = wrapper_slots
            .get(name)
            .unwrap_or_else(|| panic!("slot {name}"));
        assert_eq!(binding(&slot["body"], "level")["value"], level, "{name}");
    }
    let over = node_via(&both.wire, &wrapper["body"]["arguments"][0]);
    assert_eq!(text(binding(&over["body"], "name")), "slot_sv_sa");
    admitted(&both);

    let fwd_only = build(
        INFINITE,
        &["V"],
        &format!(
            "hyper Fwd using t over behaviours (v: V::ConfigVersion) \
         forall trace a of V forall trace b of V {{ {body} }}"
        ),
    );
    let rev_only = build(
        INFINITE,
        &["V"],
        &format!(
            "hyper Rev using t over behaviours (v: V::ConfigVersion) \
         forall trace b of V forall trace a of V {{ {body} }}"
        ),
    );
    let wrapper_id = |built: &Built| {
        let hyper = hyper_node(&built.wire);
        node_via(&built.wire, binding(&hyper["body"], "body"))["node_id"].clone()
    };
    assert_eq!(wrapper_id(&fwd_only), wrapper_id(&rev_only));
    admitted(&fwd_only);
    admitted(&rev_only);

    let only_b = build(
        INFINITE,
        &["V"],
        "hyper OnlyB using t over behaviours (v: V::ConfigVersion) \
         forall trace a of V forall trace b of V \
         { always holds(v.versionNumber @ b = 1) }",
    );
    let only_b_wrapper = node_via(
        &only_b.wire,
        binding(&hyper_node(&only_b.wire)["body"], "body"),
    );
    let only_b_slots = slots(&only_b.wire);
    assert!(!only_b_slots.contains_key("slot_sv_sa"));
    let b_slot = only_b_slots.get("slot_sv_sb").expect("only b is read");
    assert_eq!(binding(&b_slot["body"], "level")["value"], "0");
    assert_eq!(
        target(&only_b_wrapper["body"]["arguments"][0]),
        &b_slot["node_id"]
    );
    admitted(&only_b);
}

const TWO_FORALL: &str = "forall trace a of V forall trace b of V";

/// FR-488-AC-7, AC-8: argument, receiver and operation reads mint slot nodes
/// named by their step label with the types FR-487 gives; a constant
/// conjunct is a reference to a boolean literal node; `op_sb` is a different
/// node at level 0 and at level 1.
#[trace("TC-1266", "FR-488-AC-7", "FR-488-AC-8")]
#[test]
fn match_conjuncts_mint_typed_step_label_slots_at_their_own_levels() {
    let declarations = clause_over(
        "Reads",
        TWO_FORALL,
        "match { a.step.op = V::ConfigVersion::step and b.step.op = stutter and true and \
         a.step.ConfigVersion::step.i = b.step.ConfigVersion::step.i and \
         a.step.receiver = b.step.receiver }",
    );
    let built = build(INFINITE, &["V"], &declarations);
    let slots = slots(&built.wire);
    let type_form = |name: &str| {
        let slot = slots.get(name).unwrap_or_else(|| panic!("a slot {name}"));
        node_with(&built.wire, &slot["semantic_type"])["semantic_form"]
            .as_str()
            .unwrap()
            .to_owned()
    };
    let op = type_form("op_sa");
    assert_eq!(op, type_form("op_sb"));
    let argument = type_form("arg_sa_sConfigVersion_sstep_si");
    assert_eq!(argument, type_form("arg_sb_sConfigVersion_sstep_si"));
    assert_ne!(
        op, argument,
        "an argument read is an Option, an op a String"
    );
    assert_eq!(argument, type_form("rcv_sa"));
    // Five conjuncts in written order: the constant one is a reference.
    let node = hyper_node(&built.wire);
    let terms = binding(&node["body"], "match")["members"]
        .as_array()
        .unwrap();
    assert_eq!(terms.len(), 5);
    let constant = node_via(&built.wire, &terms[2]);
    assert_eq!(constant["node_tag"], "value");
    assert_eq!(constant["body"]["term"], "literal");
    assert_eq!(constant["body"]["value_kind"], "boolean");
    admitted(&built);

    // `op_sb` alone is level 0; after `a.step.op` it is level 1.
    let both = build(
        INFINITE,
        &["V"],
        &clause_over(
            "Levels",
            TWO_FORALL,
            "match { b.step.op = stutter and a.step.op = b.step.op }",
        ),
    );
    let levels = slot_levels(&both.wire);
    assert!(levels.contains(&("op_sa".into(), "0".into())), "{levels:?}");
    assert!(levels.contains(&("op_sb".into(), "0".into())), "{levels:?}");
    assert!(levels.contains(&("op_sb".into(), "1".into())), "{levels:?}");
    admitted(&both);
}

/// FR-488-AC-9: interleaved universal and existential conjuncts keep written
/// order in `match` and `conjuncts()`.
#[trace("TC-1266", "FR-488-AC-9")]
#[test]
fn interleaved_conjuncts_keep_their_written_order() {
    let declarations = clause_over(
        "Interleaved",
        "forall trace a of V exists trace b of V",
        "match { a.step.op = a.step.op and a.step.op = b.step.op and \
         a.step.receiver = a.step.receiver and b.step.op = a.step.op }",
    );
    let built = build(INFINITE, &["V"], &declarations);
    let [(_, facts)] = hyper_checks(&built.package)[..] else {
        panic!("one clause");
    };
    assert_eq!(
        facts.conjuncts(),
        [
            (MatchPart::Universal, 0),
            (MatchPart::Existential, 0),
            (MatchPart::Universal, 1),
            (MatchPart::Existential, 1),
        ]
    );
    let node = hyper_node(&built.wire);
    assert_eq!(
        binding(&node["body"], "match")["members"]
            .as_array()
            .unwrap()
            .len(),
        4
    );
    admitted(&built);
}

/// FR-488-AC-16, AC-17: a `let` rooted in `a`'s slot read inside `@ a`
/// emits; the same read inside `@ b` is refused at the read it dereferences;
/// a read with no slot root is refused.
#[trace("TC-1266", "FR-488-AC-16", "FR-488-AC-17", "TC-3000", "FR-488-AC-30")]
#[test]
fn a_read_must_stay_in_the_component_its_slot_root_names() {
    let linked = |atom: &str| {
        format!(
            "hyper Linked using t over behaviours (c: V::ConfigVersion) {TWO_FORALL} \
             {{ always holds({atom}) }}"
        )
    };
    let emits =
        linked("(let r = c.parent in present(r) and deref(value(r)).versionNumber = 1) @ a");
    let built = build(INFINITE, &["V"], &emits);
    let let_binder = nodes(&built.wire)
        .iter()
        .find(|node| {
            node["semantic_form"] == "parameter" && text(binding(&node["body"], "name")) == "r"
        })
        .expect("the let binder r is emitted as a slot parameter");
    assert_eq!(binding(&let_binder["body"], "level")["value"], "1");
    let admitted = admitted(&built);
    let root = hyper_roots(&admitted).expect("Linked hyper root").remove(0);
    supplied_hyper(&built, &admitted, |bare| {
        let form = bare
            .hyper_clause_form(root.occurrence(), &execution().0, &execution().1)
            .unwrap_or_else(|error| {
                let metadata: Vec<_> = nodes(&built.wire)
                    .iter()
                    .filter(|node| {
                        node["body"]["operation"]["member"]["kind"]
                            .as_str()
                            .is_some_and(|kind| kind != "field")
                    })
                    .map(|node| &node["body"]["operation"])
                    .collect();
                panic!("Linked package form: {error:?}; operation metadata: {metadata:?}");
            });
        bare.project_hyper_holds(
            root.occurrence(),
            form.atoms[0].0,
            &execution().0,
            &execution().1,
        )
        .unwrap_or_else(|error| panic!("the Linked alias projects: {error:?}"));
    });

    let crossing =
        linked("(let r = (c.parent @ a) in present(r) and deref(value(r)).versionNumber = 1) @ b");
    let (text, refusals) = refused(INFINITE, &["V"], &crossing);
    assert_eq!(
        not_emitted_text(&text, &refusals),
        "deref(value(r)).versionNumber"
    );
}

/// A symmetric initializer still lies inside an opaque let. Normalizing its
/// arithmetic through the let would incorrectly grant a copy swap.
#[trace("FR-940-AC-16")]
#[test]
fn a_package_hyper_let_with_symmetric_slot_reads_stays_opaque() {
    let declaration = "hyper Opaque using t over behaviours (c: V::ConfigVersion) \
        forall trace a of V forall trace b of V \
        { always holds(let n = c.versionNumber @ a + c.versionNumber @ b in n <= 3) }";
    let built = build(INFINITE, &["V"], declaration);
    let admitted = admitted(&built);
    let root = hyper_roots(&admitted).expect("hyper root").remove(0);
    assert!(hyper_checks(&built.package)[0]
        .0
        .copy_group()
        .classes()
        .is_empty());
    assert!(hyper_checks(&built.package)[0]
        .0
        .copy_group()
        .generators()
        .is_empty());
    supplied_hyper(&built, &admitted, |bare| {
        let form = bare
            .hyper_clause_form(root.occurrence(), &execution().0, &execution().1)
            .expect("opaque let form");
        assert!(form.copy_group.classes().is_empty());
        assert!(form.copy_group.generators().is_empty());
        let (rebuilt, _) = fsl_semantics::source::package_hyper_clause(
            form,
            built.types(),
            1_000_000,
            &execution().0,
            &execution().1,
        )
        .expect("opaque let clause");
        assert_eq!(
            rebuilt.copy_group(),
            hyper_checks(&built.package)[0].0.copy_group()
        );
    });
}

/// FR-488-AC-18: a clause with two refusals reports the first in the order
/// of "Clauses S4 does not emit". An alias that binds no object parameter is
/// not a refusal (AC-2 emits its `model_root` subject), so the fairness set
/// under a bounded profile is reported, at its constraint, ahead of the
/// unencodable read.
#[trace("TC-1266", "FR-488-AC-18")]
#[test]
fn the_first_refusal_in_precedence_order_is_reported() {
    let body = "eventually [0, 2] holds(d.versionNumber @ s = d.versionNumber @ s)";
    let both = format!(
        "hyper Unbound using t over behaviours (d: S::ConfigVersion) \
         forall trace s of S fair weak S::ConfigVersion::mix; forall trace n of N {{ {body} }}"
    );
    let (text, refusals) = refused(EVENT, &["S", "N"], &both);
    assert_eq!(
        not_emitted_text(&text, &refusals),
        "fair weak S::ConfigVersion::mix;",
        "the fairness constraint is the first refusal"
    );
}

/// FR-488-AC-19: bounded and open intervals emit with their values.
#[trace("TC-1266", "FR-488-AC-19")]
#[test]
fn bounded_and_open_intervals_emit_and_are_admitted() {
    for (profile, formula, interval) in [
        (
            EVENT,
            "always [0, 3] holds(c.versionNumber @ a = c.versionNumber @ b)",
            ("0", "3"),
        ),
        (
            INFINITE,
            "eventually [2, *] holds(c.versionNumber @ a = c.versionNumber @ b)",
            ("2", ""),
        ),
    ] {
        let declarations = format!(
            "hyper Window using t over behaviours (c: V::ConfigVersion) {TWO_FORALL} {{ {formula} }}"
        );
        let built = build(profile, &["V"], &declarations);
        let wire = serde_json::to_string(&built.wire).unwrap();
        assert!(wire.contains(&format!("\"{}\"", interval.0)), "{wire}");
        admitted(&built);
    }
}

/// FR-513-AC-9 / TC-1308 row 19: a hyper clause's selection naming another
/// profile's definition identity refuses `invalid_package` / `invalid-value`
/// at field `definition` on the clause's span; the selection that names the
/// clause's own law emits.
#[trace("TC-1308", "FR-513-AC-9", "FR-050-AC-3")]
#[test]
fn a_substituted_hyper_clause_definition_identity_refuses_at_the_definition_field() {
    use crate::emit::{EmitRefusal, TemporalClockSelection};

    let declarations = format!(
        "hyper Window using t over behaviours (c: V::ConfigVersion) {TWO_FORALL} \
         {{ always [0, 3] holds(c.versionNumber @ a = c.versionNumber @ b) }}"
    );
    let (text, documents) = world_unit(EVENT, &["V"], &declarations);
    let graph = assemble_with_models(text.as_bytes(), &packages_of(&documents))
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}\n{text}"));
    assert_eq!(graph.checked().hyper_clauses().len(), 1);
    let span = graph.hyper_clause_facts()[0].span();
    // FR-640: one selection per quantified trace.
    let selected: Vec<TemporalClockSelection> = graph.checked().hyper_clauses()[0]
        .quantifiers()
        .iter()
        .map(|quantifier| {
            let mut selection = crate::emit::temporal_clock_selection(
                graph.source().clone(),
                span,
                filament_contract_model::ClockConfiguration::EventPosition {
                    sequence_authority: "test-hyper-events".into(),
                },
            );
            selection.trace = Some(quantifier.variable().into());
            selection
        })
        .collect();
    let package = CheckedPackage::link(graph);
    crate::emit(
        &package,
        &crate::EmitRequest {
            temporal_selections: Some(&selected),
            ..crate::EmitRequest::new(crate::EmitLimits::fixture())
        },
    )
    .expect("the selection that names the clause's own law emits");

    let mut substituted = selected;
    substituted[0].definition.identity = "filament.temporal.fixed-sample.false-extension/v1".into();
    let refusal = crate::emit(
        &package,
        &crate::EmitRequest {
            temporal_selections: Some(&substituted),
            ..crate::EmitRequest::new(crate::EmitLimits::fixture())
        },
    )
    .expect_err("a substituted definition identity cannot produce a package");
    assert!(
        matches!(
            &refusal,
            EmitRefusal::InvalidTemporalClockValue { span: at, field, .. }
                if *at == span && *field == "definition"
        ),
        "{refusal:?}"
    );
    assert_eq!(refusal.code(), fsl_foundation::Code::InvalidPackage);
    assert_eq!(refusal.cause(), Some("invalid-value"));
}

/// FR-488-AC-20: a fairness set under a bounded profile is refused at the
/// constraint.
#[trace("TC-1266", "FR-488-AC-20")]
#[test]
fn a_bounded_fairness_refusal_is_located_at_the_constraint() {
    let declarations = clause_over(
        "Bounded",
        "forall trace a of V fair weak V::ConfigVersion::mix; forall trace b of V",
        "",
    )
    .replace("always holds", "always [0, 3] holds");
    let (text, refusals) = refused(EVENT, &["V"], &declarations);
    assert!(
        not_emitted_text(&text, &refusals).starts_with("fair weak V::ConfigVersion::mix"),
        "{}",
        not_emitted_text(&text, &refusals)
    );
}

/// FR-488-AC-21: the nodes of the clause count against the node ceiling:
/// the exact count compiles and one fewer is refused with the node limit.
#[trace("TC-1266", "FR-488-AC-21")]
#[test]
fn the_emitted_nodes_count_against_the_node_ceiling_exactly() {
    let (text, documents) = world_unit(INFINITE, &["V"], &non_interference_v());
    let packages = packages_of(&documents);
    let check = |nodes: u64| {
        assemble_with_models(text.as_bytes(), &packages)
            .expect("the unit assembles")
            .check(
                CheckMode::Linked,
                CheckingLimits::default().with_nodes(nodes),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
    };
    let needed = (1..200)
        .find(|nodes| check(*nodes).is_ok())
        .expect("a ceiling admits the clause");
    assert!(needed > 1);
    let refusals = check(needed - 1).expect_err("one node short");
    let [refusal] = &refusals[..] else {
        panic!("one refusal: {refusals:?}");
    };
    let CheckCause::ResourceExhausted(limit) = &*refusal.cause else {
        panic!("a node limit: {refusal:?}");
    };
    assert_eq!(limit.kind, CheckingLimitKind::Nodes);
    assert_eq!(limit.limit, needed - 1);
    assert!(check(needed).is_ok());
}

fn non_interference_v() -> String {
    clause_over(
        "NonInterference",
        TWO_FORALL,
        "match { a.step.op = b.step.op }",
    )
}

/// FR-488-AC-4, AC-5, AC-13: the wrapper's law, activation and formula, the
/// fairness `declaration` reference, and the slot nodes the formula reads.
#[trace("TC-1266", "FR-488-AC-4", "FR-488-AC-5", "FR-488-AC-13")]
#[test]
fn the_wrapper_carries_the_profile_law_activation_and_formula() {
    let declarations = clause_over(
        "Fair",
        "forall trace a of V fair weak V::ConfigVersion::mix; forall trace b of V",
        "",
    );
    let built = build(INFINITE, &["V"], &declarations);
    let wire = &built.wire;
    let node = hyper_node(wire);
    assert!(node["body"].get("temporal_profile").is_none());
    let wrapper = node_via(wire, binding(&node["body"], "body"));
    assert_eq!(
        wrapper["body"]["operation"]["laws"],
        json!([{"role": "temporal_profile", "definition": {
            "authority": "agent-ix", "identity": INFINITE}}])
    );
    let arguments = &wrapper["body"]["arguments"];
    assert_eq!(arguments[2]["members"].as_array().unwrap().len(), 1);
    assert_eq!(arguments[2]["members"][0]["name"], "kind");
    assert_eq!(text(&arguments[2]["members"][0]["value"]), "origin");
    let formula = node_via(wire, &arguments[5]);
    assert_eq!(formula["semantic_form"], "formula");
    assert_eq!(
        formula["body"]["operation"]["identity"],
        "filament.op.temporal.always"
    );
    let operand = formula["body"]["arguments"]
        .as_array()
        .unwrap()
        .iter()
        .find(|argument| argument["term"] == "reference")
        .expect("the formula's operand");
    let holds = node_via(wire, operand);
    assert_eq!(holds["semantic_form"], "formula");
    // The quantifier Group's fairness reference names the object type's
    // `model` node as its `declaration`, which is not the `model_root`
    // subject.
    let groups = binding(&node["body"], "quantifiers")["members"]
        .as_array()
        .unwrap();
    let reference = groups[0]["members"]
        .as_array()
        .unwrap()
        .iter()
        .find(|member| member["term"] == "reference")
        .expect("a fairness reference");
    let fairness = node_via(wire, reference);
    let declaration = &fairness["body"]["operation"]["member"]["target"]["declaration"];
    let parameters = binding(&node["body"], "parameters")["members"]
        .as_array()
        .unwrap();
    let object_type = node_via(wire, &parameters[0]["value"]);
    assert_eq!(object_type["node_tag"], "model");
    assert_eq!(
        declaration, &object_type["node_id"],
        "the fairness declaration is the parameter's object type node"
    );
    let subjects = binding(&node["body"], "subjects")["members"]
        .as_array()
        .unwrap();
    assert_ne!(declaration, target(&subjects[0]["value"]));
    admitted(&built);
}

/// FR-488-AC-14, AC-15: lookups of an unknown NodeId, a non-hyper NodeId,
/// another role and another ordinal return `hyper-root-unresolved`.
#[trace("TC-1266", "FR-488-AC-14", "FR-488-AC-15")]
#[test]
fn lookups_of_what_is_no_hyper_clause_are_unresolved() {
    let built = build(INFINITE, &["V"], &non_interference_v());
    let package = admitted(&built);
    let root = hyper_roots(&package).unwrap().remove(0);
    let claim = |node, role: &str, ordinal| OccurrenceKey::new(node, origin(role, ordinal));
    let slot_node = slots(&built.wire)["slot_sc_sa"];
    let holder = nodes(&built.wire)
        .iter()
        .position(|node| node["node_id"] == slot_node["node_id"])
        .expect("the slot is a node of the wire");
    let slot =
        crate::wire_id::WireGraph::of_package_value(&built.wire, &execution().0, &execution().1)
            .unwrap()
            .key_in_row(
                holder,
                &serde_json::from_value(slot_node["node_id"].clone()).expect("a typed slot id"),
                &execution().0,
                &execution().1,
            )
            .expect("a structural slot key");
    for key in [
        claim(
            node_key("pkg", vec![PathSegment::Text("missing".into())], 0),
            "claim",
            0,
        ),
        claim(slot, "claim", 0),
        claim(root.occurrence().node().clone(), "invariant", 0),
        claim(root.occurrence().node().clone(), "claim", 9),
    ] {
        assert_eq!(
            resolve_hyper_root(&package, &key),
            Err(HyperRootUnresolved { root: key })
        );
    }
}

/// IR's strict-reader verdict on the package envelope `wire` read with
/// `built`'s domain packages: `None` when admitted, else the refusal's code
/// and the path it is located at.
fn strict_verdict(built: &Built, wire: &Value) -> Option<(String, String)> {
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    for document in &built.documents {
        evidence
            .insert_domain_package_document(package_identity(document), document.clone())
            .expect("a fresh evidence key");
    }
    match filament_contract_model::read_checked_package(
        &jcs(wire),
        filament_contract_model::CheckedPackageReadLimits::bounded(),
        &evidence,
    ) {
        filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(_) => None,
        filament_contract_model::CheckedPackageDispatchResult::Refused(refusal) => Some((
            format!("{:?}", refusal.code),
            refusal.loci[0]
                .path
                .as_ref()
                .map_or(String::new(), |path| path.as_str().to_owned()),
        )),
        other => panic!("not a V2 verdict: {other:?}"),
    }
}

/// FR-517-AC-26 (TC-3128): a hyper clause under the event-position
/// false-extension profile writes one `temporal_bindings` row per quantifier,
/// in quantifier order, keyed on its `hyperproperty` node at its `claim`
/// occurrence and none on its body wrapper; the strict reader admits them and
/// refuses one wrapper-keyed row that has no `trace`.
#[trace("TC-3128", "FR-517-AC-26")]
#[test]
fn a_clocked_hyper_clause_binds_each_quantifier_on_its_hyperproperty_node() {
    let declarations = format!(
        "hyper Ordered using t over behaviours (c: V::ConfigVersion) {TWO_FORALL} \
         {{ always [0, 3] holds(c.versionNumber @ a = c.versionNumber @ b) }}"
    );
    let built = build(EVENT, &["V"], &declarations);
    let hyperproperty = hyper_node(&built.wire);
    let wrapper = node_via(&built.wire, binding(&hyperproperty["body"], "body"));
    let claim = hyperproperty["occurrences"]
        .as_array()
        .unwrap()
        .iter()
        .find(|occurrence| occurrence["role"] == "claim")
        .expect("the hyperproperty node's claim occurrence");

    let rows = built.wire["temporal_bindings"]
        .as_array()
        .expect("binding rows");
    assert_eq!(rows.len(), 2, "{rows:?}");
    for (row, trace) in rows.iter().zip(["a", "b"]) {
        assert_eq!(row["declaration"], hyperproperty["node_id"], "{row}");
        assert_eq!(row["occurrence"], claim["ordinal"], "{row}");
        assert_eq!(row["trace"], trace, "{row}");
        assert_eq!(row["clock_name"], "model-steps", "{row}");
        assert_eq!(
            row["clock"],
            json!({"kind": "event_position", "sequence_authority": "test-hyper-events"}),
            "{row}"
        );
    }
    assert!(
        rows.iter()
            .all(|row| row["declaration"] != wrapper["node_id"]),
        "no row is keyed on the body wrapper"
    );
    admitted(&built);
    assert_eq!(strict_verdict(&built, &built.wire), None);

    // One row keyed on the wrapper with no `trace` is refused at its
    // `declaration`.
    let mut wrapped = built.wire.clone();
    let mut row = rows[0].clone();
    row["declaration"] = wrapper["node_id"].clone();
    row.as_object_mut().unwrap().remove("trace");
    wrapped["temporal_bindings"] = json!([row]);
    let (code, path) = strict_verdict(&built, &wrapped).expect("the wrapper-keyed row is refused");
    assert_eq!(code, "InvalidPackage", "{path}");
    assert_eq!(path, "/temporal_bindings/0/declaration");
}

/// FR-322 "Claim declaration names": a unit mixing a state-clause (`post`)
/// claim, a temporal claim and a hyper clause writes its name rows in the
/// strict reader's order (resolved structural key, then occurrence), so the
/// I2 read admits the package. The temporal claim is named by its own
/// sidecar; the hyper clause's `claim` node sorts before the `state_clause` node although
/// it is placed later in the graph.
#[trace("TC-1266", "FR-488-AC-24")]
#[test]
fn state_temporal_and_hyper_claims_are_named_in_the_readers_order() {
    let declarations = format!(
        "post VersionUnchanged using v on Config::ConfigVersion::attemptUpdate {{ \
         self.versionNumber = pre(self.versionNumber) }}\n\
         temporal ReachesTwo using t over (c: Config::ConfigVersion) clock \"model-steps\" on origin {{ \
         fair weak each Config::ConfigVersion::attemptUpdate; \
         always eventually holds(c.versionNumber = 2) }}\n{}",
        non_interference()
    );
    let compiled = compile(&unit(INFINITE, &declarations));
    let named: Vec<&str> = compiled.wire["claim_names"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| row["name"].as_str().unwrap())
        .collect();
    assert_eq!(named, ["NonInterference", "VersionUnchanged"]);
    admit(&compiled);
}

/// The rover mode-machine shape (a state-clause postcondition beside a
/// fair-weak `temporal` claim over `behaviours` of one model) is admitted by
/// the package route's strict read.
#[trace("TC-1266", "FR-447-AC-19")]
#[test]
fn a_postcondition_beside_a_fair_temporal_claim_is_admitted() {
    let declarations = "pre Ready using v on Config::ConfigVersion::attemptUpdate { true }\n\
         post Bumped using v on Config::ConfigVersion::attemptUpdate { \
         self.versionNumber >= pre(self.versionNumber) }\n\
         temporal Settles using t over (c: Config::ConfigVersion) clock \"model-steps\" on origin { \
         fair weak Config::ConfigVersion::attemptUpdate; \
         always (holds(c.versionNumber = 0) implies eventually holds(c.versionNumber = 2)) }\n";
    admit(&compile(&unit(INFINITE, declarations)));
}

/// FR-322-AC-511 "Hyper clause source unit": a hyper clause's `claim_names`
/// row names the clause's own source unit, the one its `declaration_region`
/// is under; every other row names none, and the hyper clause's
/// `temporal_bindings` rows carry none. The I2 read then locks the unit.
#[trace("TC-1266", "FSpec-FR-322-AC-511", "TC-1327", "FR-488-AC-31")]
#[test]
fn only_a_hyper_name_row_carries_the_clauses_source_unit() {
    let declarations = format!(
        "post VersionUnchanged using v on Config::ConfigVersion::attemptUpdate {{ \
         self.versionNumber = pre(self.versionNumber) }}\n{}",
        hyper(
            "NonInterference",
            "",
            "",
            "match { a.step.op = b.step.op }",
            "always[0, 1] holds(c.versionNumber @ a = c.versionNumber @ b)",
        )
    );
    let compiled = compile_as_with_event_clock(&unit(EVENT, &declarations), "example");
    let rows = compiled.wire["claim_names"].as_array().expect("rows");
    let hyper_id = &hyper_node(&compiled.wire)["node_id"];
    assert_eq!(rows.len(), 2, "{rows:?}");
    for row in rows {
        if row["declaration"] == *hyper_id {
            assert_eq!(row["source_unit"], row["declaration_region"]["source"]);
            assert_eq!(
                row["source_unit"],
                json!({"authority": "agent-ix", "identity": "example"})
            );
            assert!(row["source_unit"]["identity"].is_string(), "{row}");
        } else {
            assert!(row.get("source_unit").is_none(), "{row}");
        }
    }
    let bindings = compiled.wire["temporal_bindings"].as_array();
    let bindings = bindings.expect("the hyperproperty's clock rows");
    assert_eq!(bindings.len(), 2, "{bindings:?}");
    assert!(bindings.iter().all(|row| row.get("source_unit").is_none()));
    admit(&compiled);
}

/// FR-488-AC-31 (TC-1327): the finite trace set's selected timestamped clock
/// carries its unit from `example`, and the emitted package passes strict I2.
#[trace("TC-1327", "FR-488-AC-31")]
#[test]
fn a_finite_hyper_clause_resolves_its_timestamp_unit_in_its_source_unit() {
    let source = "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile t = \"filament.temporal.timestamped-event.finite-window/v1\";\n\
         dimension Time;\n\
         unit ms : Time = rational(1, 1);\n\
         record Obs { inp: Int[0, 3]; res: Int[0, 3]; }\n\
         hyper Fast using t over t in Obs bounded 3 forall trace a forall trace b \
         { (a.inp = b.inp) implies (a.res = b.res) }";
    let emission = emit_finite_with_clock(
        source,
        std::iter::empty::<&[u8]>(),
        filament_contract_model::ClockConfiguration::TimestampedEvent {
            timestamp_unit: "ms".into(),
        },
    );
    let wire = wire(&emission);
    let bindings = wire["temporal_bindings"]
        .as_array()
        .expect("the finite hyper's temporal binding rows");
    assert_eq!(bindings.len(), 2, "{bindings:?}");
    for row in bindings {
        assert_eq!(
            row["clock"],
            json!({"kind": "timestamped_event", "timestamp_unit": "ms"})
        );
    }
    crate::read::read_checked_package_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence(&wire),
    )
    .unwrap_or_else(|failure| panic!("the strict reader admits Fast with local ms: {failure:?}"));
}

/// FR-402-AC-14, AC-15: the body wrapper's slots are one node per name at
/// levels `0..n` in ascending byte order of the name, and its `over` is the
/// first, wherever the formula first reads them.
#[trace("TC-1266", "FSpec-FR-402-AC-14", "FSpec-FR-402-AC-15")]
#[test]
fn wrapper_slots_take_levels_in_byte_name_order_with_over_first() {
    let declarations = "hyper SavesPower using t over behaviours \
         (d: S::ConfigVersion, e: N::ConfigVersion) forall trace s of S forall trace n of N \
         match { s.step.ConfigVersion::step.i = n.step.ConfigVersion::step.i } \
         { always holds(e.versionNumber @ n >= d.versionNumber @ s) }";
    let built = build(INFINITE, &["S", "N"], declarations);
    let wire = &built.wire;
    let wrapper = node_via(wire, binding(&hyper_node(wire)["body"], "body"));
    let over = node_via(wire, &wrapper["body"]["arguments"][0]);
    assert_eq!(text(binding(&over["body"], "name")), "slot_sd_ss");
    assert_eq!(binding(&over["body"], "level")["value"], "0");
    let slots = slots(wire);
    let other = slots.get("slot_se_sn").expect("the slot e@n");
    assert_eq!(binding(&other["body"], "level")["value"], "1");
    admitted(&built);
}

/// The two aliases both declare ConfigVersion::step. A valid reference to
/// the wrong model must fail at the quantifier that uses it, before the
/// caller can reconstruct a clause.
#[trace("FR-940-AC-82")]
#[test]
fn package_hyper_fairness_refuses_a_foreign_owner_non_operation_or_missing_name() {
    use filament_contract_model::{
        CheckedPackageRefusalCause as Cause, CheckedPackageRefusalCode as Code,
    };

    let built = build(
        INFINITE,
        &["S", "N"],
        "hyper Fair using t over behaviours (d: S::ConfigVersion, e: N::ConfigVersion) \
         forall trace s of S fair weak S::ConfigVersion::step; \
         forall trace n of N fair weak N::ConfigVersion::step; \
         { always holds(d.versionNumber @ s <= e.versionNumber @ n) }",
    );
    let packages = packages_of(&built.documents);
    let admit = |wire: &Value| {
        crate::admit_checked_package(&jcs(wire), &packages, crate::V2ReadLimits::fixture())
    };
    admit(&built.wire).expect("both operations belong to their own model");
    let index = |node: &Value| {
        nodes(&built.wire)
            .iter()
            .position(|candidate| candidate == node)
            .unwrap()
    };
    let claim = index(hyper_node(&built.wire));
    let pointer = format!("/semantic_graph/nodes/{claim}/body/members/3/value/members/0/members/3");
    let other = format!("/semantic_graph/nodes/{claim}/body/members/3/value/members/1/members/3");
    let first = built.wire.pointer(&pointer).unwrap();
    let second = built.wire.pointer(&other).unwrap();
    assert_ne!(target(first), target(second));
    let operation = index(node_via(&built.wire, first));
    let mut foreign = built.wire.clone();
    *foreign.pointer_mut(&pointer).unwrap() = second.clone();
    *foreign.pointer_mut(&other).unwrap() = first.clone();
    let changed = |key: &str, value: &str| {
        let mut wire = built.wire.clone();
        wire["semantic_graph"]["nodes"][operation]["body"]["operation"]["member"]["target"][key] =
            json!(value);
        wire
    };
    for (wire, code, cause) in [
        (
            foreign,
            Code::InvalidModelBinding,
            Cause::MalformedDeclaration,
        ),
        (
            changed("kind", "hybrid_transition"),
            Code::InvalidModelBinding,
            Cause::MalformedDeclaration,
        ),
        (
            changed("name", "Absent"),
            Code::MissingDeclaration,
            Cause::MissingName,
        ),
    ] {
        assert_eq!(
            strict_verdict(&built, &wire),
            Some((format!("{code:?}"), pointer.clone()))
        );
        let refusal =
            admit(&wire).expect_err("strict package admission must refuse the quantifier");
        assert_eq!(refusal.code, fsl_foundation::Code::InvalidPackage);
        assert_eq!(refusal.cause, Some(cause));
        assert_eq!(refusal.pointer.as_deref(), Some(pointer.as_str()));
    }
}

/// Checked order is observable independently of the sorted identity prefix
/// and the two copy groups. X and Y name distinct effective operations.
#[trace("FR-940-AC-82")]
#[test]
fn package_hyper_fairness_keeps_order_and_only_swaps_equal_sets_before_reduction() {
    use filament_semantic_value::fairness::{
        FairnessConstraint, FairnessGranularity, FairnessKind,
    };

    let x = "fair weak V::ConfigVersion::step;";
    let y = "fair strong each V::ConfigVersion::attemptUpdate;";
    let whole = "fair strong whole V::ConfigVersion::attemptUpdate;";
    let xy = format!("{x} {y}");
    let yx = format!("{y} {x}");
    let check = |a: &str, b: &str, symmetric: bool| {
        let declaration = format!(
            "hyper Equal using t over behaviours (c: V::ConfigVersion) \
             forall trace a of V {a} forall trace b of V {b} \
             {{ always holds(c.versionNumber @ a = c.versionNumber @ b) }}"
        );
        let built = build(INFINITE, &["V"], &declaration);
        let source = hyper_checks(&built.package)[0].0;
        let package = admitted(&built);
        let root = hyper_roots(&package).expect("hyper roots").remove(0);
        supplied_hyper(&built, &package, |bare| {
            let form = bare
                .hyper_clause_form(root.occurrence(), &execution().0, &execution().1)
                .expect("ordered quantifiers");
            if symmetric && !a.is_empty() {
                let mut stale = bare
                    .hyper_clause_form(root.occurrence(), &execution().0, &execution().1)
                    .expect("ordered quantifiers");
                // Keep both two-member sets and the supplied swap intact.
                // Change only b's strong each Y to strong whole.
                assert_eq!(stale.copy_group.classes().len(), 1);
                assert_eq!(stale.copy_group.generators().len(), 1);
                assert_eq!(stale.quantifiers[0].fairness.len(), 2);
                assert_eq!(stale.quantifiers[1].fairness.len(), 2);
                let member = stale.quantifiers[1]
                    .fairness
                    .iter_mut()
                    .find(|constraint| constraint.operation().name() == "attemptUpdate")
                    .expect("Y in b's set");
                assert_eq!(member.kind(), FairnessKind::Strong);
                assert_eq!(member.granularity(), FairnessGranularity::Each);
                *member = FairnessConstraint::new(
                    member.kind(),
                    member.operation().clone(),
                    FairnessGranularity::Whole,
                );
                assert!(matches!(
                    fsl_semantics::source::package_hyper_clause(
                        stale,
                        built.types(),
                        1_000_000,
                        &execution().0,
                        &execution().1
                    ),
                    Err(fsl_semantics::source::PackageClauseRefusal::Shape)
                ));
            }
            let (rebuilt, _) = fsl_semantics::source::package_hyper_clause(
                form,
                built.types(),
                1_000_000,
                &execution().0,
                &execution().1,
            )
            .expect("package hyper clause");
            assert_eq!(source.identity().prefix(), rebuilt.identity().prefix());
            for (before, after) in source.quantifiers().iter().zip(rebuilt.quantifiers()) {
                assert_eq!(before.fairness(), after.fairness());
            }
            for clause in [source, &rebuilt] {
                for (group, swap) in [
                    (clause.copy_group(), symmetric),
                    (
                        clause.fairness_preserving_copy_group(),
                        a.is_empty() && b.is_empty(),
                    ),
                ] {
                    let classes = if swap {
                        vec![vec!["a".to_owned(), "b".to_owned()]]
                    } else {
                        vec![]
                    };
                    assert_eq!(group.classes(), classes);
                    assert_eq!(group.generators().len(), usize::from(swap));
                }
            }
        });
        built
    };
    let forward = check(&xy, &yx, true);
    let reverse = check(&yx, &xy, true);
    let repeat = check(&format!("{x} {y} {x}"), &yx, true);
    let [forward, reverse, repeat] =
        [&forward, &reverse, &repeat].map(|built| hyper_checks(&built.package)[0].0);
    assert_eq!(forward.identity().prefix(), reverse.identity().prefix());
    assert_eq!(forward.identity().prefix(), repeat.identity().prefix());
    let ordered = forward.quantifiers()[0].fairness();
    assert_eq!(ordered.len(), 2);
    assert_eq!(repeat.quantifiers()[0].fairness(), ordered);
    assert_eq!(
        reverse.quantifiers()[0].fairness(),
        &[ordered[1].clone(), ordered[0].clone()]
    );
    let left = check(&xy, x, false);
    let right = check(x, &xy, false);
    let [left, right] = [&left, &right].map(|built| hyper_checks(&built.package)[0].0);
    assert_ne!(left.identity().prefix(), right.identity().prefix());
    let changed = check(&xy, &format!("{x} {whole}"), false);
    let changed = hyper_checks(&changed.package)[0].0;
    assert_ne!(forward.identity().prefix(), changed.identity().prefix());
    check("", "", true);
}
