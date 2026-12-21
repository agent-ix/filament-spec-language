// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-410 (TC-1140): a checked state-graph claim emits as FSpec FR-475's
//! `claim`/`state_graph` node over the ConfigVersion domain package, FSL's I2
//! read admits it and refuses each FR-475 defect at FR-475's locus, and the
//! I2 state-graph lookup returns each declaration's identity triple.

use filament_contract_model::CheckedPackageRefusalCode;
use filament_exact::Origin;
use filament_semantic_value::checking::CheckMode;

use super::admission_corpus::config_version_unit;
use super::*;
use crate::read::{
    clause_roots, resolve_clause_root, resolve_state_graph_root, state_graph_roots,
    ClauseRootUnresolved, StateGraphKind, StateGraphRoot, V2ReadRefusal,
};

pub(super) fn document() -> &'static [u8] {
    config_version_unit::DOMAIN_PACKAGE.as_bytes()
}

/// A unit selecting the ConfigVersion model, then `declarations`.
pub(super) fn unit(declarations: &str) -> String {
    unit_after("", declarations)
}

/// [`unit`] with `prelude` declared before the model selection.
pub(super) fn unit_after(prelude: &str, declarations: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile t = \"filament.temporal.infinite-trace/v1\";\n\
         {prelude}\
         model Config = \"example/config-version\";\n\
         {declarations}\n"
    )
}

pub(super) const REACHES_TWO: &str =
    "possible ReachesTwo using v over (c: Config::ConfigVersion) { c.versionNumber = 2 }";
const CAN_STILL_WIN: &str = "always possible CanStillWin using v over (c: Config::ConfigVersion) \
     from (c.versionNumber != 0) { c.versionNumber = 2 }";
const IN_ONE_WAY: &str = "unique path InOneWay using v over (c: Config::ConfigVersion) \
     from (c.versionNumber = 0) to (c.versionNumber = 2);";
const OPEN_ALWAYS: &str =
    "always possible Open using v over (c: Config::ConfigVersion) { c.versionNumber = 2 }";
const TRUE_FROM: &str = "always possible Open using v over (c: Config::ConfigVersion) \
     from (true) { c.versionNumber = 2 }";
const ANYTHING: &str = "possible Anything using v { true }";

pub(super) struct Compiled {
    pub(super) emission: Emission,
    pub(super) wire: Value,
}

pub(super) fn compile(unit: &str) -> Compiled {
    let packages = crate::emit::tests::model_input([document()]).unwrap();
    let (graph, owner) = check_prepared(
        assemble_with_models(unit.as_bytes(), &packages).expect("the unit assembles"),
        CheckMode::Linked,
        CheckingLimits::default(),
    )
    .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    let package = crate::link_prepared(graph, owner).expect("the original source owner links");
    let emission = emit_checked(&package).expect("the package emits");
    assert_eq!(emission.omitted(), []);
    let wire = wire(&emission);
    Compiled { emission, wire }
}

pub(super) fn evidence(wire: &Value) -> CheckedPackageEvidence {
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    evidence
        .insert_domain_package_document(package_identity(document()), document().to_vec())
        .expect("a fresh evidence key");
    evidence
}

fn read_bytes(bytes: &[u8], wire: &Value) -> Read {
    read_v2(bytes, library(), V2ReadLimits::fixture(), &evidence(wire))
}

/// FSL's full I2 read of `compiled`, and IR's admitted package.
pub(super) fn admit(
    compiled: &Compiled,
) -> std::sync::Arc<filament_contract_model::CheckedPackageV2> {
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

fn target(term: &Value) -> &Value {
    assert_eq!(term["term"], "reference", "{term}");
    &term["target"]
}

fn binding<'v>(body: &'v Value, name: &str) -> &'v Value {
    body["members"]
        .as_array()
        .expect("an aggregate")
        .iter()
        .find(|member| member["name"] == name)
        .map(|member| &member["value"])
        .unwrap_or_else(|| panic!("a binding {name} in {body}"))
}

fn text(term: &Value) -> &str {
    assert_eq!(term["value_kind"], "text", "{term}");
    term["value"].as_str().expect("text")
}

/// The `claim`/`state_graph` nodes of `wire`, in graph order.
fn claim_nodes(wire: &Value) -> Vec<&Value> {
    nodes(wire)
        .iter()
        .filter(|node| node["node_tag"] == "claim" && node["semantic_form"] == "state_graph")
        .collect()
}

/// The one claim node of `wire` whose `kind` is `kind`.
pub(super) fn claim_of<'w>(wire: &'w Value, kind: &str) -> &'w Value {
    let found: Vec<&Value> = claim_nodes(wire)
        .into_iter()
        .filter(|node| text(binding(&node["body"], "kind")) == kind)
        .collect();
    let [node] = found[..] else {
        panic!("one {kind} claim node");
    };
    node
}

pub(super) fn key(wire: &Value, node: &Value) -> NodeKey {
    let (bounds, storage) = crate::emit::tests::execution();
    crate::wire_id::WireGraph::of_package_value(wire, &bounds, &storage)
        .unwrap()
        .key_of_value(&node["node_id"], &bounds, &storage)
        .expect("a structural node key")
}

fn is_empty_aggregate(term: &Value) -> bool {
    term["term"] == "aggregate" && term["members"] == json!([])
}

/// FR-410-AC-1: the three forms emit as `claim`/`state_graph` nodes whose
/// body binds `kind`, `over`, `from` and `target` in that order, with no
/// `declaration` or `owner`; every occurrence has role `claim`; the I2 read
/// admits the package and the state-graph lookup returns each form, its
/// predicates and its `over` node.
#[trace("TC-1140", "FR-410-AC-1")]
#[test]
fn the_three_forms_emit_claim_nodes_the_i2_read_admits() {
    let (bounds, storage) = crate::emit::tests::execution();
    let compiled = compile(&unit(&format!(
        "{REACHES_TWO}\n{CAN_STILL_WIN}\n{IN_ONE_WAY}"
    )));
    let wire = &compiled.wire;
    assert_eq!(claim_nodes(wire).len(), 3);
    for node in claim_nodes(wire) {
        let names: Vec<&str> = node["body"]["members"]
            .as_array()
            .unwrap()
            .iter()
            .map(|member| member["name"].as_str().unwrap())
            .collect();
        assert_eq!(names, ["kind", "over", "from", "target"]);
        assert!(node.get("declaration").is_none(), "{node}");
        assert!(node.get("owner").is_none(), "{node}");
        let roles: Vec<&Value> = node["occurrences"]
            .as_array()
            .unwrap()
            .iter()
            .map(|occurrence| &occurrence["role"])
            .collect();
        assert_eq!(roles, [&json!("claim")]);
        let boolean = node_with(wire, &node["semantic_type"]);
        assert_eq!(boolean["semantic_form"], "boolean");
    }

    let possible = claim_of(wire, "possible");
    let body = &possible["body"];
    let over = node_with(wire, target(binding(body, "over")));
    assert_eq!(over["semantic_form"], "parameter");
    assert_eq!(text(binding(&over["body"], "name")), "c");
    assert!(is_empty_aggregate(binding(body, "from")));
    let goal = node_with(wire, target(binding(body, "target")));
    assert_eq!(goal["node_tag"], "expression");

    let always = claim_of(wire, "always-possible");
    let from = node_with(wire, target(binding(&always["body"], "from")));
    assert_eq!(from["node_tag"], "expression");
    assert_eq!(
        target(binding(&always["body"], "over")),
        target(binding(body, "over"))
    );
    let unique = claim_of(wire, "unique-path");
    assert!(!is_empty_aggregate(binding(&unique["body"], "from")));

    let admitted = admit(&compiled);
    let roots = state_graph_roots(&admitted, &bounds, &storage)
        .unwrap()
        .expect("the roots read");
    assert_eq!(roots.len(), 3);
    let root_of = |kind| {
        roots
            .iter()
            .find(|root| root.kind() == kind)
            .unwrap_or_else(|| panic!("a {kind:?} root"))
    };
    let possible_root = root_of(StateGraphKind::Possible);
    assert_eq!(possible_root.from(), None);
    assert_eq!(possible_root.over(), Some(&key(wire, over)));
    assert_eq!(possible_root.target(), &key(wire, goal));
    let always_root = root_of(StateGraphKind::AlwaysPossible);
    assert_eq!(always_root.from(), Some(&key(wire, from)));
    let unique_root = root_of(StateGraphKind::UniquePath);
    assert_eq!(
        unique_root.from(),
        Some(
            &crate::wire_id::WireGraph::of_package_value(wire, &bounds, &storage)
                .unwrap()
                .key_of_value(target(binding(&unique["body"], "from")), &bounds, &storage)
                .unwrap()
        )
    );
    assert_eq!(
        unique_root.target(),
        &crate::wire_id::WireGraph::of_package_value(wire, &bounds, &storage)
            .unwrap()
            .key_of_value(
                target(binding(&unique["body"], "target")),
                &bounds,
                &storage
            )
            .unwrap()
    );
}

/// FR-410-AC-2: an `always possible` claim without `from` and with
/// `from (true)` emit the `true` literal node as `from`; a
/// claim with no `over` emits the empty aggregate for `over` and the `true`
/// literal node as its `target`; one claim declared twice under two names
/// emits one node with two `claim` occurrences and no `declaration`.
#[trace("TC-1140", "FR-410-AC-2")]
#[test]
fn the_form_enters_the_identity_and_equal_claims_share_one_node() {
    let omitted = compile(&unit(OPEN_ALWAYS));
    let written = compile(&unit(TRUE_FROM));
    let (omitted_node, written_node) = (
        claim_of(&omitted.wire, "always-possible"),
        claim_of(&written.wire, "always-possible"),
    );
    assert_eq!(omitted_node["body"], written_node["body"]);
    let truth = node_with(
        &omitted.wire,
        target(binding(&omitted_node["body"], "from")),
    );
    assert_eq!(
        (truth["node_tag"].as_str(), truth["semantic_form"].as_str()),
        (Some("value"), Some("literal"))
    );
    assert_eq!(truth["body"]["value"], json!(true));

    let anything = compile(&unit(ANYTHING));
    let node = claim_of(&anything.wire, "possible");
    assert!(is_empty_aggregate(binding(&node["body"], "over")));
    let goal = node_with(&anything.wire, target(binding(&node["body"], "target")));
    assert_eq!(
        (goal["node_tag"].as_str(), goal["semantic_form"].as_str()),
        (Some("value"), Some("literal"))
    );
    admit(&anything);

    let twice = compile(&unit(&format!(
        "{REACHES_TWO}\n{}",
        REACHES_TWO.replace("ReachesTwo", "ReachesTwoAgain")
    )));
    let [shared] = claim_nodes(&twice.wire)[..] else {
        panic!("one shared node");
    };
    assert!(shared.get("declaration").is_none());
    let ordinals: Vec<&Value> = shared["occurrences"]
        .as_array()
        .unwrap()
        .iter()
        .map(|occurrence| &occurrence["ordinal"])
        .collect();
    assert_eq!(ordinals, [&json!(0), &json!(1)]);
}

const OVER_C: &str = "using v over (c: Config::ConfigVersion)";

/// QSL-1108 (SR-17237 FND-001): a `{ true }` target is the `true` literal
/// node the omitted `from` already references, so one literal node serves
/// both.
#[trace("TC-1140")]
#[test]
fn a_true_target_reuses_the_true_literal_node() {
    let compiled = compile(&unit(&format!(
        "always possible Always {OVER_C} {{ true }}"
    )));
    let node = claim_of(&compiled.wire, "always-possible");
    let from = target(binding(&node["body"], "from"));
    assert_eq!(from, target(binding(&node["body"], "target")));
    let truth = node_with(&compiled.wire, from);
    assert_eq!(truth["body"]["value"], json!(true));
    let literals = nodes(&compiled.wire)
        .iter()
        .filter(|node| node["semantic_form"] == "literal" && node["body"]["value"] == json!(true))
        .count();
    assert_eq!(literals, 1, "one true literal node in the package");
}

/// FR-410-AC-3: the lookup returns `[node, "claim", ordinal]` for
/// `ReachesTwo`, and it resolves in the recompiled package; a triple with an
/// unknown node, a `temporal`/`temporal_clause` node, or another ordinal is
/// `clause-root-unresolved` from the state-graph lookup, and `ReachesTwo`'s
/// triple given to the temporal lookup is `clause-root-unresolved`.
#[trace("TC-1140", "FR-410-AC-3")]
#[test]
fn the_i2_lookup_resolves_the_triple_and_each_lookup_takes_only_its_own_form() {
    let (bounds, storage) = crate::emit::tests::execution();
    let text = unit(&format!(
        "{REACHES_TWO}\n\
         temporal Liveness using t over (c: Config::ConfigVersion) clock \"model-steps\" \
         on origin {{ always eventually holds(c.versionNumber = 2) }}"
    ));
    let compiled = compile(&text);
    let admitted = admit(&compiled);
    let claim = claim_of(&compiled.wire, "possible");
    let [root] = state_graph_roots(&admitted, &bounds, &storage)
        .unwrap()
        .expect("the roots read")
        .try_into()
        .unwrap_or_else(|roots: Vec<StateGraphRoot>| panic!("one root: {roots:?}"));
    let triple = root.occurrence().clone();
    assert_eq!(triple.node(), &key(&compiled.wire, claim));
    assert_eq!(triple.origin().role().as_str(), "claim");

    let recompiled = admit(&compile(&text));
    assert_eq!(
        resolve_state_graph_root(&recompiled, &triple, &bounds, &storage).unwrap(),
        Ok(Ok(root))
    );

    let claim_at = |node, ordinal| {
        OccurrenceKey::new(
            node,
            Origin::construct(
                Role::construct("claim".to_owned(), &bounds, &storage).unwrap(),
                ordinal,
                &bounds,
                &storage,
            )
            .unwrap(),
        )
    };
    let ordinal = triple.origin().ordinal();
    for foreign in [
        claim_at(
            crate::emit::tests::node_key("pkg", vec![PathSegment::Text("missing".into())], 0),
            ordinal,
        ),
        claim_at(triple.node().clone(), ordinal + 1),
    ] {
        assert_eq!(
            resolve_state_graph_root(&recompiled, &foreign, &bounds, &storage).unwrap(),
            Ok(Err(ClauseRootUnresolved {
                root: foreign.clone()
            })),
            "{foreign:?}"
        );
    }
    assert_eq!(
        resolve_clause_root(&recompiled, &triple, &bounds, &storage).unwrap(),
        Err(ClauseRootUnresolved {
            root: triple.clone()
        })
    );
    assert!(clause_roots(&recompiled, &bounds, &storage)
        .unwrap()
        .expect("the roots read")
        .iter()
        .all(|clause| clause.occurrence() != &triple));
}

/// `compiled`'s wire with one structurally keyed node edited by `edit`.
fn edited(compiled: &Compiled, key: &Value, edit: impl FnOnce(&mut Value)) -> Value {
    let mut envelope = compiled.wire.clone();
    let node = envelope["semantic_graph"]["nodes"]
        .as_array_mut()
        .expect("nodes")
        .iter_mut()
        .find(|node| &node["node_id"] == key)
        .expect("the edited node");
    edit(node);
    envelope
}

fn ir_refusal(
    compiled: &Compiled,
    envelope: &Value,
) -> filament_contract_model::CheckedPackageRefusal {
    match read_bytes(&jcs(envelope), &compiled.wire) {
        Read::Refused(V2ReadRefusal::Envelope { refusal, .. }) => *refusal,
        other => panic!("an IR refusal, not {other:?}"),
    }
}

fn path(refusal: &filament_contract_model::CheckedPackageRefusal) -> String {
    refusal.loci[0]
        .path
        .as_ref()
        .map(|pointer| pointer.as_str().to_owned())
        .unwrap_or_default()
}

fn position(envelope: &Value, key: &Value) -> usize {
    nodes(envelope)
        .iter()
        .position(|node| &node["node_id"] == key)
        .expect("the node is in the graph")
}

/// FR-410-AC-4: AC-1's `ReachesTwo` node with `kind` `eventually-possible`
/// refuses `invalid_package`/`invalid-value` at the `kind` binding, and with
/// `target` a reference to `c`'s parameter node and `dependencies` rewritten
/// to the body's targets refuses `ill_typed`/`operator-ineligible` at the
/// target, with structural keys remaining stable after each edit.
#[trace("TC-1140", "FR-410-AC-4")]
#[test]
fn the_i2_read_refuses_each_fr475_defect_at_its_locus() {
    use filament_contract_model::CheckedPackageRefusalCause as Cause;
    let compiled = compile(&unit(REACHES_TWO));
    let node = claim_of(&compiled.wire, "possible");
    let claim_key = node["node_id"].clone();

    let envelope = edited(&compiled, &claim_key, |node| {
        node["body"]["members"][0]["value"]["value"] = json!("eventually-possible");
    });
    let refusal = ir_refusal(&compiled, &envelope);
    assert_eq!(
        (refusal.code, refusal.cause),
        (
            CheckedPackageRefusalCode::InvalidPackage,
            Some(Cause::InvalidValue)
        ),
        "{refusal:?}"
    );
    let at = position(&envelope, &claim_key);
    assert_eq!(
        path(&refusal),
        format!("/semantic_graph/nodes/{at}/body/members/0")
    );

    let over = target(binding(&node["body"], "over")).to_owned();
    let node_ref = node_with(&compiled.wire, &over)["node_id"].clone();
    let envelope = edited(&compiled, &claim_key, |node| {
        node["body"]["members"][3]["value"]["target"] = over.clone();
        node["dependencies"] = json!([node_ref]);
    });
    let refusal = ir_refusal(&compiled, &envelope);
    assert_eq!(
        (refusal.code, refusal.cause),
        (
            CheckedPackageRefusalCode::IllTyped,
            Some(Cause::OperatorIneligible)
        ),
        "{refusal:?}"
    );
    let at = position(&envelope, &claim_key);
    assert_eq!(
        path(&refusal),
        format!("/semantic_graph/nodes/{at}/body/members/3/value/target"),
        "{refusal:?}"
    );
}
