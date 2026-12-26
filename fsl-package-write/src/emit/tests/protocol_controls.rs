// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1061, TC-1062, TC-1063: the event controls of a protocol's `run` tree
//! (FSpec FR-464 "Controls" and binder levels, FR-466 control layouts;
//! FR-383-AC-7, AC-9, AC-10, AC-14, AC-20). Every shape is emitted by
//! `emit_checked` and read back by IR's strict reader; each mutation's
//! verdict is the reader's, not one the test computes.

use super::admission_corpus::config_version_unit;
use super::owner_model::targets;
use super::population_bound::document;
use super::protocol_graph::{argument, clause, member, target, PROFILES};
use super::protocol_reference::clause_argument;
use super::protocol_terminal::argument as named_argument;
use super::reachability::{lower_with, Lowered};
use super::*;
use crate::read::V2ReadRefusal;
use filament_contract_model::{CheckedPackageRefusalCause, CheckedPackageRefusalCode};
use filament_contract_model::{
    ProtocolCorrelationGroup, ProtocolCorrelationProvenance, ProtocolCorrelationReadError,
};
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};

fn channel_connection_model() -> fsl_semantics::model::intake::SelectedModel {
    let (bounds, storage) = crate::emit::tests::execution();
    use filament_checked::key::DeclarationKey;
    use filament_checked::model::domain_package::DomainPackageRef;
    use fsl_foundation::Span;
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::domain_package::{
        ComponentRecord, DomainPackage, DomainPackageRecord, EndpointRecord, Multiplicity,
        ObjectTypeRecord, PortDirection, RelationshipDirection, RelationshipEnd,
        RelationshipRecord,
    };
    use fsl_semantics::model::intake::SelectedModel;
    use fsl_semantics::model::normalize::{normalize, NormalizeOutcome};

    let key = |name: &str| DeclarationKey {
        package: "example/channel-connection".to_owned(),
        node: format!("ix://example/channel-connection/{name}"),
    };
    let one = Multiplicity {
        lower: 1,
        upper: Some(1),
        ordered: false,
        unique: true,
    };
    let package = DomainPackage::new(
        DomainPackageRef {
            identity: "example/channel-connection".to_owned(),
        },
        vec![
            DomainPackageRecord::ObjectType(ObjectTypeRecord {
                key: key("Sys"),
                interface_features: None,
                abstract_type: false,
                supertypes: Vec::new(),
            }),
            DomainPackageRecord::ObjectType(ObjectTypeRecord {
                key: key("Pump"),
                interface_features: None,
                abstract_type: false,
                supertypes: Vec::new(),
            }),
            DomainPackageRecord::ObjectType(ObjectTypeRecord {
                key: key("Tank"),
                interface_features: None,
                abstract_type: false,
                supertypes: Vec::new(),
            }),
            DomainPackageRecord::ObjectType(ObjectTypeRecord {
                key: key("Flow"),
                interface_features: Some(Vec::new()),
                abstract_type: false,
                supertypes: Vec::new(),
            }),
            DomainPackageRecord::Component(ComponentRecord {
                key: key("sys_pump"),
                owning_type: key("Sys"),
                value_type: key("Pump"),
                multiplicity: one,
                has_part_signature: true,
            }),
            DomainPackageRecord::Component(ComponentRecord {
                key: key("sys_tank"),
                owning_type: key("Sys"),
                value_type: key("Tank"),
                multiplicity: one,
                has_part_signature: true,
            }),
            DomainPackageRecord::Endpoint(EndpointRecord {
                key: key("pump_out"),
                owning_component: key("sys_pump"),
                value_type: key("Flow"),
                direction: Some(PortDirection::Out),
                multiplicity: one,
            }),
            DomainPackageRecord::Endpoint(EndpointRecord {
                key: key("tank_in"),
                owning_component: key("sys_tank"),
                value_type: key("Flow"),
                direction: Some(PortDirection::In),
                multiplicity: one,
            }),
            DomainPackageRecord::Relationship(RelationshipRecord::test_support(
                key("link"),
                None,
                RelationshipEnd {
                    type_identity: key("pump_out"),
                    role: None,
                    multiplicity: Some(one),
                },
                RelationshipEnd {
                    type_identity: key("tank_in"),
                    role: None,
                    multiplicity: Some(one),
                },
                RelationshipDirection::SourceToTarget,
                false,
            )),
        ],
    );
    let NormalizeOutcome::Completed(view) = normalize(
        &package,
        ModelNormalizationLimits::UNLIMITED,
        &bounds,
        &storage,
    ) else {
        panic!("the connection fixture normalizes");
    };
    SelectedModel {
        alias: "M".to_owned(),
        span: Span { start: 0, end: 0 },
        view,
        operation_clauses: Vec::new(),
        type_invariants: Vec::new(),
    }
}

/// FR-897-AC-1 (TC-2533): S4 emits the channel's `connection` reference to
/// the exact model relationship node already included in the clause's
/// `relationships` set, and the channel lists it as a dependency.
#[ix_trace_rs::trace("FR-897-AC-1", "TC-2533")]
#[test]
fn a_channel_emits_only_its_declared_connection_reference() {
    let (bounds, storage) = crate::emit::tests::execution();
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = "language \"ix:native\" edition \"1-draft\";\n\
        profile p = \"filament.protocol.finite-global/v1\";\n\
        model M = \"example/channel-connection\";\n\
        protocol Pipeline using p over (input: M::Sys) on origin {\n\
        role Outlet on M::pump_out;\n\
        role Inlet on M::tank_in;\n\
        relationship Link = M::link;\n\
        channel Feed from Outlet to Inlet via Link carries M::Flow ordering unordered \
        delivery exactly-once-premise capacity 2 overflow reject;\n\
        run sequence Main { }\n\
        finish Closed as (closed: Boolean) { true };\n\
        }";
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("agent-ix", "test:protocol-connection"),
        "protocol.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the source");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let graph = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        vec![channel_connection_model()],
        Vec::new(),
        &bounds,
        &storage,
    )
    .expect("I1 admits the model")
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_semantics::check::test_support::ZeroRewardEvaluator,
    )
    .unwrap_or_else(|refusals| panic!("{refusals:?}"));
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("the package emits");
    assert_eq!(emission.omitted(), []);
    let wire = wire(&emission);
    let channels = nodes(&wire)
        .iter()
        .filter(|node| node["semantic_form"] == "channel")
        .collect::<Vec<_>>();
    let [channel] = &channels[..] else {
        panic!("one channel: {channels:?}");
    };
    let connection = argument(
        channel,
        &[
            "from",
            "to",
            "carries",
            "ordering",
            "delivery",
            "connection",
        ],
        "connection",
    );
    let relationship = target(&wire, connection);
    let clause = clause(&wire);
    let held = clause_argument(clause, "relationships")["members"]
        .as_array()
        .unwrap()
        .iter()
        .map(|term| target(&wire, term))
        .any(|node| node["node_id"] == relationship["node_id"]);
    assert!(
        held,
        "the channel connection is in the clause relationships set"
    );
    assert!(channel["dependencies"]
        .as_array()
        .unwrap()
        .iter()
        .any(|dependency| dependency == &relationship["node_id"]));
}

/// Read the complete envelope through FSL's I2 dispatch with its domain evidence.
fn read_protocol(wire: &Value) -> Read {
    read_protocol_over(wire, &document())
}

pub(super) fn read_protocol_over(wire: &Value, document: &[u8]) -> Read {
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    evidence
        .insert_domain_package_document(package_identity(document), document)
        .expect("fresh domain evidence");
    read_v2(&jcs(wire), library(), V2ReadLimits::fixture(), &evidence)
}

fn refused_at(
    wire: &Value,
    code: CheckedPackageRefusalCode,
    cause: Option<CheckedPackageRefusalCause>,
    pointer: &str,
) -> filament_contract_model::CheckedPackageRefusal {
    assert_refused_at(read_protocol(wire), code, cause, pointer)
}

pub(super) fn assert_refused_at(
    outcome: Read,
    code: CheckedPackageRefusalCode,
    cause: Option<CheckedPackageRefusalCause>,
    pointer: &str,
) -> filament_contract_model::CheckedPackageRefusal {
    let Read::Refused(V2ReadRefusal::Envelope { refusal, .. }) = outcome else {
        panic!("expected {code:?} at {pointer}");
    };
    assert_eq!(refusal.code, code, "{refusal:?}");
    assert_eq!(refusal.cause, cause, "{refusal:?}");
    assert_eq!(
        refusal
            .loci
            .first()
            .and_then(|locus| locus.path.as_ref())
            .map(|path| path.as_str()),
        Some(pointer),
        "{refusal:?}"
    );
    *refusal
}

const MEMBERS: &str = "role Buyer on M::Order;\nrole Seller on M::Person;\n\
    channel Ch from Buyer to Seller carries Boolean ordering unordered \
    delivery at-least-once capacity 4 overflow block;";

fn flow_with(members: &str, run: &str) -> String {
    format!(
        "protocol Flow using p over (input: M::Order) on origin {{\n{members}\nrun {run}\n\
         finish End as (outcome: Boolean) {{ true }};\n}}\n"
    )
}

fn flow(run: &str) -> String {
    flow_with(MEMBERS, run)
}

/// Every event control except `attempt`, `effect` and `await`, which need the
/// ConfigVersion model, in source order.
const RUN: &str = "sequence Main {\n\
    send Placed via Ch as (placed: Boolean) { true };\n\
    receive Got via Ch of Placed as (got: Boolean) { true };\n\
    check Gate using v { true };\n\
    event Done by Buyer as (done: Boolean) { true };\n\
    commit Cm by Buyer as (cm: Boolean) { true };\n\
    fence Barrier ordering seq_cst;\n}";

/// `text` emitted over the `acme/orders` document and read back by IR.
fn emitted(text: &str) -> Lowered {
    let lowered = lower_with(document(), PROFILES, text);
    assert!(
        lowered.ir.is_ok(),
        "{:?}\n{}",
        lowered.ir.err(),
        lowered.text
    );
    assert!(lowered.verified, "{}", lowered.text);
    lowered
}

/// The node declared at `path`, which must be the one node of that
/// declaration.
fn control<'w>(wire: &'w Value, path: &[&str]) -> &'w Value {
    let found: Vec<&Value> = nodes(wire)
        .iter()
        .filter(|node| node["declaration"]["qualified_name"] == json!(path))
        .collect();
    let [node] = found[..] else {
        panic!("one node {path:?}: {found:?}");
    };
    node
}

fn run_control<'w>(wire: &'w Value, name: &str) -> &'w Value {
    control(wire, &["Flow", "run", "Main", name])
}

fn position(wire: &Value, node: &Value) -> usize {
    nodes(wire)
        .iter()
        .position(|candidate| candidate["node_id"] == node["node_id"])
        .expect("a node of the graph")
}

fn operator(node: &Value) -> &str {
    node["body"]["operation"]["member"]["operator"]
        .as_str()
        .expect("a profile operator")
}

fn names(node: &Value) -> Vec<&str> {
    node["body"]["arguments"]
        .as_array()
        .expect("arguments")
        .iter()
        .map(|argument| argument["name"].as_str().expect("a name"))
        .collect()
}

/// The `(name, level)` of a binder `parameter` node.
fn level(binder: &Value) -> (String, String) {
    assert_eq!(binder["semantic_form"], "parameter", "{binder}");
    let text = |name: &str| {
        member(&binder["body"], name)["value"]
            .as_str()
            .expect("a literal")
            .to_owned()
    };
    (text("name"), text("level"))
}

/// The binder an introducing control binds, as `(name, level)`.
fn binder_of(wire: &Value, control: &Value) -> (String, String) {
    let value = &control["body"]["arguments"]
        .as_array()
        .unwrap()
        .iter()
        .find(|argument| argument["name"] == "binder")
        .expect("a binder binding")["value"];
    level(target(wire, value))
}

fn pair(name: &str, level: &str) -> (String, String) {
    (name.to_owned(), level.to_owned())
}

/// Sets `node`'s dependencies to the reference targets of its body, once each
/// in ascending structural-key order (a control depends on what it names).
fn redepend(envelope: &mut Value, position: usize) {
    let (bounds, storage) = crate::emit::tests::execution();
    let graph = crate::wire_id::WireGraph::of_package_value(envelope, &bounds, &storage).unwrap();
    let node = &mut envelope["semantic_graph"]["nodes"][position];
    let mut found = Vec::new();
    targets(&node["body"], &mut found);
    found.sort_by_key(|value| graph.key_of_value(value, &bounds, &storage).unwrap());
    found.dedup();
    node["dependencies"] = Value::Array(found);
}

/// `lowered` after `edit`; structural keys remain stable.
fn modified(lowered: &Lowered, edit: impl FnOnce(&mut Value)) -> Value {
    let mut envelope = lowered.wire.clone();
    edit(&mut envelope);
    envelope
}

fn children_of(envelope: &mut Value, position: usize) -> &mut Vec<Value> {
    envelope["semantic_graph"]["nodes"][position]["body"]["arguments"][0]["value"]["members"]
        .as_array_mut()
        .expect("children")
}

fn bound_value_mut<'a>(term: &'a mut Value, name: &str) -> &'a mut Value {
    let members = if term["term"] == "application" {
        term["arguments"]
            .as_array_mut()
            .expect("application arguments")
    } else {
        term["members"].as_array_mut().expect("group members")
    };
    &mut members
        .iter_mut()
        .find(|member| member["name"] == name)
        .unwrap_or_else(|| panic!("the authentic binding {name}"))["value"]
}

fn compensation_wire(source: &str) -> (Value, Vec<u8>) {
    let document = crate::emit::tests::wire_bytes(&tc1070::document()).unwrap();
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let graph = assemble_with_models(source.as_bytes(), &packages)
        .expect("the compensation fixture assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .expect("the compensation fixture checks");
    let emission =
        emit_checked(&CheckedPackage::link(graph)).expect("the compensation fixture emits");
    assert!(emission.omitted().is_empty());
    let wire = wire(&emission);
    assert!(
        matches!(read_protocol_over(&wire, &document), Read::Verified { .. }),
        "the original package admits"
    );
    (wire, document)
}

/// Malformed template rows fail whole-package admission before execution.
#[trace("FR-1048-AC-3", "TC-3215")]
#[test]
fn package_protocol_forms_malformed_compensation_rows_are_not_admitted() {
    let (wire, document) = compensation_wire(tc1070::SOURCE);
    let at = position(&wire, control(&wire, &["Refunds", "compensate", "Refund"]));
    let mut missing = wire.clone();
    missing["semantic_graph"]["nodes"][at]["body"]["arguments"]
        .as_array_mut()
        .unwrap()
        .retain(|member| member["name"] != "recovery");
    redepend(&mut missing, at);
    assert_refused_at(
        read_protocol_over(&missing, &document),
        CheckedPackageRefusalCode::MalformedWire,
        None,
        &format!("/semantic_graph/nodes/{at}"),
    );

    let mut zero = wire.clone();
    let attempts = bound_value_mut(&mut zero["semantic_graph"]["nodes"][at]["body"], "attempts");
    bound_value_mut(attempts, "maximum")["value"] = json!("0");
    let refusal = assert_refused_at(
        read_protocol_over(&zero, &document),
        CheckedPackageRefusalCode::IllTyped,
        Some(CheckedPackageRefusalCause::TypeMismatch),
        &format!("/semantic_graph/nodes/{at}/body/arguments/9/value/members/0/value"),
    );
    assert!(
        matches!(refusal.protocol_detail.as_deref(), Some(filament_contract_model::CheckedProtocolRefusalDetail::Interval { member, .. }) if member.as_ref() == "attempts")
    );
}

/// Quorum count shape and range are reader admission facts.
#[trace("FR-1048-AC-7", "TC-3215")]
#[test]
fn package_protocol_forms_invalid_quorum_counts_are_not_admitted() {
    let lowered = emitted(&flow("sequence Main { parallel Par { branch a sequence A {} branch b sequence B {} } join quorum(1) [a,b] outstanding cancel; }"));
    let at = position(&lowered.wire, run_control(&lowered.wire, "Par"));
    for count in ["0", "3"] {
        let mut wire = lowered.wire.clone();
        let join = bound_value_mut(&mut wire["semantic_graph"]["nodes"][at]["body"], "join");
        bound_value_mut(join, "count")["value"] = json!(count);
        assert_refused_at(
            read_protocol(&wire),
            CheckedPackageRefusalCode::InvalidPackage,
            Some(CheckedPackageRefusalCause::InvalidValue),
            &format!("/semantic_graph/nodes/{at}/body/arguments/2/value/members/1/value"),
        );
    }
    let mut missing = lowered.wire.clone();
    bound_value_mut(&mut missing["semantic_graph"]["nodes"][at]["body"], "join")["members"]
        .as_array_mut()
        .unwrap()
        .retain(|member| member["name"] != "count");
    assert_refused_at(
        read_protocol(&missing),
        CheckedPackageRefusalCode::MalformedWire,
        None,
        &format!("/semantic_graph/nodes/{at}"),
    );
}

/// Deleting declaration provenance from both occurrence inventories is
/// rejected by the strict reader before any execution projection is built.
#[trace("TC-3215")]
#[test]
fn package_protocol_forms_missing_declaration_provenance_is_rejected_before_projection() {
    let lowered = emitted(&flow("sequence Main { parallel Par { branch z sequence Z {} branch a sequence A {} } join all [z,a]; choice Decide by Buyer visible () { case z when { false } sequence Zed {} case a when { true } sequence Ay {} } }"));
    let mut wire = lowered.wire;
    // Keep the occurrence and source-map inventories consistent: the
    // declaration's own required occurrence is what this case violates.
    let holder = control(&wire, &["Flow", "run", "Main"])["node_id"].clone();
    let at = nodes(&wire)
        .iter()
        .position(|node| node["node_id"] == holder)
        .expect("the structural holder");
    wire["semantic_graph"]["nodes"][at]["occurrences"]
        .as_array_mut()
        .unwrap()
        .retain(|occurrence| occurrence["role"] != "declaration");
    let source_map = wire["source_map"].as_array_mut().unwrap();
    let original = source_map.len();
    source_map.retain(|entry| entry["node_id"] != holder || entry["role"] != "declaration");
    assert_eq!(source_map.len(), original - 1);
    assert_refused_at(
        read_protocol(&wire),
        CheckedPackageRefusalCode::InvalidSemanticGraph,
        None,
        &format!("/semantic_graph/nodes/{at}/declaration"),
    );
}

/// Observe boundaries preserve the source eligibility rules, including the
/// eligible ordinary event and fence cases.
#[trace("FR-1048-AC-2", "TC-3215", "FSpec-FR-822-AC-2", "FSpec-FR-822-AC-4")]
#[test]
fn package_protocol_forms_observe_reader_refuses_each_effectful_action() {
    let prefix = "protocol Flow using p over (input: Config::ConfigVersion) on origin { role R on Config::ConfigVersion; run ";
    let suffix = " finish End as (outcome: Boolean) { true }; }";
    let eligible = admitted_config(&format!("{prefix}observe sequence Main {{ event Seen by R as (seen: Boolean) {{ true }}; fence Barrier ordering seq_cst; }}{suffix}"));
    let boundary = run_control(&eligible, "Seen");
    assert_eq!(operator(boundary), "event");
    let boundary = control(&eligible, &["Flow", "run", "Main"])["body"]["arguments"]
        .as_array()
        .unwrap()
        .iter()
        .find(|member| member["name"] == "boundary")
        .unwrap()
        .clone();
    let attempt = "attempt Update by R on Config::ConfigVersion::attemptUpdate contracts [] as (tried: Boolean) { true };";
    let mut cases = Vec::new();
    for (action, before, inside) in [
        ("attempt", "", attempt),
        (
            "effect",
            attempt,
            "effect Applied of Main::Update as (applied: Boolean) { true };",
        ),
        (
            "commit",
            "",
            "commit Committed by R as (committed: Boolean) { true };",
        ),
    ] {
        let mut wire = admitted_config(&format!(
            "{prefix}sequence Main {{ {before} sequence Observed {{ {inside} }} }}{suffix}"
        ));
        let at = position(&wire, control(&wire, &["Flow", "run", "Main", "Observed"]));
        wire["semantic_graph"]["nodes"][at]["body"]["arguments"]
            .as_array_mut()
            .unwrap()
            .push(boundary.clone());
        cases.push((wire, domain_document().to_vec(), action));
    }
    let lowered = emitted(&flow(
        "sequence Main { sequence Observed { send Placed via Ch as (placed: Boolean) { true }; } }",
    ));
    let mut send = lowered.wire;
    let at = position(&send, run_control(&send, "Observed"));
    send["semantic_graph"]["nodes"][at]["body"]["arguments"]
        .as_array_mut()
        .unwrap()
        .push(boundary.clone());
    cases.push((send, document(), "send"));

    let source = tc1070::SOURCE.replace("    commit Committed by Service", "    sequence Observed { event Report by Service for Refund as (reported: M::Flag) { true }; }\n    commit Committed by Service");
    let (mut event, document) = compensation_wire(&source);
    let at = position(
        &event,
        control(&event, &["Refunds", "run", "Main", "Observed"]),
    );
    event["semantic_graph"]["nodes"][at]["body"]["arguments"]
        .as_array_mut()
        .unwrap()
        .push(boundary);
    cases.push((event, document, "event-for"));
    for (wire, document, expected) in cases {
        let Read::Refused(V2ReadRefusal::Envelope { refusal, .. }) =
            read_protocol_over(&wire, &document)
        else {
            panic!("the reader must refuse observed {expected}");
        };
        assert_eq!(
            refusal.code,
            CheckedPackageRefusalCode::IllTyped,
            "{refusal:?}"
        );
        assert_eq!(
            refusal.cause,
            Some(CheckedPackageRefusalCause::OperatorIneligible),
            "{refusal:?}"
        );
        assert!(
            matches!(refusal.protocol_detail.as_deref(), Some(filament_contract_model::CheckedProtocolRefusalDetail::ObserveOnlyBoundary { action, .. }) if action.as_ref() == expected),
            "{refusal:?}"
        );
    }
}

/// I2 retains each emitted protocol node and its occurrence records.
#[trace("FR-383-AC-19", "FR-493-AC-4", "TC-1063")]
#[test]
fn protocol_nodes_and_occurrences_survive_the_whole_i2_read() {
    let lowered = emitted(&flow(RUN));
    let Read::Verified { admitted, .. } = read_protocol(&lowered.wire) else {
        panic!("the emitted protocol is admitted");
    };
    let expected = nodes(&lowered.wire)
        .iter()
        .filter(|node| node["node_tag"] == "protocol")
        .collect::<Vec<_>>();
    assert!(!expected.is_empty());
    for node in expected {
        let id = &node["node_id"];
        let typed = admitted
            .resolved_graph()
            .nodes
            .iter()
            .find(|candidate| serde_json::to_value(&candidate.node_id).unwrap() == node["node_id"])
            .expect("emitted protocol node retained by I2");
        let retained = serde_json::to_value(typed).unwrap();
        for field in [
            "node_id",
            "node_tag",
            "semantic_form",
            "semantic_type",
            "declaration",
            "body",
            "dependencies",
            "occurrences",
        ] {
            assert_eq!(retained[field], node[field], "{id}: {field}");
        }
    }
    assert_eq!(
        serde_json::to_value(admitted.source_map()).unwrap(),
        lowered.wire["source_map"]
    );
}

/// TC-1063 row 8a: sets are strictly ascending and duplicate-free.
#[trace("FR-383-AC-20", "TC-1063")]
#[test]
fn a_misordered_or_repeated_role_is_refused_by_i2_at_its_normative_locus() {
    let lowered = emitted(&flow(RUN));
    let at = position(&lowered.wire, clause(&lowered.wire));
    for repeat in [false, true] {
        let mut wire = lowered.wire.clone();
        let roles = wire["semantic_graph"]["nodes"][at]["body"]["arguments"][3]["value"]["members"]
            .as_array_mut()
            .unwrap();
        assert_eq!(roles.len(), 2);
        if repeat {
            roles.insert(0, roles[0].clone());
        } else {
            roles.swap(0, 1);
        }
        let at = if repeat {
            position(
                &wire,
                target(
                    &wire,
                    &clause_argument(clause(&wire), "roles")["members"][0],
                ),
            )
        } else {
            at
        };
        refused_at(
            &wire,
            CheckedPackageRefusalCode::InvalidSemanticGraph,
            None,
            &format!("/semantic_graph/nodes/{at}"),
        );
    }
}

/// TC-1063 row 8b: each channel has exactly one queue.
#[trace("FR-383-AC-20", "TC-1063")]
#[test]
fn a_missing_or_second_queue_is_refused_by_i2() {
    let (bounds, storage) = crate::emit::tests::execution();
    let lowered = emitted(&flow_with(
        &format!(
            "{MEMBERS}\nchannel Other from Seller to Buyer carries Boolean ordering unordered delivery unknown capacity 2 overflow block;"
        ),
        RUN,
    ));
    let clause_at = position(&lowered.wire, clause(&lowered.wire));
    let queues = nodes(&lowered.wire)
        .iter()
        .filter(|node| node["semantic_form"] == "queue")
        .collect::<Vec<_>>();
    assert_eq!(queues.len(), 2);
    for second in [false, true] {
        let mut wire = lowered.wire.clone();
        if second {
            let at = position(&wire, queues[1]);
            wire["semantic_graph"]["nodes"][at]["body"]["arguments"][0]["value"] =
                queues[0]["body"]["arguments"][0]["value"].clone();
            redepend(&mut wire, at);
        } else {
            let key = &queues[1]["node_id"];
            wire["semantic_graph"]["nodes"][clause_at]["body"]["arguments"][6]["value"]["members"]
                .as_array_mut()
                .unwrap()
                .retain(|entry| entry["target"] != *key);
            wire["semantic_graph"]["nodes"]
                .as_array_mut()
                .unwrap()
                .retain(|node| node["node_id"] != *key);
            wire["source_map"]
                .as_array_mut()
                .unwrap()
                .retain(|entry| entry["node_id"] != *key);
        }
        let clause_at = position(&wire, clause(&lowered.wire));
        super::owner_model::depend_on(&mut wire, clause_at, &clause(&lowered.wire)["owner_model"]);
        let expected_channel = if second {
            let mut channels = nodes(&wire)
                .iter()
                .filter(|node| node["semantic_form"] == "channel")
                .collect::<Vec<_>>();
            channels.sort_by_key(|node| {
                fsl_foundation::node_wire::node_key_from_json(&node["node_id"], &bounds, &storage)
                    .unwrap()
            });
            channels[0]
        } else {
            target(&wire, &queues[1]["body"]["arguments"][0]["value"])
        };
        let channel_at = position(&wire, expected_channel);
        refused_at(
            &wire,
            CheckedPackageRefusalCode::InvalidSemanticGraph,
            None,
            &format!("/semantic_graph/nodes/{channel_at}"),
        );
    }
}

/// TC-1063 row 8f: a role's model is a domain object, never a record type.
#[trace("FR-383-AC-20", "TC-1063")]
#[test]
fn a_record_type_as_a_role_model_is_refused_at_the_target() {
    let lowered = emitted(&deciding(&format!("sequence Main {{ {RECEIVED} }}")));
    let record = nodes(&lowered.wire)
        .iter()
        .find(|node| node["node_tag"] == "composite_type" && node["semantic_form"] == "record")
        .expect("the channel carries the Ack record");
    let role_at = position(
        &lowered.wire,
        control(&lowered.wire, &["Flow", "role", "Buyer"]),
    );
    let mut wire = lowered.wire.clone();
    wire["semantic_graph"]["nodes"][role_at]["body"]["arguments"][0]["value"] =
        json!({"term": "reference", "target": record["node_id"]});
    redepend(&mut wire, role_at);
    refused_at(
        &wire,
        CheckedPackageRefusalCode::InvalidModelBinding,
        Some(CheckedPackageRefusalCause::MalformedDeclaration),
        &format!("/semantic_graph/nodes/{role_at}/body/arguments/0/value/target"),
    );
}

/// TC-1063 row 8h: a choice's cases follow label byte order.
#[trace("FR-383-AC-20", "TC-1063")]
#[test]
fn descending_choice_labels_are_refused_by_i2() {
    let lowered = emitted(&flow(
        "sequence Main { choice Pick by Buyer visible () { case a when { true } sequence A { } case z when { false } sequence Z { } } }",
    ));
    let at = position(&lowered.wire, run_control(&lowered.wire, "Pick"));
    let mut wire = lowered.wire.clone();
    wire["semantic_graph"]["nodes"][at]["body"]["arguments"][2]["value"]["members"]
        .as_array_mut()
        .unwrap()
        .swap(0, 1);
    refused_at(
        &wire,
        CheckedPackageRefusalCode::InvalidSemanticGraph,
        None,
        &format!("/semantic_graph/nodes/{at}"),
    );
}

/// FR-383-AC-7, FR-466 (FSpec): `send`, `receive`, `check`, `event`, `commit`
/// and `fence` emit the operator FR-466 names with its arguments in layout
/// order, and the `sequence` lists them in source order; IR's reader admits
/// the package.
#[trace("FR-383-AC-7", "TC-1061")]
#[test]
fn the_event_controls_emit_their_layouts_in_source_order() {
    let lowered = emitted(&flow(RUN));
    let wire = &lowered.wire;
    let layouts: [(&str, &str, &[&str]); 6] = [
        (
            "Placed",
            "send",
            &["channel", "binder", "related", "constraint"],
        ),
        (
            "Got",
            "receive",
            &["channel", "of", "binder", "related", "constraint"],
        ),
        ("Gate", "check", &["condition"]),
        (
            "Done",
            "event",
            &["role", "compensation", "binder", "related", "constraint"],
        ),
        ("Cm", "commit", &["role", "binder", "constraint"]),
        ("Barrier", "fence", &["ordering"]),
    ];
    let main = control(wire, &["Flow", "run", "Main"]);
    assert_eq!(operator(main), "sequence");
    let children: Vec<&Value> = argument(main, &["children"], "children")["members"]
        .as_array()
        .unwrap()
        .iter()
        .map(|child| target(wire, child))
        .collect();
    assert_eq!(children.len(), layouts.len());
    for ((name, operator_name, arguments), child) in layouts.into_iter().zip(children) {
        let node = run_control(wire, name);
        assert_eq!(node["node_id"], child["node_id"], "{name} in source order");
        assert_eq!(node["semantic_form"], "control");
        assert_eq!(operator(node), operator_name, "{name}");
        assert_eq!(names(node), arguments, "{name}");
    }

    // The receive names its send, the send and the receive their channel, and
    // the event and the commit their role.
    let placed = run_control(wire, "Placed");
    let got = run_control(wire, "Got");
    let channel = control(wire, &["Flow", "channel", "Ch"]);
    let buyer = control(wire, &["Flow", "role", "Buyer"]);
    let of = &got["body"]["arguments"][1]["value"];
    assert_eq!(target(wire, of)["node_id"], placed["node_id"]);
    for node in [placed, got] {
        assert_eq!(
            target(wire, &node["body"]["arguments"][0]["value"])["node_id"],
            channel["node_id"]
        );
    }
    for name in ["Done", "Cm"] {
        assert_eq!(
            target(
                wire,
                &run_control(wire, name)["body"]["arguments"][0]["value"]
            )["node_id"],
            buyer["node_id"]
        );
    }
    assert_eq!(
        run_control(wire, "Done")["body"]["arguments"][1]["value"],
        json!({"term": "aggregate", "members": []}),
        "an event with no compensation template"
    );
    let ordering = argument(run_control(wire, "Barrier"), &["ordering"], "ordering");
    assert_eq!(ordering["value"], "seq_cst");
}

/// The existing operation fixture with two ConfigVersion relationships.
fn correlation_document() -> Vec<u8> {
    let mut document: Value =
        serde_json::from_str(config_version_unit::DOMAIN_PACKAGE).expect("the model is JSON");
    let version = document["types"]
        .as_array_mut()
        .expect("model types")
        .iter_mut()
        .find(|ty| ty["identity"] == "ix://example/config-version/ConfigVersion")
        .expect("the ConfigVersion object");
    let multiplicity = json!({"lower": 0, "upper": 2, "ordered": false, "unique": true});
    version["relationships"] = Value::Array(
        ["owns", "other"]
            .into_iter()
            .map(|name| {
                json!({
                    "identity": format!("ix://example/config-version/relationship/ConfigVersion-{name}-ConfigVersion"),
                    "category": "structural", "composite": false,
                    "direction": "source-to-target",
                    "origin": {"source": {
                        "sourceIdentity": "ix://example/config-version/spec", "path": "model.fspec",
                        "startLine": 1, "startColumn": 1,
                    }},
                    "sourceEnd": {"type": "ix://example/config-version/ConfigVersion",
                        "role": name, "multiplicity": multiplicity},
                    "targetEnd": {"type": "ix://example/config-version/ConfigVersion",
                        "multiplicity": multiplicity},
                })
            })
            .collect(),
    );
    wire_bytes(&document).expect("the domain document canonicalizes")
}

/// Compile actual Source and retain the strict reader result with its graph.
fn correlation_source(run: &str) -> Lowered {
    let clauses = format!(
        "post VersionUnchanged using v on M::ConfigVersion::attemptUpdate {{ 1 < 2 }}\n\
         protocol Flow using p over (input: M::ConfigVersion) on origin {{\n\
         role Buyer on M::ConfigVersion;\nrole Seller on M::ConfigVersion;\n\
         relationship Owns = M::owns;\nrelationship owns = M::owns;\n\
         relationship Else = M::other;\n\
         channel Ch from Buyer to Seller carries Boolean ordering unordered \
         delivery at-least-once capacity 4 overflow block;\n\
         run sequence Main {{ {run} }}\n\
         finish End as (outcome: Boolean) {{ true }};\n}}"
    );
    let lowered = super::reachability::lower_package(
        correlation_document(),
        ("example/config-version", "1.0.0"),
        PROFILES,
        &clauses,
    );
    assert!(
        lowered.verified,
        "the strict I2 read admits {}",
        lowered.text
    );
    assert!(lowered.ir.is_ok(), "{:?}", lowered.ir.as_ref().err());
    lowered
}

fn correlation_control(lowered: &Lowered, name: &str) -> CheckedNodeId {
    serde_json::from_value(run_control(&lowered.raw, name)["node_id"].clone())
        .expect("the full emitted control id")
}

fn correlation_identity(
    lowered: &Lowered,
) -> Vec<filament_contract_model::CheckedNodeProjectionV2> {
    lowered
        .ir
        .as_ref()
        .expect("the package admits")
        .resolved_graph()
        .nodes
        .iter()
        .map(filament_contract_model::CheckedNodeProjectionV2::from)
        .collect()
}

/// Read through BarePackage without retaining any Source-side supplied rows.
fn correlation_group<'a>(
    admitted: &'a CheckedPackageV2,
    control: &CheckedNodeId,
) -> ProtocolCorrelationGroup<'a> {
    let bare = crate::BarePackage::new(admitted);
    let ProtocolCorrelationProvenance::Complete(table) =
        bare.package().protocol_correlation_provenance()
    else {
        panic!("Source published complete correlation provenance");
    };
    let occurrence = admitted
        .graph()
        .nodes()
        .find(|node| node.node_id().as_ref() == control)
        .expect("the admitted control")
        .occurrences()
        .iter()
        .find(|occurrence| occurrence.role == CheckedOccurrenceRole::Declaration)
        .expect("the recorded declaration occurrence");
    table
        .group(control, occurrence.ordinal)
        .expect("the complete table has this authored group")
}

fn read_correlation(wire: &Value) -> std::sync::Arc<CheckedPackageV2> {
    match read_protocol_over(wire, &correlation_document()) {
        Read::Verified { admitted, .. } => admitted,
        other => panic!("the strict I2 read admits the package: {other:?}"),
    }
}

/// Exercise both production re-encoders on the same strictly admitted input.
fn assert_correlation_reencodes(lowered: &Lowered, base: &CheckedPackageV2) {
    let limits = crate::checked::EmitLimits::fixture();
    let retained = emit_checked(&lowered.package).expect("the authentic source emits");
    let monitor = super::super::monitor_plan::finish(
        base,
        &retained,
        &[],
        super::super::monitor_plan::PlanGraph {
            nodes: base.resolved_graph().nodes.clone(),
            source_map: base.source_map().to_vec(),
            inspection_source_map: (*retained.source_map()).clone(),
        },
        limits,
        &mut crate::UseEmissionBudget::new(limits, &filament_exact::Cancel::new()),
    )
    .expect("the monitor's final writer re-encodes the package");
    let timed = super::super::emit_timed_models(base, &[], limits)
        .expect("the typed timed writer retains this nontimed graph");
    for emission in [monitor, timed] {
        let after = raw_wire(&emission);
        let admitted = read_correlation(&after);
        match base.protocol_correlation_provenance() {
            ProtocolCorrelationProvenance::Complete(table) => {
                let expected = table
                    .groups()
                    .flat_map(|group| group.clauses().iter().cloned())
                    .collect::<Vec<_>>();
                assert_eq!(
                    after["protocol_correlation_occurrences"],
                    serde_json::to_value(expected).unwrap()
                );
                assert!(matches!(
                    admitted.protocol_correlation_provenance(),
                    ProtocolCorrelationProvenance::Complete(_)
                ));
            }
            ProtocolCorrelationProvenance::Unavailable(_) => {
                assert!(after.get("protocol_correlation_occurrences").is_none());
                assert!(matches!(
                    admitted.protocol_correlation_provenance(),
                    ProtocolCorrelationProvenance::Unavailable(_)
                ));
            }
        }
    }
}

/// Every related-bearing Source form publishes rows readable without Source.
#[trace("FSpec-FR-831-AC-3", "FSpec-FR-831-AC-8")]
#[test]
fn protocol_correlation_all_six_source_forms_reach_bare_getters() {
    let lowered = correlation_source(
        "send Placed via Ch as (placed: Boolean) related by Owns (input, input) { true };\n\
         receive Got via Ch of Placed as (got: Boolean) related by Owns (input, input) { true };\n\
         attempt Update by Buyer on M::ConfigVersion::attemptUpdate contracts [VersionUnchanged] \
         as (tried: Boolean) related by Owns (input, input) { true };\n\
         effect Applied of Update as (applied: Boolean) related by Owns (input, input) { true };\n\
         event Done by Buyer as (done: Boolean) related by Owns (input, input) { true };\n\
         recommend Advise by Buyer on M::ConfigVersion::attemptUpdate contracts [] \
         as (advice: Boolean) related by Owns (input, input) { true };",
    );
    let admitted = lowered.ir.as_ref().expect("the emitted package admits");
    let bare = crate::BarePackage::new(admitted);
    let ProtocolCorrelationProvenance::Complete(table) =
        bare.package().protocol_correlation_provenance()
    else {
        panic!("Source emits a complete table");
    };
    assert_eq!(table.len(), 6);
    for (name, expected_operator) in [
        ("Placed", "send"),
        ("Got", "receive"),
        ("Update", "attempt"),
        ("Applied", "effect"),
        ("Done", "event"),
        ("Advise", "recommend"),
    ] {
        assert_eq!(
            operator(run_control(&lowered.wire, name)),
            expected_operator
        );
        let id = correlation_control(&lowered, name);
        let group = correlation_group(bare.package(), &id);
        let [row] = group.clauses() else {
            panic!("one authored clause of {name}");
        };
        assert_eq!(row.control, id);
        assert_eq!(&row.occurrence, group.occurrence());
        assert_eq!(row.alias.as_ref(), "Owns");
        assert_eq!((row.source_ordinal, row.canonical_index), (0, 0));
        assert_eq!(
            bare.package().protocol_correlation_clauses(&id).unwrap(),
            group.clauses()
        );
    }
    assert_correlation_reencodes(&lowered, admitted);
}

/// Equality facts and identities follow canonical end names, including
/// duplicate authored clauses that share one retained expression occurrence.
#[trace("FR-1048-AC-1", "FR-1048-AC-8", "TC-3215")]
#[test]
fn protocol_correlation_equality_context_follows_canonical_duplicate_ends() {
    let end = "related by Owns ((if done = done then input else input), input)";
    let lowered = correlation_source(&format!(
        "event Done by Buyer as (done: Boolean) {end} {end} {{ true }};"
    ));
    let graph = lowered.package.checker_record();
    let rows = graph
        .equality_producer_identities()
        .iter()
        .filter(|((_, location), _)| {
            matches!(&location.origin, Origin::TypeDeclaration { name }
                if name == "protocol Flow run Main Done related 0 from")
        })
        .collect::<Vec<_>>();
    assert_eq!(
        rows.len(),
        1,
        "canonical duplicate ends share one equality row"
    );
    for ((node, location), identity) in rows {
        assert_eq!(identity.application(), node);
        assert_eq!(identity.location(), location);
        assert!(graph
            .equality_producer_data()
            .contains_key(&(node.clone(), location.clone())));
    }
    let admitted = lowered.ir.as_ref().unwrap();
    let group = correlation_group(admitted, &correlation_control(&lowered, "Done"));
    assert_eq!(group.clauses().len(), 2);
    assert!(group.clauses().iter().all(|row| row.canonical_index == 0));
    assert_correlation_reencodes(&lowered, admitted);
}

/// Repeated Source clauses and differently cased aliases retain every row.
#[trace("FSpec-FR-831-AC-2", "FSpec-FR-831-AC-8")]
#[test]
fn protocol_correlation_preserves_case_sensitive_aliases_and_trailing_duplicates() {
    let lowered = correlation_source(
        "event Done by Buyer as (done: Boolean) \
         related by Owns (input, input) related by owns (input, input) \
         related by Owns (input, input) related by Owns (input, input) { true };",
    );
    let admitted = lowered.ir.as_ref().unwrap();
    let group = correlation_group(admitted, &correlation_control(&lowered, "Done"));
    assert_eq!(
        group
            .clauses()
            .iter()
            .map(|row| (row.alias.as_ref(), row.source_ordinal, row.canonical_index))
            .collect::<Vec<_>>(),
        [
            ("Owns", 0, 0),
            ("owns", 1, 0),
            ("Owns", 2, 0),
            ("Owns", 3, 0)
        ],
    );
    let control = run_control(&lowered.wire, "Done");
    let related = argument(
        control,
        &["role", "compensation", "binder", "related", "constraint"],
        "related",
    );
    assert_eq!(related["members"].as_array().unwrap().len(), 1);
    let single = correlation_source(
        "event Done by Buyer as (done: Boolean) related by Owns (input, input) { true };",
    );
    assert_eq!(
        correlation_identity(&lowered),
        correlation_identity(&single)
    );
    let varied = correlation_source(
        "event Done by Buyer as (done: M::ConfigVersion) \
         related by Owns (input, input) related by Owns (done, input) \
         related by Owns (input, input) { true };",
    );
    let varied_group = correlation_group(
        varied.ir.as_ref().unwrap(),
        &correlation_control(&varied, "Done"),
    );
    let [first, second, third] = varied_group.clauses() else {
        panic!("three authored clauses of one alias");
    };
    assert!(varied_group
        .clauses()
        .iter()
        .all(|row| row.alias.as_ref() == "Owns"));
    assert_eq!(first.canonical_index, third.canonical_index);
    assert_ne!(first.canonical_index, second.canonical_index);
}

/// Authored order changes only the row mapping, preserving canonical facts.
#[trace("FSpec-FR-831-AC-2", "FSpec-FR-831-AC-8", "FSpec-FR-831-AC-11")]
#[test]
fn protocol_correlation_reversing_source_order_preserves_canonical_members() {
    let source = |first: &str, second: &str| {
        correlation_source(&format!(
            "event Done by Buyer as (done: Boolean) related by {first} (input, input) \
         related by {second} (input, input) {{ true }};"
        ))
    };
    let forward = source("Owns", "Else");
    let reverse = source("Else", "Owns");
    assert_eq!(
        correlation_identity(&forward),
        correlation_identity(&reverse)
    );
    let rows = |lowered: &Lowered| {
        correlation_group(
            lowered.ir.as_ref().unwrap(),
            &correlation_control(lowered, "Done"),
        )
        .clauses()
        .iter()
        .map(|row| (row.alias.to_string(), row.canonical_index))
        .collect::<Vec<_>>()
    };
    let forward_rows = rows(&forward);
    let mut reversed_rows = rows(&reverse);
    reversed_rows.reverse();
    assert_eq!(forward_rows, reversed_rows);
    assert_ne!(forward_rows[0].1, forward_rows[1].1);

    let with = read_correlation(&forward.raw);
    let mut absent = forward.raw.clone();
    absent
        .as_object_mut()
        .unwrap()
        .remove("protocol_correlation_occurrences");
    let without = read_correlation(&absent);
    assert_eq!(with.graph(), without.graph());
    assert_eq!(with.source_map(), without.source_map());
    assert_eq!(with.checked_term_data(), without.checked_term_data());
}

/// Source explicitly publishes complete emptiness, rather than absence.
#[trace("FSpec-FR-831-AC-1", "FSpec-FR-831-AC-8")]
#[test]
fn protocol_correlation_empty_source_emits_complete_empty_table() {
    let lowered = correlation_source("event Done by Buyer as (done: Boolean) { true };");
    assert_eq!(lowered.raw["protocol_correlation_occurrences"], json!([]));
    let bare = crate::BarePackage::new(lowered.ir.as_ref().unwrap());
    let ProtocolCorrelationProvenance::Complete(table) =
        bare.package().protocol_correlation_provenance()
    else {
        panic!("Some([]) is complete empty provenance");
    };
    assert!(table.is_empty());
    assert_eq!(table.groups().count(), 0);
    assert!(bare
        .package()
        .protocol_correlation_clauses(&correlation_control(&lowered, "Done"))
        .unwrap()
        .is_empty());
    assert_correlation_reencodes(&lowered, bare.package());
}

/// The native capability borrows the exact full-key entry and every region.
#[trace("FSpec-FR-831-AC-8", "FSpec-FR-831-AC-9")]
#[test]
fn protocol_correlation_group_retains_whole_source_map_entry() {
    let lowered = correlation_source(
        "event Done by Buyer as (done: Boolean) related by Owns (input, input) { true };",
    );
    let id = correlation_control(&lowered, "Done");
    let admitted = lowered.ir.as_ref().unwrap();
    let group = correlation_group(admitted, &id);
    let entry = admitted
        .source_map()
        .iter()
        .find(|entry| {
            entry.node_id == id
                && entry.role == group.occurrence().role
                && entry.ordinal == group.occurrence().ordinal
        })
        .unwrap();
    assert!(std::ptr::eq(group.source_entry(), entry));
    assert!(!entry.regions.is_empty());

    let mut multiple = lowered.raw.clone();
    let entry = multiple["source_map"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|entry| {
            entry["node_id"] == serde_json::to_value(&id).unwrap()
                && entry["role"] == "declaration"
                && entry["ordinal"] == group.occurrence().ordinal
        })
        .unwrap();
    let regions = entry["regions"].as_array_mut().unwrap();
    let mut additional = regions[0].clone();
    let start = additional["start"].as_u64().unwrap();
    assert!(additional["end"].as_u64().unwrap() >= start + 2);
    regions[0]["end"] = json!(start + 1);
    additional["start"] = json!(start + 1);
    regions.push(additional);
    let admitted = read_correlation(&multiple);
    let group = correlation_group(&admitted, &id);
    let entry = admitted
        .source_map()
        .iter()
        .find(|entry| {
            entry.node_id == id
                && entry.role == group.occurrence().role
                && entry.ordinal == group.occurrence().ordinal
        })
        .unwrap();
    assert!(std::ptr::eq(group.source_entry(), entry));
    assert_eq!(group.source_entry().regions.len(), 2);
    assert_eq!(group.source_entry().regions, entry.regions);
}

/// Missing provenance refuses precisely the read that needs authored order.
#[trace("FSpec-FR-831-AC-1", "FSpec-FR-831-AC-12")]
#[test]
fn protocol_correlation_missing_member_is_typed_unavailable_only_when_needed() {
    for related in ["related by Owns (input, input)", ""] {
        let lowered = correlation_source(&format!(
            "event Done by Buyer as (done: Boolean) {related} {{ true }};"
        ));
        let id = correlation_control(&lowered, "Done");
        let mut absent = lowered.raw.clone();
        absent
            .as_object_mut()
            .unwrap()
            .remove("protocol_correlation_occurrences");
        let admitted = read_correlation(&absent);
        let bare = crate::BarePackage::new(&admitted);
        assert!(matches!(
            bare.package().protocol_correlation_provenance(),
            ProtocolCorrelationProvenance::Unavailable(_)
        ));
        let clauses = bare.package().protocol_correlation_clauses(&id);
        if related.is_empty() {
            assert_eq!(clauses, Ok(&[][..]));
        } else {
            let Err(ProtocolCorrelationReadError::Unavailable(unavailable)) = clauses else {
                panic!("nonempty related requires authored provenance: {clauses:?}");
            };
            assert_eq!(unavailable.as_str(), "unavailable_correlation_provenance");
        }
        assert_correlation_reencodes(&lowered, bare.package());
    }
}

/// FR-218-AC-15: a checked `related by` clause survives S4 as one ordered
/// relationship record with both checked ends linked into the package.
#[trace("FR-218-AC-15")]
#[test]
fn a_related_clause_carries_its_relationship_and_both_ends_into_the_package() {
    let (bounds, storage) = crate::emit::tests::execution();
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    use filament_checked::key::DeclarationKey;
    use filament_checked::model::domain_package::DomainPackageRef;
    use fsl_foundation::Span;
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::domain_package::{
        DomainPackage, DomainPackageRecord, Multiplicity, ObjectTypeRecord, RelationshipDirection,
        RelationshipEnd, RelationshipRecord,
    };
    use fsl_semantics::model::intake::SelectedModel;
    use fsl_semantics::model::normalize::{normalize, NormalizeOutcome};

    let key = |name: &str| DeclarationKey {
        package: "test/related".to_owned(),
        node: format!("ix://test/related/{name}"),
    };
    let one = Multiplicity {
        lower: 1,
        upper: Some(1),
        ordered: false,
        unique: true,
    };
    let model = DomainPackage::new(
        DomainPackageRef {
            identity: "test/related".to_owned(),
        },
        vec![
            DomainPackageRecord::ObjectType(ObjectTypeRecord {
                key: key("Node"),
                interface_features: None,
                abstract_type: false,
                supertypes: Vec::new(),
            }),
            DomainPackageRecord::Relationship(RelationshipRecord::test_support(
                key("owns"),
                None,
                RelationshipEnd {
                    type_identity: key("Node"),
                    role: None,
                    multiplicity: Some(one),
                },
                RelationshipEnd {
                    type_identity: key("Node"),
                    role: None,
                    multiplicity: Some(one),
                },
                RelationshipDirection::SourceToTarget,
                false,
            )),
        ],
    );
    let NormalizeOutcome::Completed(view) = normalize(
        &model,
        ModelNormalizationLimits::UNLIMITED,
        &bounds,
        &storage,
    ) else {
        panic!("the related-by model normalizes");
    };
    let source = "language \"ix:native\" edition \"1-draft\";\n\
        profile p = \"filament.protocol.finite-global/v1\";\n\
        model M = \"test/related\";\n\
        protocol Flow using p over (input: M::Node) on origin {\n\
        role Buyer on M::Node;\n\
        relationship Owns = M::owns;\n\
        run sequence Main { event Done by Buyer as (done: M::Node) \
        related by Owns (done, input) { true }; }\n\
        finish End as (outcome: Boolean) { true };\n\
        }";
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("agent-ix", "test:related-by-package"),
        "protocol.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the source");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let graph = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        vec![SelectedModel {
            alias: "M".to_owned(),
            span: Span { start: 0, end: 0 },
            view,
            operation_clauses: Vec::new(),
            type_invariants: Vec::new(),
        }],
        Vec::new(),
        &bounds,
        &storage,
    )
    .expect("I1 admits the model")
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_semantics::check::test_support::ZeroRewardEvaluator,
    )
    .unwrap_or_else(|refusals| panic!("{refusals:?}"));
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("the package emits");
    let wire = wire(&emission);
    let event = run_control(&wire, "Done");
    let related = argument(
        event,
        &["role", "compensation", "binder", "related", "constraint"],
        "related",
    );
    let [record] = related["members"].as_array().unwrap().as_slice() else {
        panic!("one related-by record: {related}");
    };
    let relationship = target(&wire, member(record, "relationship"));
    let held_relationships = clause_argument(clause(&wire), "relationships")["members"]
        .as_array()
        .unwrap()
        .iter()
        .map(|term| target(&wire, term))
        .filter(|held| held["node_id"] == relationship["node_id"])
        .count();
    assert_eq!(held_relationships, 1, "the exact relationship is carried");
    assert_eq!(member(record, "from")["term"], "reference");
    assert_eq!(member(record, "to")["term"], "reference");
    let raw = raw_wire(&emission);
    let [row] = raw["protocol_correlation_occurrences"]
        .as_array()
        .unwrap()
        .as_slice()
    else {
        panic!("the original Source clause publishes exactly one authored row");
    };
    assert_eq!(row["control"], run_control(&raw, "Done")["node_id"]);
    let occurrence = run_control(&raw, "Done")["occurrences"]
        .as_array()
        .unwrap()
        .iter()
        .find(|occurrence| occurrence["role"] == "declaration")
        .unwrap();
    assert_eq!(&row["occurrence"], occurrence);
    assert_eq!(row["alias"], "Owns");
    assert_eq!(row["canonical_index"], 0);
    assert_eq!(row["source_ordinal"], 0);
}

/// FR-383-AC-10, FR-383-AC-9 (FSpec FR-464 "Binders"): a control's binder
/// level is the size of its entry set; each control is declared at the path
/// of its holder followed by its own name; `check` and `fence` introduce no
/// binder.
#[trace("FR-383-AC-9", "FR-383-AC-10", "TC-1062")]
#[test]
fn a_control_binder_is_levelled_by_its_entry_set_and_declared_by_its_holder() {
    let lowered = emitted(&flow(RUN));
    let wire = &lowered.wire;
    let levels = [
        ("Placed", pair("placed", "1")),
        ("Got", pair("got", "2")),
        ("Done", pair("done", "3")),
        ("Cm", pair("cm", "4")),
    ];
    for (name, expected) in levels {
        assert_eq!(binder_of(wire, run_control(wire, name)), expected, "{name}");
        assert_eq!(
            run_control(wire, name)["declaration"]["qualified_name"],
            json!(["Flow", "run", "Main", name])
        );
    }
    for name in ["Gate", "Barrier"] {
        assert!(!names(run_control(wire, name)).contains(&"binder"));
    }
    // The run root hangs off the clause at its own declaration.
    let run = target(wire, clause_argument(clause(wire), "run"));
    assert_eq!(
        run["declaration"]["qualified_name"],
        json!(["Flow", "run", "Main"])
    );
}

fn controls(wire: &Value) -> Vec<(Value, Value)> {
    nodes(wire)
        .iter()
        .filter(|node| node["semantic_form"] == "control")
        .map(|node| (node["declaration"].clone(), node["node_id"].clone()))
        .collect()
}

/// FR-383-AC-14: reformatting the protocol, adding a comment and a second
/// reference to it leave every control key unchanged.
#[trace("FR-383-AC-14", "TC-1062")]
#[test]
fn control_keys_do_not_move_with_layout_comments_or_a_second_reference() {
    let base = emitted(&flow(RUN));
    let spread = RUN.replace(";\n", ";\n\n   // a comment\n");
    let reformatted = emitted(&flow(&spread));
    assert_eq!(controls(&reformatted.wire), controls(&base.wire));

    let referred = format!(
        "{}function refers using v(): Boolean pure {{ protocol Flow }}\n",
        flow(RUN)
    );
    let referred = emitted(&referred);
    assert_eq!(controls(&referred.wire), controls(&base.wire));
    assert_eq!(
        node_of_clause_key(&referred.wire),
        node_of_clause_key(&base.wire),
        "the protocol clause key"
    );
}

fn node_of_clause_key(wire: &Value) -> Value {
    clause(wire)["node_id"].clone()
}

/// FR-383-AC-20, TC-1063 row 8c: the control `Gate` removed from `Main`'s
/// children but kept as a node is refused by IR's reader at the control.
#[trace("FR-383-AC-20", "TC-1063")]
#[test]
fn a_control_dropped_from_its_holders_children_is_refused_at_the_control() {
    let lowered = emitted(&flow(RUN));
    let wire = &lowered.wire;
    let main = position(wire, control(wire, &["Flow", "run", "Main"]));
    let gate = run_control(wire, "Gate");
    let at = position(wire, gate);
    let mutated = modified(&lowered, |envelope| {
        children_of(envelope, main).retain(|child| child["target"] != gate["node_id"]);
        redepend(envelope, main);
    });
    refused_at(
        &mutated,
        CheckedPackageRefusalCode::InvalidSemanticGraph,
        None,
        &format!("/semantic_graph/nodes/{at}"),
    );
}

/// FR-383-AC-20, TC-1063 row 8d: a `receive` sequenced before the `send` it
/// names is a definition cycle.
#[trace("FR-383-AC-20", "TC-1063")]
#[test]
fn a_receive_sequenced_before_its_send_is_a_definition_cycle() {
    let lowered = emitted(&flow(RUN));
    let wire = &lowered.wire;
    let main = position(wire, control(wire, &["Flow", "run", "Main"]));
    let mutated = modified(&lowered, |envelope| children_of(envelope, main).swap(0, 1));
    let at = position(wire, run_control(wire, "Got"));
    let refusal = refused_at(
        &mutated,
        CheckedPackageRefusalCode::InvalidPackage,
        Some(CheckedPackageRefusalCause::DefinitionCycle),
        &format!("/semantic_graph/nodes/{at}"),
    );
    let Some(filament_contract_model::CheckedProtocolRefusalDetail::CausalCycle { controls }) =
        refusal.protocol_detail.as_deref()
    else {
        panic!("the causal cycle retains its controls: {refusal:?}");
    };
    assert_eq!(
        serde_json::to_value(controls).unwrap(),
        json!([
            run_control(wire, "Got")["node_id"],
            run_control(wire, "Placed")["node_id"]
        ])
    );
}

/// FR-383-AC-20, TC-1063 row 8e: a binding missing from a control, and two
/// of its arguments swapped, are each `malformed_wire` at the control node (the layout refusal's
/// locus is the node, FSpec STD-650).
#[trace("FR-383-AC-20", "TC-1063")]
#[test]
fn a_missing_or_swapped_control_binding_is_malformed_wire() {
    let mut attempt = admitted_config(
        "protocol Flow using p over (input: Config::ConfigVersion) on origin {\n\
         role R on Config::ConfigVersion;\n\
         run attempt Update by R on Config::ConfigVersion::attemptUpdate \
         contracts [] as (tried: Boolean) { true };\n\
         finish End as (outcome: Boolean) { true };\n}\n",
    );
    let at = position(&attempt, control(&attempt, &["Flow", "run", "Update"]));
    attempt["semantic_graph"]["nodes"][at]["body"]["arguments"]
        .as_array_mut()
        .unwrap()
        .remove(3);
    redepend(&mut attempt, at);
    assert_refused_at(
        read_protocol_over(&attempt, domain_document()),
        CheckedPackageRefusalCode::MalformedWire,
        None,
        &format!("/semantic_graph/nodes/{at}"),
    );

    let lowered = emitted(&flow(RUN));
    let wire = &lowered.wire;
    let placed = position(wire, run_control(wire, "Placed"));
    let expected = format!("/semantic_graph/nodes/{placed}");
    let swapped = modified(&lowered, |envelope| {
        envelope["semantic_graph"]["nodes"][placed]["body"]["arguments"]
            .as_array_mut()
            .unwrap()
            .swap(0, 1);
    });
    refused_at(
        &swapped,
        CheckedPackageRefusalCode::MalformedWire,
        None,
        &expected,
    );
}

/// FR-383-AC-20, TC-1063 row 8g: a `check` condition that reads model state
/// (the `over` input) is `ill_typed`/`operator-ineligible` at the read, the `over` binder. The
/// checked source cannot say it (S3 refuses it), so the condition of the
/// emitted `check` is repointed at a Boolean initializer that reads `input`.
#[trace("FR-383-AC-20", "TC-1063")]
#[test]
fn a_check_condition_that_reads_model_state_is_operator_ineligible() {
    let captured = format!(
        "protocol Flow using p over (input: M::Order) on origin {{\n\
         capture seen: Boolean = present(deref(input).trail);\n{MEMBERS}\n\
         run sequence Main {{ check Gate using v {{ seen }}; }}\n\
         finish End as (outcome: Boolean) {{ true }};\n}}\n"
    );
    let lowered = emitted(&captured);
    let wire = &lowered.wire;
    let capture = &clause_argument(clause(wire), "captures")["members"][0];
    let initializer = member(capture, "initializer").clone();
    assert_eq!(initializer["term"], "reference");
    let at = position(wire, run_control(wire, "Gate"));
    let mutated = modified(&lowered, |envelope| {
        envelope["semantic_graph"]["nodes"][at]["body"]["arguments"][0]["value"] = initializer;
        redepend(envelope, at);
    });
    let over = nodes(&mutated)
        .iter()
        .position(|node| node["semantic_form"] == "parameter" && level(node) == pair("input", "0"))
        .expect("the over binder");
    refused_at(
        &mutated,
        CheckedPackageRefusalCode::IllTyped,
        Some(CheckedPackageRefusalCause::OperatorIneligible),
        &format!("/semantic_graph/nodes/{over}"),
    );
}

fn domain_document() -> &'static [u8] {
    config_version_unit::DOMAIN_PACKAGE.as_bytes()
}

/// `declarations` over the ConfigVersion model (one operation,
/// `attemptUpdate`), emitted and read back by IR; returns the wire.
fn admitted_config(declarations: &str) -> Value {
    let packages = crate::emit::tests::model_input([domain_document()]).unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile p = \"filament.protocol.finite-global/v1\";\n\
         model Config = \"example/config-version\";\n{declarations}\n"
    );
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{unit}\n{refusals:?}"));
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("the package emits");
    assert_eq!(emission.omitted(), []);
    let wire = wire(&emission);
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    evidence
        .insert_domain_package_document(
            package_identity(domain_document()),
            domain_document().to_vec(),
        )
        .expect("a fresh evidence key");
    crate::read::read_checked_package_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    )
    .unwrap_or_else(|failure| panic!("the I2 read admits the package: {failure:?}"));
    wire
}

/// FR-383-AC-7, FR-466 (FSpec): an `attempt` names the existing no-point
/// operation anchor and the existing state clauses it contracts, and an
/// `effect` the attempt it is the effect of; IR's reader admits the package.
#[trace("FR-383-AC-7", "TC-1061")]
#[test]
fn an_attempt_names_its_operation_anchor_and_contracts_and_an_effect_its_attempt() {
    let wire = admitted_config(
        "post VersionUnchanged using v on Config::ConfigVersion::attemptUpdate { 1 < 2 }\n\
         protocol Flow using p over (input: Config::ConfigVersion) on origin {\n\
         role R on Config::ConfigVersion;\n\
         run sequence Main {\n\
         attempt Update by R on Config::ConfigVersion::attemptUpdate \
         contracts [VersionUnchanged] as (tried: Boolean) { true };\n\
         effect Applied of Update as (applied: Boolean) { true };\n\
         }\n\
         finish End as (outcome: Boolean) { true };\n}\n",
    );
    let update = run_control(&wire, "Update");
    assert_eq!(operator(update), "attempt");
    assert_eq!(
        names(update),
        [
            "role",
            "operation",
            "ordering",
            "contracts",
            "binder",
            "related",
            "constraint"
        ]
    );
    let operation = target(&wire, &update["body"]["arguments"][1]["value"]);
    assert_eq!(operation["semantic_form"], "operation_anchor");
    let contracts = update["body"]["arguments"][3]["value"]["members"]
        .as_array()
        .unwrap();
    let [contract] = contracts.as_slice() else {
        panic!("one contract: {contracts:?}");
    };
    assert_eq!(target(&wire, contract)["semantic_form"], "state_clause");
    assert_eq!(binder_of(&wire, update), pair("tried", "1"));

    let applied = run_control(&wire, "Applied");
    assert_eq!(operator(applied), "effect");
    assert_eq!(names(applied), ["of", "binder", "related", "constraint"]);
    assert_eq!(
        target(&wire, &applied["body"]["arguments"][0]["value"])["node_id"],
        update["node_id"]
    );
    assert_eq!(binder_of(&wire, applied), pair("applied", "2"));
}

/// FR-383-AC-7, FR-466 (FSpec): an `await` anchored at an event node emits
/// its clock text, closed interval, awaited event, `then` and `timeout`, and
/// the lock selects the unit's temporal profile, which an `await` needs for
/// its clock role; IR's reader admits the package.
#[trace("FR-383-AC-7", "TC-1061")]
#[test]
fn an_await_emits_its_anchor_clock_window_event_then_and_timeout() {
    let profiles = format!("{PROFILES}profile t = \"filament.temporal.timed/v1\";\n");
    let run = "sequence Main {\n\
        event Done by Buyer as (done: Boolean) { true };\n\
        await Wait after Done using e clock \"ticks\" within [0,1] \
        match event Seen by Seller as (seen: Boolean) { true }; \
        then sequence Then { } timeout sequence Late { }\n}";
    let lowered = lower_with(document(), &profiles, &flow(run));
    assert!(
        lowered.ir.is_ok(),
        "{:?}\n{}",
        lowered.ir.err(),
        lowered.text
    );
    assert!(lowered.verified, "{}", lowered.text);
    let wire = &lowered.wire;
    let wait = run_control(wire, "Wait");
    assert_eq!(operator(wait), "await");
    assert_eq!(
        names(wait),
        ["after", "clock", "within", "event", "then", "timeout"]
    );
    let after = &wait["body"]["arguments"][0]["value"];
    assert_eq!(member(after, "kind")["value"], "event");
    assert_eq!(
        target(wire, member(after, "target"))["node_id"],
        run_control(wire, "Done")["node_id"]
    );
    assert_eq!(wait["body"]["arguments"][1]["value"]["value"], "ticks");
    let within = &wait["body"]["arguments"][2]["value"];
    assert_eq!(member(within, "lower")["value"], "0");
    assert_eq!(member(within, "upper")["value"], "1");
    let seen = target(wire, &wait["body"]["arguments"][3]["value"]);
    assert_eq!(operator(seen), "event");
    for (index, name) in [(4, "sequence"), (5, "sequence")] {
        let branch = target(wire, &wait["body"]["arguments"][index]["value"]);
        assert_eq!(operator(branch), name);
    }
    let selected = wire["lock"]["profile_selections"].as_array().unwrap();
    assert!(
        selected.contains(&json!({
            "role": "temporal_profile",
            "definition": {
                "authority": "agent-ix",
                "identity": "filament.temporal.timed/v1"
            }
        })),
        "{selected:?}"
    );
}

/// The `Main` sequence of an `event` and an `await` after it, whose `then`
/// and `timeout` each hold an `event` with a binder, `using` the profile
/// alias `using`.
fn awaiting(using: &str) -> String {
    format!(
        "sequence Main {{\n\
         event Done by Buyer as (done: Boolean) {{ true }};\n\
         await Wait after Done using {using} clock \"ticks\" within [0,1] \
         match event Seen by Seller as (seen: Boolean) {{ true }}; \
         then sequence Then {{ event After by Buyer as (later: Boolean) {{ true }}; }} \
         timeout sequence Late {{ event Gave by Buyer as (gave: Boolean) {{ true }}; }}\n}}"
    )
}

fn lock_selections(wire: &Value) -> Vec<Value> {
    wire["lock"]["profile_selections"]
        .as_array()
        .expect("selections")
        .clone()
}

fn temporal_rows(wire: &Value) -> Vec<Value> {
    lock_selections(wire)
        .into_iter()
        .filter(|row| row["role"] == "temporal_profile")
        .collect()
}

/// FR-508: an emitted protocol's `await` retains its independently selected
/// protocol and temporal profile identities.
#[trace("FR-383-AC-7", "TC-1061")]
#[test]
fn an_await_selects_protocol_and_temporal_profiles() {
    let profiles = format!("{PROFILES}profile t = \"filament.temporal.timed/v1\";\n");
    let with = lower_with(document(), &profiles, &flow(&awaiting("t")));
    assert!(with.ir.is_ok(), "{:?}\n{}", with.ir.err(), with.text);
    assert!(!controls(&with.wire).is_empty());
    assert_eq!(
        lock_selections(&with.wire)
            .iter()
            .filter_map(|row| row["role"].as_str())
            .collect::<Vec<_>>(),
        ["protocol_profile", "temporal_profile"]
    );
}

/// FR-464 "Profiles and laws", FR-322: an emitted `await` selects exactly
/// the one temporal profile its `using` alias names, though the header
/// selects two.
#[trace("FR-383-AC-7", "TC-1061")]
#[test]
fn an_emitted_await_selects_exactly_one_temporal_profile() {
    let profiles = format!(
        "{PROFILES}profile t = \"filament.temporal.timed/v1\";\n\
         profile u = \"filament.temporal.timestamped-event.finite-window/v1\";\n"
    );
    for (alias, identity) in [
        ("e", "filament.temporal.timed/v1"),
        ("u", "filament.temporal.timestamped-event.finite-window/v1"),
    ] {
        let lowered = lower_with(document(), &profiles, &flow(&awaiting(alias)));
        assert!(lowered.verified, "{}", lowered.text);
        let awaited = nodes(&lowered.wire)
            .iter()
            .find(|node| node["body"]["operation"]["member"]["operator"] == "await")
            .expect("the await control");
        assert_eq!(
            awaited["body"]["temporal_profile"],
            json!({"authority": "agent-ix", "identity": identity}),
            "{alias}: {awaited}"
        );
        assert_eq!(
            temporal_rows(&lowered.wire),
            [json!({
                "role": "temporal_profile",
                "definition": {"authority": "agent-ix", "identity": identity}
            })],
            "{alias}"
        );
    }
}

/// FR-466 "Binder scope" (FSpec): the binder levels along an `await` are the
/// sizes of each entry set: the input is 0, `done` 1, the matched event's
/// binder 2, a binder in `then` 3 and one in `timeout` 2.
#[trace("FR-383-AC-9", "TC-1062")]
#[test]
fn await_then_and_timeout_binders_are_levelled_by_their_entry_sets() {
    let profiles = format!("{PROFILES}profile t = \"filament.temporal.timed/v1\";\n");
    let lowered = lower_with(document(), &profiles, &flow(&awaiting("t")));
    assert!(lowered.verified, "{}", lowered.text);
    let wire = &lowered.wire;
    let named = |name: &str| -> &Value {
        let found: Vec<&Value> = nodes(wire)
            .iter()
            .filter(|node| {
                node["semantic_form"] == "control"
                    && node["declaration"]["qualified_name"]
                        .as_array()
                        .and_then(|path| path.last())
                        == Some(&json!(name))
            })
            .collect();
        let [node] = found[..] else {
            panic!("one control {name}: {found:?}");
        };
        node
    };
    for (name, expected) in [
        ("Done", pair("done", "1")),
        ("Seen", pair("seen", "2")),
        ("After", pair("later", "3")),
        ("Gave", pair("gave", "2")),
    ] {
        assert_eq!(binder_of(wire, named(name)), expected, "{name}");
    }
}

/// FR-466 (FSpec): a `fence` emits each of its orderings, not only
/// `seq_cst`.
#[trace("FR-383-AC-7", "TC-1061")]
#[test]
fn a_fence_emits_each_of_its_orderings() {
    for ordering in ["acquire", "release", "acq_rel", "seq_cst"] {
        let lowered = emitted(&flow(&RUN.replace("seq_cst", ordering)));
        let barrier = run_control(&lowered.wire, "Barrier");
        assert_eq!(operator(barrier), "fence");
        assert_eq!(
            argument(barrier, &["ordering"], "ordering")["value"],
            ordering
        );
    }
}

/// FR-466 (FSpec): an `attempt`'s `ordering` group is written only for an
/// attempt the checker admits an ordering on. MA-1 shares no place outside a
/// `parallel`, so an attempt in a `sequence` is `Local` and an ordering on it
/// is refused at S3; the `Some` branch of the group is reachable once
/// `parallel` is written (QSL-1126 c2), and is exercised there.
#[trace("FR-383-AC-7", "TC-1061")]
#[test]
fn an_attempt_ordering_outside_a_parallel_is_refused_so_the_group_is_empty() {
    let packages = crate::emit::tests::model_input([domain_document()]).unwrap();
    let unit = String::from(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile p = \"filament.protocol.finite-global/v1\";\n\
         model Config = \"example/config-version\";\n\
         protocol Flow using p over (input: Config::ConfigVersion) on origin {\n\
         role R on Config::ConfigVersion;\n\
         run attempt Update by R on Config::ConfigVersion::attemptUpdate \
         ordering seq_cst contracts [] as (tried: Boolean) { true };\n\
         finish End as (outcome: Boolean) { true };\n}\n",
    );
    let refusals = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .expect_err("an ordering on a local attempt is refused");
    let text = format!("{refusals:?}");
    assert!(
        text.contains("AccessOrdering") && text.contains("Local"),
        "{text}"
    );
    let unordered = admitted_config(
        "protocol Flow using p over (input: Config::ConfigVersion) on origin {\n\
         role R on Config::ConfigVersion;\n\
         run attempt Update by R on Config::ConfigVersion::attemptUpdate \
         contracts [] as (tried: Boolean) { true };\n\
         finish End as (outcome: Boolean) { true };\n}\n",
    );
    assert_eq!(
        control(&unordered, &["Flow", "run", "Update"])["body"]["arguments"][2]["value"],
        json!({"term": "aggregate", "members": []})
    );
}

/// FR-383-AC-12 (FSpec): an `attempt`'s `contracts` are its state clauses'
/// keys in digest order, whatever order the source lists them in.
#[trace("FR-383-AC-12", "TC-1061")]
#[test]
fn two_contracts_are_listed_in_digest_order_whatever_the_source_order() {
    let (bounds, storage) = crate::emit::tests::execution();
    let contracts = |listed: &str| -> Vec<NodeKey> {
        let wire = admitted_config(&format!(
            "post Alpha using v on Config::ConfigVersion::attemptUpdate {{ 1 < 2 }}\n\
             post Beta using v on Config::ConfigVersion::attemptUpdate {{ 2 < 3 }}\n\
             protocol Flow using p over (input: Config::ConfigVersion) on origin {{\n\
             role R on Config::ConfigVersion;\n\
             run attempt Update by R on Config::ConfigVersion::attemptUpdate \
             contracts [{listed}] as (tried: Boolean) {{ true }};\n\
             finish End as (outcome: Boolean) {{ true }};\n}}\n"
        ));
        let graph = crate::wire_id::WireGraph::of_package_value(&wire, &bounds, &storage).unwrap();
        control(&wire, &["Flow", "run", "Update"])["body"]["arguments"][3]["value"]["members"]
            .as_array()
            .unwrap()
            .iter()
            .map(|member| {
                graph
                    .key_of_value(&member["target"], &bounds, &storage)
                    .unwrap()
            })
            .collect::<Vec<NodeKey>>()
    };
    let forward = contracts("Alpha, Beta");
    assert_eq!(forward.len(), 2);
    assert!(forward[0] < forward[1], "{forward:?}");
    assert_eq!(forward, contracts("Beta, Alpha"));
}

/// A `send` and the `receive` of it, whose `got` record binder the
/// `Seller`, the channel's `to` role, observes field by field.
const RECEIVED: &str = "send Placed via Ch as (placed: Ack) { true };\n\
    receive Got via Ch of Placed as (got: Ack) { true };\n";

/// [`flow`] whose channel carries the record `Ack`, the decision facts'
/// record.
fn deciding(run: &str) -> String {
    format!(
        "record Ack {{ ok: Boolean; }}\n{}",
        flow_with(&MEMBERS.replace("carries Boolean", "carries Ack"), run)
    )
}

const CHOICE: [&str; 3] = ["owner", "visible", "cases"];
const REPEAT: [&str; 7] = [
    "owner",
    "visible",
    "maximum",
    "proof",
    "guard",
    "body",
    "exhausted",
];

fn references(wire: &Value, set: &Value) -> Vec<Value> {
    set["members"]
        .as_array()
        .expect("a set")
        .iter()
        .map(|entry| target(wire, entry)["node_id"].clone())
        .collect()
}

/// FR-466 "Control layouts" (FR-464-AC-1, AC-2, AC-4): a `choice` writes its
/// owning role, its `visible` entries as nodes and its `cases` sorted by
/// label as UTF-8 bytes, each with its guard and its body's control; a case
/// body is declared at the `choice`'s declaration and its own name (the case
/// label is no segment); a guard that reads a listed fact names that
/// entry's node; and IR's reader admits the package.
#[trace(
    "FSpec-FR-464-AC-1",
    "FSpec-FR-464-AC-2",
    "FSpec-FR-464-AC-4",
    "TC-1021"
)]
#[test]
fn a_choice_emits_its_owner_facts_and_sorted_cases_and_reads_back() {
    let lowered = emitted(&deciding(&format!(
        "sequence Main {{\n{RECEIVED}\
         choice Pick by Seller visible (got.ok) {{ \
         case yes when {{ got.ok }} sequence Yes {{ check Fine using v {{ true }}; }} \
         case no when {{ not got.ok }} sequence No {{ }} }}\n}}"
    )));
    let wire = &lowered.wire;
    let pick = run_control(wire, "Pick");
    assert_eq!(operator(pick), "choice");
    assert_eq!(names(pick), CHOICE);
    let seller = control(wire, &["Flow", "role", "Seller"]);
    assert_eq!(
        target(wire, argument(pick, &CHOICE, "owner"))["node_id"],
        seller["node_id"]
    );
    let got = binder_of(wire, run_control(wire, "Got"));
    let visible = argument(pick, &CHOICE, "visible");
    let [fact] = &references(wire, visible)[..] else {
        panic!("one visible entry: {visible}");
    };
    // The fact projects `ok` of the receive's binder.
    let projection = target(wire, &visible["members"][0]);
    assert_eq!(
        projection["body"]["operation"]["identity"],
        "filament.op.record.project"
    );
    assert_eq!(
        level(target(wire, &projection["body"]["arguments"][0])),
        got
    );

    let cases = argument(pick, &CHOICE, "cases")["members"]
        .as_array()
        .expect("case records");
    let labels: Vec<&str> = cases
        .iter()
        .map(|case| member(case, "label")["value"].as_str().expect("a label"))
        .collect();
    assert_eq!(labels, ["no", "yes"]);
    let no = control(wire, &["Flow", "run", "Main", "Pick", "No"]);
    let yes = control(wire, &["Flow", "run", "Main", "Pick", "Yes"]);
    control(wire, &["Flow", "run", "Main", "Pick", "Yes", "Fine"]);
    assert_eq!(member(&cases[0], "body")["target"], no["node_id"]);
    assert_eq!(member(&cases[1], "body")["target"], yes["node_id"]);
    // `got` is the listed fact itself; `not got` reads it.
    assert_eq!(member(&cases[1], "guard")["target"], *fact);
    let negated = target(wire, member(&cases[0], "guard"));
    assert_eq!(negated["dependencies"], json!([fact]));
}

/// FR-218-AC-34 and FR-383-AC-6 (TC-1056): accepted visible entries, including
/// a composite that reads a capture, are emitted as expression-node refs for
/// both choice and repeat and admitted by IR's reader.
#[trace("TC-1056", "FR-218-AC-34", "FR-383-AC-6", "FR-383-AC-11")]
#[test]
fn choice_and_repeat_visible_entries_reference_expression_nodes() {
    let source = deciding(&format!(
        "sequence Main {{\n{RECEIVED}\
         choice Pick by Seller visible (got.ok, true and limit) {{ \
         case yes when {{ got.ok }} sequence Yes {{ }} \
         case no when {{ not got.ok }} sequence No {{ }} }}\
         repeat Again by Seller visible (got.ok, true and limit) max 1 \
         while {{ got.ok }} sequence Body {{ \
         event Tick by Seller as (tick: Ack) {{ true }}; }} \
         exhausted sequence Exhausted {{ }}\n}}"
    ));
    let source = source.replace("role Buyer", "capture limit: Boolean = true;\nrole Buyer");
    let lowered = emitted(&source);
    for (name, members) in [("Pick", &CHOICE[..]), ("Again", &REPEAT[..])] {
        let visible = argument(run_control(&lowered.wire, name), members, "visible");
        let entries = visible["members"].as_array().expect("visible set members");
        assert_eq!(entries.len(), 2, "{name} visible entry count");
        for entry in entries {
            let expression = target(&lowered.wire, entry);
            assert_eq!(
                expression["node_tag"], "expression",
                "{name} visible entries reference expression nodes"
            );
        }
    }
}

/// FR-466 "Control layouts" (FR-464-AC-1, AC-2, AC-4): a `repeat` writes its
/// owning role, its `visible` entries, the written `maximum`, its `proof`
/// Group, its guard, its body and the `exhausted` control present exactly
/// with a maximum; unwritten optionals are the empty Group and an absent
/// proof the empty Group; both packages read back.
#[trace(
    "FSpec-FR-464-AC-1",
    "FSpec-FR-464-AC-2",
    "FSpec-FR-464-AC-4",
    "TC-1021"
)]
#[test]
fn a_repeat_emits_its_bound_proof_guard_body_and_exhausted_and_reads_back() {
    let bounded = emitted(&deciding(&format!(
        "sequence Main {{\n{RECEIVED}\
         repeat Loop by Seller visible (got.ok) max 2 invariant {{ true }} variant {{ 1 }} \
         while {{ got.ok }} sequence Body {{ event Tick by Seller as (tick: Boolean) {{ true }}; }} \
         exhausted sequence Spent {{ }}\n}}"
    )));
    let wire = &bounded.wire;
    let repeat = run_control(wire, "Loop");
    assert_eq!(operator(repeat), "repeat");
    assert_eq!(names(repeat), REPEAT);
    let seller = control(wire, &["Flow", "role", "Seller"]);
    assert_eq!(
        target(wire, argument(repeat, &REPEAT, "owner"))["node_id"],
        seller["node_id"]
    );
    let facts = references(wire, argument(repeat, &REPEAT, "visible"));
    assert_eq!(facts.len(), 1);
    assert_eq!(argument(repeat, &REPEAT, "guard")["target"], facts[0]);
    assert_eq!(
        argument(repeat, &REPEAT, "maximum")["members"][0]["value"],
        "2"
    );
    let proof = argument(repeat, &REPEAT, "proof");
    assert_eq!(
        proof["members"]
            .as_array()
            .expect("proof bindings")
            .iter()
            .map(|binding| binding["name"].as_str().expect("a name"))
            .collect::<Vec<_>>(),
        ["invariant", "variant"]
    );
    let body = control(wire, &["Flow", "run", "Main", "Loop", "Body"]);
    let spent = control(wire, &["Flow", "run", "Main", "Loop", "Spent"]);
    control(wire, &["Flow", "run", "Main", "Loop", "Body", "Tick"]);
    assert_eq!(argument(repeat, &REPEAT, "body")["target"], body["node_id"]);
    assert_eq!(
        argument(repeat, &REPEAT, "exhausted")["members"],
        json!([{"term": "reference", "target": spent["node_id"]}])
    );

    let open = emitted(&flow(
        "sequence Main { repeat Loop by Buyer visible () while { true } \
         sequence Body { event Tick by Buyer as (tick: Boolean) { true }; } }",
    ));
    let repeat = run_control(&open.wire, "Loop");
    for empty in ["visible", "maximum", "proof", "exhausted"] {
        assert_eq!(
            argument(repeat, &REPEAT, empty)["members"],
            json!([]),
            "{empty}"
        );
    }
}

/// A `repeat` as a case's body and a `choice` as a `repeat`'s body read
/// back, each declared at its holder's declaration and its own name (the
/// case label is no segment).
#[trace("FSpec-FR-464-AC-4", "TC-1021")]
#[test]
fn choices_and_repeats_nest_in_each_other_and_read_back() {
    let lowered = emitted(&flow(
        "sequence Main { choice Pick by Buyer visible () { \
         case a when { true } repeat Inner by Buyer visible () max 1 while { true } \
         sequence Step { event Tick by Buyer as (tick: Boolean) { true }; } \
         exhausted sequence Spent { } \
         case b when { false } sequence Other { } } \
         repeat Loop by Buyer visible () while { true } \
         choice Each by Buyer visible () { \
         case x when { true } sequence X { event Ex by Buyer as (ex: Boolean) { true }; } \
         case y when { false } sequence Y { event Why by Buyer as (why: Boolean) { true }; } } }",
    ));
    let wire = &lowered.wire;
    let pick = run_control(wire, "Pick");
    let inner = control(wire, &["Flow", "run", "Main", "Pick", "Inner"]);
    control(
        wire,
        &["Flow", "run", "Main", "Pick", "Inner", "Step", "Tick"],
    );
    let cases = argument(pick, &CHOICE, "cases")["members"]
        .as_array()
        .expect("case records");
    assert_eq!(member(&cases[0], "body")["target"], inner["node_id"]);
    let each = control(wire, &["Flow", "run", "Main", "Loop", "Each"]);
    control(wire, &["Flow", "run", "Main", "Loop", "Each", "X", "Ex"]);
    assert_eq!(
        argument(run_control(wire, "Loop"), &REPEAT, "body")["target"],
        each["node_id"]
    );
}

/// A guard that refers to a protocol directly is written (FR-880-AC-3): the
/// package checks, with the reference as a `protocol_reference` carrier.
#[trace("FR-880-AC-3", "TC-2501")]
#[test]
fn a_guard_that_refers_to_a_protocol_checks() {
    use super::protocol_graph::checked;
    let text = format!(
        "{}protocol Other using p over (input: M::Order) on origin {{\n\
             role Buyer on M::Order;\nrun sequence Main {{ }}\n\
             finish End as (outcome: Boolean) {{ true }};\n}}\n",
        flow(
            "sequence Main { repeat Loop by Buyer visible () while { protocol Other } \
                 sequence Body { event Tick by Buyer as (tick: Boolean) { true }; } }",
        )
    );
    checked(&text, false).unwrap_or_else(|refusals| panic!("{text}: {refusals:?}"));
}

/// A decision that calls a function is written once the function's node is
/// (QSL-1131): the guard names the call's node, and IR's reader admits the
/// package.
#[trace("FSpec-FR-464-AC-1", "TC-1021")]
#[test]
fn a_decision_that_calls_a_function_reads_back() {
    emitted(&format!(
        "function ok using v(): Boolean pure {{ true }}\n{}",
        flow(
            "sequence Main { repeat Loop by Buyer visible () max 1 while { ok() } \
             sequence Body { event Tick by Buyer as (tick: Boolean) { true }; } \
             exhausted sequence Out { } }",
        )
    ));
}

#[path = "../../../../fsl-semantics/tests/support/tc1070.rs"]
pub(super) mod tc1070;

/// Finds an existing emitted subexpression below the given expression reference.
fn expression_with_operation<'a>(
    wire: &'a Value,
    term: &'a Value,
    operation: &str,
) -> Option<&'a Value> {
    if term["term"] != "reference" {
        return None;
    }
    let body = &target(wire, term)["body"];
    if body["operation"]["identity"] == operation {
        return Some(term);
    }
    body["arguments"]
        .as_array()?
        .iter()
        .find_map(|argument| expression_with_operation(wire, argument, operation))
}

/// TC-1074 rows 4-6: actual E bytes admit before either initializer edit;
/// the reader then reports the offending binder read, retaining structural keys.
#[test]
#[trace("TC-1074", "FR-390-AC-12")]
fn activation_capture_self_and_foreign_reads_are_refused_by_the_reader() {
    let document = crate::emit::tests::wire_bytes(&tc1070::document()).unwrap();
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let graph = assemble_with_models(tc1070::SOURCE.as_bytes(), &packages)
        .expect("E assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .expect("E checks");
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("E emits");
    assert!(emission.omitted().is_empty());
    let wire = wire(&emission);
    let positive = read_protocol_over(&wire, &document);
    assert!(
        matches!(positive, Read::Verified { .. }),
        "unchanged E admits: {positive:?}"
    );
    let refund = control(&wire, &["Refunds", "compensate", "Refund"]);
    let partial = control(&wire, &["Refunds", "compensate", "Partial"]);
    let refund_at = position(&wire, refund);
    let self_read = expression_with_operation(
        &wire,
        member(named_argument(refund, "retry"), "relation"),
        "filament.op.boolean.not",
    )
    .expect("Refund's retry contains not activated");
    let foreign_read = expression_with_operation(
        &wire,
        member(named_argument(partial, "trigger"), "guard"),
        "filament.op.integer.ge",
    )
    .expect("Partial's guard contains partialTarget >= 0");
    for (replacement, name, read) in [
        (self_read, "activated", "forward"),
        (foreign_read, "partialTarget", "foreign"),
    ] {
        let mut mutated = wire.clone();
        let arguments = mutated["semantic_graph"]["nodes"][refund_at]["body"]["arguments"]
            .as_array_mut()
            .unwrap();
        let captures = &mut arguments
            .iter_mut()
            .find(|argument| argument["name"] == "activation_captures")
            .unwrap()["value"]["members"];
        let initializer = captures[0]["members"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|binding| binding["name"] == "initializer")
            .unwrap();
        initializer["value"] = replacement.clone();
        redepend(&mut mutated, refund_at);
        assert_eq!(mutated["name"], wire["name"]);
        assert_eq!(
            nodes(&mutated)
                .iter()
                .map(|node| &node["node_id"])
                .collect::<Vec<_>>(),
            nodes(&wire)
                .iter()
                .map(|node| &node["node_id"])
                .collect::<Vec<_>>()
        );
        let refusal = assert_refused_at(
            read_protocol_over(&mutated, &document),
            CheckedPackageRefusalCode::MissingDeclaration,
            Some(CheckedPackageRefusalCause::MissingName),
            &format!("/semantic_graph/nodes/{refund_at}"),
        );
        assert!(
            matches!(refusal.protocol_detail.as_deref(), Some(filament_contract_model::CheckedProtocolRefusalDetail::BinderScope { name: actual, stage, owner, read: actual_read }) if actual.as_ref() == name && stage.as_ref() == "activation-capture" && actual_read.as_ref() == read && serde_json::to_value(owner).unwrap() == refund["node_id"]),
            "{refusal:?}"
        );
    }
}

/// The `expression` occurrences the checked package records for the one node
/// that has an `expression` occurrence at `at`, in ordinal order.
pub(super) fn expression_occurrences_of_node_at(
    graph: &fsl_semantics::check::SourceCheckedGraph,
    at: &Location,
) -> Vec<(u64, Location)> {
    let (bounds, storage) = crate::emit::tests::execution();
    let expression = |origin: &filament_exact::Origin| origin.role().as_str() == "expression";
    let mut nodes = graph
        .occurrences(&bounds, &storage)
        .expect("the generous fixture allowance admits")
        .filter(|(_, origin, location)| expression(origin) && *location == at)
        .map(|(key, _, _)| key);
    let node = nodes.next().expect("one node has an occurrence there");
    assert_eq!(
        nodes.next(),
        None,
        "exactly one node has an occurrence there"
    );
    graph
        .occurrences(&bounds, &storage)
        .expect("the generous fixture allowance admits")
        .filter(|(key, origin, _)| *key == node && expression(origin))
        .map(|(_, origin, location)| (origin.ordinal(), location.clone()))
        .collect()
}

/// TC-1063 row L8h: an application written at two positions has one
/// `expression` occurrence per position, numbered in document order -- in
/// one slot (`earlier.tally` twice in `Refund`'s retry relation) and across
/// two slots (`wanted >= 0` in the trigger guard, then the retry relation).
/// These are the occurrences FR-383 keys each visit's row to.
#[trace("TC-1063", "FR-383-AC-61")]
#[test]
fn each_position_of_an_application_has_its_own_occurrence_in_document_order() {
    let document = crate::emit::tests::wire_bytes(&tc1070::document()).unwrap();
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let graph = assemble_with_models(tc1070::SOURCE.as_bytes(), &packages)
        .expect("E assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .expect("E checks");
    let site = |name: &str, path: &[usize]| {
        Location::at(
            Origin::TypeDeclaration {
                name: format!("protocol Refunds compensate Refund {name}"),
            },
            path,
        )
    };
    // `((earlier.tally < 3 and later.tally = earlier.tally + 1) and
    // wanted >= 0) and not activated`: `earlier.tally` is the left operand
    // of `<` and of `+`.
    let in_less = site("retry 0", &[0, 0, 0, 0]);
    let in_plus = site("retry 0", &[0, 0, 1, 1, 0]);
    assert_eq!(
        expression_occurrences_of_node_at(&graph, &in_less),
        [(0, in_less.clone()), (1, in_plus.clone())]
    );
    assert_eq!(
        expression_occurrences_of_node_at(&graph, &in_plus),
        [(0, in_less), (1, in_plus)]
    );
    // `not trigger.ready and wanted >= 0`, then the retry relation's
    // `wanted >= 0` at `[0, 1]`.
    let in_guard = site("trigger-guard 0", &[1]);
    let in_retry = site("retry 0", &[0, 1]);
    assert_eq!(
        expression_occurrences_of_node_at(&graph, &in_retry),
        [(0, in_guard), (1, in_retry)]
    );
}

/// The `Tried` and `Picked` attempt controls of TC-1070 fixture E-C, which
/// both constrain `order >= 0` over the protocol capture `order`. The result
/// binders use `M::Flag` from fixture E's model; neither constraint reads
/// them, so the shared application is unchanged.
pub(super) const E_C_TRIED_PICKED: &str = r#"
language "ix:native" edition "1-draft";
profile P = "filament.protocol.finite-global/v1";
model M = "test/orders";
protocol Composed using P over (view: M::Node) on origin {
  capture order: M::Total = view.total;
  role Service on M::Node;
  run sequence Main {
    attempt Tried by Service on M::Node::step contracts []
        as (t: M::Flag) { order >= 0 };
    attempt Picked by Service on M::Node::step contracts []
        as (p: M::Flag) { order >= 0 };
  }
  finish Closed as (closed: M::Flag) { true };
}
"#;

/// TC-1063 row L8h over fixture E-C: `order >= 0`, held by the `Tried` and
/// `Picked` constraints, is one node with occurrence 0 at `Tried` and
/// occurrence 1 at `Picked` -- declaration order, although `Picked` sorts
/// first by origin name. These are the keys of FR-383-AC-56.
#[trace("TC-1063", "FR-383-AC-61")]
#[test]
fn e_c_shared_constraint_has_occurrence_zero_at_tried_and_one_at_picked() {
    let document = crate::emit::tests::wire_bytes(&tc1070::document()).unwrap();
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let graph = assemble_with_models(E_C_TRIED_PICKED.as_bytes(), &packages)
        .expect("E-C fragment assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .expect("E-C fragment checks");
    let body = |attempt: &str| {
        Location::at(
            Origin::TypeDeclaration {
                name: format!("protocol Composed run Main {attempt} body"),
            },
            &[],
        )
    };
    let (tried, picked) = (body("Tried"), body("Picked"));
    assert_eq!(
        expression_occurrences_of_node_at(&graph, &picked),
        [(0, tried), (1, picked)]
    );
}

/// FR-880-AC-8: a post-test `repeat` (FSpec FR-729) with a body-binder guard
/// is written and read back.
#[test]
#[trace("TC-2502", "FR-880-AC-8", "FSpec-FR-729-AC-1")]
fn a_post_test_repeat_is_written() {
    let post_test = emitted(&deciding(
        "sequence Main { repeat Loop by Seller visible (got.ok) invariant { got.ok } \
         variant { if got.ok then 1 else 0 } while { not got.ok } \
         sequence Body { send Placed via Ch as (placed: Ack) { true }; \
         receive Got via Ch of Placed as (got: Ack) { true }; } }",
    ));
    let repeat = run_control(&post_test.wire, "Loop");
    let members = [
        "owner",
        "visible",
        "maximum",
        "proof",
        "guard",
        "body",
        "exhausted",
        "test",
    ];
    assert_eq!(names(repeat), members);
    assert_eq!(
        argument(repeat, &members, "test")["value"],
        "post",
        "the repeat carries test post: {repeat}"
    );
}

/// FR-880-AC-8 and FR-464's nested-repeat progress rule: a repeat body that
/// is itself a repeat still makes progress when the inner body has an action.
#[test]
#[trace("TC-2502", "FR-880-AC-8", "FSpec-FR-464-AC-23", "FSpec-TC-946")]
fn a_nested_repeat_with_a_stepping_body_is_written() {
    emitted(&flow(
        "sequence Main { repeat Loop by Buyer visible () while { true } \
         repeat Inner by Buyer visible () while { true } \
         sequence Step { event Tick by Buyer as (tick: Boolean) { true }; } }",
    ));
}

/// FR-880-AC-3, FSpec FR-728-AC-1: a `protocol` reference in a `repeat`
/// guard is written as one carrier and the package is admitted.
#[test]
#[trace("TC-2501", "FR-880-AC-3", "FSpec-FR-728-AC-1")]
fn a_protocol_reference_in_a_body_is_written() {
    emitted(&format!(
        "protocol Other using p over (input: M::Order) on origin {{\n\
         role Buyer on M::Order;\nrun sequence Main {{ }}\n\
         finish End as (outcome: Boolean) {{ true }};\n}}\n{}",
        flow(
            "sequence Main { repeat Loop by Buyer visible () while { protocol Other } \
             sequence Body { event Tick by Buyer as (tick: Boolean) { true }; } }",
        )
    ));
}

/// FR-880-AC-5: a protocol that refers to itself is one cyclic component,
/// written as one recursion group.
#[test]
#[trace("TC-2501", "FR-880-AC-5")]
fn a_self_referring_protocol_is_written_as_one_recursion_group() {
    let lowered = emitted(&flow(
        "sequence Main { repeat Loop by Buyer visible () while { protocol Flow } \
         sequence Body { event Tick by Buyer as (tick: Boolean) { true }; } }",
    ));
    let grouped = nodes(&lowered.wire)
        .iter()
        .filter(|node| !node["recursion_group"].is_null())
        .count();
    assert!(
        grouped >= 2,
        "the component shares one group: {}",
        lowered.text
    );
}

/// FR-880-AC-9: a pre-test `repeat` whose `visible` entry or proof slots
/// read its body's binder is written without `test`, those reads being
/// FSpec FR-729 back-edge reads, and the package is admitted.
#[test]
#[trace("TC-2502", "FR-880-AC-9", "FSpec-FR-729-AC-5")]
fn a_pre_test_decision_that_reads_its_body_is_written() {
    for run in [
        "sequence Main { repeat Loop by Seller visible (got.ok) while { true } \
         sequence Body { send Placed via Ch as (placed: Ack) { true }; \
         receive Got via Ch of Placed as (got: Ack) { true }; } }",
        "sequence Main { repeat Loop by Seller visible () invariant { got.ok } \
         variant { if got.ok then 1 else 0 } while { true } sequence Body { \
         send Placed via Ch as (placed: Ack) { true }; \
         receive Got via Ch of Placed as (got: Ack) { true }; } }",
    ] {
        let lowered = emitted(&deciding(run));
        let repeat = run_control(&lowered.wire, "Loop");
        assert_eq!(
            names(repeat),
            REPEAT,
            "a pre-test repeat has no test member"
        );
        let visible = argument(repeat, &REPEAT, "visible");
        if let Some(entry) = visible["members"]
            .as_array()
            .and_then(|members| members.first())
        {
            assert_eq!(target(&lowered.wire, entry)["node_tag"], "expression");
        }
    }
}
