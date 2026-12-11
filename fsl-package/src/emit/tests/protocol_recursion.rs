// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-383-AC-24/25: cyclic protocol references use the checked graph's
//! recursion-group encoding and read back through I2.

use super::admission_corpus::config_version_unit;
use super::*;
use filament_semantic_value::checking::CheckMode;
use fsl_semantics::check::{CheckCause, CheckingLimitKind};

const PROTOCOL_PROFILE: &str = "filament.protocol.finite-global/v1";

fn package_text(declarations: &str) -> String {
    package_text_with_named_function("refers", "protocol Flow", declarations, true)
}

fn package_text_with_named_function(
    function_name: &str,
    function_body: &str,
    declarations: &str,
    function_first: bool,
) -> String {
    let fixture = spine_model_without(&[FIELD_ACCESS, CONFORMING_EQUALITY]);
    let fixture = fixture.replace(
        "profile v = \"filament.model.complete/v1\";\n",
        &format!(
            "profile v = \"filament.model.complete/v1\";\nprofile p = \"{PROTOCOL_PROFILE}\";\n"
        ),
    );
    let function = format!(
        "function {function_name} using v(left: Boolean, right: Boolean): Boolean pure {{ {function_body} }}\n"
    );
    if function_first {
        format!("{fixture}{function}{declarations}")
    } else {
        format!("{fixture}{declarations}{function}")
    }
}

fn protocol_declarations(cyclic: bool) -> String {
    protocol_declarations_with_predicate(cyclic, "refers")
}

fn protocol_declarations_with_predicate(cyclic: bool, predicate: &str) -> String {
    let join = if cyclic {
        format!("join predicate({predicate}) [west, east] outstanding cancel;")
    } else {
        "join all [west, east];".to_owned()
    };
    let flow = "protocol Flow using p over (input: M::Gadget) on origin {\n\
        role R on M::Gadget;\n\
        run parallel Main {\n\
          branch west sequence West { }\n\
          branch east sequence East { }\n\
        } $JOIN\n\
        finish End as (outcome: Boolean) { true };\n\
        }\n";
    format!(
        "{}protocol Idle using p over (input: M::Gadget) on origin {{\n\
         role R on M::Gadget;\n\
         run sequence Main {{ }}\n\
         finish End as (outcome: Boolean) {{ true }};\n\
         }}\n",
        flow.replace("$JOIN", &join)
    )
}

fn checked(text: &str) -> (fsl_semantics::check::SourceCheckedGraph, String) {
    checked_with_limits(text, CheckingLimits::default())
}

fn checked_with_limits(
    text: &str,
    limits: CheckingLimits,
) -> (fsl_semantics::check::SourceCheckedGraph, String) {
    let (graph, digest) =
        check_result(text, limits).unwrap_or_else(|refusals| panic!("unit checks: {refusals:?}"));
    (graph, digest)
}

fn check_result(
    text: &str,
    limits: CheckingLimits,
) -> Result<
    (fsl_semantics::check::SourceCheckedGraph, String),
    Vec<fsl_semantics::check::SemanticCheckRefusal>,
> {
    let packages = fsl_model_intake::package_input([SPINE_MODEL_DOCUMENT])
        .expect("the spine model document admits");
    let identity = package_identity(SPINE_MODEL_DOCUMENT);
    let declarations = assemble_with_models(text.as_bytes(), &packages).expect("unit assembles");
    declarations
        .check(
            CheckMode::Linked,
            limits,
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .map(|graph| (graph, identity))
}

fn declaration_is_idle(node: &fsl_semantics::check::SemanticNode) -> bool {
    node.declaration()
        .is_some_and(|segments| segments.len() == 1 && segments[0].as_str() == "Idle")
}

#[trace("FR-383-AC-24", "FR-383-AC-25")]
#[test]
fn a_cyclic_predicate_join_protocol_is_grouped_and_reads_back() {
    let cyclic_text = package_text(&protocol_declarations(true));
    let (graph, model_digest) = checked(&cyclic_text);
    let cycle_nodes: Vec<_> = graph
        .semantic_graph()
        .nodes()
        .filter(|node| node.recursion().is_some())
        .collect();
    assert!(
        !cycle_nodes.is_empty(),
        "the checked graph has a cycle group"
    );
    let groups: BTreeSet<_> = cycle_nodes
        .iter()
        .map(|node| node.recursion().unwrap().anchor().clone())
        .collect();
    assert_eq!(groups.len(), 1, "one shared cyclic component");
    assert!(
        cycle_nodes
            .iter()
            .any(|node| node.semantic_form() == "protocol_clause"),
        "the protocol clause belongs to the component"
    );
    assert!(
        cycle_nodes
            .iter()
            .any(|node| node.semantic_form() == "protocol_reference"),
        "the protocol reference carrier belongs to the component"
    );
    let group_size = cycle_nodes.len();
    let ordinals: BTreeSet<_> = cycle_nodes
        .iter()
        .map(|node| {
            let recursion = node.recursion().unwrap();
            assert_eq!(recursion.size(), group_size);
            recursion.ordinal()
        })
        .collect();
    assert_eq!(ordinals, (0..group_size).collect());
    let idle_cyclic = graph
        .semantic_graph()
        .nodes()
        .find(|node| node.semantic_form() == "protocol_clause" && declaration_is_idle(node))
        .expect("acyclic protocol clause in the mixed unit")
        .key();
    let (acyclic_graph, _) = checked(&package_text(&protocol_declarations(false)));
    let idle_acyclic = acyclic_graph
        .semantic_graph()
        .nodes()
        .find(|node| node.semantic_form() == "protocol_clause" && declaration_is_idle(node))
        .expect("acyclic protocol clause in acyclic unit")
        .key();
    assert_eq!(
        idle_cyclic, idle_acyclic,
        "acyclic key inputs stay unchanged"
    );

    let emission = emit_checked(&CheckedPackage::link(graph)).expect("package emits");
    assert_eq!(emission.omitted(), []);
    let wire = wire(&emission);
    let mut evidence = read_evidence(&emission);
    evidence
        .insert_domain_package_document(model_digest.as_str(), SPINE_MODEL_DOCUMENT)
        .expect("model evidence admitted");
    let read = read_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    );
    assert!(matches!(read, Read::Verified { .. }), "I2 read: {read:?}");
    let wire_nodes = nodes(&wire);
    let members: Vec<_> = wire_nodes
        .iter()
        .filter(|node| node.get("recursion_group").is_some())
        .collect();
    assert_eq!(members.len(), group_size);
    assert!(members
        .iter()
        .all(|node| node["recursion_group"] == members[0]["recursion_group"]));
    let wire_graph = WireGraph::of_package_value(&wire).expect("the emitted wire graph parses");
    let group_keys: BTreeSet<_> = members
        .iter()
        .map(|member| {
            wire_graph
                .key_of_value(&member["node_id"])
                .expect("group member id is structural")
        })
        .collect();
    fn collect_group_edges(
        graph: &WireGraph,
        group: &BTreeSet<NodeKey>,
        value: &Value,
        found: &mut BTreeSet<NodeKey>,
    ) {
        match value {
            Value::Object(fields) => {
                if fields.get("term") == Some(&json!("reference")) {
                    if let Some(target) = fields.get("target") {
                        if let Ok(key) = graph.key_of_value(target) {
                            if group.contains(&key) {
                                found.insert(key);
                            }
                        }
                    }
                }
                fields
                    .values()
                    .for_each(|value| collect_group_edges(graph, group, value, found));
            }
            Value::Array(items) => items
                .iter()
                .for_each(|value| collect_group_edges(graph, group, value, found)),
            _ => {}
        }
    }
    let mut group_edges = BTreeSet::new();
    for member in &members {
        collect_group_edges(&wire_graph, &group_keys, &member["body"], &mut group_edges);
    }
    assert!(
        !group_edges.is_empty(),
        "the emitted component carries structural edges between its members"
    );
    let idle = wire_nodes
        .iter()
        .find(|node| {
            node["semantic_form"] == "protocol_clause"
                && node["declaration"]["qualified_name"] == json!(["Idle"])
        })
        .expect("acyclic protocol clause");
    assert!(idle["recursion_group"].is_null());
    assert!(idle["recursion_group"].is_null());
    // The grouped and the acyclic clause both end their declaration path with
    // the operand naming their owner.
    let raw = raw_wire(&emission);
    for name in ["Flow", "Idle"] {
        let (position, clause) = wire_nodes
            .iter()
            .enumerate()
            .find(|(_, node)| {
                node["semantic_form"] == "protocol_clause"
                    && node["declaration"]["qualified_name"] == json!([name])
            })
            .expect("a protocol clause");
        let written = &nodes(&raw)[position]["node_id"]["path"];
        let slot = written[1]["operand"]
            .as_u64()
            .expect("the owner operand slot");
        assert_eq!(*written, json!([name, {"operand": slot}]));
        let owner = wire_nodes
            .iter()
            .position(|node| node["node_id"] == clause["owner_model"])
            .expect("the owner is in the graph");
        assert_eq!(
            raw["semantic_graph"]["operand_rows"][position][slot as usize],
            json!(owner)
        );
    }
    assert_eq!(
        wire_graph
            .key_of_value(&idle["node_id"])
            .expect("acyclic protocol has a structural identity"),
        idle_acyclic,
        "the acyclic protocol key inputs and identity are unchanged"
    );
}

/// FR-383-AC-24, AC-26: a group whose one declared member is the owned
/// clause (its activation guard is a reference to its own protocol) keys each
/// anonymous member on the clause's path, owner operand included, as FSpec
/// FR-322 gives an anonymous member the sole declared member's path.
#[trace("FR-383-AC-24", "FR-383-AC-26")]
#[test]
fn a_clause_that_is_its_groups_only_declaration_reads_back() {
    let text = package_text(
        "record Tick { ready: Boolean; }\n\
         protocol Flow using p over (input: M::Gadget) \
         on each (t: Tick) when (protocol Flow) {\n\
         role R on M::Gadget;\n\
         run sequence Main { }\n\
         finish End as (outcome: Boolean) { true };\n\
         }\n",
    );
    let (graph, model_digest) = checked(&text);
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("package emits");
    assert_eq!(emission.omitted(), []);
    let wire = wire(&emission);
    let members: Vec<_> = nodes(&wire)
        .iter()
        .filter(|node| node.get("recursion_group").is_some())
        .collect();
    let declared: Vec<_> = members
        .iter()
        .filter(|node| node.get("declaration").is_some())
        .collect();
    let [clause] = declared[..] else {
        panic!("one declared member: {declared:?}");
    };
    assert_eq!(clause["semantic_form"], "protocol_clause");
    assert!(members.len() > 1);
    let wire_graph = WireGraph::of_package_value(&wire).expect("the emitted wire graph parses");
    let path = |node: &Value| {
        let key = wire_graph.key_of_value(&node["node_id"]).expect("a key");
        key.path()
    };
    for member in &members {
        assert_eq!(path(member), path(clause), "{member}");
    }
    let mut evidence = read_evidence(&emission);
    evidence
        .insert_domain_package_document(model_digest.as_str(), SPINE_MODEL_DOCUMENT)
        .expect("model evidence admitted");
    let read = read_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    );
    assert!(matches!(read, Read::Verified { .. }), "I2 read: {read:?}");
}

#[trace("FR-880-AC-13", "TC-2501")]
#[test]
fn an_attempt_contract_state_clause_cycle_is_key_ordered_and_reads_back() {
    let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
    let packages =
        fsl_model_intake::package_input([document]).expect("the ConfigVersion model admits");
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile p = \"{PROTOCOL_PROFILE}\";\n\
         model Config = \"example/config-version\";\n\
         predicate refers using v(): Boolean {{ protocol Flow }}\n\
         pre S using v on Config::ConfigVersion::attemptUpdate {{ refers() }}\n\
         protocol Flow using p over (input: Config::ConfigVersion) on origin {{\n\
           role R on Config::ConfigVersion;\n\
           run sequence Main {{\n\
             attempt Update by R on Config::ConfigVersion::attemptUpdate contracts [S] \
               as (tried: Boolean) {{ true }};\n\
           }}\n\
           finish End as (outcome: Boolean) {{ true }};\n\
         }}\n"
    );
    let (graph, model_digest) = {
        let graph = assemble_with_models(text.as_bytes(), &packages)
            .expect("the unit assembles")
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .unwrap_or_else(|refusals| panic!("unit checks: {refusals:?}"));
        (graph, package_identity(document))
    };
    let cycle_nodes: Vec<_> = graph
        .semantic_graph()
        .nodes()
        .filter(|node| node.recursion().is_some())
        .collect();
    let protocol_clause = cycle_nodes.iter().find(|node| {
        node.node_tag().as_str() == "protocol" && node.semantic_form() == "protocol_clause"
    });
    let attempt = cycle_nodes.iter().find(|node| {
        node.node_tag().as_str() == "protocol"
            && node.semantic_form() == "control"
            && node.declaration().is_some_and(|name| {
                name.iter().map(|part| part.as_str()).collect::<Vec<_>>()
                    == ["Flow", "run", "Main", "Update"]
            })
    });
    let state_clause = cycle_nodes
        .iter()
        .find(|node| node.node_tag().as_str() == "state" && node.semantic_form() == "state_clause");
    let predicate = cycle_nodes.iter().find(|node| {
        node.node_tag().as_str() == "function"
            && node.declaration().is_some_and(|name| {
                name.iter().map(|part| part.as_str()).collect::<Vec<_>>() == ["refers"]
            })
    });
    let carrier = cycle_nodes.iter().find(|node| {
        node.node_tag().as_str() == "protocol" && node.semantic_form() == "protocol_reference"
    });
    for (description, member) in [
        ("protocol clause P", protocol_clause),
        ("attempt control", attempt),
        ("state clause S", state_clause),
        ("predicate f", predicate),
        ("reference carrier to P", carrier),
    ] {
        assert!(
            member.is_some(),
            "{description} belongs to the checked cycle"
        );
    }
    let group_anchor = cycle_nodes[0].recursion().unwrap().anchor().clone();
    assert!(cycle_nodes
        .iter()
        .all(|node| node.recursion().unwrap().anchor() == &group_anchor));

    let emission = emit_checked(&CheckedPackage::link(graph)).expect("package emits");
    assert_eq!(emission.omitted(), []);
    let wire = wire(&emission);
    let wire_nodes = nodes(&wire);
    let emitted_named = |tag: &str, form: Option<&str>, name: &[&str]| {
        wire_nodes
            .iter()
            .find(|node| {
                node["node_tag"] == tag
                    && form.is_none_or(|form| node["semantic_form"] == form)
                    && node["declaration"]["qualified_name"] == json!(name)
            })
            .unwrap_or_else(|| panic!("{tag}/{form:?} {name:?} is emitted: {wire_nodes:?}"))
    };
    let emitted_protocol = emitted_named("protocol", Some("protocol_clause"), &["Flow"]);
    let emitted_attempt = emitted_named(
        "protocol",
        Some("control"),
        &["Flow", "run", "Main", "Update"],
    );
    let emitted_state = wire_nodes
        .iter()
        .find(|node| node["node_tag"] == "state" && node["semantic_form"] == "state_clause")
        .expect("the named precondition S is emitted");
    let emitted_predicate = emitted_named("function", None, &["refers"]);
    let emitted_carrier = wire_nodes
        .iter()
        .find(|node| {
            node["node_tag"] == "protocol" && node["semantic_form"] == "protocol_reference"
        })
        .expect("the protocol-reference carrier is emitted");
    assert_eq!(
        emitted_carrier["body"]["target"], emitted_protocol["node_id"],
        "the carrier points to protocol P"
    );
    assert_eq!(
        emitted_attempt["body"]["arguments"][3]["value"]["members"][0]["target"],
        emitted_state["node_id"],
        "attempt Update lists state clause S"
    );
    let emitted_members = [
        emitted_protocol,
        emitted_attempt,
        emitted_state,
        emitted_predicate,
        emitted_carrier,
    ];
    assert!(emitted_members
        .iter()
        .all(|node| { node["recursion_group"] == emitted_protocol["recursion_group"] }));
    let grouped: Vec<_> = wire_nodes
        .iter()
        .filter(|node| node["recursion_group"].is_string())
        .collect();
    assert!(
        !grouped.is_empty(),
        "the emitted recursion group has members"
    );
    let wire_graph = crate::wire_id::WireGraph::of_package_value(&wire)
        .expect("the package graph has node identities");
    let keys: Vec<_> = grouped
        .iter()
        .map(|node| {
            wire_graph
                .key_of_value(&node["node_id"])
                .expect("a recursion member has a key")
        })
        .collect();
    assert!(
        keys.windows(2).all(|pair| pair[0] < pair[1]),
        "recursion-group members use ascending Candidate NodeKey order: {keys:?}"
    );
    let mut evidence = read_evidence(&emission);
    evidence
        .insert_domain_package_document(model_digest.as_str(), document)
        .expect("model evidence admitted");
    let read = read_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    );
    assert!(matches!(read, Read::Verified { .. }), "I2 read: {read:?}");
}

fn mixed_cycle_text(checks: usize, protocol_first: bool) -> String {
    let fixture = spine_model_without(&[FIELD_ACCESS, CONFORMING_EQUALITY]);
    let fixture = fixture.replace(
        "profile v = \"filament.model.complete/v1\";\n",
        &format!(
            "profile v = \"filament.model.complete/v1\";\nprofile p = \"{PROTOCOL_PROFILE}\";\n"
        ),
    );
    let function = "function refers using v(): Boolean pure { protocol Flow }\n";
    let mut protocol = String::from(
        "protocol Flow using p over (input: M::Gadget) on origin {\n\
         role R on M::Gadget;\n\
         run sequence Main {\n",
    );
    for index in 0..checks {
        use std::fmt::Write as _;
        writeln!(protocol, "check Gate{index:06} using v {{ refers() }};")
            .expect("writing to a String succeeds");
    }
    protocol.push_str("}\nfinish End as (outcome: Boolean) { true };\n}\n");
    if protocol_first {
        format!("{fixture}{protocol}{function}")
    } else {
        format!("{fixture}{function}{protocol}")
    }
}

fn checked_large_text(
    text: &str,
    limits: CheckingLimits,
) -> (fsl_semantics::check::SourceCheckedGraph, String) {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let packages = fsl_model_intake::package_input([SPINE_MODEL_DOCUMENT])
        .expect("the spine model document admits");
    let identity = package_identity(SPINE_MODEL_DOCUMENT);
    let mut parse_limits = fsl_cst::SyntaxLimits::default();
    parse_limits.source_bytes = parse_limits.source_bytes.max(text.len());
    parse_limits.tokens = parse_limits.tokens.max(text.len());
    parse_limits.nodes = parse_limits.nodes.max(text.len().saturating_mul(16));
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("agent-ix", "test:spine-model"),
        "program.native",
        text.as_bytes(),
        parse_limits,
    )
    .expect("S1 admits the caller-sized unit");
    assert!(
        parsed.diagnostics().is_empty(),
        "S1 diagnostics: {:?}",
        parsed.diagnostics()
    );
    let raw = parsed.source().reference().clone();
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let models = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
    )
    .expect("the spine model admits");
    let graph = PackageDeclarations::assemble(raw, "pkg".to_owned(), unit, models, Vec::new())
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            limits,
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("unit checks: {refusals:?}"));
    (graph, identity)
}

fn recursion_group(
    graph: &fsl_semantics::check::SourceCheckedGraph,
) -> Vec<&fsl_semantics::check::SemanticNode> {
    graph
        .semantic_graph()
        .nodes()
        .filter(|node| node.recursion().is_some())
        .collect()
}

fn minimum_mixed_cycle_work(calls: usize) -> u64 {
    let text = mixed_cycle_text(calls, false);
    let limits = CheckingLimits::default();
    assert!(check_result(&text, limits.with_work_budget(0)).is_err());
    let mut upper = 1_024_u64;
    loop {
        match check_result(&text, limits.with_work_budget(upper)) {
            Ok(_) => break,
            Err(refusals) if upper == u64::MAX => {
                panic!("the mixed cycle refuses even at unlimited work: {refusals:?}")
            }
            Err(_) => upper = upper.saturating_mul(2),
        }
    }
    let mut lower = 0_u64;
    while upper - lower > 1 {
        let middle = lower + (upper - lower) / 2;
        if check_result(&text, limits.with_work_budget(middle)).is_ok() {
            upper = middle;
        } else {
            lower = middle;
        }
    }
    upper
}

#[trace("FR-383-AC-25")]
#[test]
fn mixed_protocol_cycle_work_is_linear_and_uses_the_exact_budget() {
    let measured = [32, 64, 128].map(minimum_mixed_cycle_work);
    println!("minimum mixed-cycle S3 work for 32/64/128 controls: {measured:?}");
    // Each control's application also retains one selected occurrence and
    // one leaf capture edge, charged once each by the shared S3 allowance.
    assert_eq!(measured, [483, 867, 1_635]);
    let first_increment = measured[1] - measured[0];
    let second_increment = measured[2] - measured[1];
    assert!(first_increment > 0 && second_increment > 0);
    assert!(
        second_increment <= first_increment.saturating_mul(2)
            && first_increment <= second_increment.saturating_mul(2),
        "doubling cycle nodes doubles charged work within a factor of two: {measured:?}"
    );

    let (function_first, _) = checked(&mixed_cycle_text(128, false));
    let (protocol_first, _) = checked(&mixed_cycle_text(128, true));
    let identity = |graph: &fsl_semantics::check::SourceCheckedGraph| {
        recursion_group(graph)
            .iter()
            .map(|node| node.recursion().unwrap().anchor().clone())
            .collect::<BTreeSet<_>>()
    };
    assert_eq!(
        identity(&function_first),
        identity(&protocol_first),
        "permuting authored declaration order leaves the SCC identity unchanged"
    );

    let calls = 64;
    let text = mixed_cycle_text(calls, false);
    let exact = measured[1];
    let limits = CheckingLimits::default();
    for (bound, label) in [(0, "zero units"), (exact - 1, "one unit short")] {
        let refusals = check_result(&text, limits.with_work_budget(bound))
            .expect_err("the insufficient S3 work budget refuses");
        let refusal = refusals
            .iter()
            .find(|refusal| matches!(refusal.cause.as_ref(), CheckCause::ResourceExhausted(_)))
            .unwrap_or_else(|| panic!("typed S3 work refusal for {label}: {refusals:?}"));
        assert_eq!(
            refusal.cause.code(),
            fsl_foundation::Code::StageLimitExceeded,
            "{label} uses the typed stage-limit cause"
        );
        let CheckCause::ResourceExhausted(limit) = &*refusal.cause else {
            panic!("a typed resource-exhaustion cause for {label}: {refusal:?}");
        };
        assert_eq!(limit.kind, CheckingLimitKind::WorkBudget, "{label}");
        assert_eq!(
            limit.kind.setting(),
            fsl_foundation::Setting::S3WorkUnits,
            "{label} names the S3 work-unit setting"
        );
        assert_eq!(limit.limit, bound, "{label}");
    }
    assert!(check_result(&text, limits.with_work_budget(exact)).is_ok());
}

/// The 100,000-control mixed function/protocol cycle, checked within its
/// measured S3 charge and emitted.
fn emitted_100000_member_cycle() -> (Emission, String) {
    const CHECKS: usize = 100_000;
    // The measured mixed-cycle charge is exactly 12 units per control plus
    // 99 fixed units (94, plus 3 for the unused `Rock` object, which FR-094
    // "Model declaration nodes" roots, plus 2 for the reference-argument
    // upcast nodes FR-093-AC-79 lowers, #4448) at 32, 64 and 128 controls; use
    // that measured linear charge at full scale rather than an unlimited ceiling.
    // Two of the per-control units retain the application's selected
    // occurrence and its consuming-use capture edge.
    const S3_WORK: u64 = 12 * CHECKS as u64 + 99;
    let text = mixed_cycle_text(CHECKS, false);
    let limits = CheckingLimits::new(500_000)
        .with_input_bytes(8_000_000)
        .with_work_budget(S3_WORK);
    let (graph, model_digest) = checked_large_text(&text, limits);
    let group = recursion_group(&graph);
    assert!(
        group.len() == CHECKS + 5,
        "the mixed function/protocol SCC has 100,000 control members plus five protocol/function members: {}",
        group.len()
    );
    assert!(group
        .iter()
        .any(|node| node.semantic_form() == "protocol_clause"));
    assert!(group
        .iter()
        .any(|node| node.semantic_form() == "protocol_reference"));

    let emission = emit_checked_with_limits(
        &CheckedPackage::link(graph),
        crate::EmitLimits::new(4_300_000_000),
    )
    .expect("package emits within its measured output limit");
    assert!(emission.omitted().is_empty());
    let wire = wire(&emission);
    let wire_group = nodes(&wire)
        .iter()
        .filter(|node| node.get("recursion_group").is_some())
        .collect::<Vec<_>>();
    assert_eq!(wire_group.len(), CHECKS + 5);
    (emission, model_digest)
}

/// Emits the 100,000-member cycle within its measured S3 charge. It does not
/// read the package back, so it does not carry FR-383-AC-25; the read-back
/// below does.
#[test]
fn a_100000_member_function_protocol_cycle_is_budgeted_and_order_invariant() {
    let _heavy = crate::heavy_test::heavy_test();
    emitted_100000_member_cycle();
}

/// The I2 read of the package above, with explicit limits for the measured
/// 100,000-member graph and its emitted package.
#[trace("FR-383-AC-25")]
#[test]
fn a_100000_member_function_protocol_cycle_reads_back_at_i2() {
    let _heavy = crate::heavy_test::heavy_test();
    let (emission, model_digest) = emitted_100000_member_cycle();
    let mut evidence = read_evidence(&emission);
    evidence
        .insert_domain_package_document(model_digest.as_str(), SPINE_MODEL_DOCUMENT)
        .expect("model evidence admitted");
    let read_limits = V2ReadLimits::fixture()
        .with_artifact_bytes(usize::MAX)
        .with_nodes(500_000)
        .with_edges(1_000_000)
        .with_occurrences(500_000)
        .with_work(50_000_000_000);
    let read = read_v2(
        emission.package().bytes(),
        library(),
        read_limits,
        &evidence,
    );
    assert!(matches!(read, Read::Verified { .. }), "I2 read: {read:?}");
}

/// FR-383-AC-21: the I2 node limit is caller-controlled, and a deeply nested
/// protocol containing 5,000 sequence children emits without a depth refusal.
#[trace("FR-383-AC-21", "TC-1063")]
#[test]
fn large_protocol_controls_observe_i2_node_limit_and_emit_at_depth() {
    use std::fmt::Write as _;

    const NODE_LIMIT_CONTROLS: usize = 10_001;
    const DEEP_CHILDREN: usize = 5_000;
    let source_with = |control_count: usize, nested: bool| {
        let mut text = spine_model_without(&[FIELD_ACCESS, CONFORMING_EQUALITY]).replace(
            "profile v = \"filament.model.complete/v1\";\n",
            &format!(
                "profile v = \"filament.model.complete/v1\";\nprofile p = \"{PROTOCOL_PROFILE}\";\n"
            ),
        );
        let opening = if nested {
            "protocol Flow using p over (input: M::Gadget) on origin {\n\
             role R on M::Gadget;\n\
             run parallel Outer {\n\
             branch nested repeat Loop by R visible () while { true } parallel Inner {\n\
             branch many sequence Many {\n"
        } else {
            "protocol Flow using p over (input: M::Gadget) on origin {\n\
             role R on M::Gadget;\n\
             run sequence Main {\n"
        };
        text.push_str(opening);
        for index in 0..control_count {
            writeln!(text, "check Gate{index:05} using v {{ true }};")
                .expect("writing to a String succeeds");
        }
        if nested {
            text.push_str(
                "}\nbranch other sequence Other { }\n} join all [many, other];\n\
                 branch spare sequence Spare { }\n} join all [nested, spare];\n",
            );
        } else {
            text.push_str("}\n");
        }
        text.push_str("finish End as (outcome: Boolean) { true };\n}\n");
        text
    };
    let check_large = |text: &str| {
        let limits = CheckingLimits::new(500_000)
            .with_input_bytes(8_000_000)
            .with_work_budget(2_000_000);
        let (graph, model_digest) = checked_large_text(text, limits);
        let emission = emit_checked(&CheckedPackage::link(graph)).expect("S4 emits the protocol");
        assert!(emission.omitted().is_empty());
        (emission, model_digest)
    };

    let bounded = source_with(NODE_LIMIT_CONTROLS, false);
    let (emission, model_digest) = check_large(&bounded);
    let mut evidence = read_evidence(&emission);
    evidence
        .insert_domain_package_document(model_digest.as_str(), SPINE_MODEL_DOCUMENT)
        .expect("model evidence admitted");
    let default_read = read_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture().with_artifact_bytes(usize::MAX),
        &evidence,
    );
    let Read::Limit(limit) = default_read else {
        panic!("the default i2.nodes bound rejects 10,001 controls: {default_read:?}");
    };
    assert_eq!(
        limit.kind(),
        fsl_foundation::diagnostic::LimitKind::NodeCount
    );
    assert_eq!(limit.setting(), fsl_foundation::Setting::I2Nodes);
    let raised = V2ReadLimits::fixture()
        .with_artifact_bytes(usize::MAX)
        .with_nodes(100_000)
        .with_work(1 << 30);
    let raised_read = read_v2(emission.package().bytes(), library(), raised, &evidence);
    assert!(
        matches!(raised_read, Read::Verified { .. }),
        "{raised_read:?}"
    );

    let nested = source_with(DEEP_CHILDREN, true);
    let (_, _) = check_large(&nested);
}
