// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-852 and FSpec FR-712 (TC-2412): `possible`, `always possible` and
//! `unique path` items over the timed `Rpc` subject route to EN-6 and are
//! decided over the timed state graph on zones, with exact-rational evidence
//! that replays and a zone certificate.

use fsl_analyze::analyze::document::ItemSelection;
use fsl_eval::simulation::TransitionSystem;
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{analyze, label, request_over, Run, Workspace};
use crate::analyze_family_support::{rpc_snapshot, rpc_unit};

/// The actual declared identity under the fixture's bounded storage owner.
fn fixture_declared_type(object: &filament_exact::EffectiveId) -> filament_exact::EffectiveId {
    let owner = object
        .checked_owner_effective_type(fixture_bounds(), fixture_storage())
        .expect("the fixture's owning type fits");
    filament_exact::EffectiveId::construct(
        owner.as_ref(),
        object.original().clone(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the fixture's declared type fits")
}

const CLAIMS: &str = "possible ReplyPossible using v over (c: M::Call) { c.phase = 2 }\n\
    possible LatePossible using v over (c: M::Call) { c.phase = 3 }\n\
    possible IdlePossible using v over (c: M::Call) { c.phase = 0 }\n\
    always possible BackToIdle using v over (c: M::Call) { c.phase = 0 }\n\
    unique path OneReply using v over (c: M::Call) from (c.phase = 0) to (c.phase = 2);\n";

/// The `Rpc` unit at timeout 4 with [`CLAIMS`]; without `reset`, the
/// `reset` precondition is `false`, so no step leaves `phase` 2 or 3.
fn unit(reset: bool) -> String {
    let text = rpc_unit(4, CLAIMS);
    if reset {
        text
    } else {
        text.replace(
            "not self.inflight and (self.phase = 2 or self.phase = 3)",
            "false",
        )
    }
}

fn run(name: &str, reset: bool, items: Value) -> Run {
    let ws = Workspace::new(name);
    analyze(&request_over(
        &ws,
        &unit(reset),
        &crate::zone_search::rpc_document(),
        &[rpc_snapshot()],
        json!({"items": items}),
    ))
}

#[trace("TC-3245", "FR-126-AC-33", "FR-126-AC-34", "FR-621-AC-37")]
#[test]
fn digital_graph_search_preserves_traps_and_counts_all_discoveries() {
    use crate::analyze_cli_support::native_with_search_controls;
    use fsl_analyze::model_check::{FingerprintBits, FingerprintOptions, FingerprintSeed};
    let selected = FingerprintOptions {
        bits: FingerprintBits::Bits128,
        seed: FingerprintSeed::from_hex(&"7b".repeat(32)).unwrap(),
    };
    let run = |fingerprint, ceiling| {
        let ws = Workspace::new("timed-graph-search");
        let path = request_over(
            &ws,
            &unit(true),
            &crate::zone_search::rpc_document(),
            &[rpc_snapshot()],
            json!({"items":[
                {"claim":"ReplyPossible","options":{"method":"digital-clocks"}},
                {"claim":"LatePossible","options":{"method":"digital-clocks"}}
            ]}),
        );
        let result = native_with_search_controls(&ws, &path, fingerprint, ceiling);
        fsl_replay::read_outcome_document(&serde_json::to_vec(&result).unwrap()).unwrap();
        result["items"].clone()
    };
    for fp in [None, Some(selected)] {
        let memory = run(fp, None);
        let disk = run(fp, Some(1024));
        for i in 0..2 {
            assert_eq!(disk[i]["accounting"]["spill_memory_ceiling_bytes"], 1024);
            assert_eq!(memory[i]["record"], disk[i]["record"]);
            assert_eq!(memory[i]["exploration"], disk[i]["exploration"]);
            assert_eq!(
                memory[i]["accounting"]["fingerprint"],
                disk[i]["accounting"]["fingerprint"]
            );
        }
        assert_eq!(label(&disk[1]), "refuted", "{disk}");
        assert_eq!(disk[1]["replay"]["reproduced"], true);
        if fp.is_some() {
            let cause = &disk[0]["record"]["cause"];
            assert_eq!(label(&disk[0]), "inconclusive");
            assert!(
                disk[0]["instance"].is_null(),
                "a clean search has no deciding instance: {}",
                disk[0]
            );
            assert_eq!(cause["kind"], "fingerprint-collision-bound");
            let attempts = cause["fingerprint_key_inputs"].as_u64().unwrap();
            // This subject has one initial state. Every edge presents a
            // destination to discovery, including returns to earlier nodes.
            assert_eq!(
                disk[0]["exploration"]["transitions"],
                (attempts - 1).to_string()
            );
            for item in disk.as_array().unwrap() {
                assert_eq!(
                    item["accounting"]["fingerprint"]["key_inputs"],
                    attempts.to_string()
                );
            }
        } else {
            assert_eq!(label(&disk[0]), "proved");
        }
    }
    let denied = run(Some(selected), Some(1));
    for item in denied.as_array().unwrap() {
        assert_eq!(label(item), "incomplete");
        assert_eq!(item["record"]["cause"]["limit"], "spill_memory_bytes");
        assert_eq!(item["accounting"]["fingerprint"]["key_inputs"], "0");
    }
}

fn rpc_empty_snapshot() -> Vec<u8> {
    let mut snapshot: Value = serde_json::from_slice(&rpc_snapshot()).expect("snapshot JSON");
    snapshot["populations"][0]["objects"] = json!([]);
    snapshot.to_string().into_bytes()
}

/// FR-852-AC-1, FSpec FR-712-AC-1: `Replied` proves on `en-6` with a
/// replayed, certified witness `send` then `reply`; `Late` is unreachable
/// within the server deadline and refutes.
#[trace("TC-2412", "FR-852-AC-1")]
#[trace("FR-289-AC-3")]
#[trace("TC-2412", "FSpec-FR-712-AC-1")]
#[trace("FR-621-AC-37")]
#[test]
fn a_timed_possible_claim_proves_on_zones_and_refutes() {
    let run = run(
        "timed-sg-possible",
        true,
        json!([{"claim": "ReplyPossible"}, {"claim": "LatePossible"}]),
    );
    let proved = run.item(0);
    assert_eq!(label(&proved), "proved", "{proved}");
    assert_eq!(proved["record"]["backend"], "en-6", "{proved}");
    assert_eq!(
        proved["record"]["basis"]["type"], "zone-certified",
        "{proved}"
    );
    assert_eq!(proved["record"]["certification"], "certified", "{proved}");
    let path = &proved["record"]["evidence"]["paths"][0]["path"];
    assert_eq!(path["steps"].as_array().map(Vec::len), Some(2), "{proved}");
    assert_eq!(label(&run.item(1)), "refuted", "{}", run.item(1));
    for index in 0..2 {
        let item = run.item(index);
        let accounting = &item["accounting"];
        assert_eq!(accounting["request_index"], index);
        assert_eq!(accounting["settled_by"], "result");
        let defaults = fsl_analyze::zone_check::ZoneCheckLimits::default();
        assert_eq!(
            accounting["limits"]["max_symbolic_states"],
            defaults.max_symbolic_states
        );
        assert_eq!(
            accounting["limits"]["max_symbolic_transitions"],
            defaults.max_symbolic_transitions
        );
        assert_eq!(
            accounting["limits"]["max_zone_bytes"],
            defaults.max_zone_bytes
        );
        assert_eq!(
            accounting["limits"]["max_clocks"],
            fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS.get()
        );
        for absent in [
            "method",
            "max_depth",
            "seed",
            "witness_samples",
            "load_buffering_diagnostics",
        ] {
            assert!(
                accounting.get(absent).is_none(),
                "timed zones did not use {absent}: {item}"
            );
        }
        assert!(
            accounting["limits"].get("max_states").is_none(),
            "no untimed graph budget ran: {item}"
        );
    }
    let checker = fsl_replay::CertificateCheckLimits::default();
    assert_eq!(
        proved["accounting"]["limits"]["max_certificate_bytes"],
        checker.max_certificate_bytes
    );
}

/// FR-852-AC-2, FSpec FR-712-AC-2: `BackToIdle` proves; with `reset`
/// disabled it refutes with a path ending at `phase` 2. The proof's accepted
/// certificate carries the `E(P)` zones in its `state_graph` part.
#[trace("TC-2412", "FR-852-AC-2")]
#[trace("TC-2412", "FSpec-FR-712-AC-2")]
#[test]
fn a_timed_always_possible_claim_proves_and_refutes() {
    let items = json!([{"claim": "BackToIdle"}]);
    let proved = run("timed-sg-always", true, items.clone());
    let item = proved.item(0);
    assert_eq!(label(&item), "proved", "{item}");
    assert_eq!(item["certificate"]["accepted"], true, "{item}");
    assert_eq!(
        item["certificate"]["document"]["state_graph"]["form"], "always-possible",
        "{item}"
    );
    assert!(
        item["certificate"]["document"]["state_graph"]["ef_nodes"]
            .as_array()
            .is_some_and(|nodes| !nodes.is_empty()),
        "the proof certificate carries the E(P) zones: {item}"
    );
    let refuted = run("timed-sg-always-no-reset", false, items);
    let item = refuted.item(0);
    assert_eq!(label(&item), "refuted", "{item}");
    assert_eq!(item["replay"]["reproduced"], true, "{item}");
    assert_eq!(item["certificate"]["accepted"], false, "{item}");
    assert_eq!(
        item["certificate"]["document"]["state_graph"]["form"], "always-possible",
        "{item}"
    );
}

/// A state-graph certificate establishes reachability and the claim's graph
/// predicate. It remains valid when the timed graph has only zero-time
/// behavior; FR-244's non-Zeno witness belongs to liveness certificates.
#[trace("TC-2412", "FR-852-AC-2")]
#[trace("TC-2412", "FSpec-FR-712-AC-2")]
#[test]
fn a_zeno_only_timed_graph_accepts_state_graph_certificate() {
    let frozen = unit(true).replace(
        "time invariant ServerDeadline",
        "time invariant Frozen when { true } { self.x <= 0 ms }\n\
         time invariant ServerDeadline",
    );
    let ws = Workspace::new("timed-sg-zeno-only");
    let run = analyze(&request_over(
        &ws,
        &frozen,
        &crate::zone_search::rpc_document(),
        &[rpc_snapshot()],
        json!({"items": [{"claim": "IdlePossible"}]}),
    ));
    let item = run.item(0);
    assert_eq!(label(&item), "proved", "{item}");
    assert_eq!(item["record"]["backend"], "en-6", "{item}");
    assert_eq!(item["certificate"]["accepted"], true, "{item}");
    assert_eq!(
        item["certificate"]["document"]["state_graph"]["form"], "possible",
        "{item}"
    );
    assert!(
        item["certificate"]["document"]["admitted"].is_null(),
        "{item}"
    );
}

/// FR-852-AC-3, FSpec FR-712-AC-3: the `reset` cycle gives `OneReply`
/// infinitely many paths; without it the one step sequence `send`, `reply`
/// is one path whatever the delay before `reply`.
#[trace("TC-2412", "FR-852-AC-3")]
#[trace("TC-2412", "FSpec-FR-712-AC-3")]
#[test]
fn a_timed_unique_path_counts_step_sequences() {
    let items = json!([{"claim": "OneReply"}]);
    let cycle_unit = unit(true).replace("self.x <= 3 ms", "self.x <= 4 ms");
    let ws = Workspace::new("timed-sg-unique");
    let cyclic = analyze(&request_over(
        &ws,
        &cycle_unit,
        &crate::zone_search::rpc_document(),
        &[rpc_snapshot()],
        json!({"items": items.clone()}),
    ));
    assert_eq!(label(&cyclic.item(0)), "refuted", "{}", cyclic.item(0));
    let acyclic = run("timed-sg-unique-no-reset", false, items);
    assert_eq!(label(&acyclic.item(0)), "proved", "{}", acyclic.item(0));
}

/// FR-852-AC-4, FSpec FR-712-AC-4 (negative): EN-1 is no candidate for a
/// timed state-graph item, and a state budget settles `incomplete`.
#[trace("TC-2412", "FR-852-AC-4")]
#[trace("TC-2412", "FSpec-FR-712-AC-4", "FR-289-AC-3")]
#[trace("FR-621-AC-37")]
#[test]
fn en_1_is_no_candidate_and_a_budget_stops_the_zone_search() {
    let named = run(
        "timed-sg-en1",
        true,
        json!([{"claim": "ReplyPossible", "backend": "en-1"}]),
    );
    let item = named.item(0);
    assert_eq!(label(&item), "unsupported", "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["cause"], "unsupported-requested-capability",
        "{item}"
    );
    assert_eq!(named.exit, 21);
    assert_eq!(
        item["accounting"],
        json!({"request_index": 0, "settled_by": "disposition"})
    );
    let limited = run(
        "timed-sg-budget",
        true,
        json!([{"claim": "ReplyPossible", "temporal": {"limits": {"max_states": 1}}}]),
    );
    let item = limited.item(0);
    assert_eq!(label(&item), "incomplete", "{item}");
    assert_eq!(item["record"]["cause"]["limit"], "max_states", "{item}");
    assert_eq!(item["accounting"]["limits"]["max_symbolic_states"], 1);
    assert_eq!(item["accounting"]["limits"]["max_states"], 1);
    assert_eq!(item["accounting"]["reached"], json!(["max_states"]));
    assert!(
        item["accounting"]["limits"]
            .get("max_certificate_bytes")
            .is_none(),
        "no proof checker ran after search stopped: {item}"
    );
}

/// FR-852-AC-5: EN-6 advertises the three state-graph forms.
#[trace("TC-2412", "FR-852-AC-5")]
#[test]
fn en_6_advertises_the_state_graph_forms() {
    use fsl_route::StateGraphFormKind;
    let engines = fsl_analyze::analyze::Engines::fsl().expect("the layer-A engines register");
    let en6 = engines
        .registrations()
        .find(|descriptor| descriptor.id().as_str() == "en-6")
        .expect("en-6 registers");
    for form in [
        StateGraphFormKind::Possible,
        StateGraphFormKind::AlwaysPossible,
        StateGraphFormKind::UniquePath,
    ] {
        assert!(en6.state_graph_forms().contains(&form), "{form:?}");
    }
}

/// FR-852-AC-6: with `options.method` `digital-clocks` the closed `Rpc`
/// subject's state-graph items settle on `en-1` over the digitized subject,
/// the proof with basis `exhaustive`; EN-1 lists the forms.
#[trace("TC-2412", "FR-852-AC-6")]
#[trace("FR-289-AC-3")]
#[trace("TC-2412", "FSpec-FR-712-AC-4")]
#[test]
fn digital_clocks_decide_timed_state_graph_items_on_en_1() {
    let run = run(
        "timed-sg-digital",
        true,
        json!([
            {"claim": "ReplyPossible", "options": {"method": "digital-clocks"}},
            {"claim": "LatePossible", "options": {"method": "digital-clocks"}}
        ]),
    );
    let proved = run.item(0);
    assert_eq!(label(&proved), "proved", "{proved}");
    assert_eq!(proved["record"]["backend"], "en-1", "{proved}");
    assert_eq!(proved["record"]["basis"]["type"], "exhaustive", "{proved}");
    assert_eq!(proved["record"]["certification"], "uncertified", "{proved}");
    let evidence = &proved["record"]["evidence"];
    assert_eq!(evidence["arm"], "witness", "{proved}");
    let paths = evidence["paths"].as_array().expect("witness paths");
    assert!(!paths.is_empty(), "{proved}");
    assert!(
        paths.iter().all(|entry| {
            entry["path"]["steps"]
                .as_array()
                .is_some_and(|steps| steps.iter().all(|step| step["delay"]["denominator"] == "1"))
        }),
        "digital-clock witnesses use integral delays: {proved}"
    );
    let refuted = run.item(1);
    assert_eq!(label(&refuted), "refuted", "{refuted}");
    assert_eq!(refuted["record"]["backend"], "en-1", "{refuted}");
    assert_eq!(refuted["replay"]["reproduced"], true, "{refuted}");

    let engines = fsl_analyze::analyze::Engines::fsl().expect("the layer-A engines register");
    let en1 = engines
        .registrations()
        .find(|descriptor| descriptor.id().as_str() == "en-1")
        .expect("en-1 registers");
    assert_eq!(en1.state_graph_forms().len(), 3);
}

/// `item` is EN-1's decline of the state-graph claim `declared` in `unit`,
/// carrying `rule` and the declaration's span, with no search.
fn assert_not_digitisable(item: &Value, unit: &str, declared: &str, rule: &str) {
    let start = unit.find(declared).expect("the claim is declared");
    assert_eq!(label(item), "declined", "{item}");
    assert_eq!(item["record"]["backend"], "en-1", "{item}");
    assert_eq!(item["record"]["settled_by"], "result", "{item}");
    assert_eq!(item["record"]["cause"]["kind"], "invalid-input", "{item}");
    assert_eq!(
        item["record"]["diagnostic"],
        json!({"code": "invalid_runtime_input", "cause": "invalid-value",
            "detail": {"not_digitisable": {"rule": rule,
                "span": {"start": start, "end": start + declared.len()}}}}),
        "{item}"
    );
    assert!(item.get("exploration").is_none(), "no search runs: {item}");
}

const BACK_TO_IDLE: &str = "always possible BackToIdle using v over (c: M::Call) { c.phase = 0 }";
const ONE_REPLY: &str =
    "unique path OneReply using v over (c: M::Call) from (c.phase = 0) to (c.phase = 2);";

/// FR-243-AC-6, TC-2412 step 7: with `options.method` `digital-clocks`,
/// `always possible` and `unique path` are declined naming the form, whatever
/// their verdict, and no search runs.
#[trace("TC-2412", "FR-243-AC-6")]
#[test]
fn digital_clocks_decline_always_possible_and_unique_path() {
    let method = json!({"method": "digital-clocks"});
    for (name, reset) in [
        ("timed-sg-digital-forms", true),
        ("timed-sg-digital-forms-no-reset", false),
    ] {
        let run = run(
            name,
            reset,
            json!([
                {"claim": "BackToIdle", "options": method.clone()},
                {"claim": "OneReply", "options": method.clone()}
            ]),
        );
        let unit = unit(reset);
        assert_not_digitisable(&run.item(0), &unit, BACK_TO_IDLE, "always-possible");
        assert_not_digitisable(&run.item(1), &unit, ONE_REPLY, "unique-path");
    }
}

/// FR-243-AC-6, TC-2412 step 8: `first` runs at a time `t` in [0, 1] ms and
/// resets `x`; `y` reads the time. From phase 1, `zero` needs `t = 0` and
/// `one` needs `t = 1`, so only a fractional `t` is trapped, which no
/// integer-clock reading visits. EN-1 declines both forms instead of proving
/// them.
#[trace("TC-2412", "FR-243-AC-6")]
#[test]
fn digital_clocks_decline_the_forms_over_a_fractional_trap() {
    let always = "always possible Done using v over (c: M::Call) { c.phase >= 2 }";
    let unique = "unique path Done using v over (c: M::Call) from (c.phase = 1) to (c.phase >= 2);";
    for (name, declared, rule) in [
        ("timed-sg-fraction-trap", always, "always-possible"),
        ("timed-sg-fraction-unique", unique, "unique-path"),
    ] {
        let body = format!(
            "{}\
             pre First using v on M::Call::first {{ self.phase = 0 }}\n\
             post FirstDone using v on M::Call::first {{ self.phase = 1 and self.x = 0 ms }}\n\
             pre Zero using v on M::Call::zero {{ self.phase = 1 and self.y >= 2 ms and self.x >= 2 ms }}\n\
             post ZeroDone using v on M::Call::zero {{ self.phase = 2 }}\n\
             pre One using v on M::Call::one {{ self.phase = 1 and self.y >= 2 ms and self.x <= 1 ms }}\n\
             post OneDone using v on M::Call::one {{ self.phase = 3 }}\n\
             time invariant Early when {{ self.phase = 0 }} {{ self.y <= 1 ms }}\n\
             time invariant Late when {{ self.phase = 1 }} {{ self.y <= 2 ms }}\n\
             {declared}\n",
            crate::timed_world::DENSE,
        );
        let unit = crate::timed_world::unit_text(
            crate::timed_world::PACKAGE,
            crate::zone_search::TIMED,
            &body,
        );
        let document = crate::timed_world::document(
            &["x", "y"],
            &[
                ("first", &["phase", "x"]),
                ("zero", &["phase"]),
                ("one", &["phase"]),
            ],
        );
        let run = analyze(&request_over(
            &Workspace::new(name),
            &unit,
            &document,
            &[rpc_snapshot()],
            json!({"items": [{"claim": "Done", "options": {"method": "digital-clocks"}}]}),
        ));
        assert_not_digitisable(&run.item(0), &unit, declared, rule);
    }
}

/// FR-852-AC-9 and FR-852-AC-13: both timed state-graph routes settle an
/// undefined reachable reset guard as the first undefined-evaluation
/// refutation, including when `possible` has a witness.
#[trace("TC-2412", "FR-852-AC-9")]
#[trace("TC-2412", "FR-852-AC-13")]
#[trace("TC-2412", "FR-852-AC-8")]
#[trace("TC-2412", "FR-852-AC-12")]
#[trace("TC-2412", "FR-852-AC-17")]
#[trace("TC-2412", "FR-852-AC-25")]
#[test]
fn timed_state_graph_routes_refute_an_undefined_guard() {
    let guard = "q(2 - self.phase) >= 0";
    let mut source = unit(true)
        .replace(
            "not self.inflight and (self.phase = 2 or self.phase = 3)",
            guard,
        )
        .replacen(
            "pre SendIdle",
            "function q using v(x: Integer): Integer pure { 6 mod x }\npre SendIdle",
            1,
        )
        .replacen(
            "model M = ",
            "profile d = \"filament.value.integer-division.truncating/v1\";\nmodel M = ",
            1,
        );
    source.push_str(
        "\npossible Never using v over (c: M::Call) { false }\n\
         possible UndefinedTarget using v over (c: M::Call) { q(2 - c.phase) >= 0 }\n\
         unique path UndefinedUnique using v over (c: M::Call) from (c.phase = 2) to (c.phase = 2);\n",
    );
    let body = source
        .split_once("model M = \"test/timed\";\n")
        .map(|(_, body)| body)
        .expect("the timed fixture has a model declaration");
    let world = crate::timed_world::world_with_mode(
        &crate::zone_search::rpc_document(),
        &format!(
            "{}profile d = \"filament.value.integer-division.truncating/v1\";\n",
            crate::zone_search::TIMED
        ),
        body,
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    assert!(
        String::from_utf8_lossy(&world.extra.unit).contains("q(2 - self.phase) >= 0"),
        "the checked fixture carries the undefined guard: {}",
        String::from_utf8_lossy(&world.extra.unit)
    );
    let system = world.system();
    let timed = fsl_eval::simulation::model::TimedSystem::new(
        &system,
        "M",
        &crate::route::TestRoot::new().exec(),
    )
    .expect("the source selects a timed model");
    let zones = fsl_analyze::zone_check::explore_timed_state_graph(
        &timed,
        fsl_analyze::zone_check::ZoneCheckLimits::default(),
        &mut crate::route::TestRoot::new().exec(),
    );
    let zones = zones.expect("the zone graph keeps the undefined finding");
    assert_eq!(zones.undefined.len(), 1, "{zones:?}");
    assert_eq!(
        zones.undefined[0].reading.site,
        fsl_eval::simulation::model::TimedSite::Guard {
            clause: "Reset".to_owned()
        }
    );
    assert!(format!("{:?}", zones.undefined[0].reading.cause).contains("DivisionByZero"));
    assert!(zones.undefined[0].reading.transition.is_some(), "{zones:?}");
    assert!(zones.undefined[0].reading.location.is_some(), "{zones:?}");
    let claim = world
        .package
        .checked()
        .state_graph_claims()
        .iter()
        .find(|claim| claim.name() == "ReplyPossible")
        .expect("the source package has the state-graph claim");
    let parameter = claim.over().expect("the claim is over a call");
    let instance = system
        .instances(
            &filament_exact::ValueType::Reference(fixture_declared_type(parameter.object())),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("enumerate claim instances")
        .into_iter()
        .next()
        .expect("one call instance");
    let over = system
        .bound_reference(
            fixture_declared_type(parameter.object()),
            &instance,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the bound reference fits")
        .expect("bind the claim instance");
    let decision = fsl_analyze::zone_check::decide_timed_state_graph(
        &timed,
        &zones,
        claim,
        Some(&over),
        fsl_analyze::zone_check::ZoneCheckLimits::default(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("decide the claim over the graph");
    assert!(
        matches!(
            decision,
            fsl_analyze::zone_check::TimedStateGraphDecision::Undefined { .. }
        ),
        "undefined subject evaluation outranks this claim's graph decision: {decision:?}"
    );
    for name in ["BackToIdle", "UndefinedUnique"] {
        let claim = world
            .package
            .checked()
            .state_graph_claims()
            .iter()
            .find(|claim| claim.name() == name)
            .unwrap_or_else(|| panic!("the source package has the {name} claim"));
        let parameter = claim.over().expect("the claim is over a call");
        let over = system
            .bound_reference(
                fixture_declared_type(parameter.object()),
                &instance,
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("the bound reference fits")
            .expect("bind the claim instance");
        let decision = fsl_analyze::zone_check::decide_timed_state_graph(
            &timed,
            &zones,
            claim,
            Some(&over),
            fsl_analyze::zone_check::ZoneCheckLimits::default(),
            &mut crate::route::TestRoot::new().exec(),
        )
        .unwrap_or_else(|error| panic!("decide {name}: {error:?}"));
        assert!(
            matches!(
                decision,
                fsl_analyze::zone_check::TimedStateGraphDecision::Undefined { .. }
            ),
            "the undefined guard also settles {name}: {decision:?}"
        );
    }
    let never = world
        .package
        .checked()
        .state_graph_claims()
        .iter()
        .find(|claim| claim.name() == "Never")
        .expect("the fixture has an earlier trap claim");
    let never_parameter = never.over().expect("the claim is over a call");
    let never_over = system
        .bound_reference(
            fixture_declared_type(never_parameter.object()),
            &instance,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the bound reference fits")
        .expect("bind the never claim instance");
    let never_decision = fsl_analyze::zone_check::decide_timed_state_graph(
        &timed,
        &zones,
        never,
        Some(&never_over),
        fsl_analyze::zone_check::ZoneCheckLimits::default(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("decide the earlier trap");
    assert!(
        matches!(
            never_decision,
            fsl_analyze::zone_check::TimedStateGraphDecision::Refuted { node: 0, .. }
        ),
        "the initial trap precedes the later undefined node: {never_decision:?}"
    );
    let undefined_target = world
        .package
        .checked()
        .state_graph_claims()
        .iter()
        .find(|claim| claim.name() == "UndefinedTarget")
        .expect("the fixture has a claim predicate undefined at the same node");
    let target_parameter = undefined_target.over().expect("the claim is over a call");
    let target_over = system
        .bound_reference(
            fixture_declared_type(target_parameter.object()),
            &instance,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the bound reference fits")
        .expect("bind the undefined target instance");
    let target_decision = fsl_analyze::zone_check::decide_timed_state_graph(
        &timed,
        &zones,
        undefined_target,
        Some(&target_over),
        fsl_analyze::zone_check::ZoneCheckLimits::default(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("decide the undefined predicate");
    assert!(
        matches!(&target_decision, fsl_analyze::zone_check::TimedStateGraphDecision::Undefined { reading, .. }
            if reading.predicate == Some(filament_checked::model::state_graph::PredicateRole::Target)
                && reading.transition.is_none()),
        "same-node claim predicate undefined takes precedence over the guard: {target_decision:?}"
    );
    assert_eq!(zones.undefined.len(), 1, "{zones:?}");
    let phase_two = zones
        .nodes
        .iter()
        .find(|node| {
            node.state
                .state()
                .populations
                .values()
                .flat_map(|objects| objects.values())
                .flat_map(|object| object.fields.values())
                .any(|value| matches!(&**value, filament_exact::Value::Integer(value) if value.fixture_to_string() == "2"))
        })
        .expect("phase 2 is explored");
    let clocks = fsl_eval::simulation::model::ClockValuation::new(
        (0..timed.places().len())
            .map(|_| fixture_rational(0, 1))
            .collect(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the zero clock valuation fits");
    let phase_two_timed =
        fsl_eval::simulation::model::TimedState::new(phase_two.state.clone(), clocks);
    let expansion = system
        .successors(&phase_two.state, &mut crate::route::TestRoot::new().exec())
        .expect("expand phase two");
    assert!(expansion
        .findings
        .iter()
        .any(|finding| finding.undefined_contract().is_some()));
    let phase_two_steps = timed.steps(&phase_two_timed, &mut crate::route::TestRoot::new().exec());
    assert!(
        matches!(
            phase_two_steps,
            Err(fsl_eval::simulation::model::TimedStop::Undecided(_))
        ),
        "the reset guard has the undefined division: {phase_two_timed:?}; {phase_two_steps:?}"
    );
    assert!(
        zones.nodes.iter().any(|node| {
            node.state
                .state()
                .populations
                .values()
                .flat_map(|objects| objects.values())
                .flat_map(|object| object.fields.values())
                .any(|value| matches!(&**value, filament_exact::Value::Integer(value) if value.fixture_to_string() == "2"))
        }),
        "phase 2 is explored: {zones:?}"
    );
    let digital = fsl_replay::explore_digital_state_graph(
        &timed,
        10_000,
        100_000,
        &mut crate::route::TestRoot::new().exec(),
    );
    let digital = digital.expect("the digital graph keeps the undefined finding");
    assert!(!digital.undefined.is_empty(), "{digital:?}");
    assert!(
        digital.undefined[0].reading.location.is_some(),
        "{digital:?}"
    );
    assert!(
        digital.nodes.iter().any(|node| {
            node.discrete()
                .state()
                .populations
                .values()
                .flat_map(|objects| objects.values())
                .flat_map(|object| object.fields.values())
                .any(|value| matches!(&**value, filament_exact::Value::Integer(value) if value.fixture_to_string() == "2"))
        }),
        "phase 2 is explored: {digital:?}"
    );
}

/// FR-852-AC-10 and FR-852-AC-14: both timed routes retain an undefined
/// `terminal when` reading at the reachable terminal model state.
#[trace("TC-2412", "FR-852-AC-10")]
#[trace("TC-2412", "FR-852-AC-14")]
#[test]
fn timed_state_graph_routes_retain_undefined_terminal_readings() {
    let source = unit(false).replacen(
        "pre SendIdle",
        "function q using v(x: Integer): Integer pure { 6 mod x }\npre SendIdle",
        1,
    ) + "\nterminal Done using v on M when { q(2 - self.phase) >= 0 };\n";
    let body = source
        .split_once("model M = \"test/timed\";\n")
        .map(|(_, body)| body)
        .expect("the timed fixture has a model declaration");
    let world = crate::timed_world::world_with_mode(
        &crate::zone_search::rpc_document(),
        &format!(
            "{}profile d = \"filament.value.integer-division.truncating/v1\";\n",
            crate::zone_search::TIMED
        ),
        body,
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let system = world.system();
    let timed = fsl_eval::simulation::model::TimedSystem::new(
        &system,
        "M",
        &crate::route::TestRoot::new().exec(),
    )
    .expect("the source selects a timed model");
    let zones = fsl_analyze::zone_check::explore_timed_state_graph(
        &timed,
        fsl_analyze::zone_check::ZoneCheckLimits::default(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("zone exploration retains the terminal undefined reading");
    assert!(
        zones.undefined.iter().any(|entry| {
            matches!(
                entry.reading.site,
                fsl_eval::simulation::model::TimedSite::Terminal { .. }
            ) && entry.reading.location.is_some()
                && format!("{:?}", entry.reading.cause).contains("DivisionByZero")
        }),
        "{zones:?}"
    );
    let claim = world
        .package
        .checked()
        .state_graph_claims()
        .iter()
        .find(|claim| claim.name() == "ReplyPossible")
        .expect("the source package has the state-graph claim");
    let parameter = claim.over().expect("the claim is over a call");
    let instance = system
        .instances(
            &filament_exact::ValueType::Reference(fixture_declared_type(parameter.object())),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("enumerate claim instances")
        .into_iter()
        .next()
        .expect("one call instance");
    let over = system
        .bound_reference(
            fixture_declared_type(parameter.object()),
            &instance,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the bound reference fits")
        .expect("bind the claim instance");
    let decision = fsl_analyze::zone_check::decide_timed_state_graph(
        &timed,
        &zones,
        claim,
        Some(&over),
        fsl_analyze::zone_check::ZoneCheckLimits::default(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("decide the claim over terminal undefined evidence");
    assert!(
        matches!(&decision, fsl_analyze::zone_check::TimedStateGraphDecision::Undefined { reading, .. }
            if reading.transition.is_none() && reading.locus.is_some()),
        "{decision:?}"
    );
    let digital = fsl_replay::explore_digital_state_graph(
        &timed,
        10_000,
        100_000,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("digital exploration retains the terminal undefined reading");
    assert!(
        digital.undefined.iter().any(|entry| {
            matches!(
                entry.reading.site,
                fsl_eval::simulation::model::TimedSite::Terminal { .. }
            ) && entry.reading.location.is_some()
                && format!("{:?}", entry.reading.cause).contains("DivisionByZero")
        }),
        "{digital:?}"
    );
}

/// FR-852-AC-11 and FR-852-AC-15: the selected state constraint's undefined
/// reading remains a refutation on both timed graph routes.
#[trace("TC-2412", "FR-852-AC-11")]
#[trace("TC-2412", "FR-852-AC-15")]
#[test]
fn timed_state_graph_routes_refute_an_undefined_state_constraint() {
    let source = unit(true).replacen(
        "pre SendIdle",
        "function q using v(x: Integer): Integer pure { 6 mod x }\n\
         constraint C using v on M::Call at current { q(2 - self.phase) >= 0 }\n\
         pre SendIdle",
        1,
    );
    let body = source
        .split_once("model M = \"test/timed\";\n")
        .map(|(_, body)| body)
        .expect("the timed fixture has a model declaration");
    let world = crate::timed_world::world_with_mode(
        &crate::zone_search::rpc_document(),
        &format!(
            "{}profile d = \"filament.value.integer-division.truncating/v1\";\n",
            crate::zone_search::TIMED
        ),
        body,
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let system = world.system();
    let timed = fsl_eval::simulation::model::TimedSystem::new(
        &system,
        "M",
        &crate::route::TestRoot::new().exec(),
    )
    .expect("the source selects a timed model");
    let zones = fsl_analyze::zone_check::explore_timed_state_graph(
        &timed,
        fsl_analyze::zone_check::ZoneCheckLimits::default(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("zone exploration reaches the undefined constraint state");
    let claim = world
        .package
        .checked()
        .state_graph_claims()
        .iter()
        .find(|claim| claim.name() == "ReplyPossible")
        .expect("the source package has the state-graph claim");
    let parameter = claim.over().expect("the claim is over a call");
    let instance = system
        .instances(
            &filament_exact::ValueType::Reference(fixture_declared_type(parameter.object())),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("enumerate claim instances")
        .into_iter()
        .next()
        .expect("one call instance");
    let over = system
        .bound_reference(
            fixture_declared_type(parameter.object()),
            &instance,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the bound reference fits")
        .expect("bind the claim instance");
    let decision = fsl_analyze::zone_check::decide_timed_state_graph_with_constraint(
        &timed,
        &zones,
        claim,
        Some(&over),
        Some("C"),
        fsl_analyze::zone_check::ZoneCheckLimits::default(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("decide the selected constraint");
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let expected_locus = system
        .state_clause_locus("C", &exec)
        .expect("the source locus fits");
    assert!(
        matches!(&decision, fsl_analyze::zone_check::TimedStateGraphDecision::Undefined { reading, .. }
            if reading.locus == expected_locus
                && format!("{:?}", reading.cause).contains("DivisionByZero")),
        "{decision:?}"
    );
    let digital = fsl_replay::explore_digital_state_graph(
        &timed,
        10_000,
        100_000,
        &mut exec,
    )
    .expect("digital exploration reaches the undefined constraint state");
    assert!(digital.nodes.iter().any(|node| {
        matches!(
            system.constraint_value(node.discrete(), "C", &mut exec),
            Ok(fsl_eval::simulation::ConstraintValue::Undefined { .. })
        )
    }));
}

/// FR-243: EN-1 refuses an open timed state-graph subject before search.
#[trace("TC-2412", "FR-852-AC-6")]
#[test]
fn digital_clocks_decline_a_strict_timed_subject() {
    let strict = unit(true).replace(
        "self.inflight and self.x >= 1 ms",
        "self.inflight and self.x > 1 ms",
    );
    let run = analyze(&request_over(
        &Workspace::new("timed-sg-digital-strict"),
        &strict,
        &crate::zone_search::rpc_document(),
        &[rpc_snapshot()],
        json!({"items": [{"claim": "ReplyPossible",
            "options": {"method": "digital-clocks"}}]}),
    ));
    let item = run.item(0);
    assert_eq!(label(&item), "declined", "{item}");
    assert_eq!(item["record"]["backend"], "en-1", "{item}");
    assert_eq!(item["record"]["settled_by"], "result", "{item}");
    assert!(
        item["record"]
            .to_string()
            .contains("strict-clock-constraint"),
        "{item}"
    );
    assert!(item.get("exploration").is_none(), "no search runs: {item}");
}

#[trace("TC-2412", "FR-243-AC-4", "FR-230-AC-69")]
#[test]
fn digital_clocks_name_the_whole_selected_strict_constraint() {
    use crate::timed_world::{ident, timers_document, unit_text, PACKAGE};

    const CONSTRAINT: &str = "self.ts[0].ys[1] > 1 ms";
    let unit = unit_text(
        PACKAGE,
        crate::zone_search::TIMED,
        &format!(
            "dimension Time;\nunit ms : Time = rational(1, 1);\ntime M dense unit ms;\n\
             pre Ready using v on M::Call::advance {{ size(self.ts) >= 1 and \
                 size(self.ts[0].ys) >= 2 and {CONSTRAINT} }}\n\
             possible Reaches using v over (c: M::Call) {{ c.phase = 1 }}\n"
        ),
    );
    let mut domain: Value = serde_json::from_slice(&timers_document(3, &[("advance", &["phase"])]))
        .expect("the Timer domain");
    let timer = &ident("Timer");
    let fields = domain["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|ty| ty["identity"] == *timer)
        .expect("the Timer declaration")["fields"]
        .as_array_mut()
        .unwrap();
    let mut ys = fields[0].clone();
    let ys_id = ident("Timer/ys");
    ys["name"] = json!("ys");
    ys["identity"] = json!(ys_id);
    ys["origin"]["generated"]["generatorIdentity"] = json!(ys_id);
    ys["origin"]["generated"]["inputIdentities"] = json!([ys_id]);
    ys["multiplicity"] = json!({"lower": 0, "upper": 2, "ordered": true, "unique": false});
    fields.push(ys);

    let mut snapshot: Value =
        serde_json::from_slice(&rpc_snapshot()).expect("the initial snapshot");
    let shell = json!({"tuple": {"type": "ix://filament/native/Clock", "components": []}});
    snapshot["populations"][0]["objects"][0]["fields"]["ts"] = json!({
        "sequence": [{"record": {"type": timer, "fields": {
            "n": {"integer": "0"}, "ys": {"sequence": [shell, shell]}
        }}}]
    });
    let ws = Workspace::new("timed-sg-digital-strict-selection");
    let request_path = request_over(
        &ws,
        &unit,
        &serde_json::to_vec(&domain).unwrap(),
        &[serde_json::to_vec(&snapshot).unwrap()],
        json!({"items": [{"claim": "Reaches", "options": {"method": "digital-clocks"}}]}),
    );
    let item = analyze(&request_path).item(0);
    let start = unit.find(CONSTRAINT).expect("the authored comparison");
    assert_eq!(label(&item), "declined", "{item}");
    assert_eq!(item["record"]["backend"], "en-1", "{item}");
    assert_eq!(item["record"]["settled_by"], "result", "{item}");
    assert_eq!(item["record"]["cause"]["kind"], "invalid-input", "{item}");
    assert_eq!(
        item["record"]["diagnostic"],
        json!({"code": "invalid_runtime_input", "cause": "strict-clock-constraint",
            "detail": {"strict_constraint": {"start": start, "end": start + CONSTRAINT.len()}}}),
        "{item}"
    );
    assert!(item.get("exploration").is_none(), "no search runs: {item}");
}

/// FR-125: timed state-graph items settle NoInstance or NoInitialState
/// before exploring, through either timed route.
#[trace("TC-2412")]
#[trace("FSpec-FR-125-AC-7")]
#[test]
fn timed_state_graph_items_report_empty_instance_and_initial_causes() {
    for options in [json!({}), json!({"method": "digital-clocks"})] {
        let empty_universe = analyze(&request_over(
            &Workspace::new("timed-sg-no-instance"),
            &unit(true),
            &crate::zone_search::rpc_document(),
            &[rpc_empty_snapshot()],
            json!({"items": [{"claim": "ReplyPossible", "options": options.clone()}]}),
        ));
        let item = empty_universe.item(0);
        assert_eq!(label(&item), "inconclusive", "{item}");
        assert_eq!(item["record"]["cause"]["kind"], "no-instance", "{item}");
        assert_eq!(item["exploration"]["states"], "0", "{item}");

        let start = json!({"authority": "test", "identity": "s0"});
        let no_initial = analyze(&request_over(
            &Workspace::new("timed-sg-no-initial"),
            &unit(true),
            &crate::zone_search::rpc_document(),
            &[rpc_snapshot()],
            json!({"items": [{"claim": "ReplyPossible", "options": options}],
                "subject": {"initial_states": [], "universes": [start], "proof_bounds": []}}),
        ));
        let item = no_initial.item(0);
        assert_eq!(label(&item), "inconclusive", "{item}");
        assert_eq!(
            item["record"]["cause"]["kind"], "no-initial-state",
            "{item}"
        );
        assert_eq!(item["exploration"]["states"], "0", "{item}");
    }
}

/// The Zeno-only `Rpc` variant of FR-244-AC-7: the time invariant
/// `x <= 0 ms` holds at every state and `reply` needs `x >= 0 ms`, so no
/// positive delay is ever admissible and the only infinite path is the
/// zero-delay `send`, `reply`, `reset` cycle.
fn zeno_only_unit() -> String {
    let claims = format!(
        "{CLAIMS}possible Replied using v over (c: M::Call) {{ c.phase = 2 }}\n\
         temporal NoLateReply using tt over (c: M::Call) clock \"model-time\" on origin \
         {{ always holds(not c.late) }}\n"
    );
    let text = crate::analyze_family_support::rpc_unit_with(4, ">= 0", ">=", &claims);
    // FR-244-AC-7 names the possible claim `Replied`; this fixture gives the
    // unit's `post Replied` clause another name so the two do not clash.
    let renamed = text.replace("post Replied using", "post ReplyEffect using");
    assert_ne!(renamed, text, "the unit declares `post Replied`");
    let zeno = renamed.replace(
        "time invariant ServerDeadline when { self.inflight } { self.x <= 3 ms }",
        "time invariant ServerDeadline when { true } { self.x <= 0 ms }",
    );
    assert_ne!(zeno, renamed, "the unit declares the server deadline");
    zeno
}

/// FR-244-AC-7, FR-245-AC-11: a state-graph item's certificate certifies the
/// reachable timed graph with no `admitted` witness and is accepted over a
/// Zeno-only graph; a temporal claim over the same subject still settles
/// `NoAdmittedBehaviour` (negative: its witness requirement stays).
#[trace("TC-3030", "FR-244-AC-7")]
#[trace("TC-3030", "FR-245-AC-11")]
#[test]
fn a_state_graph_certificate_over_a_zeno_only_graph_needs_no_divergence_witness() {
    let unit = zeno_only_unit();
    assert!(unit.contains("when { true } { self.x <= 0 ms }"), "{unit}");
    let ws = Workspace::new("timed-sg-zeno-certificate");
    let run = analyze(&request_over(
        &ws,
        &unit,
        &crate::zone_search::rpc_document(),
        &[rpc_snapshot()],
        json!({"items": [
            {"claim": "Replied"},
            {"claim": "BackToIdle"},
            {"claim": "NoLateReply"}
        ]}),
    ));
    for index in [0, 1] {
        let item = run.item(index);
        assert_eq!(label(&item), "proved", "{item}");
        assert_eq!(item["certificate"]["accepted"], true, "{item}");
        assert_eq!(item["record"]["certification"], "certified", "{item}");
        assert!(
            item["certificate"]["document"].get("admitted").is_none(),
            "a state-graph certificate carries no admitted witness: {item}"
        );
    }
    assert!(
        run.item(1)["certificate"]["document"]["state_graph"]["ef_nodes"]
            .as_array()
            .is_some_and(|nodes| !nodes.is_empty()),
        "{}",
        run.item(1)
    );
    let temporal = run.item(2);
    assert_eq!(label(&temporal), "inconclusive", "{temporal}");
    assert!(
        temporal.to_string().contains("no-admitted-behaviour"),
        "{temporal}"
    );
    assert!(temporal["certificate"].is_null(), "{temporal}");
}

/// The document item `analyze` writes for `item` over a timed subject whose
/// object types the unit declares: `Derived` extends `Base` and the base
/// population holds `c` as a `Derived`, so a binding of `over (c: Base)` has
/// an admitted type other than its declared type. A domain package declaring
/// both types cannot name one of them as its time source, and the `analyze`
/// request reader names no population of a unit's own, so the binding is
/// given directly. The selected domain package holds no object.
fn settle_over_base(claim: &str, item: fsl_analyze::analyze::document::ItemSelection) -> Value {
    let limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let (document, _) = settle_over_base_with(claim, item, limits, false).expect("a settled run");
    document["items"][0].clone()
}

/// [`settle_over_base`] under `limits`, the whole document or the refusal;
/// `stated` hands the run the item as the caller stated it.
fn settle_over_base_with(
    claim: &str,
    item: fsl_analyze::analyze::document::ItemSelection,
    limits: fsl_analyze::analyze::AnalyzeLimits,
    stated: bool,
) -> Result<(Value, u8), fsl_analyze::analyze::document::AnalyzeDocumentError> {
    use crate::timed_world::{world_over, DENSE};
    use fsl_analyze::analyze::document::{
        analyze_document, resolve_items, AnalyzeRun, SubjectSelection,
    };
    use fsl_analyze::analyze::{Engines, SourceProvision, SubjectBinding};
    use fsl_eval::simulation::model::PopulationUniverse;
    use fsl_semantics::model::domain_package::DomainPackageRecord;
    use fsl_semantics::model::observation::document_reference;

    let world = world_over(
        &crate::zone_search::rpc_document(),
        crate::zone_search::TIMED,
        &format!(
            "{DENSE}\
             time Base dense unit ms;\n\
             object Base {{ x: Clock; population bases; }}\n\
             object Derived extends Base {{ }}\n\
             {claim}"
        ),
        &[],
    );
    let bases = world
        .package
        .checker_record()
        .source_packages()
        .iter()
        .flat_map(|source| &source.records)
        .find_map(|record| match record {
            DomainPackageRecord::Population(population) => Some(population.key.clone()),
            _ => None,
        })
        .expect("the unit declares one population");
    let mut snapshot: Value = serde_json::from_slice(
        world
            .documents
            .snapshots
            .values()
            .next()
            .expect("one snapshot"),
    )
    .expect("snapshot JSON");
    snapshot["populations"]
        .as_array_mut()
        .expect("snapshot populations")
        .push(json!({"population": "bases", "complete": true,
            "objects": [{"key": "c", "type": "Derived", "fields": {}}]}));
    let bytes = snapshot.to_string().into_bytes();
    let snapshots = std::collections::BTreeMap::from([(
        document_reference(&bytes).expect("a document names itself"),
        bytes,
    )]);
    let request = world.request();
    let mut universes = request.universes.clone();
    universes.push(PopulationUniverse {
        population: bases,
        keys: vec!["c".to_owned()],
    });
    let binding = SubjectBinding {
        universe_selectors: Vec::new(),
        packages: request.packages,
        snapshots: &snapshots,
        initial: request.initial.clone(),
        universes,
    };
    let engines = Engines::fsl().expect("the manifests register");
    let mut registry = fsl_route::Registry::new();
    for descriptor in engines.registrations() {
        registry
            .register(descriptor.clone())
            .expect("a unique backend");
    }
    let selections = vec![item];
    let source = world.package.checker_record().source().clone();
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let items = resolve_items(
        &world.package,
        &SubjectSelection::default_over(&snapshots),
        Some(&selections),
        &registry,
        std::slice::from_ref(&source),
        &binding,
        &limits,
        &mut exec,
    );
    analyze_document(
        AnalyzeRun {
            source_observation: None,
            selections: if stated { &selections } else { &[] },
            package: &world.package,
            binding,
            provision: SourceProvision::single(&source, &world.extra.unit),
            items,
            engines: &engines,
            limits,
            certification: Default::default(),
            invocation: None,
        },
        &crate::analyze_cli_support::Fr290,
        &Cancel::new(),
    )
}

/// FR-125 "Instancing"'s written binding of the held `Derived` under `c` for
/// a parameter of type `Base`: `Base`'s universe, the admitted type `Derived`
/// and the key.
fn the_admitted_derived() -> Value {
    json!({
        "identity": "c",
        "object_type": {
            "original": {"node": "ix://source/package/Derived", "package": "source/package"},
            "owner_effective_type": null
        },
        "type": "reference",
        "universe": {
            "ordinal": 0,
            "package": "source/package",
            "path": ["model", "object_type", "ix://source/package/Base"]
        }
    })
}

/// QSL-3553 (FR-255-AC-25): the library path refuses a timed item that states
/// `temporal.limits.max_states` when the caller also set
/// `zone_check.max_symbolic_states`, as the command does, and with the same
/// item position and setting.
#[trace("FR-255-AC-25")]
#[test]
fn the_library_refuses_a_timed_item_limit_the_caller_also_set() {
    use fsl_analyze::analyze::document::AnalyzeDocumentError;
    use fsl_analyze::analyze::{AnalyzeLimits, AnalyzeRefusal, DeadlineSupply};
    let item = ItemSelection {
        claim: Some("AnyBase".to_owned()),
        temporal: Some(fsl_analyze::analyze::document::TemporalSelection {
            limits: Some(fsl_analyze::analyze::document::TemporalLimitsSelection {
                max_states: std::num::NonZeroU64::new(2),
                ..Default::default()
            }),
            ..Default::default()
        }),
        ..ItemSelection::default()
    };
    let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    assert!(limits
        .engines
        .set(fsl_foundation::Setting::ZoneCheckMaxSymbolicStates, 5));
    let refused = settle_over_base_with(BASE_POSSIBLE, item, limits, true)
        .expect_err("the item and the caller state one bound twice");
    let (position, setting) = match refused {
        AnalyzeDocumentError::Refused(refusal) => match *refusal {
            AnalyzeRefusal::EngineConflict { position, setting } => (position, setting),
            other => panic!("an engine conflict, not {other:?}"),
        },
        other => panic!("an engine conflict, not {other:?}"),
    };
    assert_eq!(position, 0);
    assert_eq!(setting, fsl_foundation::Setting::ZoneCheckMaxSymbolicStates);
    // The caller's bound alone, or the item's alone, settles.
    let mut caller_only = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    caller_only
        .engines
        .set(fsl_foundation::Setting::ZoneCheckMaxSymbolicStates, 5);
    settle_over_base_with(
        BASE_POSSIBLE,
        ItemSelection {
            claim: Some("AnyBase".to_owned()),
            ..ItemSelection::default()
        },
        caller_only,
        true,
    )
    .expect("a caller bound alone settles");
}

const BASE_POSSIBLE: &str = "possible AnyBase using v over (c: Base) { true }\n";

/// FR-125 "Instancing": the zone route's state-graph evidence of
/// `over (c: Base)` names the admitted `Derived`, and its replay and zone
/// certificate accept that binding.
#[trace("TC-520")]
#[test]
fn zone_state_graph_evidence_binds_the_admitted_member_type() {
    let item = settle_over_base(
        BASE_POSSIBLE,
        ItemSelection {
            claim: Some("AnyBase".to_owned()),
            ..ItemSelection::default()
        },
    );
    assert_eq!(label(&item), "proved", "{item}");
    assert_eq!(item["record"]["backend"], "en-6", "{item}");
    assert_eq!(item["certificate"]["accepted"], true, "{item}");
    assert_eq!(
        item["record"]["evidence"]["instance"],
        json!({
            "type": "instance",
            "parameter": "c",
            "key": crate::model_instances::typed_key(the_admitted_derived())
        }),
        "{item}"
    );
}

/// FR-125 "Instancing": the digital-clocks route's state-graph evidence of
/// `over (c: Base)` names the admitted `Derived`, and its replay accepts that
/// binding.
#[trace("TC-520")]
#[test]
fn digital_state_graph_evidence_binds_the_admitted_member_type() {
    let item = settle_over_base(
        BASE_POSSIBLE,
        ItemSelection {
            claim: Some("AnyBase".to_owned()),
            options: Some(std::collections::BTreeMap::from([(
                "method".to_owned(),
                "digital-clocks".to_owned(),
            )])),
            ..ItemSelection::default()
        },
    );
    assert_eq!(label(&item), "proved", "{item}");
    assert_eq!(item["record"]["backend"], "en-1", "{item}");
    assert_eq!(
        item["record"]["evidence"]["instance"],
        json!({
            "type": "instance",
            "parameter": "c",
            "key": crate::model_instances::typed_key(the_admitted_derived())
        }),
        "{item}"
    );
}

/// FR-125 "Instancing": a refuted zone temporal `over_binding` of
/// `over (c: Base)` names the admitted `Derived`.
#[trace("TC-520", "FR-125-AC-9")]
#[test]
fn a_zone_temporal_over_binding_names_the_admitted_member_type() {
    let item = settle_over_base(
        "temporal NeverBase using tt over (c: Base) clock \"model-time\" on origin \
            { always holds(false) }\n",
        ItemSelection {
            claim: Some("NeverBase".to_owned()),
            ..ItemSelection::default()
        },
    );
    assert_eq!(label(&item), "refuted", "{item}");
    assert_eq!(item["record"]["backend"], "en-6", "{item}");
    assert_eq!(
        item["counterexample"]["over_binding"],
        // FSpec FR-181: the UTF-8 byte of the key `c`.
        crate::model_instances::with_identity(the_admitted_derived(), "63"),
        "{item}"
    );
}

const PHASE_OPS: [(&str, &[&str]); 3] = [
    ("first", &["phase", "x"]),
    ("zero", &["phase"]),
    ("one", &["phase"]),
];

/// The declarations of the trap subject. `first` runs at a time `t` in
/// [0, 1] ms and resets `x`; `y` reads the time. Phase 1 ends by `y = 2 ms`,
/// where `zero` needs `x >= 2 ms` (`t` is 0) and `one` has the guard
/// `one_guard`; there `x` reads `2 ms - t`.
fn trap_body(one_guard: &str, claim: &str) -> String {
    format!(
        "{}\
         pre First using v on M::Call::first {{ self.phase = 0 }}\n\
         post FirstDone using v on M::Call::first {{ self.phase = 1 and self.x = 0 ms }}\n\
         pre Zero using v on M::Call::zero {{ self.phase = 1 and self.y >= 2 ms and self.x >= 2 ms }}\n\
         post ZeroDone using v on M::Call::zero {{ self.phase = 2 }}\n\
         pre One using v on M::Call::one {{ self.phase = 1 and {one_guard} }}\n\
         post OneDone using v on M::Call::one {{ self.phase = 3 }}\n\
         time invariant Early when {{ self.phase = 0 }} {{ self.y <= 1 ms }}\n\
         time invariant Late when {{ self.phase = 1 }} {{ self.y <= 2 ms }}\n\
         {claim}\n",
        crate::timed_world::DENSE,
    )
}

/// `analyze` of the claim `Done` over a dense subject of `body`.
fn timed_run(
    name: &str,
    body: &str,
    clocks: &[&str],
    ops: &[(&str, &[&str])],
    items: Value,
) -> Run {
    let unit =
        crate::timed_world::unit_text(crate::timed_world::PACKAGE, crate::zone_search::TIMED, body);
    analyze(&request_over(
        &Workspace::new(name),
        &unit,
        &crate::timed_world::document(clocks, ops),
        &[rpc_snapshot()],
        json!({"items": items}),
    ))
}

fn trapped_with(name: &str, one_guard: &str, claim: &str) -> Value {
    let run = timed_run(
        name,
        &trap_body(one_guard, claim),
        &["x", "y"],
        &PHASE_OPS,
        json!([{"claim": "Done"}]),
    );
    let item = run.item(0);
    assert_eq!(item["record"]["backend"], "en-6", "{item}");
    item
}

const ALWAYS_DONE: &str = "always possible Done using v over (c: M::Call) { c.phase >= 2 }";
const UNIQUE_DONE: &str =
    "unique path Done using v over (c: M::Call) from (c.phase = 1) to (c.phase >= 2);";
const POSSIBLE_THREE: &str = "possible Done using v over (c: M::Call) { c.phase = 3 }";

fn assert_refuted_and_replayed(item: &Value) {
    assert_eq!(label(item), "refuted", "{item}");
    assert_eq!(item["replay"]["reproduced"], true, "{item}");
    assert_eq!(item["certificate"]["accepted"], false, "{item}");
}

fn assert_proved_and_certified(item: &Value) {
    assert_eq!(label(item), "proved", "{item}");
    assert_eq!(item["certificate"]["accepted"], true, "{item}");
}

/// With `one` never enabled, every `first` after time 0 leaves a reachable
/// state from which no run reaches phase 2, so the claim is false.
#[trace("TC-2412", "FR-852-AC-32")]
#[trace("TC-2412", "FSpec-FR-712-AC-10")]
#[test]
fn zones_refute_always_possible_when_part_of_a_zone_is_trapped() {
    let item = trapped_with("timed-sg-part-zone-trap", "false", ALWAYS_DONE);
    assert_refuted_and_replayed(&item);
}

/// `unique path` counts the ways from every reachable `X` state: a trapped
/// state has none, so the claim is false although every other state has one.
#[trace("TC-2412", "FR-852-AC-32")]
#[trace("TC-2412", "FSpec-FR-712-AC-10")]
#[test]
fn zones_refute_unique_path_when_part_of_a_zone_has_no_path() {
    let item = trapped_with("timed-sg-part-zone-unique", "false", UNIQUE_DONE);
    assert_refuted_and_replayed(&item);
}

/// `zero` takes `t = 0` and `one` exactly the other times, so every state has
/// a way, and one way, although two steps leave the node of phase 1.
#[trace("TC-2412", "FR-852-AC-32")]
#[trace("TC-2412", "FSpec-FR-712-AC-10")]
#[test]
fn zones_prove_over_steps_that_split_a_zone_between_them() {
    let guard = "self.y >= 2 ms and self.x < 2 ms";
    assert_proved_and_certified(&trapped_with("timed-sg-split-always", guard, ALWAYS_DONE));
    assert_proved_and_certified(&trapped_with("timed-sg-split-unique", guard, UNIQUE_DONE));
}

/// At `t = 0` both `zero` and `one` run: two sequences from one state.
#[trace("TC-2412", "FR-852-AC-32")]
#[trace("TC-2412", "FSpec-FR-712-AC-10")]
#[test]
fn zones_refute_unique_path_with_two_sequences_from_part_of_a_zone() {
    let item = trapped_with(
        "timed-sg-split-overlap",
        "self.y >= 2 ms and self.x <= 2 ms",
        UNIQUE_DONE,
    );
    assert_refuted_and_replayed(&item);
}

/// `one` takes `t` strictly inside (0, 1) ms only, so the one time `t = 1`
/// is trapped: a strict bound's boundary.
#[trace("TC-2412", "FR-852-AC-32")]
#[trace("TC-2412", "FSpec-FR-712-AC-10")]
#[test]
fn zones_refute_when_only_a_strict_boundary_is_trapped() {
    let guard = "self.y >= 2 ms and self.x < 2 ms and self.x > 1 ms";
    assert_refuted_and_replayed(&trapped_with("timed-sg-edge-always", guard, ALWAYS_DONE));
    assert_refuted_and_replayed(&trapped_with("timed-sg-edge-unique", guard, UNIQUE_DONE));
}

/// TC-2412 step 8's subject on EN-6: with `first` strictly between 0 and
/// 1 ms, neither `zero` nor `one` is ever taken, so both claims are false.
#[trace("TC-2412", "FR-852-AC-32")]
#[trace("TC-2412", "FSpec-FR-712-AC-10")]
#[test]
fn zones_refute_the_trap_between_two_integer_times() {
    let guard = "self.y >= 2 ms and self.x <= 1 ms";
    assert_refuted_and_replayed(&trapped_with(
        "timed-sg-fraction-always",
        guard,
        ALWAYS_DONE,
    ));
    assert_refuted_and_replayed(&trapped_with(
        "timed-sg-fraction-unique",
        guard,
        UNIQUE_DONE,
    ));
}

/// One step through two overlapping guard parts is one transition sequence.
#[trace("TC-2412", "FR-852-AC-32")]
#[trace("TC-2412", "FSpec-FR-712-AC-10")]
#[test]
fn zones_count_one_sequence_for_a_step_through_two_guard_parts() {
    let item = trapped_with(
        "timed-sg-two-parts",
        "self.y >= 2 ms and self.x < 2 ms and (self.x <= 1 ms or self.x >= 1 ms)",
        UNIQUE_DONE,
    );
    assert_proved_and_certified(&item);
}

/// `possible` is read from the initial state alone: phase 3 is reachable
/// when `one` can run and not when it never can.
#[trace("TC-2412", "FR-852-AC-32")]
#[trace("TC-2412", "FSpec-FR-712-AC-10")]
#[test]
fn zones_decide_possible_from_the_initial_valuation() {
    let never = trapped_with("timed-sg-possible-never", "false", POSSIBLE_THREE);
    assert_eq!(label(&never), "refuted", "{never}");
    let some = trapped_with(
        "timed-sg-possible-some",
        "self.y >= 2 ms and self.x <= 1 ms",
        POSSIBLE_THREE,
    );
    assert_proved_and_certified(&some);
}

/// `renew` leaves `x` behind the time, where `finish`'s lower bound is out of
/// reach before phase 1 ends. The aLU simulation covers that state by
/// `keep`'s and would hide it.
#[trace("TC-2412", "FR-852-AC-32")]
#[trace("TC-2412", "FSpec-FR-712-AC-10")]
#[test]
fn zones_refute_a_trap_that_lower_bound_coverage_would_hide() {
    let body = format!(
        "{}\
         pre Keep using v on M::Call::keep {{ self.phase = 0 }}\n\
         post KeepDone using v on M::Call::keep {{ self.phase = 1 }}\n\
         pre Renew using v on M::Call::renew {{ self.phase = 0 }}\n\
         post RenewDone using v on M::Call::renew {{ self.phase = 1 and self.x = 0 ms }}\n\
         pre Finish using v on M::Call::finish {{ self.phase = 1 and self.x >= 2 ms }}\n\
         post FinishDone using v on M::Call::finish {{ self.phase = 2 }}\n\
         time invariant Early when {{ self.phase = 0 }} {{ self.y <= 1 ms }}\n\
         time invariant Late when {{ self.phase = 1 }} {{ self.y <= 2 ms }}\n\
         {ALWAYS_DONE}\n",
        crate::timed_world::DENSE,
    );
    let run = timed_run(
        "timed-sg-lower-cover",
        &body,
        &["x", "y"],
        &[
            ("keep", &["phase"]),
            ("renew", &["phase", "x"]),
            ("finish", &["phase"]),
        ],
        json!([{"claim": "Done"}]),
    );
    assert_refuted_and_replayed(&run.item(0));
}

/// `enter` reaches phase 1 with `x >= 5 ms`, and `join` goes on to a phase 2
/// whose node `skip` already stored with any `x`. The edge into that wider
/// node leads on to phase 3; no run from phase 1 does.
#[trace("TC-2412", "FR-852-AC-32")]
#[trace("TC-2412", "FSpec-FR-712-AC-10")]
#[test]
fn zones_refute_where_a_covering_edge_leads_further_than_any_run() {
    for (name, claim) in [
        (
            "timed-sg-covered-always",
            "always possible Done using v over (c: M::Call) from (c.phase = 1) { c.phase = 3 }",
        ),
        (
            "timed-sg-covered-unique",
            "unique path Done using v over (c: M::Call) from (c.phase = 1) to (c.phase = 3);",
        ),
    ] {
        let body = format!(
            "{}\
             pre Skip using v on M::Call::skip {{ self.phase = 0 }}\n\
             post SkipDone using v on M::Call::skip {{ self.phase = 2 }}\n\
             pre Enter using v on M::Call::enter {{ self.phase = 0 and self.x >= 5 ms }}\n\
             post EnterDone using v on M::Call::enter {{ self.phase = 1 }}\n\
             pre Join using v on M::Call::join {{ self.phase = 1 }}\n\
             post JoinDone using v on M::Call::join {{ self.phase = 2 }}\n\
             pre Last using v on M::Call::done {{ self.phase = 2 and self.x <= 1 ms }}\n\
             post LastDone using v on M::Call::done {{ self.phase = 3 }}\n\
             {claim}\n",
            crate::timed_world::DENSE,
        );
        let run = timed_run(
            name,
            &body,
            &["x"],
            &[
                ("skip", &["phase"]),
                ("enter", &["phase"]),
                ("join", &["phase"]),
                ("done", &["phase"]),
            ],
            json!([{"claim": "Done"}]),
        );
        assert_refuted_and_replayed(&run.item(0));
    }
}

/// `first` enters phase 1 resetting `x`, where `escape` runs only at once.
/// Every later time in phase 1 is trapped, and only waiting gets there.
/// The `late` step takes some of those times on to phase 3, a state that is
/// trapped as soon as it is entered. The `direct` step is a second way from
/// phase 0 to phase 2.
fn escape_run(name: &str, extra: Option<&str>, claim: &str) -> Value {
    let extra_step = match extra {
        Some("late") => {
            "pre Late using v on M::Call::slide { self.phase = 1 and self.x > 1 ms }\n\
             post LateDone using v on M::Call::slide { self.phase = 3 }\n"
        }
        Some("direct") => {
            "pre Direct using v on M::Call::direct { self.phase = 0 }\n\
             post DirectDone using v on M::Call::direct { self.phase = 2 }\n"
        }
        _ => "",
    };
    let body = format!(
        "{}\
         pre First using v on M::Call::first {{ self.phase = 0 }}\n\
         post FirstDone using v on M::Call::first {{ self.phase = 1 and self.x = 0 ms }}\n\
         pre Escape using v on M::Call::escape {{ self.phase = 1 and self.x <= 0 ms }}\n\
         post EscapeDone using v on M::Call::escape {{ self.phase = 2 }}\n\
         {extra_step}\
         time invariant Stay when {{ self.phase = 1 }} {{ self.x <= 2 ms }}\n\
         {claim}\n",
        crate::timed_world::DENSE,
    );
    let mut ops: Vec<(&str, &[&str])> = vec![("first", &["phase", "x"]), ("escape", &["phase"])];
    if let Some(extra) = extra {
        // `late` is a field of the subject, so its step is named `slide`.
        let op = if extra == "late" { "slide" } else { extra };
        ops.push((op, &["phase"]));
    }
    let run = timed_run(name, &body, &["x"], &ops, json!([{"claim": "Done"}]));
    let item = run.item(0);
    assert_eq!(
        item["record"]["backend"],
        "en-6",
        "{item} in {}",
        run.document()
    );
    item
}

/// A trap stem ends at a trapped state. Here every trapped state of the one
/// violating node is reached only by waiting, which the stem cannot say, so
/// the item is inconclusive: never a counterexample that ends where the
/// target is still reachable.
#[trace("TC-2412", "FR-852-AC-34")]
#[trace("TC-1742", "FSpec-FR-712-AC-12")]
#[test]
fn zones_report_no_trap_stem_that_ends_where_the_target_is_reachable() {
    for (name, claim) in [
        (
            "timed-sg-wait-always",
            "always possible Done using v over (c: M::Call) from (c.phase = 1) { c.phase = 2 }",
        ),
        (
            "timed-sg-wait-unique",
            "unique path Done using v over (c: M::Call) from (c.phase = 1) to (c.phase = 2);",
        ),
    ] {
        let item = escape_run(name, None, claim);
        assert_eq!(label(&item), "inconclusive", "{item}");
        assert_eq!(
            item["record"]["cause"]["kind"], "lasso-not-concretized",
            "{item}"
        );
        assert!(
            item.get("counterexample").is_none_or(Value::is_null),
            "{item}"
        );
    }
}

/// A later violating node whose trapped states a step lands in gives the
/// stem, although an earlier node's are reached only by waiting.
#[trace("TC-2412", "FR-852-AC-34")]
#[trace("TC-1742", "FSpec-FR-712-AC-12")]
#[test]
fn zones_take_the_trap_stem_from_a_node_a_step_lands_in() {
    for (name, claim) in [
        (
            "timed-sg-late-always",
            "always possible Done using v over (c: M::Call) \
             from (c.phase = 1 or c.phase = 3) { c.phase = 2 }",
        ),
        (
            "timed-sg-late-unique",
            "unique path Done using v over (c: M::Call) \
             from (c.phase = 1 or c.phase = 3) to (c.phase = 2);",
        ),
    ] {
        let item = escape_run(name, Some("late"), claim);
        assert_refuted_and_replayed(&item);
        assert_eq!(item["counterexample"]["arm"], "trap", "{item}");
        let stem = &item["counterexample"]["stem"]["steps"];
        assert_eq!(stem.as_array().map(Vec::len), Some(2), "{item}");
        // The last step is `slide`, whose post-state is phase 3, a trapped
        // state: the stem ends there, not at a point before a delay.
        let last = stem[1]["transition"]["operation"].as_str().unwrap_or("");
        assert!(last.contains("Call/slide"), "{item}");
    }
}

/// Phase 1 has a trap no stem reaches, and phase 0 has two sequences to
/// phase 2: the second violation refutes.
#[trace("TC-2412", "FR-852-AC-34")]
#[trace("TC-1742", "FSpec-FR-712-AC-12")]
#[test]
fn zones_refute_by_two_sequences_beside_a_trap_with_no_stem() {
    let item = escape_run(
        "timed-sg-wait-pair",
        Some("direct"),
        "unique path Done using v over (c: M::Call) \
         from (c.phase = 0 or c.phase = 1) to (c.phase = 2);",
    );
    assert_refuted_and_replayed(&item);
    assert_eq!(item["counterexample"]["arm"], "path-pair", "{item}");
}

/// A certificate over the explored graph of the trap subject, listing
/// `ef_nodes`, and the checker's verdict on it.
fn check_listing(
    one_guard: &str,
    claim: &str,
    ef_nodes: &[usize],
    max_certificate_edges: u64,
) -> fsl_replay::ZoneCertificateVerdict {
    decide_listing(one_guard, claim, ef_nodes, max_certificate_edges, |_| {}).0
}

/// [`check_listing`] after `forge` has changed the certificate, with the
/// checker's decision on the claim's form beside its verdict.
fn decide_listing(
    one_guard: &str,
    claim: &str,
    ef_nodes: &[usize],
    max_certificate_edges: u64,
    forge: impl FnOnce(&mut fsl_replay::ZoneCertificate<fsl_route::deadlock::ItemObligation<()>>),
) -> (
    fsl_replay::ZoneCertificateVerdict,
    Option<fsl_replay::StateGraphCertificateDecision>,
) {
    use fsl_analyze::zone_check::{explore_timed_state_graph, Bound, ZoneCheckLimits};
    use fsl_eval::simulation::model::TimedSystem;
    use fsl_route::deadlock::{ItemObligation, ObligationKind};

    let world = crate::timed_world::world(
        &crate::timed_world::document(&["x", "y"], &PHASE_OPS),
        crate::zone_search::TIMED,
        &trap_body(one_guard, claim),
    );
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .expect("timed subject");
    let graph = explore_timed_state_graph(
        &timed,
        ZoneCheckLimits::default(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("closed graph");
    // Phase 0 holds every time up to 1 ms, in units of 1 ms.
    for clock in 1..3 {
        assert_eq!(
            graph.nodes[0].zone.bound(clock, 0).expect("a clock"),
            &Bound::le(1.into())
        );
    }
    let nodes = graph
        .nodes
        .iter()
        .map(|node| {
            let mut bounds = Vec::new();
            for i in 0..3 {
                for j in 0..3 {
                    bounds.push(match node.zone.bound(i, j).expect("a clock") {
                        Bound::Finite { value, strict } => {
                            Some((fixture_integer(&value.to_string()), *strict))
                        }
                        Bound::Infinite => None,
                    });
                }
            }
            fsl_replay::CertNode {
                state_key: fsl_eval::simulation::StateKey::from_canonical_bytes(
                    system
                        .state_key(
                            &node.state,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                            &crate::route::TestRoot::new().exec(),
                        )
                        .expect("state key")
                        .0,
                ),
                automaton_state: 0,
                zone: fsl_replay::Zone::from_matrix(
                    3,
                    bounds,
                    &crate::route::TestRoot::new().exec(),
                )
                .expect("a node zone"),
                locked: false,
                product: None,
            }
        })
        .collect();
    let edges = graph
        .edges
        .iter()
        .map(|edge| fsl_replay::CertEdge {
            from: edge.from,
            to: edge.to,
            transition: Some(edge.transition.clone()),
            part: Some(edge.part_index),
            task_transition: None,
            horizon: None,
            silent: None,
        })
        .collect();
    let claim = world
        .package
        .checked()
        .state_graph_claims()
        .iter()
        .find(|claim| claim.name() == "Done")
        .expect("Done");
    let instance = fsl_eval::model_subject::ModelInstance {
        population: world.request().universes[0].population.clone(),
        key: "c".to_owned(),
    };
    let over = system
        .bound_reference(
            fixture_declared_type(claim.over().expect("over").object()),
            &instance,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the bound reference fits")
        .expect("bound c");
    let mut certificate = fsl_replay::ZoneCertificate {
        obligation: ItemObligation {
            subject: (),
            kind: ObligationKind::StateGraphAuthored(
                claim.occurrence().expect("occurrence").clone(),
            ),
            reductions: Default::default(),
        },
        scale: fixture_integer_value(1),
        lu_bounds: fsl_replay::LuBounds {
            lower: vec![
                Some(fixture_integer_value(10)),
                Some(fixture_integer_value(10)),
            ],
            upper: vec![
                Some(fixture_integer_value(10)),
                Some(fixture_integer_value(10)),
            ],
        },
        nodes,
        edges,
        initials: graph.initials.clone(),
        components: None,
        non_zeno: None,
        divergence: None,
        admitted: None,
        state_graph: matches!(
            claim.form().view(),
            filament_checked::model::state_graph::StateGraphFormView::AlwaysPossible { .. }
        )
        .then(|| fsl_replay::StateGraphPart {
            form: fsl_replay::StateGraphCertificateForm::AlwaysPossible,
            ef_nodes: ef_nodes.to_vec(),
        }),
        refinement: None,
        task_product: None,
    };
    forge(&mut certificate);
    fsl_replay::check_state_graph_certificate(
        fsl_replay::ZoneCertificateRequest {
            identity: world.system().identity_limits(),
            subject: fsl_replay::checked_subject(&(world.request()), Vec::new())
                .expect("the zone subject names its package"),
            package_provision: Ok(Some(&crate::timed_world::package_provision(
                &world.package,
                world.request().limits.emit,
            ))),
            model: "M",
            max_clocks: fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
            item: fsl_replay::CertifiedItem::StateGraph {
                claim,
                over: Some(&over),
            },
        },
        &certificate.obligation,
        &certificate,
        fsl_replay::CertificateCheckLimits {
            max_certificate_edges,
            ..fsl_replay::CertificateCheckLimits::default()
        },
        &mut crate::route::TestRoot::new().exec(),
    )
    .map(|checked| checked.into_observations())
    .expect("a checked certificate")
}

fn rule(verdict: fsl_replay::ZoneCertificateVerdict) -> fsl_replay::CertificateRule {
    match verdict {
        fsl_replay::ZoneCertificateVerdict::Rejected(rejection) => rejection.rule,
        other => panic!("a rejection: {other:?}"),
    }
}

/// The checker, on certificates written here. Nodes 0, 1 and 2 are phases 0,
/// 1 and 2 when `one` never runs; closing over whole nodes lists all three,
/// but only phase 2's zone lies in `E(P)`.
#[trace("TC-2412", "FR-852-AC-32")]
#[trace("TC-2412", "FSpec-FR-712-AC-10")]
#[test]
fn the_checker_rejects_a_node_level_closure() {
    use fsl_replay::CertificateRule;
    assert_eq!(
        rule(check_listing("false", ALWAYS_DONE, &[0, 1, 2], u64::MAX)),
        CertificateRule::RankBroken
    );
    assert_eq!(
        rule(check_listing("false", ALWAYS_DONE, &[2], u64::MAX)),
        CertificateRule::SuccessorMissing
    );
    assert!(matches!(
        check_listing(
            "self.y >= 2 ms and self.x < 2 ms",
            ALWAYS_DONE,
            &[0, 1, 2, 3],
            u64::MAX
        ),
        fsl_replay::ZoneCertificateVerdict::Accepted
    ));
}

/// The coverage checks reject under the rule a violated form also reports, so
/// only the checker's decision says that the claim is false. With `one` never
/// run, phase 1 never reaches `done`: the honest listing is a violation. The
/// same listing with its edges removed covers no successor and decides
/// nothing.
#[trace("TC-2412", "FR-852-AC-2")]
#[trace("TC-2412", "FSpec-FR-712-AC-2")]
#[test]
fn a_coverage_rejection_is_no_state_graph_decision() {
    use fsl_replay::{CertificateRule, StateGraphCertificateDecision};
    let (verdict, decision) = decide_listing("false", ALWAYS_DONE, &[2], u64::MAX, |_| {});
    assert_eq!(rule(verdict), CertificateRule::SuccessorMissing);
    assert_eq!(decision, Some(StateGraphCertificateDecision::Violated));
    let (verdict, decision) = decide_listing("false", ALWAYS_DONE, &[2], u64::MAX, |forged| {
        forged.edges.clear();
    });
    assert_eq!(rule(verdict), CertificateRule::SuccessorMissing);
    assert_eq!(decision, None);
}

/// The checker's own `unique path` and `possible`, and its budget.
#[trace("TC-2412", "FR-852-AC-32")]
#[trace("TC-2412", "FSpec-FR-712-AC-10")]
#[test]
fn the_checker_decides_unique_path_and_possible_on_valuations() {
    use fsl_replay::{CertificateRule, ZoneCertificateVerdict};
    assert_eq!(
        rule(check_listing("false", UNIQUE_DONE, &[], u64::MAX)),
        CertificateRule::CountBroken
    );
    assert_eq!(
        rule(check_listing(
            "self.y >= 2 ms and self.x <= 2 ms",
            UNIQUE_DONE,
            &[],
            u64::MAX
        )),
        CertificateRule::CountBroken
    );
    assert!(matches!(
        check_listing(
            "self.y >= 2 ms and self.x < 2 ms",
            UNIQUE_DONE,
            &[],
            u64::MAX
        ),
        ZoneCertificateVerdict::Accepted
    ));
    assert_eq!(
        rule(check_listing("false", POSSIBLE_THREE, &[], u64::MAX)),
        CertificateRule::InitialMissing
    );
    let stopped = check_listing("self.y >= 2 ms and self.x < 2 ms", UNIQUE_DONE, &[], 6);
    assert!(
        matches!(stopped, ZoneCertificateVerdict::Stopped(_)),
        "{stopped:?}"
    );
}

/// The producer's own result on the trap subject: only the phase-2 node's
/// whole zone lies in `E(P)`. The initial node's trapped states are reached
/// by waiting, so the stem is the step that lands in a trapped state of
/// phase 1.
#[trace("TC-2412", "FR-852-AC-32")]
#[trace("TC-2412", "FSpec-FR-712-AC-10")]
#[test]
fn the_decision_lists_whole_nodes_of_e_p_and_a_trapped_node() {
    use fsl_analyze::zone_check::{
        decide_timed_state_graph, explore_timed_state_graph, TimedStateGraphDecision,
        ZoneCheckLimits,
    };
    use fsl_eval::simulation::model::TimedSystem;

    let world = crate::timed_world::world(
        &crate::timed_world::document(&["x", "y"], &PHASE_OPS),
        crate::zone_search::TIMED,
        &trap_body("false", ALWAYS_DONE),
    );
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .expect("timed subject");
    let graph = explore_timed_state_graph(
        &timed,
        ZoneCheckLimits::default(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("closed graph");
    assert_eq!((graph.nodes.len(), graph.edges.len()), (3, 2));
    let claim = world
        .package
        .checked()
        .state_graph_claims()
        .iter()
        .find(|claim| claim.name() == "Done")
        .expect("Done");
    let instance = fsl_eval::model_subject::ModelInstance {
        population: world.request().universes[0].population.clone(),
        key: "c".to_owned(),
    };
    let over = system
        .bound_reference(
            fixture_declared_type(claim.over().expect("over").object()),
            &instance,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the bound reference fits")
        .expect("bound c");
    let decision = decide_timed_state_graph(
        &timed,
        &graph,
        claim,
        Some(&over),
        ZoneCheckLimits::default(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("decided");
    let TimedStateGraphDecision::Refuted {
        stem,
        node,
        ef_nodes,
        paths,
    } = decision
    else {
        panic!("refuted: {decision:?}");
    };
    assert_eq!(ef_nodes, [2]);
    assert_eq!(node, 1);
    assert_eq!(stem.steps.len(), 1, "{stem:?}");
    // `first` at time 0 still leads on to phase 2.
    assert!(
        stem.steps[0]
            .delay
            .as_ref()
            .is_some_and(|delay| delay != &fixture_rational(0, 1)),
        "{stem:?}"
    );
    assert_eq!(paths, None);
}

/// The decision draws on what the exploration left: a budget the explored
/// graph fills exactly lets the search finish and stops the decision, and the
/// item settles `incomplete` naming it.
#[trace("TC-2412", "FR-852-AC-33")]
#[test]
fn a_budget_the_graph_fills_stops_the_decision() {
    use fsl_analyze::zone_check::{
        decide_timed_state_graph, explore_timed_state_graph, ZoneCheckLimit, ZoneCheckLimits,
        ZoneCheckRefusal, ZoneStop,
    };
    use fsl_eval::simulation::model::TimedSystem;

    let world = crate::timed_world::world(
        &crate::timed_world::document(&["x", "y"], &PHASE_OPS),
        crate::zone_search::TIMED,
        &trap_body("false", ALWAYS_DONE),
    );
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .expect("timed subject");
    let claim = world
        .package
        .checked()
        .state_graph_claims()
        .iter()
        .find(|claim| claim.name() == "Done")
        .expect("Done");
    let instance = fsl_eval::model_subject::ModelInstance {
        population: world.request().universes[0].population.clone(),
        key: "c".to_owned(),
    };
    let over = system
        .bound_reference(
            fixture_declared_type(claim.over().expect("over").object()),
            &instance,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the bound reference fits")
        .expect("bound c");
    // The graph holds three nodes and two edges.
    for (limits, limit) in [
        (
            ZoneCheckLimits {
                max_symbolic_states: 3,
                ..ZoneCheckLimits::default()
            },
            ZoneCheckLimit::MaxSymbolicStates(3),
        ),
        (
            ZoneCheckLimits {
                max_symbolic_transitions: 2,
                ..ZoneCheckLimits::default()
            },
            ZoneCheckLimit::MaxSymbolicTransitions(2),
        ),
    ] {
        let graph =
            explore_timed_state_graph(&timed, limits, &mut crate::route::TestRoot::new().exec())
                .expect("the graph fits");
        assert_eq!((graph.nodes.len(), graph.edges.len()), (3, 2));
        let decided = decide_timed_state_graph(
            &timed,
            &graph,
            claim,
            Some(&over),
            limits,
            &mut crate::route::TestRoot::new().exec(),
        );
        assert!(matches!(
            decided,
            Err(ZoneCheckRefusal::Stopped(ZoneStop::LimitReached(actual))) if actual == limit
        ));
    }
    let run = timed_run(
        "timed-sg-decision-budget",
        &trap_body("false", ALWAYS_DONE),
        &["x", "y"],
        &PHASE_OPS,
        json!([{"claim": "Done", "temporal": {"limits": {"max_states": 3}}}]),
    );
    let item = run.item(0);
    assert_eq!(label(&item), "incomplete", "{item}");
    assert_eq!(item["record"]["cause"]["limit"], "max_states", "{item}");
}

/// Each zone pair a subtraction reads is charged to
/// `max_symbolic_transitions` by the producer: on the trap subject the
/// decision completes at `TOTAL` transitions, the two of the graph's edges
/// and the work of the decision, and stops at one fewer.
#[trace("TC-2412", "FR-852-AC-33")]
#[test]
fn the_producer_charges_each_pair_a_subtraction_reads() {
    use fsl_analyze::zone_check::{
        decide_timed_state_graph, explore_timed_state_graph, ZoneCheckLimit, ZoneCheckLimits,
        ZoneCheckRefusal, ZoneStop,
    };
    use fsl_eval::simulation::model::TimedSystem;

    const TOTAL: u64 = 9;

    let world = crate::timed_world::world(
        &crate::timed_world::document(&["x", "y"], &PHASE_OPS),
        crate::zone_search::TIMED,
        &trap_body("false", ALWAYS_DONE),
    );
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .expect("timed subject");
    let graph = explore_timed_state_graph(
        &timed,
        ZoneCheckLimits::default(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("closed graph");
    let claim = world
        .package
        .checked()
        .state_graph_claims()
        .iter()
        .find(|claim| claim.name() == "Done")
        .expect("Done");
    let instance = fsl_eval::model_subject::ModelInstance {
        population: world.request().universes[0].population.clone(),
        key: "c".to_owned(),
    };
    let over = system
        .bound_reference(
            fixture_declared_type(claim.over().expect("over").object()),
            &instance,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the bound reference fits")
        .expect("bound c");
    let decide = |budget: u64| {
        let limits = ZoneCheckLimits {
            max_symbolic_transitions: budget,
            ..ZoneCheckLimits::default()
        };
        decide_timed_state_graph(
            &timed,
            &graph,
            claim,
            Some(&over),
            limits,
            &mut crate::route::TestRoot::new().exec(),
        )
    };
    assert!(decide(TOTAL).is_ok());
    assert!(matches!(
        decide(TOTAL - 1),
        Err(ZoneCheckRefusal::Stopped(ZoneStop::LimitReached(
            ZoneCheckLimit::MaxSymbolicTransitions(actual)
        ))) if actual == TOTAL - 1
    ));
}

/// The subject of the trap-before-pair order: phase 0 has two steps, `a` and
/// `b`, to phase 1 (a path pair to phase 1); phase 1 takes `c` to phase 2
/// and `d` to phase 3; phase 3 has no step, a trap. `e` at phase 2 has the
/// guard `guard`, which is undefined there when it divides by `2 - phase`.
/// The nodes are in that order: phase 0 is node 0, phase 2 is node 2 and
/// phase 3 is node 3.
fn trap_and_pair_decision(guard: &str) -> fsl_analyze::zone_check::TimedStateGraphDecision {
    let body = format!(
        "{}\
         pre A using v on M::Call::a {{ self.phase = 0 }}\n\
         post ADone using v on M::Call::a {{ self.phase = 1 }}\n\
         pre B using v on M::Call::b {{ self.phase = 0 }}\n\
         post BDone using v on M::Call::b {{ self.phase = 1 }}\n\
         pre C using v on M::Call::c {{ self.phase = 1 }}\n\
         post CDone using v on M::Call::c {{ self.phase = 2 }}\n\
         pre D using v on M::Call::d {{ self.phase = 1 }}\n\
         post DDone using v on M::Call::d {{ self.phase = 3 }}\n\
         pre E using v on M::Call::e {{ self.phase = 2 and {guard} }}\n\
         post EDone using v on M::Call::e {{ self.phase = 2 }}\n\
         function q using v(x: Integer): Integer pure {{ 6 mod x }}\n\
         unique path Done using v over (c: M::Call) \
         from (c.phase = 0 or c.phase = 3) to (c.phase = 1);\n",
        crate::timed_world::DENSE,
    );
    let ops: [(&str, &[&str]); 5] = [
        ("a", &["phase"]),
        ("b", &["phase"]),
        ("c", &["phase"]),
        ("d", &["phase"]),
        ("e", &["phase"]),
    ];
    let world = crate::timed_world::world_with_mode(
        &crate::timed_world::document(&["x"], &ops),
        &format!(
            "{}profile d = \"filament.value.integer-division.truncating/v1\";\n",
            crate::zone_search::TIMED
        ),
        &body,
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let system = world.system();
    let timed = fsl_eval::simulation::model::TimedSystem::new(
        &system,
        "M",
        &crate::route::TestRoot::new().exec(),
    )
    .expect("the source selects a timed model");
    let limits = fsl_analyze::zone_check::ZoneCheckLimits::default();
    let graph = fsl_analyze::zone_check::explore_timed_state_graph(
        &timed,
        limits,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the zone graph is explored");
    let claim = world
        .package
        .checked()
        .state_graph_claims()
        .iter()
        .find(|claim| claim.name() == "Done")
        .expect("the source package has the claim");
    let parameter = claim.over().expect("the claim is over a call");
    let instance = system
        .instances(
            &filament_exact::ValueType::Reference(fixture_declared_type(parameter.object())),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("enumerate claim instances")
        .into_iter()
        .next()
        .expect("one call instance");
    let over = system
        .bound_reference(
            fixture_declared_type(parameter.object()),
            &instance,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the bound reference fits")
        .expect("bind the claim instance");
    fsl_analyze::zone_check::decide_timed_state_graph(
        &timed,
        &graph,
        claim,
        Some(&over),
        limits,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the claim is decided")
}

/// For `unique path` a trap is taken before a path pair, and the evidence is
/// compared with an undefined reading by its node: with the pair at node 0, an
/// undefined guard at node 2 and the trap at node 3, the undefined reading
/// decides; without it the trap at node 3 does, not the pair at node 0.
#[trace("TC-2412", "FR-852-AC-34")]
#[test]
fn a_unique_path_trap_precedes_a_pair_and_is_compared_by_its_node() {
    use fsl_analyze::zone_check::TimedStateGraphDecision;

    let decision = trap_and_pair_decision("q(2 - self.phase) >= 0");
    assert!(
        matches!(&decision, TimedStateGraphDecision::Undefined { node: 2, reading, .. }
            if format!("{:?}", reading.cause).contains("DivisionByZero")),
        "{decision:?}"
    );
    let decision = trap_and_pair_decision("true");
    let TimedStateGraphDecision::Refuted {
        stem, node, paths, ..
    } = decision
    else {
        panic!("refuted by the trap: {decision:?}");
    };
    assert_eq!((node, paths), (3, None), "{stem:?}");
    // `a` or `b`, `d`: the last step lands in phase 3.
    assert_eq!(stem.steps.len(), 2, "{stem:?}");
}

/// The subject of the pair order: `a` takes phase 0 (node 0) to phase 1; `c`
/// and `d` take phase 1 to phase 2, and `h` takes it to phase 3 (node 3); `f`
/// and `g` take phase 3 to phase 2 at once; `e` at phase 2 has the guard
/// `guard`, undefined there when it divides by `2 - phase`. The nodes are in
/// that order. With `unique path` from `from` to phase 2 there is no trap;
/// node 0 has its shortest pair (`a c`, `a d`) with sequences of two steps,
/// and node 3 has its pair (`f`, `g`) with sequences of one step.
fn pair_order_decision(
    guard: &str,
    from: &str,
) -> fsl_analyze::zone_check::TimedStateGraphDecision {
    let d_step = "pre D using v on M::Call::d { self.phase = 1 }\n\
                  post DDone using v on M::Call::d { self.phase = 2 }\n";
    let body = format!(
        "{}\
         pre A using v on M::Call::a {{ self.phase = 0 }}\n\
         post ADone using v on M::Call::a {{ self.phase = 1 }}\n\
         pre C using v on M::Call::c {{ self.phase = 1 }}\n\
         post CDone using v on M::Call::c {{ self.phase = 2 }}\n\
         {d_step}\
         pre H using v on M::Call::h {{ self.phase = 1 }}\n\
         post HDone using v on M::Call::h {{ self.phase = 3 }}\n\
         pre F using v on M::Call::f {{ self.phase = 3 }}\n\
         post FDone using v on M::Call::f {{ self.phase = 2 }}\n\
         pre G using v on M::Call::g {{ self.phase = 3 }}\n\
         post GDone using v on M::Call::g {{ self.phase = 2 }}\n\
         pre E using v on M::Call::e {{ self.phase = 2 and {guard} }}\n\
         post EDone using v on M::Call::e {{ self.phase = 2 }}\n\
         function q using v(x: Integer): Integer pure {{ 6 mod x }}\n\
         unique path Done using v over (c: M::Call) \
         from ({from}) to (c.phase = 2);\n",
        crate::timed_world::DENSE,
    );
    let ops: [(&str, &[&str]); 7] = [
        ("a", &["phase"]),
        ("c", &["phase"]),
        ("d", &["phase"]),
        ("e", &["phase"]),
        ("f", &["phase"]),
        ("g", &["phase"]),
        ("h", &["phase"]),
    ];
    let world = crate::timed_world::world_with_mode(
        &crate::timed_world::document(&["x"], &ops),
        &format!(
            "{}profile d = \"filament.value.integer-division.truncating/v1\";\n",
            crate::zone_search::TIMED
        ),
        &body,
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let system = world.system();
    let timed = fsl_eval::simulation::model::TimedSystem::new(
        &system,
        "M",
        &crate::route::TestRoot::new().exec(),
    )
    .expect("the source selects a timed model");
    let limits = fsl_analyze::zone_check::ZoneCheckLimits::default();
    let graph = fsl_analyze::zone_check::explore_timed_state_graph(
        &timed,
        limits,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the zone graph is explored");
    let claim = world
        .package
        .checked()
        .state_graph_claims()
        .iter()
        .find(|claim| claim.name() == "Done")
        .expect("the source package has the claim");
    let parameter = claim.over().expect("the claim is over a call");
    let instance = system
        .instances(
            &filament_exact::ValueType::Reference(fixture_declared_type(parameter.object())),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("enumerate claim instances")
        .into_iter()
        .next()
        .expect("one call instance");
    let over = system
        .bound_reference(
            fixture_declared_type(parameter.object()),
            &instance,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the bound reference fits")
        .expect("bind the claim instance");
    fsl_analyze::zone_check::decide_timed_state_graph(
        &timed,
        &graph,
        claim,
        Some(&over),
        limits,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the claim is decided")
}

/// A `unique path` pair is taken at the earliest node that has one, with that
/// node's shortest sequences, though a later node has a pair of shorter
/// sequences; an undefined reading at node 2 outranks a pair only at a later
/// node.
#[trace("TC-2412", "FR-852-AC-34")]
#[test]
fn a_unique_path_pair_is_taken_at_the_earliest_node() {
    use fsl_analyze::zone_check::TimedStateGraphDecision;

    let undefined_guard = "q(2 - self.phase) >= 0";
    let both = "c.phase = 0 or c.phase = 3";
    let late = "c.phase = 3";
    for (guard, from, node, undefined) in [
        // Pairs at nodes 0 and 3: node 0's, with two-step sequences.
        ("true", both, 0, false),
        // The same with an undefined reading at node 2: the pair at node 0
        // is earlier, so it wins.
        (undefined_guard, both, 0, false),
        // Only node 3 is a source, and no undefined reading: node 3's pair,
        // with one-step sequences.
        ("true", late, 3, false),
        // Only node 3 is a source, and node 2 reads undefined: node 2.
        (undefined_guard, late, 2, true),
    ] {
        let decision = pair_order_decision(guard, from);
        match (&decision, undefined) {
            (TimedStateGraphDecision::Undefined { node: found, .. }, true) => {
                assert_eq!(*found, node, "{decision:?}");
            }
            (
                TimedStateGraphDecision::Refuted {
                    node: found,
                    stem,
                    paths: Some((first, second)),
                    ..
                },
                false,
            ) => {
                assert_eq!(*found, node, "{decision:?}");
                // From node 0 each sequence has two steps, from node 3 one;
                // node 0 is reached by no step.
                let steps = if node == 0 { 2 } else { 1 };
                assert_eq!((first.len(), second.len()), (steps, steps), "{decision:?}");
                assert_eq!(
                    stem.steps.len(),
                    if node == 0 { 0 } else { 2 },
                    "{decision:?}"
                );
            }
            _ => panic!("guard {guard}, from {from}: {decision:?}"),
        }
    }
}

/// FR-125 "Instancing": on the digital probabilistic route, the proved entry
/// and the refuted binding of `over (c: Base)` name the admitted `Derived`,
/// and the proof's certificate accepts that binding.
#[trace("TC-520", "FR-125-AC-9")]
#[test]
fn a_digital_probability_binding_names_the_admitted_member_type() {
    for (comparison, expected) in [("<= 0.5", "proved"), (">= 0.5", "refuted")] {
        let item = settle_over_base(
            &format!(
                "probabilistic OverBase using tt on M over (c: Base) under every scheduler \
                 on origin {{ probability {comparison} [ eventually[0 ms, 1 ms] holds(false) ] }}\n"
            ),
            ItemSelection {
                claim: Some("OverBase".to_owned()),
                ..ItemSelection::default()
            },
        );
        assert_eq!(label(&item), expected, "{item}");
        let binding = if expected == "proved" {
            assert_eq!(item["certificate"]["accepted"], true, "{item}");
            &item["record"]["basis"]["entries"][0]["binding"]
        } else {
            &item["counterexample"]["binding"]
        };
        assert_eq!(
            *binding,
            crate::model_instances::with_identity(the_admitted_derived(), "63"),
            "{item}"
        );
    }
}
/// A timed RPC unit with one undefined source. `U-P` makes the claim target
/// undefined at phase 2; the other variants make a subject-side predicate
/// undefined at the same reachable state.
fn fr852_gap_undefined_unit(source: &str) -> String {
    let q = "function q using v(x: Integer): Integer pure { 6 mod x }\n";
    let profile = "profile d = \"filament.value.integer-division.truncating/v1\";\n";
    let base = match source {
        "U-G" => unit(true).replace(
            "not self.inflight and (self.phase = 2 or self.phase = 3)",
            "q(2 - self.phase) >= 0",
        ),
        "U-T" => unit(false) + "\nterminal Done using v on M when { q(2 - self.phase) >= 0 };\n",
        "U-C" => unit(true).replacen(
            "pre SendIdle",
            "constraint C using v on M::Call at current { q(2 - self.phase) >= 0 }\npre SendIdle",
            1,
        ),
        "U-P" => unit(true),
        _ => panic!("known undefined source variant: {source}"),
    };
    let with_function = base.replacen("pre SendIdle", &format!("{q}pre SendIdle"), 1);
    let with_profile = with_function.replacen("model M = ", &format!("{profile}model M = "), 1);
    if source == "U-P" {
        with_profile + "\npossible UndefinedTarget using v over (c: M::Call) { c.phase = 2 and q(2 - c.phase) > 0 }\n\
         always possible UndefinedAlways using v over (c: M::Call) { q(2 - c.phase) >= 0 }\n\
         unique path UndefinedUnique using v over (c: M::Call) from (c.phase = 3) to (q(2 - c.phase) >= 0);\n"
    } else {
        with_profile
            + "\nalways possible UndefinedAlways using v over (c: M::Call) { c.phase = 2 }\n\
         unique path UndefinedUnique using v over (c: M::Call) from (c.phase = 3) to (c.phase = 2);\n"
    }
}

fn fr852_gap_request_item(variant: &str, claim: &str, options: Option<Value>) -> Value {
    let mut item = json!({"claim": claim});
    if let Some(options) = options {
        item["options"] = options;
    }
    if variant == "U-C" {
        item["reductions"] = json!({"constraint": "C"});
    }
    item
}

#[derive(Debug)]
struct NativeFr852GraphFacts {
    label: fsl_replay::ResultLabel,
    basis: fsl_replay::SettlementBasis,
    execution: fsl_replay::Execution,
    has_counterexample: bool,
}

#[derive(Debug)]
struct NativeFr852Facts {
    was_terminal: bool,
    backend_is_en1: bool,
    backend_is_en6: bool,
    state_graph: Option<NativeFr852GraphFacts>,
}

impl NativeFr852Facts {
    fn of(record: &fsl_analyze::analyze::AnalyzeRecord) -> Self {
        let backend = record.terminal().and_then(|terminal| terminal.backend());
        Self {
            was_terminal: matches!(
                &record.settlement,
                fsl_analyze::analyze::AnalysisSettlement::Terminal(_)
            ),
            backend_is_en1: backend.is_some_and(|backend| backend.as_str() == "en-1"),
            backend_is_en6: backend.is_some_and(|backend| backend.as_str() == "en-6"),
            state_graph: record
                .state_graph
                .as_ref()
                .map(|graph| NativeFr852GraphFacts {
                    label: graph.record.label(),
                    basis: graph.record.basis(),
                    execution: graph.record.execution(),
                    has_counterexample: graph.counterexample.is_some(),
                }),
        }
    }
}

struct Fr852GapRun {
    items: Vec<Value>,
    records: Vec<NativeFr852Facts>,
    wire_loci: Vec<Value>,
}

impl Fr852GapRun {
    fn item(&self, index: usize) -> Value {
        self.items[index].clone()
    }

    fn record(&self, index: usize) -> &NativeFr852Facts {
        &self.records[index]
    }

    fn wire_locus(&self, index: usize) -> &Value {
        &self.wire_loci[index]
    }
}

fn fr852_gap_analyze(_name: &str, source: &str, items: Value) -> Fr852GapRun {
    use fsl_analyze::analyze::{
        test_support_state_graph_item, AnalyzeLimits, DeadlineSupply, Engines, RunInput,
        SourceProvision, StateGraphItemSource, StateGraphItemTarget, SubjectBinding, TemporalItem,
    };
    use fsl_foundation::RequestIndex;

    let body = source
        .split_once("model M = \"test/timed\";\n")
        .map(|(_, body)| body)
        .expect("the fixture carries its model declaration");
    let profiles = if source.contains("profile d =") {
        format!(
            "{}profile d = \"filament.value.integer-division.truncating/v1\";\n",
            crate::zone_search::TIMED
        )
    } else {
        crate::zone_search::TIMED.to_owned()
    };
    let world = crate::timed_world::world_with_mode(
        &crate::zone_search::rpc_document(),
        &profiles,
        body,
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let request = world.request();
    let package = &world.package;
    let phase_two_initial = items.as_array().is_some_and(|selections| {
        selections.len() == 1
            && selections[0]["claim"] == "UndefinedTarget"
            && selections[0]["options"]["method"] == "digital-clocks"
    });
    let mut snapshots = world.documents.snapshots.clone();
    if phase_two_initial {
        let snapshot = snapshots
            .values_mut()
            .next()
            .expect("the U-P fixture has one initial snapshot");
        let mut document: Value =
            serde_json::from_slice(snapshot).expect("the initial snapshot is valid JSON");
        document["populations"][0]["objects"][0]["fields"]["phase"] = json!({"integer": "2"});
        *snapshot = serde_json::to_vec(&document).expect("the phase-2 snapshot serializes");
    }
    let input = RunInput::source(package);
    let binding = SubjectBinding {
        universe_selectors: Vec::new(),
        packages: request.packages,
        snapshots: &snapshots,
        initial: request.initial,
        universes: request.universes,
    };
    let source_ref = package.checker_record().source();
    let provision = SourceProvision::single(source_ref, &world.extra.unit);
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission = crate::analyze_cli_support::output_admission_for_limits(&limits);
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let engines = Engines::fsl().expect("the layer-A engines register");
    let selections = items
        .as_array()
        .expect("the scenario supplies item selections");
    let wire_loci = selections
        .iter()
        .map(|selection| {
            let name = selection["claim"]
                .as_str()
                .expect("each selection names its claim");
            let claim = package
                .checked()
                .state_graph_claims()
                .iter()
                .find(|claim| claim.name() == name)
                .expect("the checked package contains the selected claim");
            let occurrence = claim.occurrence().expect("the claim has an occurrence");
            json!({
                "node": fsl_foundation::node_wire::node_key_to_json(
                    occurrence.node(),
                    exec.bounds(),
                    exec.builder(),
                )
                    .expect("the claim node has an FR-364 wire spelling"),
                "occurrence": {
                    "role": occurrence.origin().role().as_str(),
                    "ordinal": occurrence.origin().ordinal(),
                }
            })
        })
        .collect::<Vec<_>>();
    let records = selections
        .iter()
        .enumerate()
        .map(|(index, selection)| {
            let name = selection["claim"]
                .as_str()
                .expect("each selection names its claim");
            let claim = package
                .checked()
                .state_graph_claims()
                .iter()
                .find(|claim| claim.name() == name)
                .expect("the checked package contains the selected claim");
            let key = claim.occurrence().expect("the claim has an occurrence");
            let mut form = TemporalItem::default();
            if let Some(constraint) = selection["reductions"]["constraint"].as_str() {
                form.reductions.constraint = Some(constraint.to_owned());
            }
            let method = selection["options"]["method"].as_str();
            test_support_state_graph_item(
                &engines,
                &input,
                &binding,
                StateGraphItemSource {
                    limits,
                    provision: &provision,
                },
                &StateGraphItemTarget {
                    key,
                    index: RequestIndex::new(index),
                    form: &form,
                    method,
                },
                &Cancel::new(),
                &exec,
                &mut output_admission,
            )
            .expect("the state-graph analysis request admits its output")
            .expect("the selected state-graph claim builds an item")
        })
        .collect::<Vec<_>>();
    let (items, records) = records
        .into_iter()
        .map(|mut record| {
            let facts = NativeFr852Facts::of(&record);
            let outcome = if let Some(graph) = record.state_graph.take() {
                let request_index = record.request_index;
                let mut terminal = match record.settlement {
                    fsl_analyze::analyze::AnalysisSettlement::Terminal(terminal) => terminal,
                    other => panic!("the graph item is terminal: {other:?}"),
                };
                let backend = terminal
                    .backend()
                    .expect("the graph item names its backend");
                output_admission
                    .admit_output_materialization(backend.as_str().len())
                    .expect("the original request admits its output association identity");
                let backend = backend.clone();
                fsl_analyze::analyze::analyze_item(
                    &mut terminal,
                    &[fsl_analyze::analyze::ItemCounterexample {
                        request_index,
                        backend,
                        counterexample: fsl_analyze::analyze::Counterexample::StateGraph(graph),
                        wire: Ok(Value::Null),
                    }],
                    &exec,
                    &mut output_admission,
                )
                .expect("the analyzed graph writes FR-286 and FR-393 evidence")
            } else {
                record
                    .outcome_item(package, &exec, &mut output_admission)
                    .expect("the analyzed claim writes an outcome")
                    .unwrap_or_else(|error| {
                        panic!("the outcome carries FR-286 and FR-393 evidence: {error}; {facts:?}")
                    })
            };
            (
                serde_json::to_value(outcome).expect("the outcome serializes"),
                facts,
            )
        })
        .unzip();
    Fr852GapRun {
        items,
        records,
        wire_loci,
    }
}

fn fr852_gap_assert_undefined_record(
    item: &Value,
    expected_locus: &str,
    expected_position: u64,
    record: &NativeFr852Facts,
) {
    assert_eq!(item["result"], "refuted", "{item}; {record:?}");
    let graph = record
        .state_graph
        .as_ref()
        .expect("the state-graph item settled its full record");
    assert_eq!(graph.label, fsl_replay::ResultLabel::Refuted, "{graph:?}");
    assert_eq!(
        graph.basis,
        fsl_replay::SettlementBasis::DecisiveCounterexample,
        "{graph:?}"
    );
    assert_eq!(
        graph.execution,
        fsl_replay::Execution::Completed,
        "a completed refutation includes successful replay: {graph:?}"
    );
    assert!(graph.has_counterexample, "FR-393 evidence: {graph:?}");
    let evidence = &item["counterexample"]["undefined"];
    assert_eq!(evidence["type"], "undefined-evaluation", "{item}");
    assert_eq!(evidence["cause"], "division-by-zero", "{item}");
    assert_eq!(evidence["where"]["position"], expected_position, "{item}");
    assert!(evidence["where"]["state_key"]["key"].is_string(), "{item}");
    let wire_locus = evidence["where"]["locus"]
        .as_object()
        .expect("FR-393 where.locus is an object");
    assert!(wire_locus.contains_key("node"), "{item}");
    assert!(wire_locus["occurrence"].is_object(), "{item}");
    assert!(wire_locus["occurrence"]["role"].is_string(), "{item}");
    assert!(wire_locus["occurrence"]["ordinal"].is_number(), "{item}");
    match expected_locus {
        "target" => assert!(evidence["where"]["predicate"].is_string(), "{item}"),
        "guard" => assert!(evidence["where"]["transition"].is_object(), "{item}"),
        "terminal" | "constraint" => {
            assert!(evidence["where"].get("transition").is_none(), "{item}")
        }
        _ => panic!("known undefined locus: {expected_locus}"),
    }
}

/// FR-852-AC-16 and AC-24: at adapter level, not the command route, EN-6
/// reports U-P target undefinedness for both forms with FR-393 evidence.
#[trace("TC-2412", "FR-852-AC-16")]
#[trace("TC-2412", "FR-852-AC-24")]
#[test]
fn fr852_gap_zone_route_refutes_undefined_target_for_always_and_unique() {
    let source = fr852_gap_undefined_unit("U-P");
    let run = fr852_gap_analyze(
        "fr852-gap-zone-target",
        &source,
        json!([
            {"claim": "UndefinedAlways"},
            {"claim": "UndefinedUnique"}
        ]),
    );
    for (index, item) in [run.item(0), run.item(1)].into_iter().enumerate() {
        fr852_gap_assert_undefined_record(&item, "target", 2, run.record(index));
        assert!(run.record(index).backend_is_en6, "{:?}", run.record(index));
        assert!(
            run.record(index)
                .state_graph
                .as_ref()
                .is_some_and(|graph| graph.has_counterexample),
            "{:?}",
            run.record(index)
        );
    }
}

/// FR-852-AC-18/19/26/27: at adapter level, not the command route, EN-6
/// settles U-T and U-C for both forms with FR-393 undefined evidence.
#[trace("TC-2412", "FR-852-AC-18")]
#[trace("TC-2412", "FR-852-AC-19")]
#[trace("TC-2412", "FR-852-AC-26")]
#[trace("TC-2412", "FR-852-AC-27")]
#[test]
fn fr852_gap_zone_route_refutes_undefined_terminal_and_constraint() {
    for (variant, claim, locus, name) in [
        ("U-T", "UndefinedAlways", "terminal", "terminal-always"),
        ("U-C", "UndefinedAlways", "constraint", "constraint-always"),
        ("U-T", "UndefinedUnique", "terminal", "terminal-unique"),
        ("U-C", "UndefinedUnique", "constraint", "constraint-unique"),
    ] {
        let run = fr852_gap_analyze(
            &format!("fr852-gap-zone-{name}"),
            &fr852_gap_undefined_unit(variant),
            json!([fr852_gap_request_item(variant, claim, None)]),
        );
        let item = run.item(0);
        fr852_gap_assert_undefined_record(&item, locus, 2, run.record(0));
        assert!(run.record(0).backend_is_en6, "{:?}", run.record(0));
        assert!(
            run.record(0)
                .state_graph
                .as_ref()
                .is_some_and(|graph| graph.has_counterexample),
            "{:?}",
            run.record(0)
        );
    }
}

/// FR-852-AC-12..15: at adapter level, not the command route, EN-1's
/// digital-clocks method settles each source with FR-393 evidence and replay.
#[trace("TC-2412", "FR-852-AC-12")]
#[trace("TC-2412", "FR-852-AC-13")]
#[trace("TC-2412", "FR-852-AC-14")]
#[trace("TC-2412", "FR-852-AC-15")]
#[test]
fn fr852_gap_digital_clocks_refutes_all_undefined_sources() {
    for (variant, claim, locus, name, position) in [
        ("U-P", "UndefinedTarget", "target", "target", 0),
        ("U-G", "ReplyPossible", "guard", "guard", 2),
        ("U-T", "ReplyPossible", "terminal", "terminal", 2),
        ("U-C", "ReplyPossible", "constraint", "constraint", 2),
    ] {
        let run = fr852_gap_analyze(
            &format!("fr852-gap-digital-{name}"),
            &fr852_gap_undefined_unit(variant),
            json!([fr852_gap_request_item(
                variant,
                claim,
                Some(json!({"method": "digital-clocks"}))
            )]),
        );
        let item = run.item(0);
        fr852_gap_assert_undefined_record(&item, locus, position, run.record(0));
        assert!(run.record(0).backend_is_en1, "{:?}", run.record(0));
        assert!(
            run.record(0)
                .state_graph
                .as_ref()
                .is_some_and(|graph| graph.has_counterexample),
            "{:?}",
            run.record(0)
        );
    }
}

/// FR-852-AC-20..23 and AC-28..31: at adapter level, not the command route,
/// EN-1 returns the exact digital-clocks decline for each source and form.
#[trace("TC-2412", "FR-852-AC-20")]
#[trace("TC-2412", "FR-852-AC-21")]
#[trace("TC-2412", "FR-852-AC-22")]
#[trace("TC-2412", "FR-852-AC-23")]
#[trace("TC-2412", "FR-852-AC-28")]
#[trace("TC-2412", "FR-852-AC-29")]
#[trace("TC-2412", "FR-852-AC-30")]
#[trace("TC-2412", "FR-852-AC-31")]
#[test]
fn fr852_gap_digital_clocks_declines_unsupported_forms_for_all_sources() {
    for (variant, claim, requested_form, expected_name) in [
        (
            "U-P",
            "UndefinedAlways",
            "always-possible",
            "always-possible",
        ),
        (
            "U-G",
            "UndefinedAlways",
            "always-possible",
            "always-possible",
        ),
        (
            "U-T",
            "UndefinedAlways",
            "always-possible",
            "always-possible",
        ),
        (
            "U-C",
            "UndefinedAlways",
            "always-possible",
            "always-possible",
        ),
        ("U-P", "UndefinedUnique", "unique-path", "unique-path"),
        ("U-G", "UndefinedUnique", "unique-path", "unique-path"),
        ("U-T", "UndefinedUnique", "unique-path", "unique-path"),
        ("U-C", "UndefinedUnique", "unique-path", "unique-path"),
    ] {
        let run = fr852_gap_analyze(
            &format!("fr852-gap-decline-{variant}-{requested_form}"),
            &fr852_gap_undefined_unit(variant),
            json!([fr852_gap_request_item(
                variant,
                claim,
                Some(json!({"method": "digital-clocks"}))
            )]),
        );
        let item = run.item(0);
        assert!(item.to_string().contains("not_digitisable"), "{item}");
        assert!(item.to_string().contains(expected_name), "{item}");
        assert!(
            run.record(0).was_terminal,
            "the EN-1 request settles its decline: {:?}",
            run.record(0)
        );
        assert!(
            run.record(0).backend_is_en1,
            "the decline uses the EN-1 backend: {:?}",
            run.record(0)
        );
        assert!(
            run.record(0).state_graph.is_none(),
            "a declined form does not search: {:?}",
            run.record(0)
        );
    }
}

/// FR-852-AC-18/19/26/27: the full FR-364 wire locus identifies the selected
/// claim occurrence for both terminal-predicate and state-constraint cases.
#[trace("TC-2412", "FR-852-AC-18")]
#[trace("TC-2412", "FR-852-AC-19")]
#[trace("TC-2412", "FR-852-AC-26")]
#[trace("TC-2412", "FR-852-AC-27")]
#[test]
fn fr852_gap_zone_records_name_the_selected_claim_occurrence() {
    for (variant, claim, locus, name) in [
        ("U-T", "UndefinedAlways", "terminal", "terminal-always"),
        ("U-C", "UndefinedAlways", "constraint", "constraint-always"),
        ("U-T", "UndefinedUnique", "terminal", "terminal-unique"),
        ("U-C", "UndefinedUnique", "constraint", "constraint-unique"),
    ] {
        let run = fr852_gap_analyze(
            &format!("fr852-gap-zone-locus-{name}"),
            &fr852_gap_undefined_unit(variant),
            json!([fr852_gap_request_item(variant, claim, None)]),
        );
        let item = run.item(0);
        fr852_gap_assert_undefined_record(&item, locus, 2, run.record(0));
        // FSpec FR-393 and FR-364: the locus is the source locus of the
        // expression with no value, of the terminal predicate or constraint,
        // and not the claim's occurrence.
        let written = &item["counterexample"]["undefined"]["where"]["locus"];
        assert_ne!(written, run.wire_locus(0), "{item}");
        assert_eq!(written["node"]["path"][0], "expression", "{item}");
    }
}

/// FR-852-AC-18/19/26/27: the low-level EN-6 decision retains a distinct
/// typed source location for the terminal predicate and selected constraint.
#[trace("TC-2412", "FR-852-AC-18")]
#[trace("TC-2412", "FR-852-AC-19")]
#[trace("TC-2412", "FR-852-AC-26")]
#[trace("TC-2412", "FR-852-AC-27")]
#[test]
fn fr852_gap_zone_decision_distinguishes_terminal_and_constraint_loci() {
    for (variant, claim_name, source_locus) in [
        ("U-T", "UndefinedAlways", "terminal"),
        ("U-C", "UndefinedAlways", "constraint"),
        ("U-T", "UndefinedUnique", "terminal"),
        ("U-C", "UndefinedUnique", "constraint"),
    ] {
        let source = fr852_gap_undefined_unit(variant);
        let body = source
            .split_once("model M = \"test/timed\";\n")
            .map(|(_, body)| body)
            .expect("the timed fixture has its model declaration");
        let profiles = format!(
            "{}profile d = \"filament.value.integer-division.truncating/v1\";\n",
            crate::zone_search::TIMED
        );
        let world = crate::timed_world::world_with_mode(
            &crate::zone_search::rpc_document(),
            &profiles,
            body,
            filament_semantic_value::checking::CheckMode::Kernel,
        );
        let system = world.system();
        let timed = fsl_eval::simulation::model::TimedSystem::new(
            &system,
            "M",
            &crate::route::TestRoot::new().exec(),
        )
        .expect("the source selects a timed model");
        let zones = fsl_analyze::zone_check::explore_timed_state_graph(
            &timed,
            fsl_analyze::zone_check::ZoneCheckLimits::default(),
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("zone exploration reaches the undefined state");
        let claim = world
            .package
            .checked()
            .state_graph_claims()
            .iter()
            .find(|claim| claim.name() == claim_name)
            .expect("the source package has the requested state-graph claim");
        let parameter = claim.over().expect("the claim is over a call");
        let instance = system
            .instances(
                &filament_exact::ValueType::Reference(fixture_declared_type(parameter.object())),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("enumerate claim instances")
            .into_iter()
            .next()
            .expect("one call instance");
        let over = system
            .bound_reference(
                fixture_declared_type(parameter.object()),
                &instance,
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("the bound reference fits")
            .expect("bind the claim instance");
        let constraint = (variant == "U-C").then_some("C");
        let decision = fsl_analyze::zone_check::decide_timed_state_graph_with_constraint(
            &timed,
            &zones,
            claim,
            Some(&over),
            constraint,
            fsl_analyze::zone_check::ZoneCheckLimits::default(),
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("decide the state-graph item");
        let fsl_analyze::zone_check::TimedStateGraphDecision::Undefined { reading, .. } = decision
        else {
            panic!("the undefined source refutes the item: {decision:?}");
        };
        let expected_location = match source_locus {
            "terminal" => {
                let terminal = fsl_package::resolve_terminals(&world.package)
                    .expect("the source terminal resolves")
                    .into_iter()
                    .find(|terminal| terminal.name == "Done")
                    .expect("the source declares Done");
                let model = fsl_eval::simulation::model::TerminalModel::new(
                    terminal.package,
                    terminal.model,
                )
                .with_ordinal(terminal.ordinal);
                system.terminal_locus(&model)
            }
            "constraint" => system
                .state_clause_locus("C", &crate::route::TestRoot::new().exec())
                .expect("the source locus fits"),
            _ => panic!("known source locus: {source_locus}"),
        };
        if source_locus == "terminal" {
            let terminal = fsl_package::resolve_terminals(&world.package)
                .expect("the source terminal resolves")
                .into_iter()
                .find(|terminal| terminal.name == "Done")
                .expect("the source declares Done");
            let expected_site = fsl_eval::simulation::model::TimedSite::Terminal {
                model: terminal.package.to_owned(),
            };
            let terminal_reading = zones
                .undefined
                .iter()
                .find(|entry| entry.reading.site == expected_site)
                .expect("the zone graph retains the terminal-predicate source");
            assert_eq!(
                terminal_reading.reading.location, expected_location,
                "the terminal reading names its declared predicate"
            );
        }
        assert_eq!(
            reading.locus, expected_location,
            "the typed undefined reading names its {source_locus} expression: {reading:?}"
        );
    }
}

/// FR-852-AC-20..23 and AC-28..31: the exact digital-clock refusal result is
/// `declined`, with cause `invalid-input`, for every undefined source/form.
#[trace("TC-2412", "FR-852-AC-20")]
#[trace("TC-2412", "FR-852-AC-21")]
#[trace("TC-2412", "FR-852-AC-22")]
#[trace("TC-2412", "FR-852-AC-23")]
#[trace("TC-2412", "FR-852-AC-28")]
#[trace("TC-2412", "FR-852-AC-29")]
#[trace("TC-2412", "FR-852-AC-30")]
#[trace("TC-2412", "FR-852-AC-31")]
#[test]
fn fr852_gap_digital_clocks_declines_with_invalid_input_for_all_sources() {
    for (variant, claim, form) in [
        ("U-P", "UndefinedAlways", "always-possible"),
        ("U-G", "UndefinedAlways", "always-possible"),
        ("U-T", "UndefinedAlways", "always-possible"),
        ("U-C", "UndefinedAlways", "always-possible"),
        ("U-P", "UndefinedUnique", "unique-path"),
        ("U-G", "UndefinedUnique", "unique-path"),
        ("U-T", "UndefinedUnique", "unique-path"),
        ("U-C", "UndefinedUnique", "unique-path"),
    ] {
        let run = fr852_gap_analyze(
            &format!("fr852-gap-decline-result-{variant}-{form}"),
            &fr852_gap_undefined_unit(variant),
            json!([fr852_gap_request_item(
                variant,
                claim,
                Some(json!({"method": "digital-clocks"}))
            )]),
        );
        let item = run.item(0);
        assert_eq!(item["result"], "declined", "{item}");
        assert_eq!(item["cause"]["kind"], "invalid-input", "{item}");
        assert_eq!(item["cause"]["code"], "invalid_runtime_input", "{item}");
        assert!(item.to_string().contains("not_digitisable"), "{item}");
        assert!(item.to_string().contains(form), "{item}");
        assert!(run.record(0).state_graph.is_none(), "{:?}", run.record(0));
        assert!(
            run.record(0).backend_is_en1,
            "the decline uses the EN-1 backend: {:?}",
            run.record(0)
        );
    }
}
