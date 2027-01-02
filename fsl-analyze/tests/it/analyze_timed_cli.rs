// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-632 and FR-626 (TC-1592, TC-1586) over the timed `Rpc` subject through
//! `fsl analyze`: MITL claims decided on zones with a certificate, derived
//! deadlock-freedom and time-lock-freedom items, budgets, and the exact
//! rational delays of a refutation.

use std::cell::Cell;
use std::cell::RefCell;
use std::collections::BTreeMap;

use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{Cancel, Rational, Undefined};
use fsl_analyze::model_check::digital::{
    check_digital, DigitalLimits, DigitalRefusal, DigitalRequest,
};
use crate::route::TestRoot;
use fsl_analyze::zone_check::{ZoneCheckLimits, ZoneCheckOutcome, ZoneUndecided};
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters};
use fsl_eval::simulation::model::TimedVacuity;
use fsl_eval::simulation::model::{ModelSimState, TimedSystem};
use fsl_eval::temporal::{AtomReading, CaptureReading, UndefinedCause};
use fsl_eval::context::EvalContext;
use fsl_replay::ZoneCertificateRefusal;
use fsl_replay::{CounterexampleKind, ModelCheckOutcome};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, analyze_under, decoded_state, label, package_selection, request_over, Workspace,
};
use crate::analyze_family_support::{rpc_snapshot, rpc_unit, rpc_unit_with};
use crate::zone_replay::{replay, reproduced};
use crate::zone_search::{assert_edges_cover, claim, operations, proved, violated};

/// ADR-026 section 11's `Settles`: every `Waiting` position is followed within
/// `interval` by a position that is not `Waiting`.
fn settles(interval: &str) -> String {
    format!(
        "temporal Settles using tt over (c: M::Call) clock \"model-time\" on origin \
         {{ always (holds(c.phase = 1) implies eventually{interval} holds(not (c.phase = 1))) }}\n"
    )
}

#[test]
#[trace(
    "TC-3245",
    "FR-126-AC-33",
    "FR-126-AC-34",
    "FR-126-AC-35",
    "FR-621-AC-37"
)]
fn digital_search_keeps_exact_replay_and_only_proves_with_exact_keys() {
    use crate::analyze_cli_support::native_with_search_controls;
    use fsl_analyze::model_check::{FingerprintBits, FingerprintOptions, FingerprintSeed};
    let selected = FingerprintOptions {
        bits: FingerprintBits::Bits64,
        seed: FingerprintSeed::from_hex(&"32".repeat(32)).unwrap(),
    };
    let execute = |fingerprint, spill| {
        let ws = Workspace::new("digital-search");
        let unit = rpc_unit(
            4,
            &format!(
                "{}{}",
                settles("[0 ms, 3 ms]").replace("Settles", "Within"),
                settles("[0 ms, 2 ms]").replace("Settles", "Early")
            ),
        );
        let path = request_over(
            &ws,
            &unit,
            &crate::zone_search::rpc_document(),
            &[rpc_snapshot()],
            json!({"items":[{"claim":"Within","options":{"method":"digital-clocks"}},
                {"claim":"Early","options":{"method":"digital-clocks"}}]}),
        );
        native_with_search_controls(&ws, &path, fingerprint, spill)["items"].clone()
    };
    for fp in [None, Some(selected)] {
        let memory = execute(fp, None);
        let mut disk = execute(fp, Some(1024));
        for i in 0..2 {
            assert_eq!(
                disk[i]["accounting"]["spill_memory_ceiling_bytes"], 1024,
                "{disk}"
            );
            disk[i]["accounting"]
                .as_object_mut()
                .unwrap()
                .remove("spill_memory_ceiling_bytes");
        }
        assert_eq!(disk, memory);
        assert_eq!(label(&disk[1]), "refuted");
        assert_eq!(disk[1]["replay"]["reproduced"], true);
        if fp.is_some() {
            assert_eq!(label(&disk[0]), "inconclusive");
            assert_eq!(
                disk[0]["record"]["cause"]["kind"],
                "fingerprint-collision-bound"
            );
            for item in disk.as_array().unwrap() {
                assert!(
                    item["accounting"]["fingerprint"]["key_inputs"]
                        .as_str()
                        .unwrap()
                        .parse::<u64>()
                        .unwrap()
                        > 0
                );
            }
        } else {
            assert_eq!(label(&disk[0]), "proved");
        }
    }
    let denied = execute(Some(selected), Some(37));
    assert_eq!(label(&denied[0]), "incomplete", "{denied}");
    assert_eq!(denied[0]["accounting"]["fingerprint"]["key_inputs"], "0");
    assert_eq!(
        denied[0]["record"]["cause"],
        json!({"kind":"limit-reached",
        "limit":"spill_memory_bytes","setting":"model_check.spill_memory_ceiling_bytes","value":37})
    );
}

fn run(name: &str, unit: &str, items: Value) -> (crate::analyze_cli_support::Run, Vec<Value>) {
    run_with_snapshots(name, unit, &[rpc_snapshot()], items)
}

fn run_with_snapshots(
    name: &str,
    unit: &str,
    snapshots: &[Vec<u8>],
    items: Value,
) -> (crate::analyze_cli_support::Run, Vec<Value>) {
    let ws = Workspace::new(name);
    let run = analyze(&request_over(
        &ws,
        unit,
        &crate::zone_search::rpc_document(),
        snapshots,
        json!({"items": items}),
    ));
    let items = run.document()["items"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    (run, items)
}

/// The settled documents of the two MITL items, byte for byte: a proved item
/// and a refuted one with its exact-delay counterexample.
#[trace("TC-1592", "FR-632-AC-1")]
#[test]
fn the_timed_outcome_document_bytes_are_pinned() {
    use sha2::{Digest, Sha256};
    let (_, items) = run(
        "timed-mitl-pin",
        &rpc_unit(
            4,
            &format!(
                "{}{}",
                settles("[0 ms, 3 ms]").replace("Settles", "Within"),
                settles("[0 ms, 3 ms)").replace("Settles", "Short")
            ),
        ),
        json!([{"claim": "Within"}, {"claim": "Short"}]),
    );
    let digest = |item: &Value| -> (usize, String) {
        let bytes = serde_json::to_vec(item).expect("an item serializes");
        (
            bytes.len(),
            Sha256::digest(&bytes)
                .iter()
                .map(|byte| format!("{byte:02x}"))
                .collect(),
        )
    };
    let pinned = [
        (
            1992_usize,
            "6d7450f83e6ffdbf53050e72f827cf634a5b4e120874449c568d5c62f9978d8c".to_owned(),
        ),
        (
            36295_usize,
            "7d6478940cbdc63f3f0ca9bc850133dc5352c8e6f65f19c3eb736e512b6532e8".to_owned(),
        ),
    ];
    assert_eq!(items.len(), pinned.len());
    for (item, expected) in items.iter().zip(pinned) {
        let tool = &item["accounting"]["tool"];
        assert_eq!(tool["name"], env!("CARGO_PKG_NAME"));
        assert_eq!(tool["version"], env!("CARGO_PKG_VERSION"));
        // The pins predate the 0.3.0 release. Compare every other byte
        // against the original documents after checking the live version.
        let mut original = item.clone();
        original["accounting"]["tool"]["version"] = json!("0.2.4");
        assert_eq!(digest(&original), expected);
    }
}

/// FR-632-AC-1: the MITL claim proves with basis `zone-certified` and
/// certification `certified` when the reply fits its interval, and refutes
/// with a counterexample whose delays are exact rationals when the interval
/// is cut short; the counterexample replays.
#[trace("TC-1592", "FR-632-AC-1")]
#[test]
fn an_mitl_claim_proves_certified_and_refutes_with_exact_delays() {
    let (run, items) = run(
        "timed-mitl",
        &rpc_unit(
            4,
            &format!(
                "{}{}",
                settles("[0 ms, 3 ms]").replace("Settles", "Within"),
                settles("[0 ms, 3 ms)").replace("Settles", "Short")
            ),
        ),
        json!([{"claim": "Within"}, {"claim": "Short"}]),
    );
    assert_eq!(label(&items[0]), "proved");
    assert_eq!(items[0]["record"]["basis"]["type"], "zone-certified");
    assert_eq!(items[0]["record"]["certification"], "certified");
    assert_eq!(label(&items[1]), "refuted");
    assert_eq!(items[1]["replay"]["reproduced"], true);
    let steps = items[1]["counterexample"]["prefix"]
        .as_array()
        .expect("a finite prefix");
    // FR-241 takes the least admissible delays: `send` at 0, then `reply` at 3 (the
    // violating position of `[0 ms, 3 ms)`). The lasso tail is the engine's.
    let head: Vec<(String, String, String)> = steps
        .iter()
        .take(2)
        .map(|step| {
            let delay = &step["delay"];
            (
                delay["numerator"].as_str().unwrap_or("-").to_owned(),
                delay["denominator"].as_str().unwrap_or("-").to_owned(),
                operation_name(step),
            )
        })
        .collect();
    let expected: Vec<(String, String, String)> = [("0", "1", "send"), ("3", "1", "reply")]
        .iter()
        .map(|(n, d, op)| ((*n).to_owned(), (*d).to_owned(), (*op).to_owned()))
        .collect();
    assert_eq!(head, expected, "{}", items[1]["counterexample"]);
    assert_eq!(run.exit, 10);
}

/// FR-626-AC-3: the derived time-lock-freedom item of the timed subject
/// proves when every reachable state lets time diverge, and refutes with a
/// concretised, replayed counterexample when a strict guard stalls it.
#[trace("TC-1586", "FR-626-AC-3")]
#[test]
fn time_lock_freedom_proves_and_refutes_over_a_timed_subject() {
    let item = json!([{"claim": "M", "temporal": {"item_kind": "time-lock-freedom"}}]);
    let (_, items) = run("timed-lock-free", &rpc_unit(4, ""), item.clone());
    assert_eq!(label(&items[0]), "proved");
    assert_eq!(items[0]["record"]["certification"], "certified");
    let (run, items) = run("timed-lock", &rpc_unit_with(3, "> 3", ">", ""), item);
    assert_eq!(label(&items[0]), "refuted", "{}", items[0]);
    assert_eq!(items[0]["counterexample"]["kind"], "time-lock");
    assert_eq!(items[0]["replay"]["reproduced"], true);
    assert_eq!(run.exit, 10);
}

/// The timed subject keeps its own anchor and EN-6 proof when another
/// selected model declares `terminal any`.
#[trace("FSpec-FR-368-AC-22")]
#[test]
fn a_named_time_lock_item_requires_the_model_the_subject_reads() {
    let ws = Workspace::new("timed-model-anchor");
    ws.write("unread.json", &crate::counter::document(false));
    let aliases = format!("model N = \"{}\";\nmodel M =", crate::counter::PACKAGE);
    let unit =
        rpc_unit(4, "terminal Unread using v on N any;\n").replacen("model M =", &aliases, 1);
    let mut models = crate::analyze_cli_support::request_members(None)["models"].clone();
    models.as_array_mut().expect("models").push(json!({
        "format": "semantic-ir/2.0.0",
        "source": {"file": "unread.json", "authority": "test", "identity": "unread-counter",
            "document": "UnreadCounter", "formal_revision": 1}
    }));
    let run = analyze(&request_over(
        &ws,
        &unit,
        &crate::zone_search::rpc_document(),
        &[rpc_snapshot()],
        json!({"models": models, "items": [
            {"claim": "N", "temporal": {"item_kind": "time-lock-freedom"}},
            {"claim": "M", "temporal": {"item_kind": "time-lock-freedom"}}
        ]}),
    ));
    let unread = run.item(0);
    assert_eq!(
        unread["record"]["diagnostic"]["code"], "invalid_capability",
        "{unread}"
    );
    assert_eq!(
        unread["record"]["diagnostic"]["cause"], "inapplicable-kind",
        "{unread}"
    );
    assert!(unread["request"].is_null(), "{unread}");
    let read = run.item(1);
    assert_eq!(label(&read), "proved", "{read}");
    assert_eq!(read["record"]["certification"], "certified", "{read}");
    assert_eq!(
        read["request"]["claim"]["node"]["package"],
        crate::timed_world::PACKAGE,
        "{read}"
    );
}

/// FR-626: the derived deadlock-freedom item of the timed subject is decided
/// on zones as well.
#[trace("TC-1586", "FR-626-AC-1")]
#[test]
fn deadlock_freedom_is_decided_over_a_timed_subject() {
    let (_, items) = run(
        "timed-deadlock",
        &rpc_unit(4, ""),
        json!([{"claim": "M", "temporal": {"item_kind": "deadlock-freedom"}}]),
    );
    assert_eq!(label(&items[0]), "proved", "{}", items[0]);
    assert_eq!(items[0]["request"]["candidates"]["backends"][0], "en-6");
}

/// FR-625-AC-3 on zones: a symbolic-state budget returns `incomplete` naming
/// the limit, never a verdict.
#[trace("TC-1592", "FR-632-AC-1")]
#[test]
fn a_zone_state_budget_is_incomplete() {
    let (run, items) = run(
        "timed-budget",
        &rpc_unit(4, &settles("[0 ms, 3 ms]")),
        json!([{"claim": "Settles", "temporal": {"limits": {"max_states": 2}}}]),
    );
    assert_eq!(label(&items[0]), "incomplete");
    assert_eq!(run.exit, 22);
}

/// FR-255-AC-25: a timed item's `temporal.limits.max_states` and the
/// caller's `zone_check.max_symbolic_states` are one bound given twice.
#[trace("FR-255-AC-25")]
#[test]
fn a_timed_item_limit_and_the_zone_setting_are_refused() {
    let ws = Workspace::new("timed-zone-conflict");
    let request = request_over(
        &ws,
        &rpc_unit(4, &settles("[0 ms, 3 ms]")),
        &crate::zone_search::rpc_document(),
        &[rpc_snapshot()],
        json!({"items": [{"claim": "Settles", "temporal": {"limits": {"max_states": 2}}}]}),
    );
    let run = crate::analyze_cli_support::analyze_under(
        &request,
        &[(fsl_foundation::Setting::ZoneCheckMaxSymbolicStates, 5)],
    );
    assert_eq!(run.exit, 20, "{}", run.document());
    let document = run.document().to_string();
    assert!(document.contains("items[0]"), "{document}");
    assert!(
        document.contains("zone_check.max_symbolic_states"),
        "{document}"
    );
}

/// FR-255-AC-49 (TC-721): the zone certificate of a timed claim is checked
/// under the caller's edge bound, which the stop names.
#[trace("TC-721", "FR-255-AC-49")]
#[test]
fn a_caller_certificate_edge_bound_stops_the_certificate_check() {
    let ws = Workspace::new("caller-certificate-edges");
    let request = request_over(
        &ws,
        &rpc_unit(4, &settles("[0 ms, 3 ms]")),
        &crate::zone_search::rpc_document(),
        &[rpc_snapshot()],
        json!({"items": [{"claim": "Settles"}]}),
    );
    let silent = crate::analyze_cli_support::analyze_under(&request, &[]);
    assert_eq!(label(&silent.item(0)), "proved", "{}", silent.document());
    let run = crate::analyze_cli_support::analyze_under(
        &request,
        &[(
            fsl_foundation::Setting::CertificateCheckMaxCertificateEdges,
            1,
        )],
    );
    let item = run.item(0);
    assert_ne!(item["record"]["certification"], "certified", "{item}");
    assert!(
        item.to_string()
            .contains("certificate_check.max_certificate_edges"),
        "{item}"
    );
}

/// QSL-2129: a clock bound of the wrong dimension (a bare number against a
/// `Time` clock) is refused at check, before any item runs.
#[trace("TC-1592", "FR-632-AC-1")]
#[test]
fn a_wrong_dimension_clock_bound_is_refused_at_check() {
    let unit = rpc_unit(4, "").replace("self.x <= 3 ms", "self.x <= 3");
    let ws = Workspace::new("timed-dimension");
    let run = analyze(&request_over(
        &ws,
        &unit,
        &crate::zone_search::rpc_document(),
        &[rpc_snapshot()],
        json!({"items": []}),
    ));
    assert_eq!(run.exit, 20);
    assert_eq!(run.document()["items"], json!([]));
    assert_ne!(run.document()["last_stage"], Value::Null);
}

fn run_over(
    name: &str,
    unit: &str,
    document: &[u8],
    items: Value,
) -> (crate::analyze_cli_support::Run, Vec<Value>) {
    let ws = Workspace::new(name);
    let run = analyze(&request_over(
        &ws,
        unit,
        document,
        &[rpc_snapshot()],
        json!({"items": items}),
    ));
    let items = run.document()["items"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    (run, items)
}

/// QSL-2129: a timed subject whose clock owner takes an unbounded `Integer`
/// parameter needs a proof bound, as zone search reports it; the request's
/// subject cannot make the item an engine fault.
#[trace("TC-694")]
#[test]
fn a_timed_subject_with_an_unbounded_root_requires_a_bound() {
    let document = crate::timed_world::document_unbounded(
        &["x"],
        &[
            ("send", &["phase", "inflight", "late", "x"]),
            ("reply", &["phase", "inflight", "late"]),
            ("timeout", &["phase"]),
            ("reset", &["phase"]),
        ],
    );
    let (run, items) = run_over(
        "timed-unbounded",
        &rpc_unit(4, &settles("[0 ms, 3 ms]")),
        &document,
        json!([{"claim": "Settles"}]),
    );
    let item = &items[0];
    assert_eq!(label(item), "unsupported", "{item}");
    assert_eq!(item["record"]["diagnostic"]["cause"], "unbounded-extent");
    assert_eq!(run.exit, 21);
}

/// A snapshot of two `Call` objects, so the subject holds two live clocks.
fn two_call_snapshot() -> Vec<u8> {
    let mut snapshot: Value =
        serde_json::from_slice(&rpc_snapshot()).expect("the snapshot is JSON");
    let objects = snapshot["populations"][0]["objects"]
        .as_array_mut()
        .expect("objects");
    let mut second = objects[0].clone();
    second["key"] = json!("d");
    objects.push(second);
    snapshot.to_string().into_bytes()
}

/// W6 FR-632-AC-3: `max_clocks` is read by a timed subject. Over two calls, a
/// budget of 1 stops EN-6 `incomplete` with `LimitReached{max_clocks}` and
/// value 1; on an untimed subject no route reads it, so the item is
/// `unsupported`.
#[trace("TC-1592", "FR-632-AC-3")]
#[test]
fn max_clocks_is_read_on_a_timed_subject_and_unrouted_on_an_untimed_one() {
    let ws = Workspace::new("timed-max-clocks");
    let timed = analyze(&request_over(
        &ws,
        &rpc_unit(4, &settles("[0 ms, 3 ms]")),
        &crate::zone_search::rpc_document(),
        &[two_call_snapshot()],
        json!({"items": [{"claim": "Settles", "temporal": {"limits": {"max_clocks": 1}}}]}),
    ));
    let item = timed.item(0);
    assert_eq!(label(&item), "incomplete", "{item}");
    assert_eq!(item["record"]["cause"]["kind"], "limit-reached", "{item}");
    assert_eq!(item["record"]["cause"]["limit"], "max_clocks", "{item}");
    assert_eq!(item["record"]["cause"]["value"], 1, "{item}");
    let ws = Workspace::new("untimed-max-clocks");
    let untimed = analyze(&crate::analyze_cli_support::counter_request(
        &ws,
        &crate::analyze_cli_support::bounded(),
        json!([{"claim": "Bounded", "temporal": {"limits": {"max_clocks": 1}}}]),
    ));
    assert_eq!(untimed.item(0)["record"]["result"], "unsupported");
}

/// a state-graph claim over a timed subject routes to EN-6 and
/// proves with a certified zone graph and an exact-delay witness.
#[trace("TC-2412")]
#[test]
fn a_state_graph_claim_over_a_timed_subject_proves_on_zones() {
    let (run, items) = run(
        "timed-state-graph",
        &rpc_unit(
            4,
            "possible Reaches using v over (c: M::Call) { c.phase = 1 }\n",
        ),
        json!([{"claim": "Reaches"}]),
    );
    let item = &items[0];
    assert_eq!(label(item), "proved", "{item}");
    assert_eq!(item["record"]["backend"], "en-6", "{item}");
    assert_eq!(item["record"]["basis"]["type"], "zone-certified", "{item}");
    assert_eq!(item["record"]["certification"], "certified", "{item}");
    assert_eq!(item["certificate"]["accepted"], true, "{item}");
    assert_eq!(item["certificate"]["checker"], "zone-certificate", "{item}");
    assert_eq!(
        item["certificate"]["document"]["state_graph"]["form"], "possible",
        "{item}"
    );
    let evidence = &item["record"]["evidence"];
    assert_eq!(evidence["arm"], "witness", "{item}");
    assert_eq!(
        evidence["paths"].as_array().map(Vec::len),
        Some(1),
        "{item}"
    );
    let steps = evidence["paths"][0]["path"]["steps"]
        .as_array()
        .expect("a concrete witness path");
    assert_eq!(steps.len(), 1, "{item}");
    assert_eq!(
        steps[0]["transition"]["operation"], "ix://test/timed/Call/send",
        "{item}"
    );
    assert_eq!(
        steps[0]["delay"],
        json!({"numerator": "0", "denominator": "1"}),
        "{item}"
    );
    assert_eq!(run.exit, 0);
}

/// The package route's directly reconstructed timed subset needs the selected
/// source unit to be direct; this is scale-equivalent to `timed_world::DENSE`.
fn direct_package_milliseconds(unit: String) -> String {
    unit.replacen(
        crate::timed_world::DENSE,
        "dimension Time;\nunit ms : Time = rational(1, 1);\ntime M dense unit ms;\n",
        1,
    )
}

#[trace("FR-125-AC-9", "FR-632-AC-1", "FR-940-AC-61")]
#[test]
fn compatible_zone_clauses_reuse_admission_on_both_routes() {
    use fsl_eval::simulation::model::take_preparation_counts;

    let unit = direct_package_milliseconds(rpc_unit(
        4,
        &format!(
            "{}{}",
            settles("[0 ms, 3 ms]").replace("Settles", "Within"),
            settles("[0 ms, 2 ms]").replace("Settles", "Early")
        ),
    ));
    for package in [false, true] {
        for checked in [false, true] {
            let run = |claims: &[&str]| {
                let ws =
                    Workspace::new(&format!("zone-prepare-{package}-{checked}-{}", claims.len()));
                let items: Vec<_> = claims.iter().map(|claim| json!({"claim": claim})).collect();
                let mut members = json!({"items": items});
                if checked {
                    members["evidence"] = json!("checked");
                }
                let source = request_over(
                    &ws,
                    &unit,
                    &crate::zone_search::rpc_document(),
                    &[rpc_snapshot()],
                    members,
                );
                let path = if package {
                    let request: Value =
                        serde_json::from_slice(&std::fs::read(source).unwrap()).unwrap();
                    let (members, _) = package_selection(&ws, &request["request"]);
                    ws.write(
                        "zone-package.json",
                        &serde_json::to_vec(&json!({"format": "native-analyze/1", "request": members}))
                            .unwrap(),
                    )
                } else {
                    source
                };
                let _ = take_preparation_counts();
                let outcome = analyze(&path);
                let counts = take_preparation_counts();
                (outcome, counts)
            };
            let (single, single_counts) = run(&["Within"]);
            let (many, many_counts) = run(&["Within", "Early"]);
            assert_eq!(label(&single.item(0)), "proved", "{}", single.document());
            assert_eq!(many.item(0), single.item(0));
            assert_eq!(label(&many.item(1)), "refuted", "{}", many.document());
            assert_eq!(many.item(0)["record"]["backend"], "en-6");
            eprintln!("zone package={package} checked={checked} single={single_counts:?} many={many_counts:?}");
            assert!(many_counts.root_sets_reused > single_counts.root_sets_reused);
        }
    }
}

#[trace("FR-626-AC-3")]
#[test]
fn a_named_time_lock_item_matches_its_source_route_from_a_handoff() {
    let reach = "possible Reaches using v over (c: M::Call) { c.phase = 1 }\n";
    let mut mismatched = Vec::new();
    for (result, exit, unit, max_states) in [
        ("proved", 0, rpc_unit(4, reach), None),
        ("refuted", 10, rpc_unit_with(3, "> 3", ">", reach), None),
        ("incomplete", 22, rpc_unit(4, reach), Some(2)),
    ] {
        let ws = Workspace::new(&format!("timed-derived-handoff-{result}"));
        let unit = direct_package_milliseconds(unit);
        let identity = crate::timed_world::PACKAGE;
        let mut selected =
            json!({"claim": identity, "temporal": {"item_kind": "time-lock-freedom"}});
        if let Some(max_states) = max_states {
            selected["temporal"]["limits"] = json!({"max_states": max_states});
        }
        let source_path = request_over(
            &ws,
            &unit,
            &crate::zone_search::rpc_document(),
            &[rpc_snapshot()],
            json!({"items": [selected, {"claim": "Reaches"}]}),
        );
        let source = analyze(&source_path);
        let request: Value =
            serde_json::from_slice(&std::fs::read(&source_path).expect("source request"))
                .expect("source request JSON");
        let (members, _) = package_selection(&ws, &request["request"]);
        std::fs::remove_file(ws.path("program.fsl")).expect("remove the authored unit");
        let handoff_sources = format!("{}/sources", crate::analyze_cli_support::HANDOFF);
        std::fs::remove_dir_all(ws.path(&handoff_sources)).expect("remove the handoff sources");
        let package = analyze(
            &ws.write(
                "package-analyze.json",
                json!({"format": "native-analyze/1", "request": members})
                    .to_string()
                    .as_bytes(),
            ),
        );
        let source_document = source.document();
        let package_document = package.document();
        assert_eq!(source.exit, exit, "{source_document}");
        let item = source.item(0);
        assert_eq!(label(&item), result, "{item}");
        assert_eq!(item["request_index"], 0, "{item}");
        assert_eq!(
            item["request"]["claim"]["node"]["package"], identity,
            "{item}"
        );
        assert_eq!(
            item["request"]["temporal"]["item_kind"], "time-lock-freedom",
            "{item}"
        );
        match result {
            "proved" => assert_eq!(item["record"]["certification"], "certified", "{item}"),
            "refuted" => {
                assert_eq!(item["counterexample"]["kind"], "time-lock", "{item}");
                assert_eq!(item["replay"]["reproduced"], true, "{item}");
            }
            _ => {
                assert_eq!(item["record"]["cause"]["kind"], "limit-reached", "{item}");
                assert!(item["counterexample"].is_null(), "{item}");
                assert!(item["certificate"].is_null(), "{item}");
            }
        }
        assert_eq!(label(&source.item(1)), "proved", "{source_document}");
        assert_eq!(label(&package.item(1)), "proved", "{package_document}");
        if package.exit != source.exit || package_document["items"] != source_document["items"] {
            mismatched.push(json!({"case": result, "source_exit": source.exit,
                "package_exit": package.exit, "source": source_document["items"],
                "package": package_document["items"]}));
        }
    }
    assert!(
        mismatched.is_empty(),
        "unequal source and package cases: {}",
        json!(mismatched)
    );
}

#[trace("FR-232-AC-1")]
#[test]
fn a_solo_package_time_lock_item_keeps_its_selected_model_and_clock_bound() {
    let unit = direct_package_milliseconds(rpc_unit(4, "terminal Done using v on M any;\n"));
    let selected = json!({"claim": crate::timed_world::PACKAGE,
        "temporal": {"item_kind": "time-lock-freedom", "limits": {"max_clocks": 1}}});
    let mut two_clocks: Value = serde_json::from_slice(&rpc_snapshot()).expect("snapshot");
    let objects = two_clocks["populations"][0]["objects"]
        .as_array_mut()
        .expect("Call objects");
    let mut second = objects[0].clone();
    second["key"] = json!("d");
    objects.push(second);
    for (name, snapshot, exit) in [
        ("one-clock", rpc_snapshot(), 0),
        (
            "two-clocks",
            serde_json::to_vec(&two_clocks).expect("two clocks"),
            22,
        ),
    ] {
        let ws = Workspace::new(&format!("solo-package-time-lock-{name}"));
        let source_path = request_over(
            &ws,
            &unit,
            &crate::zone_search::rpc_document(),
            &[snapshot],
            json!({"items": [selected.clone()]}),
        );
        let source = analyze(&source_path);
        let request: Value =
            serde_json::from_slice(&std::fs::read(&source_path).expect("source request"))
                .expect("source request JSON");
        let (members, _) = package_selection(&ws, &request["request"]);
        std::fs::remove_file(ws.path("program.fsl")).expect("remove the authored unit");
        std::fs::remove_dir_all(
            ws.path(&format!("{}/sources", crate::analyze_cli_support::HANDOFF)),
        )
        .expect("remove the handoff sources");
        let package = analyze(
            &ws.write(
                "package-analyze.json",
                json!({"format": "native-analyze/1", "request": members})
                    .to_string()
                    .as_bytes(),
            ),
        );
        let item = source.item(0);
        assert_eq!(source.exit, exit, "{}", source.document());
        assert_eq!(item["record"]["backend"], "en-6", "{item}");
        if exit == 0 {
            assert_eq!(label(&item), "proved", "{item}");
            assert_eq!(item["record"]["certification"], "certified", "{item}");
        } else {
            assert_eq!(label(&item), "incomplete", "{item}");
            assert_eq!(item["record"]["cause"]["limit"], "max_clocks", "{item}");
            assert_eq!(item["record"]["cause"]["value"], 1, "{item}");
        }
        assert_eq!(package.exit, source.exit, "{}", package.document());
        assert_eq!(package.document()["items"], json!([item]));
    }
}

/// FR-940-AC-39: selecting the same timed package by its handoff directory
/// settles the state-graph claim the source route settles, with the same
/// certified result.
#[trace("FR-940-AC-39")]
#[test]
fn a_timed_state_graph_claim_is_decided_from_a_package_selection() {
    let ws = Workspace::new("timed-package-state-graph");
    let items = json!([{"claim": "Reaches"}]);
    let source_path = request_over(
        &ws,
        &direct_package_milliseconds(rpc_unit(
            4,
            "possible Reaches using v over (c: M::Call) { c.phase = 1 }\n",
        )),
        &crate::zone_search::rpc_document(),
        &[rpc_snapshot()],
        json!({"items": items.clone()}),
    );
    let source = analyze(&source_path);
    let source_document: Value = source.document();
    assert_eq!(label(&source.item(0)), "proved", "{source_document}");

    let source_request: Value =
        serde_json::from_slice(&std::fs::read(&source_path).expect("source request"))
            .expect("source request JSON");
    let (members, _) = package_selection(&ws, &source_request["request"]);
    let package_path = ws.write(
        "package-analyze.json",
        json!({"format": "native-analyze/1", "request": members})
            .to_string()
            .as_bytes(),
    );
    let package = analyze(&package_path);
    let package_document: Value = package.document();
    assert_eq!(package.exit, source.exit, "{package_document}");
    assert_eq!(label(&package.item(0)), "proved", "{package_document}");
    assert_eq!(
        package.item(0)["record"],
        source.item(0)["record"],
        "{package_document}"
    );
    assert_eq!(
        package.item(0)["certificate"],
        source.item(0)["certificate"],
        "{package_document}"
    );
}

/// FR-940-AC-39, TC-2169: selected-package expected-elapsed analysis matches
/// the source route for the timed Retx model and its operation effect.
#[trace("FR-940-AC-39", "TC-2169")]
#[test]
fn package_retx_expected_elapsed_matches_source_route() {
    package_retx_claim_matches_source_route(
        "package-retx-2169",
        "inf",
        "every scheduler",
        "MeanLate",
        "expected elapsed until holds(c.late) <= 3 ms",
        "proved",
        0,
    );
}

/// FR-940-AC-39, TC-639: timed Retx MeanTime has package/source result and
/// certificate parity under the timed temporal profile.
#[trace("FR-940-AC-39", "TC-639")]
#[test]
fn package_retx_mean_time_timed_profile_matches_source_route() {
    package_retx_claim_matches_source_route(
        "package-retx-639",
        "ev",
        "every scheduler",
        "MeanLate",
        "expected elapsed until holds(c.late) <= 3 ms",
        "proved",
        0,
    );
}

/// FR-940-AC-39, TC-2494: elapsed quantiles retain package/source parity.
#[trace("FR-940-AC-39", "TC-2494")]
#[test]
fn package_retx_elapsed_quantile_matches_source_route() {
    package_retx_claim_matches_source_route(
        "package-retx-2494",
        "ev",
        "every scheduler",
        "MedianLate",
        "quantile 0.5 of (elapsed from holds(not c.late) until holds(c.late) within 5 ms) <= 3 ms",
        "proved",
        0,
    );
}

/// FR-940-AC-39, TC-633: fair timed Retx keeps package/source parity. It meets
/// FR-198's premises (one reset root, a quiescent goal), so both routes settle
/// `proved` at the minimum 10/9 ms, as the same claim without the fairness set
/// does.
#[trace("FR-940-AC-39", "TC-633")]
#[test]
fn package_retx_fair_mean_time_matches_source_route() {
    package_retx_claim_matches_source_route(
        "package-retx-633",
        "inf",
        "every scheduler fair strong M::Call::send",
        "MeanLow",
        "expected elapsed until holds(c.late) >= 1 ms",
        "proved",
        0,
    );
}

fn package_retx_claim_matches_source_route(
    workspace: &str,
    profile: &str,
    scheduler: &str,
    name: &str,
    form: &str,
    expected_label: &str,
    expected_exit: i32,
) {
    let ws = Workspace::new(workspace);
    let claim = format!(
        "probabilistic {name} using {profile} on M over (c: M::Call) under {scheduler} on origin \
         {{ {form} }}\n"
    );
    let profile_uri = if profile == "ev" {
        "filament.temporal.timed/v1"
    } else {
        "filament.temporal.infinite-trace/v1"
    };
    let profiles = format!("profile {profile} = \"{profile_uri}\";\n");
    let body = format!(
        "dimension Time; unit ms : Time = rational(1, 1);\n\
         time M dense unit ms;\n\
         pre Send using v on M::Call::send {{ not self.late and self.x >= 1 ms }}\n\
         post Sent using v on M::Call::send {{ self.late = not lost and self.x = 0 ms }}\n\
         random M::Call::send(lost) ~ {{ true: 1, false: 9 }};\n\
         time invariant Deadline when {{ not self.late }} {{ self.x <= 2 ms }}\n\
         {claim}"
    );
    let unit = crate::timed_world::unit_text("test/timed", &profiles, &body);
    let mut model: Value = serde_json::from_slice(&crate::timed_world::document(
        &["x"],
        &[("send", &["late", "x"])],
    ))
    .expect("the Retx model is JSON");
    let call = model["types"]
        .as_array_mut()
        .expect("the Retx model has types")
        .iter_mut()
        .find(|ty| ty["kind"]["name"] == "object_type")
        .expect("the Retx model has Call");
    call["operations"][0]["params"] = json!([{
        "identity": format!("{}/lost", crate::timed_world::ident("Call/send")),
        "name": "lost", "typeRef": "ix://filament/native/Boolean",
        "presence": "required", "nullable": false, "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"source": {"sourceIdentity": crate::timed_world::ident("spec"),
            "path": "spec.fspec", "startLine": 1, "startColumn": 1}},
    }]);
    let snapshot = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "start"},
        "observation": "current",
        "model": {"identity": crate::timed_world::PACKAGE},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": crate::timed_world::ident("calls"), "complete": true,
            "objects": [{"key": "c", "type": crate::timed_world::ident("Call"),
                "fields": {"phase": {"integer": "0"}, "inflight": {"boolean": false},
                    "late": {"boolean": false}, "retried": {"boolean": false}}}]}],
    });
    let mut request_members = json!({"items": [{"claim": name}]});
    if expected_label == "proved" {
        request_members["evidence"] = json!("checked");
    }
    let source_path = request_over(
        &ws,
        &unit,
        &model.to_string().into_bytes(),
        &[snapshot.to_string().into_bytes()],
        request_members,
    );
    let source = analyze(&source_path);
    let source_item = source.item(0);
    assert_eq!(source.exit, expected_exit, "{}", source.document());
    assert_eq!(label(&source_item), expected_label, "{}", source.document());
    if expected_label == "proved" {
        assert!(source_item["certificate"].is_object(), "{source_item}");
    }
    if expected_label == "incomplete" {
        assert_eq!(
            source_item["record"]["cause"]["kind"],
            "route-unavailable",
            "{}",
            source.document()
        );
        assert_eq!(
            source_item["record"]["cause"]["reason"],
            "region-mdp",
            "{}",
            source.document()
        );
    }
    let source_request: Value = serde_json::from_slice(
        &std::fs::read(&source_path).expect("the source request is readable"),
    )
    .expect("the source request is JSON");
    let (members, _) = package_selection(&ws, &source_request["request"]);
    let package_path = ws.write(
        "analyze-package.json",
        json!({"format": "native-analyze/1", "request": members})
            .to_string()
            .as_bytes(),
    );
    let package = analyze(&package_path);
    let package_item = package.item(0);
    assert_eq!(package.exit, expected_exit, "{}", package.document());
    assert_eq!(
        label(&package_item),
        expected_label,
        "{}",
        package.document()
    );
    if expected_label == "incomplete" {
        assert_eq!(
            package_item["record"]["cause"]["kind"],
            "route-unavailable",
            "{}",
            package.document()
        );
        assert_eq!(
            package_item["record"]["cause"]["reason"],
            "region-mdp",
            "{}",
            package.document()
        );
    }
    assert_eq!(package.item(0)["record"], source.item(0)["record"]);
    assert_eq!(
        package.item(0)["certificate"],
        source.item(0)["certificate"]
    );
}

/// The data predicate is the second argument itself. Both values of the
/// first argument must be possible, and neither can stand in for the second.
#[trace("FR-231-AC-5")]
#[test]
fn package_timed_guard_reads_the_second_boolean_argument() {
    use crate::timed_world::{boolean_parameter, document, unit_text, DENSE, PACKAGE};

    let ws = Workspace::new("timed-package-guard-argument");
    let mut model: Value =
        serde_json::from_slice(&document(&["x"], &[("work", &["late", "inflight"])]))
            .expect("timed model");
    model["types"][1]["operations"][0]["params"] = json!([
        boolean_parameter("work", "a"),
        boolean_parameter("work", "b")
    ]);
    let unit = direct_package_milliseconds(unit_text(
        PACKAGE,
        crate::zone_search::TIMED,
        &format!(
            "{DENSE}\
             pre Ready using v on M::Call::work {{ b and self.x >= 1 ms }}\n\
             post Done using v on M::Call::work {{ self.late = a and self.inflight = b }}\n\
             possible FirstFalse using v over (c: M::Call) {{ not c.late and c.inflight }}\n\
             possible FirstTrue using v over (c: M::Call) {{ c.late and c.inflight }}\n\
             possible SecondFalse using v over (c: M::Call) {{ c.late and not c.inflight }}\n"
        ),
    ));
    let source_path = request_over(
        &ws,
        &unit,
        &serde_json::to_vec(&model).expect("model JSON"),
        &[rpc_snapshot()],
        json!({"items": [
            {"claim": "FirstFalse"}, {"claim": "FirstTrue"}, {"claim": "SecondFalse"}
        ]}),
    );
    let source = analyze(&source_path);
    let request: Value = serde_json::from_slice(&std::fs::read(&source_path).expect("request"))
        .expect("request JSON");
    let (members, _) = package_selection(&ws, &request["request"]);
    let package = analyze(
        &ws.write(
            "package-guard-argument.json",
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        ),
    );
    assert_eq!(package.exit, source.exit, "{}", package.document());
    for (index, expected) in ["proved", "proved", "refuted"].into_iter().enumerate() {
        let item = source.item(index);
        assert_eq!(label(&item), expected, "{}", source.document());
        assert_eq!(package.item(index)["record"], item["record"]);
        assert_eq!(package.item(index)["certificate"], item["certificate"]);
    }
}

/// FR-940-AC-39: each package guard disjunct keeps its own data predicate,
/// matching the source route on the same timed model.
#[trace("FR-940-AC-39")]
#[test]
fn package_timed_guard_parts_match_their_source_predicates() {
    let ws = Workspace::new("timed-package-guard-parts");
    let unit = direct_package_milliseconds(rpc_unit(
        4,
        "possible Reaches using v over (c: M::Call) { c.phase = 1 }\n",
    ))
    .replace(
        "pre SendIdle using v on M::Call::send { self.phase = 0 }",
        "pre SendIdle using v on M::Call::send { \
                 (self.phase = 0 and self.x <= 0 ms) or \
                 (self.phase = 1 and self.x >= 0 ms) }",
    );
    let items = json!([{"claim": "Reaches"}]);
    let source_path = request_over(
        &ws,
        &unit,
        &crate::zone_search::rpc_document(),
        &[rpc_snapshot()],
        json!({"items": items.clone()}),
    );
    let source = analyze(&source_path);
    assert_eq!(label(&source.item(0)), "proved", "{}", source.document());

    let source_request: Value =
        serde_json::from_slice(&std::fs::read(&source_path).expect("source request"))
            .expect("source request JSON");
    let (members, _) = package_selection(&ws, &source_request["request"]);
    let package_path = ws.write(
        "package-guard-parts.json",
        json!({"format": "native-analyze/1", "request": members})
            .to_string()
            .as_bytes(),
    );
    let package = analyze(&package_path);
    assert_eq!(package.exit, source.exit, "{}", package.document());
    assert_eq!(package.item(0)["record"], source.item(0)["record"]);
    assert_eq!(
        package.item(0)["certificate"],
        source.item(0)["certificate"]
    );
}

/// FR-940-AC-39: each package guard part must retain its own data predicate;
/// another disjunct cannot make its clock constraint effective.
#[trace("FR-940-AC-39")]
#[test]
fn package_timed_guard_parts_do_not_share_the_disjunction_predicate() {
    let ws = Workspace::new("timed-package-guard-part-identity");
    let unit = direct_package_milliseconds(rpc_unit(
        4,
        "possible Reaches using v over (c: M::Call) { c.phase = 1 }\n",
    ))
    .replace(
        "pre SendIdle using v on M::Call::send { self.phase = 0 }",
        "pre SendIdle using v on M::Call::send { \
                 (self.phase = 0 and self.x < 0 ms) or \
                 (self.phase = 2 and self.x >= 0 ms) }",
    );
    let source_path = request_over(
        &ws,
        &unit,
        &crate::zone_search::rpc_document(),
        &[rpc_snapshot()],
        json!({"items": [{"claim": "Reaches"}]}),
    );
    let source = analyze(&source_path);
    let source_request: Value =
        serde_json::from_slice(&std::fs::read(&source_path).expect("source request"))
            .expect("source request JSON");
    let (members, _) = package_selection(&ws, &source_request["request"]);
    let package_path = ws.write(
        "package-guard-part-identity.json",
        json!({"format": "native-analyze/1", "request": members})
            .to_string()
            .as_bytes(),
    );
    let package = analyze(&package_path);
    assert_eq!(package.exit, source.exit, "{}", package.document());
    assert_eq!(label(&package.item(0)), label(&source.item(0)));
    assert_eq!(package.item(0)["record"], source.item(0)["record"]);
    assert_eq!(
        package.item(0)["certificate"],
        source.item(0)["certificate"]
    );
}

fn certified_delayed_send(item: &Value) -> &Value {
    assert_eq!(label(item), "proved", "{item}");
    assert_eq!(item["record"]["backend"], "en-6", "{item}");
    assert_eq!(item["record"]["basis"]["type"], "zone-certified", "{item}");
    assert_eq!(item["record"]["certification"], "certified", "{item}");
    assert_eq!(item["certificate"]["accepted"], true, "{item}");
    assert_eq!(item["certificate"]["checker"], "zone-certificate", "{item}");
    let paths = item["record"]["evidence"]["paths"]
        .as_array()
        .expect("a certified witness has paths");
    let [path] = paths.as_slice() else {
        panic!("one witness path: {item}");
    };
    let steps = path["path"]["steps"].as_array().expect("concrete steps");
    let [step] = steps.as_slice() else {
        panic!("one send reaches the waiting state: {item}");
    };
    assert_eq!(
        step["transition"]["operation"], "ix://test/timed/Call/send",
        "{item}"
    );
    let numerator = fixture_integer(step["delay"]["numerator"].as_str().expect("a delay numerator"));
    let denominator = fixture_integer(
        step["delay"]["denominator"]
            .as_str()
            .expect("a delay denominator"),
    );
    let delay = Rational::from_parts(&numerator, &denominator, fixture_bounds())
        .expect("an exact delay");
    assert!(
        !fixture_less(&delay, &fixture_rational(1, 1)),
        "the send guard requires at least 1 ms: {item}"
    );
    step
}

/// Multiple postconditions retain the resetting clause and give the same
/// certified timed witness on the source and package routes.
#[trace("FR-940-AC-39", "FR-230-AC-54")]
#[test]
fn package_timed_postconditions_preserve_the_clock_reset() {
    let ws = Workspace::new("timed-package-postcondition-ambiguity");
    let unit = direct_package_milliseconds(rpc_unit(
        4,
        "possible Reaches using v over (c: M::Call) { c.phase = 1 }\n",
    ))
    .replace(
        "post Send using v on M::Call::send { self.phase = 1 and self.inflight and not self.late and self.x = 0 ms }",
        "post Send using v on M::Call::send { self.phase = 1 and self.inflight and not self.late and self.x = 0 ms }\n\
         post SendAgain using v on M::Call::send { self.phase = 1 }",
    )
    .replace(
        "pre SendIdle using v on M::Call::send { self.phase = 0 }",
        "pre SendIdle using v on M::Call::send { self.phase = 0 and self.x >= 1 ms }",
    );
    assert_eq!(unit.matches("post Send").count(), 2);
    let source_path = request_over(
        &ws,
        &unit,
        &crate::zone_search::rpc_document(),
        &[rpc_snapshot()],
        json!({"items": [{"claim": "Reaches"}]}),
    );
    let source = analyze(&source_path);
    let source_request: Value =
        serde_json::from_slice(&std::fs::read(&source_path).expect("source request"))
            .expect("source request JSON");
    let (members, _) = package_selection(&ws, &source_request["request"]);
    let package_path = ws.write(
        "package-postcondition-ambiguity.json",
        json!({"format": "native-analyze/1", "request": members})
            .to_string()
            .as_bytes(),
    );
    let package = analyze(&package_path);
    assert_eq!(source.exit, 0, "{}", source.document());
    assert_eq!(package.exit, source.exit, "{}", package.document());
    let item = package.item(0);
    assert_eq!(item, source.item(0));
    let step = certified_delayed_send(&item);
    let post = decoded_state(&step["post_state"]);
    let clocks = post["clocks"]
        .as_array()
        .expect("the timed post-state's clocks");
    let [clock] = clocks.as_slice() else {
        panic!("one retained clock: {post}");
    };
    assert_eq!(
        clock["field"],
        json!({"package": "test/timed", "node": "ix://test/timed/Call/x"})
    );
    assert_eq!(
        clock["value"],
        json!({"type": "rational", "numerator": "0", "denominator": "1"})
    );
}

/// Multiple preconditions retain independent lower and upper clock bounds
/// in the joined guard, and certify the same timed witness on both routes.
#[trace("FR-940-AC-39", "FR-230-AC-54")]
#[test]
fn package_timed_preconditions_conjoin_their_clock_guards() {
    let ws = Workspace::new("timed-package-precondition-ambiguity");
    let body = direct_package_milliseconds(crate::analyze_family_support::rpc_body_with(
        4,
        ">= 1",
        ">=",
        "possible Reaches using v over (c: M::Call) { c.phase = 1 }\n",
    ))
    .replace(
        "pre SendIdle using v on M::Call::send { self.phase = 0 }",
        "pre SendIdle using v on M::Call::send { self.phase = 0 and self.x >= 1 ms }\n\
         pre SendIdleAgain using v on M::Call::send { self.phase = 0 and self.x <= 2 ms }",
    );
    let world = crate::timed_world::world(
        &crate::zone_search::rpc_document(),
        crate::zone_search::TIMED,
        &body,
    );
    let unit = String::from_utf8(world.extra.unit.clone()).expect("the authored unit is UTF-8");
    assert_eq!(unit.matches("pre SendIdle").count(), 2);
    let source_path = request_over(
        &ws,
        &unit,
        &crate::zone_search::rpc_document(),
        &[rpc_snapshot()],
        json!({"items": [{"claim": "Reaches"}]}),
    );
    let source = analyze(&source_path);
    let source_request: Value =
        serde_json::from_slice(&std::fs::read(&source_path).expect("source request"))
            .expect("source request JSON");
    let (members, bytes) = package_selection(&ws, &source_request["request"]);
    let request = world.request();
    let admitted = fsl_package::admit_checked_package(
        &bytes,
        request.packages,
        fsl_package::V2ReadLimits::fixture(),
    )
    .expect("the same compiled package is admitted");
    let fixture = FixtureContext::new();
    let identities = std::fs::read(ws.path("handoff/identities.json")).expect("identity rows");
    let identities = fsl_package::ReadIdentityRows::read(&identities, &admitted, fixture.bounds(), fixture.storage())
        .expect("the original identity rows join");
    let equality = std::fs::read(ws.path("handoff/equality.json")).expect("equality rows");
    let equality = fsl_package::ReadEqualityRows::read(
        &equality,
        &admitted,
        fixture.bounds(),
        fixture.storage(),
    )
        .expect("the original equality rows join");
    let bare = fsl_package::BarePackage::new(&admitted)
        .with_supply(
            fsl_package::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the original package supply joins");
    let retained = fsl_eval::simulation::model::PackageModelInput::of_bounded(
        &bare,
        request.packages,
        request.limits.normalization,
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the timed input is admitted");
    let consumer = retained.input();
    let [model] = consumer.timed_models else {
        panic!("one retained timed model");
    };
    let model_name = model.model().to_owned();
    let root = TestRoot::with_cancel(fixture.bounds().cancel());
    let mut exec = root.exec();
    let system = fsl_eval::simulation::model::ModelSystem::new(
        fsl_eval::simulation::model::ModelSimulationRequest {
            input: consumer,
            ..request
        },
        &mut exec,
    )
    .expect("the same snapshot and population bind to the package");
    let timed = TimedSystem::new(&system, &model_name, &exec).expect("the carried timed model");
    let initial = timed
        .initial(&exec)
        .expect("the original initial state");
    let [initial] = initial.as_slice() else {
        panic!("one original initial state");
    };
    let sends: Vec<_> = timed
        .guarded_steps(initial.discrete(), &mut exec)
        .expect("the admitted guards expand")
        .into_iter()
        .filter(|step| step.operation().contains("ix://test/timed/Call/send"))
        .collect();
    assert!(!sends.is_empty(), "the send has genuine successors");
    let whole = |value: i64| fixture_rational(value, 1);
    for send in &sends {
        // Composition keeps the first clause as the display owner. Both
        // clauses' independent bounds remain in the joined part below.
        assert_eq!(send.guards(), ["SendIdle"]);
        let [part] = send.parts() else {
            panic!("one conjunctive guard part: {send:?}");
        };
        assert_eq!(part.len(), 2, "both independent constraints: {send:?}");
        assert!(part.iter().all(|constraint| constraint.place() == 0));
        let enabled = |value| {
            part.iter().all(|constraint| {
                constraint
                    .holds(&[whole(value)][..], fixture_bounds(), fixture_storage())
                    .expect("the fixture comparison fits")
            })
        };
        assert!(!enabled(0), "the first clause excludes an early send");
        assert!(enabled(1));
        assert!(enabled(2));
        assert!(!enabled(3), "the second clause excludes a late send");
    }
    let package_path = ws.write(
        "package-precondition-ambiguity.json",
        json!({"format": "native-analyze/1", "request": members})
            .to_string()
            .as_bytes(),
    );
    let package = analyze(&package_path);
    assert_eq!(source.exit, 0, "{}", source.document());
    assert_eq!(package.exit, source.exit, "{}", package.document());
    let item = package.item(0);
    assert_eq!(item, source.item(0));
    certified_delayed_send(&item);
}

/// FR-940-AC-39: timed invariants of a package selection reach state-graph
/// analysis and match the source route's result and certificate.
#[trace("FR-940-AC-39")]
#[test]
fn package_timed_invariant_matches_its_source_route() {
    let ws = Workspace::new("timed-package-strict-origin");
    let unit = direct_package_milliseconds(rpc_unit(
        4,
        "possible Reaches using v over (c: M::Call) { c.phase = 1 }\n",
    ))
    .replace("self.x <= 3 ms", "self.x < 3 ms");
    let items = json!([{"claim": "Reaches"}]);
    let source_path = request_over(
        &ws,
        &unit,
        &crate::zone_search::rpc_document(),
        &[rpc_snapshot()],
        json!({"items": items}),
    );
    let source = analyze(&source_path);
    let source_request: Value =
        serde_json::from_slice(&std::fs::read(&source_path).expect("source request"))
            .expect("source request JSON");
    let (members, _) = package_selection(&ws, &source_request["request"]);
    let package_path = ws.write(
        "package-strict-origin.json",
        json!({"format": "native-analyze/1", "request": members})
            .to_string()
            .as_bytes(),
    );
    let package = analyze(&package_path);
    let item = package.item(0);
    let source_item = source.item(0);
    assert_eq!(label(&item), "proved", "{item}");
    assert_eq!(label(&source_item), "proved", "{source_item}");
    assert_eq!(item["record"], source_item["record"]);
    assert_eq!(item["certificate"], source_item["certificate"]);
}

/// An item carrying a member no route reads (`witness_samples` on a clause)
/// settles `unsupported` `unsupported-requested-capability` even where its
/// subject is unbounded: it is never told to add a bound that would still
/// leave it unsupported.
#[trace("TC-762")]
#[test]
fn an_unread_member_settles_unsupported_not_requires_bound() {
    let document = crate::timed_world::document_unbounded(
        &["x"],
        &[
            ("send", &["phase", "inflight", "late", "x"]),
            ("reply", &["phase", "inflight", "late"]),
            ("timeout", &["phase"]),
            ("reset", &["phase"]),
        ],
    );
    let (run, items) = run_over(
        "timed-unread",
        &rpc_unit(4, &settles("[0 ms, 3 ms]")),
        &document,
        json!([{"claim": "Settles", "temporal": {"witness_samples": 2}}]),
    );
    let item = &items[0];
    assert_eq!(label(item), "unsupported", "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["cause"], "unsupported-requested-capability",
        "{item}"
    );
    assert_eq!(run.exit, 21);
}

/// The operation's name in `step`'s transition, whose `operation` is its
/// `node` URI (FR-120, FSpec FR-181); `-` when it is not one.
fn operation_name(step: &Value) -> String {
    step["transition"]["operation"]
        .as_str()
        .and_then(|uri| uri.strip_prefix("ix://"))
        .and_then(|node| node.rsplit('/').next())
        .map_or_else(|| "-".to_owned(), str::to_owned)
}

/// The first two steps of `item`'s counterexample: each delay's numerator and
/// denominator and its operation's name.
fn head(item: &Value) -> Vec<(String, String, String)> {
    item["counterexample"]["prefix"]
        .as_array()
        .expect("a finite prefix")
        .iter()
        .take(2)
        .map(|step| {
            let delay = &step["delay"];
            (
                delay["numerator"].as_str().unwrap_or("-").to_owned(),
                delay["denominator"].as_str().unwrap_or("-").to_owned(),
                operation_name(step),
            )
        })
        .collect()
}

/// FR-632-AC-2: with `options.method` `digital-clocks` the closed `Rpc`
/// subject settles the MITL claims as the zone route does on both source
/// and checked package inputs. Within 3 ms is proved with an exhaustive
/// basis. Within 2 ms is refuted by `send` at 0 and `reply` after 3 ms,
/// a counterexample that replays.
#[trace("TC-1592", "TC-3322", "FR-632-AC-2")]
#[test]
fn digital_clocks_settle_mitl_claims_as_zones_do() {
    let unit = direct_package_milliseconds(rpc_unit(
        4,
        &format!(
            "{}{}",
            settles("[0 ms, 3 ms]").replace("Settles", "Within"),
            settles("[0 ms, 2 ms]").replace("Settles", "Early")
        ),
    ));
    let workspace = Workspace::new("timed-digital-mitl");
    let source_path = request_over(
        &workspace,
        &unit,
        &crate::zone_search::rpc_document(),
        &[rpc_snapshot()],
        json!({
            "evidence": "checked",
            "items": [
                {"claim": "Within", "options": {"method": "digital-clocks"}},
                {"claim": "Early", "options": {"method": "digital-clocks"}},
                {"claim": "Within", "options": {"method": "zones"}},
                {"claim": "Early", "options": {"method": "zones"}}
            ]
        }),
    );
    let source_request: Value =
        serde_json::from_slice(&std::fs::read(&source_path).expect("source request"))
            .expect("source request JSON");
    let (members, _) = package_selection(&workspace, &source_request["request"]);
    let package_path = workspace.write(
        "package-analyze.json",
        &serde_json::to_vec(&json!({"format": "native-analyze/1", "request": members}))
            .expect("serializable package request"),
    );
    let expected: Vec<(String, String, String)> = [("0", "1", "send"), ("3", "1", "reply")]
        .iter()
        .map(|(n, d, op)| ((*n).to_owned(), (*d).to_owned(), (*op).to_owned()))
        .collect();

    for (form, request) in [("source", source_path), ("package", package_path)] {
        let run = analyze(&request);
        let document = run.document();
        assert_eq!(run.exit, 10, "{form}: {document}");
        let items = document["items"].as_array().expect("timed analysis items");
        assert_eq!(items.len(), 4, "{form}: {document}");

        for (index, backend) in [(0, "en-1"), (2, "en-6")] {
            let proved = &items[index];
            let refuted = &items[index + 1];
            assert_eq!(proved["record"]["backend"], backend, "{form}: {proved}");
            assert_eq!(refuted["record"]["backend"], backend, "{form}: {refuted}");
            assert_eq!(label(proved), "proved", "{form}: {proved}");
            assert_eq!(label(refuted), "refuted", "{form}: {refuted}");
        }
        assert_eq!(
            items[0]["record"]["basis"]["type"], "exhaustive",
            "{form}: {}",
            items[0]
        );
        let exploration = &items[0]["exploration"];
        let state_count = |field: &str| {
            exploration[field]
                .as_str()
                .expect("a state count")
                .parse::<u64>()
                .expect("a numeric state count")
        };
        let claim_states = state_count("automaton_states");
        assert!(
            (1..state_count("states")).contains(&claim_states),
            "{form}: claim and product states must be counted separately: {exploration}"
        );
        assert_eq!(
            items[1]["replay"]["reproduced"], true,
            "{form}: {}",
            items[1]
        );
        assert_eq!(
            head(&items[1]),
            expected,
            "{form}: {}",
            items[1]["counterexample"]
        );
    }
}

/// FR-126's EN-1 statistics report the greatest automaton-state count of one
/// binding, even when different bindings reach disjoint claim states.
#[trace("TC-1592", "FR-632-AC-2")]
#[test]
fn digital_automaton_states_are_the_maximum_per_binding() {
    let body = format!(
        "{}\
         pre Idle using v on M::Call::idle {{ self.phase = 0 and self.phase = 1 }}\n\
         temporal BindingStates using tt over (c: M::Call) on origin \
         {{ always holds(c.phase = 0) }}\n",
        crate::timed_world::DENSE,
    );
    let world = crate::timed_world::world_over(
        &crate::timed_world::document(&[], &[("idle", &[])]),
        crate::zone_search::TIMED,
        &body,
        &["a", "z"],
    );
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec()).expect("timed model");
    let node = &world.package.checked().temporal_clauses()[0];
    let inner = system.clause_letters(node, &crate::route::TestRoot::new().exec()).expect("clause letters");
    let letters = DifferentBindingAtoms {
        inner: &inner,
        reads: RefCell::new(BTreeMap::new()),
    };
    let request = DigitalRequest {
        subject: &timed,
        clause: node.clause(),
        facts: crate::fixture_ids::temporal_facts(world.package.checker_record(), node),
        model_facts: crate::fixture_ids::timed_facts(world.package.checker_record(), timed.model()),
        letters: &letters,
        limits: DigitalLimits {
            max_states: u64::MAX,
            max_transitions: u64::MAX,
            max_automaton_states: u64::MAX,
        },
    };
    let outcome = check_digital(&request, &mut TestRoot::new().exec())
        .expect("digital route accepts");
    let ModelCheckOutcome::Violated { stats, .. } = outcome.outcome else {
        panic!("the false binding refutes: {outcome:?}");
    };
    assert_eq!(
        letters.reads.borrow().keys().cloned().collect::<Vec<_>>(),
        ["a", "z"]
    );
    assert_eq!(stats.automaton_states, 1);
}

/// Per-binding atoms put the two instances in disjoint one-state regions of
/// the same claim automaton.
struct DifferentBindingAtoms<'a> {
    inner: &'a dyn ModelLetters,
    reads: RefCell<BTreeMap<String, u64>>,
}

impl ModelLetters for DifferentBindingAtoms<'_> {
    fn read_timed_position(
        &self,
        plan: fsl_eval::model_subject::TimedLetterPlan<'_>,
        instance: &ModelInstance,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<fsl_eval::model_subject::TimedLetter, AtomStop> {
        crate::timed_world::scripted_timed_letter(self, plan, instance, state, ctx)
    }

    fn atom(
        &self,
        _atom: FormulaNodeId,
        instance: &ModelInstance,
        _state: &ModelSimState,
        _exec: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        *self
            .reads
            .borrow_mut()
            .entry(instance.key.clone())
            .or_default() += 1;
        Ok(if instance.key == "a" {
            AtomReading::True
        } else {
            AtomReading::False
        })
    }

    fn activation(
        &self,
        instance: &ModelInstance,
        state: &ModelSimState,
        exec: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        self.inner.activation(instance, state, exec)
    }

    fn captures(
        &self,
        instance: &ModelInstance,
        state: &ModelSimState,
        exec: &mut EvalContext<'_>,
    ) -> Result<CaptureReading, AtomStop> {
        self.inner.captures(instance, state, exec)
    }

    fn reads(&self, atom: FormulaNodeId, ctx: &EvalContext<'_>) -> crate::units::Reads {
        self.inner.reads(atom, ctx)
    }

    fn activation_reads(&self, ctx: &EvalContext<'_>) -> crate::units::Reads {
        self.inner.activation_reads(ctx)
    }
}

/// A test letter seam that returns `Undefined` on the second activation read:
/// the initial position is defined and the quiescent idle-tail read is not.
struct UndefinedOnIdleActivation<'a> {
    inner: &'a dyn ModelLetters,
    activation_reads: Cell<u8>,
}

impl ModelLetters for UndefinedOnIdleActivation<'_> {
    fn read_timed_position(
        &self,
        plan: fsl_eval::model_subject::TimedLetterPlan<'_>,
        instance: &ModelInstance,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<fsl_eval::model_subject::TimedLetter, AtomStop> {
        crate::timed_world::scripted_timed_letter(self, plan, instance, state, ctx)
    }

    fn atom(
        &self,
        atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        exec: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        self.inner.atom(atom, instance, state, exec)
    }

    fn activation(
        &self,
        instance: &ModelInstance,
        state: &ModelSimState,
        exec: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        let reads = self.activation_reads.get();
        self.activation_reads.set(reads.saturating_add(1));
        if reads == 0 {
            self.inner.activation(instance, state, exec)
        } else {
            Ok(AtomReading::Undefined(UndefinedCause::Kernel(
                Undefined::DivisionByZero,
            )))
        }
    }

    fn captures(
        &self,
        instance: &ModelInstance,
        state: &ModelSimState,
        exec: &mut EvalContext<'_>,
    ) -> Result<CaptureReading, AtomStop> {
        self.inner.captures(instance, state, exec)
    }

    fn reads(&self, atom: FormulaNodeId, ctx: &EvalContext<'_>) -> crate::units::Reads {
        self.inner.reads(atom, ctx)
    }

    fn activation_reads(&self, ctx: &EvalContext<'_>) -> crate::units::Reads {
        self.inner.activation_reads(ctx)
    }
}

/// FR-126's idle-tail expansion treats an undefined letter as an
/// `UndefinedEvaluation` violation, preserving the site's locus and cause.
#[trace("TC-1592", "FR-632-AC-2")]
#[test]
fn digital_idle_tail_undefined_reading_is_a_violation() {
    let body = format!(
        "{}\
         pre SendIdle using v on M::Call::send {{ self.phase = 0 and self.phase = 1 }}\n\
         temporal IdleTailUndefined using tt over (c: M::Call) on each (x: M::Call) when (true) \
         {{ always holds(true) }}\n",
        crate::timed_world::DENSE,
    );
    let world = crate::timed_world::world(
        &crate::zone_search::rpc_document(),
        crate::zone_search::TIMED,
        &body,
    );
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec()).expect("timed model");
    let node = &world.package.checked().temporal_clauses()[0];
    let letters = system.clause_letters(node, &crate::route::TestRoot::new().exec()).expect("clause letters");
    let letters = UndefinedOnIdleActivation {
        inner: &letters,
        activation_reads: Cell::new(0),
    };
    let request = DigitalRequest {
        subject: &timed,
        clause: node.clause(),
        facts: crate::fixture_ids::temporal_facts(world.package.checker_record(), node),
        model_facts: crate::fixture_ids::timed_facts(world.package.checker_record(), timed.model()),
        letters: &letters,
        limits: DigitalLimits {
            max_states: u64::MAX,
            max_transitions: u64::MAX,
            max_automaton_states: u64::MAX,
        },
    };
    let outcome = check_digital(&request, &mut TestRoot::new().exec())
        .expect("digital route accepts");
    let ModelCheckOutcome::Violated { counterexample, .. } = outcome.outcome else {
        panic!("the idle-tail read is a violation: {outcome:?}");
    };
    let CounterexampleKind::UndefinedEvaluation(undefined) = &counterexample.kind else {
        panic!("the counterexample names the undefined evaluation: {counterexample:?}");
    };
    assert_eq!(undefined.site.locus, fsl_replay::UndefinedLocus::Activation);
    assert_eq!(
        undefined.cause,
        UndefinedCause::Kernel(Undefined::DivisionByZero)
    );
}

/// The T5 world of QSL-3601 (derivation: Linear comment 33f09d4a): `a` is
/// armed and can go to phase 1 (an undefined reading in a time lock) or to
/// phase 2 (the claim false, a quiescent idle tail); `z` never moves.
fn undefined_beside_a_refuted_branch(keys: &[&str]) -> crate::timed_world::World {
    let body = format!(
        "{}\
         function q using v(x: Integer): Integer pure {{ 6 mod x }}\n\
         pre Send using v on M::Call::send {{ self.phase = 0 and self.inflight }}\n\
         post SendDone using v on M::Call::send {{ self.phase = 1 and self.x = 0 ms }}\n\
         pre NoReply using v on M::Call::reply {{ self.phase = 0 and self.phase = 1 }}\n\
         pre NoReset using v on M::Call::reset {{ self.phase = 0 and self.phase = 1 }}\n\
         pre Timeout using v on M::Call::timeout {{ self.phase = 0 and self.inflight }}\n\
         post TimeoutDone using v on M::Call::timeout {{ self.phase = 2 }}\n\
         time invariant Lock when {{ self.phase = 1 }} {{ self.x <= 1 ms }}\n\
         temporal Safe using tt over (c: M::Call) on origin \
         {{ always holds(c.phase != 2 and q(c.phase - 1) >= 0) }}\n",
        crate::timed_world::DENSE,
    );
    crate::timed_world::world_armed_with_mode(
        &crate::timed_world::scoped_document(
            &["x"],
            &[
                ("send", &["phase", "inflight", "late", "x"]),
                ("reply", &["phase", "inflight", "late"]),
                ("timeout", &["phase"]),
                ("reset", &["phase"]),
            ],
        ),
        &format!(
            "{}profile d = \"filament.value.integer-division.truncating/v1\";\n",
            crate::zone_search::TIMED
        ),
        &body,
        keys,
        &["a"],
        filament_semantic_value::checking::CheckMode::Kernel,
    )
}

/// FR-126 "TP-4 items" on the digital route (QSL-3601 FND-007): an undefined
/// position whose state has no time-divergent continuation is pruned, not
/// the end of its instance, so the refuting cycle on another branch of the
/// same instance is found, whichever order the instances are decided in.
#[trace("TC-2290", "FR-243-AC-10")]
#[test]
fn digital_undefined_position_without_divergence_does_not_hide_a_refutation() {
    for keys in [["a", "z"], ["z", "a"]] {
        let world = undefined_beside_a_refuted_branch(&keys);
        let system = world.system();
        let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec()).expect("timed model");
        let node = &world.package.checked().temporal_clauses()[0];
        let letters = system.clause_letters(node, &crate::route::TestRoot::new().exec()).expect("clause letters");
        let request = DigitalRequest {
            subject: &timed,
            clause: node.clause(),
            facts: crate::fixture_ids::temporal_facts(world.package.checker_record(), node),
            model_facts: crate::fixture_ids::timed_facts(
                world.package.checker_record(),
                timed.model(),
            ),
            letters: &letters,
            limits: DigitalLimits {
                max_states: u64::MAX,
                max_transitions: u64::MAX,
                max_automaton_states: u64::MAX,
            },
        };
        let outcome = check_digital(&request, &mut TestRoot::new().exec())
            .expect("digital route accepts");
        let ModelCheckOutcome::Violated { counterexample, .. } = outcome.outcome else {
            panic!("{keys:?}: the cycle at phase 2 refutes instance a: {outcome:?}");
        };
        assert_eq!(
            counterexample.over_binding.as_ref().map(|b| b.key.as_str()),
            Some("a"),
            "{keys:?}"
        );
        assert!(
            matches!(counterexample.kind, CounterexampleKind::Formula),
            "{keys:?}: {counterexample:?}"
        );
        assert!(counterexample.lasso.is_some(), "{keys:?}");
        assert_eq!(counterexample.prefix.len(), 1, "{keys:?}: Timeout(a)");
        assert_eq!(
            counterexample.prefix[0].delay,
            Some(fixture_rational(0, 1)),
            "{keys:?}"
        );
    }
}

/// QSL-2129: an item naming `options.method` `zones` negotiates to EN-6 and
/// one naming a value no backend publishes has no candidate.
#[trace("TC-2290", "FR-243-AC-4")]
#[test]
fn the_method_option_is_negotiated_by_its_published_values() {
    let (_, items) = run(
        "timed-method-values",
        &rpc_unit(4, &settles("[0 ms, 3 ms]")),
        json!([{"claim": "Settles", "options": {"method": "zones"}},
            {"claim": "Settles", "options": {"method": "regions"}}]),
    );
    assert_eq!(label(&items[0]), "proved", "{}", items[0]);
    assert_eq!(items[0]["record"]["backend"], "en-6", "{}", items[0]);
    assert_eq!(label(&items[1]), "unsupported", "{}", items[1]);
}

/// FR-625-AC-3 on the digital-clock route: a state budget returns
/// `incomplete` naming the limit, never a verdict, on backend `en-1`.
#[trace("TC-1592", "FR-632-AC-2")]
#[test]
fn a_digital_clock_state_budget_is_incomplete() {
    let (run, items) = run(
        "timed-digital-budget",
        &rpc_unit(4, &settles("[0 ms, 3 ms]")),
        json!([{"claim": "Settles", "options": {"method": "digital-clocks"},
            "temporal": {"limits": {"max_states": 2}}}]),
    );
    assert_eq!(label(&items[0]), "incomplete", "{}", items[0]);
    assert_eq!(
        items[0]["record"]["cause"]["limit"], "max_states",
        "{}",
        items[0]
    );
    assert_eq!(items[0]["record"]["backend"], "en-1", "{}", items[0]);
    assert_eq!(run.exit, 22);
}

/// FR-235-AC-8: the zone and digital-clock routes write the same FSpec
/// FR-416 `non_zeno` member for FR-632-AC-2's MITL claims.
#[trace("TC-3021", "FR-235-AC-8")]
#[test]
fn both_timed_routes_state_the_non_zeno_premise() {
    let unit = rpc_unit(
        4,
        &format!(
            "{}{}",
            settles("[0 ms, 3 ms]").replace("Settles", "Within"),
            settles("[0 ms, 2 ms]").replace("Settles", "Early")
        ),
    );
    let digital = json!({"method": "digital-clocks"});
    let (_, items) = run(
        "timed-non-zeno",
        &unit,
        json!([{"claim": "Within"}, {"claim": "Within", "options": digital.clone()},
            {"claim": "Early"}, {"claim": "Early", "options": digital}]),
    );
    let zone = &items[0]["record"]["non_zeno"];
    assert!(zone == "not-required" || zone == "assumed", "{}", items[0]);
    assert_eq!(&items[1]["record"]["non_zeno"], zone, "{}", items[1]);
    assert_eq!(items[2]["record"]["non_zeno"], "checked", "{}", items[2]);
    assert_eq!(items[3]["record"]["non_zeno"], "checked", "{}", items[3]);
}

/// A snapshot of the one call `c` of the domain package `package`.
fn call_snapshot(package: &str, identity: &str) -> Value {
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": identity},
        "observation": "current", "model": {"identity": package},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": format!("ix://{package}/calls"), "complete": true,
            "objects": [{"key": "c", "type": format!("ix://{package}/Call"),
                "fields": {"phase": {"integer": "0"}, "inflight": {"boolean": false},
                    "late": {"boolean": false}, "retried": {"boolean": false}}}]}],
    })
}

/// The untimed claim `Plain` over model `A` (`test/req`), run through
/// `fsl analyze` in a unit that also selects the timed model `M`
/// (`test/timed`, `time M dense`) when `timed_m`; `item` is the request
/// item; `scratch` names the test's own scratch directory. The one snapshot
/// covers `A` only, so the subject reads no timed model.
fn untimed_beside_timed(
    scratch: &str,
    timed_m: bool,
    item: Value,
) -> crate::analyze_cli_support::Run {
    use crate::timed_refinement::{req, treq};
    let time = if timed_m {
        "dimension Time;\nunit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\ntime M dense unit ms;\n"
    } else {
        ""
    };
    let m_decl = if timed_m {
        "model M = \"test/timed\";\n"
    } else {
        ""
    };
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\n\
         profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         profile t = \"filament.temporal.complete/v1\";\n\
         profile tt = \"filament.temporal.timed/v1\";\nmodel A = \"test/req\";\n{m_decl}{time}\
         pre Send using v on A::Call::send {{ not self.inflight }}\n\
         post Sent using v on A::Call::send {{ self.inflight }}\n\
         temporal Plain using inf over (c: A::Call) clock \"model-steps\" on origin \
         {{ always holds(c.phase <= 3) }}\n"
    );
    let ws = Workspace::new(scratch);
    ws.write("program.fsl", unit.as_bytes());
    ws.write("a.json", &req());
    ws.write("m.json", &treq());
    ws.write(
        "snap-a.json",
        call_snapshot("test/req", "sa").to_string().as_bytes(),
    );
    let source = |file: &str, identity: &str, document: &str| {
        json!({"format": "semantic-ir/2.0.0", "source": {"file": file, "authority": "test",
            "identity": identity, "document": document, "formal_revision": 1}})
    };
    let mut models = vec![source("a.json", "a-model", "A")];
    let documents = vec![json!({"file": "snap-a.json"})];
    if timed_m {
        models.push(source("m.json", "m-model", "M"));
    }
    let mut request = crate::analyze_cli_support::request_members(Some(json!([item])));
    request["models"] = json!(models);
    request["documents"] = json!(documents);
    analyze(
        &ws.write(
            "analyze.json",
            json!({"format": "native-analyze/1", "request": request})
                .to_string()
                .as_bytes(),
        ),
    )
}

/// QSL-2654, FR-243: a clause over an untimed model routes by the models its
/// subject reads, so a `time` declaration of another model of the unit leaves
/// it on EN-1: same backend, same verdict and same closure certificate as
/// without the timed model, never EN-6's zone product.
#[trace("TC-1592", "FR-243-AC-4")]
#[test]
fn an_untimed_claim_stays_on_en_1_beside_a_timed_model() {
    let mut outcomes = Vec::new();
    for timed_m in [false, true] {
        let run = untimed_beside_timed("untimed-en-1", timed_m, json!({"claim": "Plain"}));
        let item = run.item(0);
        assert_eq!(run.exit, 0, "timed_m={timed_m}: {item}");
        outcomes.push((
            item["record"].clone(),
            item["certificate"]["checker"].clone(),
            item["certificate"]["accepted"].clone(),
        ));
    }
    assert_eq!(outcomes[0].0["backend"], "en-1");
    assert_eq!(outcomes[0].0["result"], "proved");
    assert_eq!(outcomes[0], outcomes[1], "the timed model changes nothing");
}

/// QSL-2654, FSpec FR-415: `max_clocks` is read by a timed subject only. An
/// untimed claim beside a timed model it does not read ignores no option
/// silently: EN-1 does not read it, so the item is `unsupported`.
#[trace("TC-1592", "FR-632-AC-3")]
#[test]
fn max_clocks_on_an_untimed_claim_beside_a_timed_model_is_unrouted() {
    let item = json!({"claim": "Plain", "temporal": {"limits": {"max_clocks": 1}}});
    let run = untimed_beside_timed("untimed-max-clocks", true, item);
    assert_eq!(
        run.item(0)["record"]["result"],
        "unsupported",
        "{}",
        run.item(0)
    );
}

/// One `Call` object whose `ping` changes no data field, under
/// `time invariant x <= 1 ms`, with the temporal clauses `Safe`, `Live` and
/// `Wrong`; `resets` makes `ping` reset `x`. The items are the three claims
/// on EN-6, then on EN-1 `digital-clocks`; each result is backend, value and
/// cause kind.
fn stalling(name: &str, resets: bool) -> Vec<(String, String, String)> {
    stalling_items(name, resets)
        .iter()
        .map(|item| {
            (
                item["record"]["backend"]
                    .as_str()
                    .unwrap_or_default()
                    .to_owned(),
                label(item).to_owned(),
                item["record"]["cause"]["kind"]
                    .as_str()
                    .unwrap_or_default()
                    .to_owned(),
            )
        })
        .collect()
}

fn stalling_items(name: &str, resets: bool) -> Vec<Value> {
    use crate::timed_world::{document, unit_text, DENSE, PACKAGE};
    let (post, writes): (&str, &[&str]) = if resets {
        (
            "post Pinged using v on M::Call::ping { self.x = 0 ms }\n",
            &["x"],
        )
    } else {
        ("", &[])
    };
    let claims: String = [
        ("Safe", "always holds(true)"),
        ("Live", "always eventually holds(true)"),
        ("Wrong", "always holds(false)"),
    ]
    .iter()
    .map(|(claim, body)| {
        format!(
            "temporal {claim} using tt over (c: M::Call) clock \"model-time\" on origin \
             {{ {body} }}\n"
        )
    })
    .collect();
    let unit = unit_text(
        PACKAGE,
        crate::zone_search::TIMED,
        &format!(
            "{DENSE}{post}time invariant Stall when {{ true }} {{ self.x <= 1 ms }}\n{claims}"
        ),
    );
    let digital = json!({"method": "digital-clocks"});
    let ws = Workspace::new(name);
    let run = analyze(&request_over(
        &ws,
        &unit,
        &document(&["x"], &[("ping", writes)]),
        &[rpc_snapshot()],
        json!({"items": [{"claim": "Safe"}, {"claim": "Live"}, {"claim": "Wrong"},
            {"claim": "Safe", "options": digital.clone()},
            {"claim": "Live", "options": digital.clone()},
            {"claim": "Wrong", "options": digital}]}),
    ));
    (0..6).map(|n| run.item(n)).collect()
}

fn expected_on_both_routes<const N: usize>(
    per_claim: [(&str, &str); N],
) -> Vec<(String, String, String)> {
    ["en-6", "en-1"]
        .iter()
        .flat_map(|backend| {
            per_claim.iter().map(|(value, cause)| {
                (
                    (*backend).to_owned(),
                    (*value).to_owned(),
                    (*cause).to_owned(),
                )
            })
        })
        .collect()
}

/// [`expected_on_both_routes`] for fair claims over a clock constraint, which
/// EN-1 declines `invalid-input` (FR-243-AC-7).
fn expected_with_digital_declined<const N: usize>(
    per_claim: [(&str, &str); N],
) -> Vec<(String, String, String)> {
    let mut expected = expected_on_both_routes(per_claim);
    for entry in &mut expected[N..] {
        "declined".clone_into(&mut entry.1);
        "invalid-input".clone_into(&mut entry.2);
    }
    expected
}

/// FR-232 "Vacuity", FR-240 "Vacuity": FR-232-AC-3's `Stall` is closed and has
/// no time-divergent behaviour, so every claim over it, the false one
/// included, is `inconclusive` `no-admitted-behaviour` on both routes, with
/// no fairness declared.
#[trace("FR-232-AC-3", "FR-240-AC-4")]
#[test]
fn digital_clocks_prove_nothing_over_a_stalled_subject() {
    assert_eq!(
        stalling("timed-digital-stall", false),
        expected_on_both_routes([("inconclusive", "no-admitted-behaviour"); 3])
    );
}

/// The same model with `ping` resetting `x`: time diverges, so the true claims
/// are proved and the false one refuted on both routes. The first result,
/// EN-6 on `always holds(true)`, is not asserted: EN-6 rejects its own
/// certificate there (QSL-3486). A control for the stall test above; no
/// criterion states these verdicts, so it carries no trace tag.
#[test]
fn digital_clocks_decide_claims_once_time_can_diverge() {
    assert_eq!(
        stalling("timed-digital-stall-reset", true)[1..],
        expected_on_both_routes([("proved", ""), ("proved", ""), ("refuted", "")])[1..]
    );
}

/// Each claim of `claims` over `model`'s timed model with `body`'s
/// operations, on both timed routes: backend, value and cause kind. `analyze`
/// refuses a package selection of a timed model, so the source program is the
/// one input; the tests over [`partial_world`] read checked packages.
fn routes_over(
    name: &str,
    model: &[u8],
    body: &str,
    claims: &[(&str, &str)],
    snapshots: &[Vec<u8>],
    subject: Option<Value>,
) -> Vec<(String, String, String)> {
    items_on_both_routes(name, model, body, claims, snapshots, subject)
        .into_iter()
        .map(|item| {
            (
                item["record"]["backend"]
                    .as_str()
                    .unwrap_or_default()
                    .to_owned(),
                label(&item).to_owned(),
                item["record"]["cause"]["kind"]
                    .as_str()
                    .unwrap_or_default()
                    .to_owned(),
            )
        })
        .collect()
}

/// The result items [`routes_over`] reads: each claim on EN-6, then each on
/// EN-1.
fn items_on_both_routes(
    name: &str,
    model: &[u8],
    body: &str,
    claims: &[(&str, &str)],
    snapshots: &[Vec<u8>],
    subject: Option<Value>,
) -> Vec<Value> {
    use crate::timed_world::{unit_text, DENSE, PACKAGE};
    let temporal: String = claims
        .iter()
        .map(|(claim, formula)| {
            format!(
                "temporal {claim} using tt over (c: M::Call) clock \"model-time\" on origin \
                 {{ {formula} }}\n"
            )
        })
        .collect();
    let unit = unit_text(
        PACKAGE,
        crate::zone_search::TIMED,
        &format!("{DENSE}{body}{temporal}"),
    );
    let digital = json!({"method": "digital-clocks"});
    let items: Vec<Value> = claims
        .iter()
        .map(|(claim, _)| json!({"claim": claim}))
        .chain(
            claims
                .iter()
                .map(|(claim, _)| json!({"claim": claim, "options": digital.clone()})),
        )
        .collect();
    let mut extra = json!({"items": items});
    if let Some(subject) = subject {
        extra["subject"] = subject;
    }
    let ws = Workspace::new(name);
    let run = analyze(&request_over(&ws, &unit, model, snapshots, extra));
    (0..claims.len() * 2).map(|n| run.item(n)).collect()
}

/// From `phase` 0, `idle` loops and `go` enters the quiescent `phase` 1.
/// Under `fair weak go` a behaviour idles any finite time, then takes `go`.
const IDLE_OR_GO: &str = "pre Idle using v on M::Call::idle { self.phase = 0 }\n\
     post Idled using v on M::Call::idle { self.x = 0 ms }\n\
     pre Go using v on M::Call::go { self.phase = 0 }\n\
     post Gone using v on M::Call::go { self.phase = 1 and self.x = 0 ms }\n\
     time invariant Busy when { self.phase = 0 } { self.x <= 1 ms }\n";

/// FR-239 decides a fair TT-1 or TT-2 claim on the liveness product, and FSpec
/// FR-416 "Non-Zeno premise" gives a TT-1 or TT-2 result no `non_zeno`. By
/// hand over [`IDLE_OR_GO`]: `go` breaks `phase != 1`, at once or within the
/// window; no step leaves `phase <= 1`; and a behaviour that idles past 3 ms
/// has not reached `phase` 1 by then.
#[trace("FSpec-FR-416-AC-10", "FSpec-FR-161-AC-16", "FR-243-AC-7")]
#[test]
fn a_fair_invariant_or_window_claim_states_no_non_zeno_premise() {
    let items = items_on_both_routes(
        "timed-fair-forms",
        &crate::timed_world::document(&["x"], &[("idle", &["x"]), ("go", &["phase", "x"])]),
        IDLE_OR_GO,
        &[
            ("Held", "fair weak M::Call::go; always holds(c.phase <= 1)"),
            (
                "Broken",
                "fair weak M::Call::go; always holds(c.phase != 1)",
            ),
            (
                "Window",
                "fair weak M::Call::go; always[0 ms, 3 ms] holds(c.phase <= 1)",
            ),
            (
                "Early",
                "fair weak M::Call::go; always[0 ms, 3 ms] holds(c.phase != 1)",
            ),
            (
                "Late",
                "fair weak M::Call::go; eventually[0 ms, 3 ms] holds(c.phase = 1)",
            ),
        ],
        &[rpc_snapshot()],
        None,
    );
    for item in &items {
        assert_eq!(item["record"]["non_zeno"], Value::Null, "{item}");
    }
    // EN-6 decides all five; EN-1 declines each fair claim over `Busy`.
    let found: Vec<&str> = items.iter().map(label).collect();
    assert_eq!(
        found[..5],
        ["proved", "refuted", "proved", "refuted", "refuted"],
        "{items:#?}"
    );
    assert_eq!(found[5..], ["declined"; 5], "{items:#?}");
}

/// From `phase` 0, `block` enters `phase` 2, where the invariant lets no time
/// pass and no step is enabled, and `go` enters the quiescent `phase` 1.
const LOCKING: &str = "pre Block using v on M::Call::block { self.phase = 0 }\n\
     post Blocked using v on M::Call::block { self.phase = 2 }\n\
     pre Go using v on M::Call::go { self.phase = 0 }\n\
     post Gone using v on M::Call::go { self.phase = 1 }\n\
     time invariant Locked when { self.phase = 2 } { self.x <= 0 ms }\n";

/// `6 mod (2 - phase)`, undefined only at `phase` 2. Only a package checked
/// under `Kernel` holds it: a source program is refused before it runs.
const MOD_DEFINED: &str = "function mod_defined using v(n: Int[0, 3]): Boolean pure \
     { 6 mod (2 - n) >= 0 }\n";

fn locking_document() -> Vec<u8> {
    crate::timed_world::document(&["x"], &[("block", &["phase"]), ("go", &["phase"])])
}

/// [`rpc_snapshot`] as the snapshot `identity` with `phase`.
fn snapshot_at(identity: &str, phase: u8) -> Vec<u8> {
    let mut snapshot: Value = serde_json::from_slice(&rpc_snapshot()).expect("the snapshot");
    snapshot["identity"]["identity"] = json!(identity);
    snapshot["populations"][0]["objects"][0]["fields"]["phase"] =
        json!({"integer": phase.to_string()});
    snapshot.to_string().into_bytes()
}

/// FR-239-AC-5's time-lock rule on both routes: `phase != 2` is false only on
/// the time-locked state, so it is proved, and the search goes on from there
/// to `go`, where `phase = 0` is false.
#[trace("FR-239-AC-5")]
#[test]
fn a_false_reading_on_a_time_locked_branch_refutes_nothing_on_either_route() {
    let expected = expected_on_both_routes([("proved", ""), ("refuted", "")]);
    let found = routes_over(
        "timed-lock-branch",
        &locking_document(),
        LOCKING,
        &[
            ("NotLocked", "always holds(c.phase != 2)"),
            ("Wrong", "always holds(c.phase = 0)"),
        ],
        &[rpc_snapshot()],
        None,
    );
    assert_eq!(found, expected);
}

/// The same rule over two initial states, one healthy (`phase` 0) and one
/// time-locked from the start (`phase` 2): `phase != 2` is proved, and
/// `phase != 1` is refuted after `go`.
#[trace("FR-239-AC-5")]
#[test]
fn a_locked_initial_state_beside_a_healthy_one_refutes_nothing() {
    let reference = |identity: &str| json!({"authority": "test", "identity": identity});
    let expected = expected_on_both_routes([("proved", ""), ("refuted", "")]);
    let found = routes_over(
        "timed-lock-initial",
        &locking_document(),
        LOCKING,
        &[
            ("NotLocked", "always holds(c.phase != 2)"),
            ("Wrong", "always holds(c.phase != 1)"),
        ],
        &[snapshot_at("s0", 0), snapshot_at("s1", 2)],
        Some(json!({"initial_states": [reference("s1"), reference("s0")],
            "universes": [reference("s0")], "proof_bounds": []})),
    );
    assert_eq!(found, expected);
}

/// The Kernel-checked package of one claim over [`LOCKING`].
fn partial_world(formula: &str) -> crate::timed_world::World {
    crate::timed_world::world_with_mode(
        &locking_document(),
        crate::zone_search::TIMED,
        &format!(
            "{}{MOD_DEFINED}{LOCKING}temporal Partial using tt over (c: M::Call) clock \
             \"model-time\" on origin {{ {formula} }}\n",
            crate::timed_world::DENSE
        ),
        filament_semantic_value::checking::CheckMode::Kernel,
    )
}

/// [`check_digital`] on `system`'s timed model and the claim of `world`.
fn digital_on(
    world: &crate::timed_world::World,
    system: &fsl_eval::simulation::model::ModelSystem<'_>,
) -> ModelCheckOutcome {
    let timed = TimedSystem::new(system, "M", &crate::route::TestRoot::new().exec()).expect("timed model");
    let node = &world.package.checked().temporal_clauses()[0];
    let letters = system.clause_letters(node, &crate::route::TestRoot::new().exec()).expect("clause letters");
    let request = DigitalRequest {
        subject: &timed,
        clause: node.clause(),
        facts: crate::fixture_ids::temporal_facts(world.package.checker_record(), node),
        model_facts: crate::fixture_ids::timed_facts(world.package.checker_record(), timed.model()),
        letters: &letters,
        limits: UNLIMITED,
    };
    check_digital(&request, &mut TestRoot::new().exec())
        .expect("digital route accepts")
        .outcome
}

/// EN-1 declines `world`'s fair claim over a subject with a clock constraint
/// (FR-243 rule (f)).
fn digital_declines_fairness(world: &crate::timed_world::World) {
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec()).expect("timed model");
    let node = &world.package.checked().temporal_clauses()[0];
    let letters = system.clause_letters(node, &crate::route::TestRoot::new().exec()).expect("clause letters");
    let request = DigitalRequest {
        subject: &timed,
        clause: node.clause(),
        facts: crate::fixture_ids::temporal_facts(world.package.checker_record(), node),
        model_facts: crate::fixture_ids::timed_facts(world.package.checker_record(), timed.model()),
        letters: &letters,
        limits: UNLIMITED,
    };
    let found = check_digital(&request, &mut TestRoot::new().exec())
        .map(|checked| checked.outcome);
    assert!(
        matches!(
            found,
            Err(DigitalRefusal::NotDigitisable(fsl_replay::NotDigitisable {
                rule: fsl_replay::NotDigitisableRule::FairnessOverClockConstraint,
                ..
            }))
        ),
        "{found:?}"
    );
}

const UNLIMITED: DigitalLimits = DigitalLimits {
    max_states: u64::MAX,
    max_transitions: u64::MAX,
    max_automaton_states: u64::MAX,
};

/// QSL-3485 over the production evaluator and a checked package: the reading
/// undefined only on the locked branch hides nothing. By hand `phase = 0` is
/// false after `go` (so the conjunction refutes there), on both engines, and
/// both counterexamples replay.
#[trace("FR-239-AC-5")]
#[test]
fn an_undefined_reading_on_a_time_locked_branch_hides_no_violation() {
    let world = partial_world("always holds(mod_defined(c.phase) and c.phase = 0)");
    let system = world.system();
    let ModelCheckOutcome::Violated { counterexample, .. } = digital_on(&world, &system) else {
        panic!("en-1: `go` violates the claim");
    };
    let zones = violated(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
    for counterexample in [*counterexample, zones] {
        assert_eq!(counterexample.kind, CounterexampleKind::Formula);
        assert_eq!(operations(&counterexample), ["go"]);
        let settlement = replay(&world, &counterexample).expect("replays");
        assert!(reproduced(&settlement), "{settlement:?}");
    }
}

/// Where the claim holds on every admitted behaviour, the reading undefined
/// on the locked one leaves it proved: EN-1 holds, and EN-6's certificate
/// passes the independent checker.
#[trace("FR-239-AC-5")]
#[test]
fn an_undefined_reading_only_on_a_time_locked_branch_leaves_the_claim_proved() {
    let world = partial_world("always holds(mod_defined(c.phase) and c.phase <= 1)");
    let system = world.system();
    let digital = digital_on(&world, &system);
    assert!(
        matches!(digital, ModelCheckOutcome::HoldsReduced { .. }),
        "{digital:?}"
    );
    let certificate = proved(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
    assert_edges_cover(&world, &certificate);
}

/// An initial state that is time-locked and reads undefined, listed before a
/// healthy one: EN-1 goes on to the healthy one and proves.
#[trace("FR-239-AC-5")]
#[test]
fn digital_clocks_pass_an_undefined_time_locked_initial_state() {
    let world = partial_world("always holds(mod_defined(c.phase))");
    let locked = snapshot_at("locked", 2);
    let mut snapshots = world.documents.snapshots.clone();
    snapshots.insert(
        fsl_semantics::model::observation::document_reference(&locked)
            .expect("a document names itself"),
        locked,
    );
    let mut request = world.request();
    request.snapshots = &snapshots;
    request.initial.insert(
        0,
        fsl_semantics::model::observation::DocumentRef {
            authority: "test".to_owned(),
            identity: "locked".to_owned(),
        },
    );
    let system = fsl_eval::simulation::model::ModelSystem::new(request, &mut crate::route::TestRoot::new().exec()).expect("admits");
    assert_eq!(
        system
            .initial_states(&crate::route::TestRoot::new().exec())
            .expect("the fixture native initial domain constructs")
            .len(),
        2
    );
    let outcome = digital_on(&world, &system);
    assert!(
        matches!(outcome, ModelCheckOutcome::HoldsReduced { .. }),
        "{outcome:?}"
    );
}

/// FR-125-AC-13: a timed subject with no initial state is `inconclusive`
/// `no-initial-state` on both routes, never proved, and ahead of the
/// instance set, which is empty too.
#[trace("FR-125-AC-13")]
#[test]
fn a_timed_claim_over_no_initial_state_is_never_proved() {
    let start = json!({"authority": "test", "identity": "s0"});
    let expected = expected_on_both_routes([("inconclusive", "no-initial-state"); 2]);
    let found = routes_over(
        "timed-no-initial",
        &locking_document(),
        LOCKING,
        &[
            ("Safe", "always holds(true)"),
            ("Wrong", "always holds(false)"),
        ],
        &[rpc_snapshot()],
        Some(json!({"initial_states": [], "universes": [start], "proof_bounds": []})),
    );
    assert_eq!(found, expected);
}

/// Counts the atom reads and reads as `inner` does, but for the first false
/// atom when `undefine_first_false` is set.
struct CountedLetters<'a> {
    inner: &'a dyn ModelLetters,
    atoms: Cell<u64>,
    undefine_first_false: Cell<bool>,
}

impl<'a> CountedLetters<'a> {
    fn new(inner: &'a dyn ModelLetters, undefine_first_false: bool) -> Self {
        Self {
            inner,
            atoms: Cell::new(0),
            undefine_first_false: Cell::new(undefine_first_false),
        }
    }
}

impl ModelLetters for CountedLetters<'_> {
    fn read_timed_position(
        &self,
        plan: fsl_eval::model_subject::TimedLetterPlan<'_>,
        instance: &ModelInstance,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<fsl_eval::model_subject::TimedLetter, AtomStop> {
        crate::timed_world::scripted_timed_letter(self, plan, instance, state, ctx)
    }

    fn atom(
        &self,
        atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        exec: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        self.atoms.set(self.atoms.get() + 1);
        let reading = self.inner.atom(atom, instance, state, exec)?;
        if matches!(reading, AtomReading::False) && self.undefine_first_false.replace(false) {
            return Ok(AtomReading::Undefined(UndefinedCause::Kernel(
                Undefined::DivisionByZero,
            )));
        }
        Ok(reading)
    }

    fn activation(
        &self,
        instance: &ModelInstance,
        state: &ModelSimState,
        exec: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        self.inner.activation(instance, state, exec)
    }

    fn captures(
        &self,
        instance: &ModelInstance,
        state: &ModelSimState,
        exec: &mut EvalContext<'_>,
    ) -> Result<CaptureReading, AtomStop> {
        self.inner.captures(instance, state, exec)
    }

    fn reads(&self, atom: FormulaNodeId, ctx: &EvalContext<'_>) -> crate::units::Reads {
        self.inner.reads(atom, ctx)
    }

    fn activation_reads(&self, ctx: &EvalContext<'_>) -> crate::units::Reads {
        self.inner.activation_reads(ctx)
    }
}

/// [`check_digital`] on the checked package of `body`'s one claim over
/// `document`, with the letters [`CountedLetters`] wraps: the outcome and the
/// atom reads.
fn digital_over(model: &[u8], body: &str, undefine_first_false: bool) -> (ModelCheckOutcome, u64) {
    let world = crate::timed_world::world(
        model,
        crate::zone_search::TIMED,
        &format!("{}{body}", crate::timed_world::DENSE),
    );
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec()).expect("timed model");
    let node = &world.package.checked().temporal_clauses()[0];
    let inner = system.clause_letters(node, &crate::route::TestRoot::new().exec()).expect("clause letters");
    let letters = CountedLetters::new(&inner, undefine_first_false);
    let request = DigitalRequest {
        subject: &timed,
        clause: node.clause(),
        facts: crate::fixture_ids::temporal_facts(world.package.checker_record(), node),
        model_facts: crate::fixture_ids::timed_facts(world.package.checker_record(), timed.model()),
        letters: &letters,
        limits: UNLIMITED,
    };
    let outcome = check_digital(&request, &mut TestRoot::new().exec())
        .expect("digital route accepts");
    (outcome.outcome, letters.atoms.get())
}

/// QSL-3485: `block`, searched first, locks time, and the reading there is
/// made undefined; `go` still refutes `always holds(c.phase = 0)`.
#[trace("FR-239-AC-5")]
#[test]
fn digital_undefined_at_a_time_lock_does_not_hide_a_violation() {
    let body = "pre Block using v on M::Call::block { self.phase = 0 }\n\
         post Blocked using v on M::Call::block { self.phase = 2 }\n\
         pre Go using v on M::Call::go { self.phase = 0 }\n\
         post Gone using v on M::Call::go { self.phase = 1 }\n\
         time invariant Locked when { self.phase = 2 } { self.x <= 0 ms }\n\
         temporal Stays using tt over (c: M::Call) clock \"model-time\" on origin \
         { always holds(c.phase = 0) }\n";
    let (outcome, _) = digital_over(&locking_document(), body, true);
    let ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
        panic!("`go` violates the claim: {outcome:?}");
    };
    assert_eq!(counterexample.kind, CounterexampleKind::Formula);
    assert_eq!(operations(&counterexample), ["go"]);
}

/// FR-232 "Vacuity": the subject's admitted behaviour is classified before
/// any claim product, so over the stalled subject no claim atom is read.
#[trace("FR-232-AC-3")]
#[test]
fn digital_clocks_read_no_claim_over_a_stalled_subject() {
    let body = "time invariant Stall when { true } { self.x <= 1 ms }\n\
         temporal Wrong using tt over (c: M::Call) clock \"model-time\" on origin \
         { always holds(c.phase = 1) }\n";
    let (outcome, atoms) = digital_over(
        &crate::timed_world::document(&["x"], &[("ping", &[])]),
        body,
        false,
    );
    assert!(
        matches!(
            outcome,
            ModelCheckOutcome::Undecided {
                cause: fsl_replay::UndecidedCause::NoAdmittedBehaviour,
                ..
            }
        ),
        "{outcome:?}"
    );
    assert_eq!(atoms, 0);
}

/// FR-125 "Instancing": a claim whose `over` type admits no key settles
/// `inconclusive` `no-instance`, the false one included, on both timed
/// routes.
#[trace("FR-125-AC-7")]
#[test]
fn timed_claims_over_no_instance_are_never_proved() {
    let mut snapshot: Value = serde_json::from_slice(&rpc_snapshot()).expect("the snapshot");
    snapshot["populations"][0]["objects"] = json!([]);
    let expected = expected_on_both_routes([
        ("inconclusive", "no-instance"),
        ("inconclusive", "no-instance"),
    ]);
    let found = routes_over(
        "timed-no-instance",
        &locking_document(),
        LOCKING,
        &[
            ("Safe", "always holds(true)"),
            ("Never", "always holds(false)"),
        ],
        &[snapshot.to_string().into_bytes()],
        None,
    );
    assert_eq!(found, expected);
}

/// The EN-6 certificate checker accepts no certificate over a subject with no
/// instance: the proof of a claim over one object, checked where the
/// population is empty.
#[trace("FR-125-AC-7")]
#[test]
fn a_zone_certificate_over_no_instance_is_refused() {
    let world = partial_world("always holds(c.phase <= 2)");
    let certificate = proved(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
    assert_edges_cover(&world, &certificate);
    let mut snapshot: Value = serde_json::from_slice(&rpc_snapshot()).expect("the snapshot");
    snapshot["populations"][0]["objects"] = json!([]);
    snapshot["identity"]["identity"] = json!("empty");
    let empty = snapshot.to_string().into_bytes();
    let reference = fsl_semantics::model::observation::document_reference(&empty)
        .expect("a document names itself");
    let mut snapshots = world.documents.snapshots.clone();
    snapshots.insert(reference, empty);
    let mut request = world.request();
    request.snapshots = &snapshots;
    request.initial = vec![fsl_semantics::model::observation::DocumentRef {
        authority: "test".to_owned(),
        identity: "empty".to_owned(),
    }];
    let checked = crate::zone_search::check_over(
        &world,
        request,
        &certificate,
        fsl_replay::CertificateCheckLimits::default(),
    );
    assert!(matches!(
        checked,
        Err(ZoneCertificateRefusal::Vacuous(TimedVacuity::NoInstance))
    ));
}

/// The Kernel-checked package of one claim over the operations `operations`
/// with the clauses `model`, [`MOD_DEFINED`] in scope.
fn kernel_world(
    operations: &[(&str, &[&str])],
    model: &str,
    formula: &str,
) -> crate::timed_world::World {
    crate::timed_world::world_with_mode(
        &crate::timed_world::document(&["x"], operations),
        crate::zone_search::TIMED,
        &format!(
            "{}{MOD_DEFINED}{model}temporal Partial using tt over (c: M::Call) clock \
             \"model-time\" on origin {{ {formula} }}\n",
            crate::timed_world::DENSE
        ),
        filament_semantic_value::checking::CheckMode::Kernel,
    )
}

/// [`LOCKING`] with `phase` 2 let sit until `x` is 1 and `spin` looping there
/// in zero time: time never passes 1 ms from it, so it is a time-lock that a
/// delay enters.
const ZENO_LOCK: &str = "pre Block using v on M::Call::block { self.phase = 0 }\n\
     post Blocked using v on M::Call::block { self.phase = 2 }\n\
     pre Spin using v on M::Call::spin { self.phase = 2 }\n\
     post Spun using v on M::Call::spin { self.phase = 2 }\n\
     pre Go using v on M::Call::go { self.phase = 0 }\n\
     post Gone using v on M::Call::go { self.phase = 1 }\n\
     time invariant Locked when { self.phase = 2 } { self.x <= 1 ms }\n";

fn zeno_lock_world(formula: &str) -> crate::timed_world::World {
    kernel_world(
        &[
            ("block", &["phase"]),
            ("spin", &["phase"]),
            ("go", &["phase"]),
        ],
        ZENO_LOCK,
        formula,
    )
}

/// By hand: the reading is undefined only at `phase` 2, which is time-locked,
/// and `phase` 0 and 1 read true, so both routes prove the claim.
#[trace("FR-239-AC-5")]
#[test]
fn a_zero_time_loop_entered_by_a_delay_is_a_time_lock() {
    let world = zeno_lock_world("always holds(mod_defined(c.phase) and c.phase <= 1)");
    let system = world.system();
    let digital = digital_on(&world, &system);
    assert!(
        matches!(digital, ModelCheckOutcome::HoldsReduced { .. }),
        "{digital:?}"
    );
    let certificate = proved(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
    assert_edges_cover(&world, &certificate);
}

/// By hand: `go` makes `phase = 0` false, and the undefined reading on the
/// time-locked `phase` 2, found first, hides nothing.
#[trace("FR-239-AC-5")]
#[test]
fn a_zero_time_loop_entered_by_a_delay_hides_no_violation() {
    let world = zeno_lock_world("always holds(mod_defined(c.phase) and c.phase = 0)");
    let system = world.system();
    let ModelCheckOutcome::Violated { counterexample, .. } = digital_on(&world, &system) else {
        panic!("en-1: `go` violates the claim");
    };
    let zones = violated(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
    for counterexample in [*counterexample, zones] {
        assert_eq!(counterexample.kind, CounterexampleKind::Formula);
        assert_eq!(operations(&counterexample), ["go"]);
    }
}

/// FSpec FR-161 "Vacuity": `go` is enabled at every instant of the one
/// divergent behaviour (the `idle` loop) and leads to a time-lock, so under
/// `fair weak go` the subject admits no behaviour: every claim, the false one
/// included, is `inconclusive` `no-admitted-behaviour` on EN-6. EN-1 declines
/// each fair claim over a clock constraint (FR-243-AC-7).
#[trace("FSpec-FR-161-AC-15", "FR-243-AC-7")]
#[test]
fn a_timed_claim_with_no_fair_behaviour_is_never_proved() {
    let model = "pre Idle using v on M::Call::idle { self.phase = 0 }\n\
         post Idled using v on M::Call::idle { self.x = 0 ms }\n\
         pre Go using v on M::Call::go { self.phase = 0 }\n\
         post Gone using v on M::Call::go { self.phase = 2 and self.x = 0 ms }\n\
         time invariant Busy when { self.phase = 0 } { self.x <= 1 ms }\n\
         time invariant Done when { self.phase = 2 } { self.x <= 0 ms }\n";
    let expected = expected_with_digital_declined([("inconclusive", "no-admitted-behaviour"); 3]);
    let found = routes_over(
        "timed-no-fair-behaviour",
        &crate::timed_world::document(&["x"], &[("idle", &["x"]), ("go", &["phase", "x"])]),
        model,
        &[
            (
                "Invariant",
                "fair weak M::Call::go; always holds(c.phase != 1)",
            ),
            (
                "Window",
                "fair weak M::Call::go; always[0 ms, 1 ms] holds(c.phase != 1)",
            ),
            ("Never", "fair weak M::Call::go; always holds(false)"),
        ],
        &[rpc_snapshot()],
        None,
    );
    assert_eq!(found, expected);
}

/// FSpec FR-161 "Fairness over time": `phase` 3 is left only unfairly (the
/// `idle` loop, with `go` always enabled) or into a time-lock, so a claim
/// false only there holds on every fair behaviour; idling in `phase` 0 is one.
/// EN-1 declines the fair claim over a clock constraint (FR-243-AC-7).
#[trace("FSpec-FR-161-AC-16", "FR-243-AC-7")]
#[test]
fn a_violation_only_on_unfair_behaviours_refutes_nothing() {
    let model = "pre Bad using v on M::Call::block { self.phase = 0 }\n\
         post Badly using v on M::Call::block { self.phase = 3 }\n\
         pre Idle using v on M::Call::idle { self.phase = 3 }\n\
         post Idled using v on M::Call::idle { self.x = 0 ms }\n\
         pre Go using v on M::Call::go { self.phase = 3 }\n\
         post Gone using v on M::Call::go { self.phase = 2 and self.x = 0 ms }\n\
         time invariant Busy when { self.phase = 3 } { self.x <= 1 ms }\n\
         time invariant Done when { self.phase = 2 } { self.x <= 0 ms }\n";
    let expected = expected_with_digital_declined([("proved", "")]);
    let found = routes_over(
        "timed-unfair-violation",
        &crate::timed_world::document(
            &["x"],
            &[
                ("block", &["phase"]),
                ("idle", &["x"]),
                ("go", &["phase", "x"]),
            ],
        ),
        model,
        &[(
            "Invariant",
            "fair weak M::Call::go; always holds(c.phase != 3)",
        )],
        &[rpc_snapshot()],
        None,
    );
    assert_eq!(found, expected);
}

/// FSpec FR-161 "Vacuity" ahead of an undefined reading: the reading is
/// undefined at `phase` 2, from which time diverges only on the `spin` loop
/// that `fair weak go` rejects, and no behaviour at all is fair. Both routes
/// that `fair weak go` rejects, and no behaviour at all is fair. EN-6
/// settles `no-admitted-behaviour`, not `undefined-evaluation`; EN-1 declines
/// the fair claim over a clock constraint (FR-243-AC-7).
#[trace("FSpec-FR-161-AC-15", "FR-243-AC-7")]
#[test]
fn no_fair_behaviour_comes_before_an_undefined_refutation() {
    let world = kernel_world(
        &[
            ("block", &["phase"]),
            ("spin", &["x"]),
            ("go", &["phase", "x"]),
        ],
        "pre Block using v on M::Call::block { self.phase = 0 }\n\
         post Blocked using v on M::Call::block { self.phase = 2 }\n\
         pre Spin using v on M::Call::spin { self.phase = 2 }\n\
         post Spun using v on M::Call::spin { self.x = 0 ms }\n\
         pre Go using v on M::Call::go { self.phase = 2 }\n\
         post Gone using v on M::Call::go { self.phase = 1 and self.x = 0 ms }\n\
         time invariant Start when { self.phase = 0 } { self.x <= 1 ms }\n\
         time invariant Busy when { self.phase = 2 } { self.x <= 1 ms }\n\
         time invariant Done when { self.phase = 1 } { self.x <= 0 ms }\n",
        "fair weak M::Call::go; always holds(mod_defined(c.phase))",
    );
    digital_declines_fairness(&world);
    let zones = claim(&world, ZoneCheckLimits::default(), &Cancel::new());
    assert!(
        matches!(
            zones,
            ZoneCheckOutcome::Undecided {
                cause: ZoneUndecided::NoAdmittedBehaviour,
                ..
            }
        ),
        "{zones:?}"
    );
}

/// A temporal claim and a state-graph claim, each on both timed routes, over
/// `model` with `body`, no initial state and a universe snapshot listing no
/// population: each item's result, diagnostic code and cause.
fn over_no_universe(name: &str, model: &[u8], body: &str) -> Vec<(String, String, String)> {
    use crate::timed_world::{unit_text, DENSE, PACKAGE};
    let unit = unit_text(
        PACKAGE,
        crate::zone_search::TIMED,
        &format!(
            "{DENSE}{body}temporal Safe using tt over (c: M::Call) clock \"model-time\" on \
             origin {{ always holds(true) }}\n\
             possible Reaches using v over (c: M::Call) {{ c.phase = 1 }}\n"
        ),
    );
    let digital = json!({"method": "digital-clocks"});
    let ws = Workspace::new(name);
    let mut universe: Value = serde_json::from_slice(&rpc_snapshot()).expect("the snapshot");
    universe["identity"]["identity"] = json!("u0");
    universe["populations"] = json!([]);
    let run = analyze(&request_over(
        &ws,
        &unit,
        model,
        &[rpc_snapshot(), universe.to_string().into_bytes()],
        json!({"items": [{"claim": "Safe"}, {"claim": "Safe", "options": digital.clone()},
            {"claim": "Reaches"}, {"claim": "Reaches", "options": digital}],
            "subject": {"initial_states": [], "universes": [{"authority": "test", "identity": "u0"}],
                "proof_bounds": []}}),
    ));
    (0..4)
        .map(|n| {
            let record = &run.item(n)["record"];
            let text = |value: &Value| value.as_str().unwrap_or_default().to_owned();
            (
                text(&record["result"]),
                text(&record["diagnostic"]["code"]),
                text(&record["diagnostic"]["cause"]),
            )
        })
        .collect()
}

fn requires_bound_on_all_four() -> Vec<(String, String, String)> {
    vec![
        (
            "unsupported".to_owned(),
            "unsupported_projection".to_owned(),
            "unbounded-extent".to_owned(),
        );
        4
    ]
}

/// `rest` loops at `phase` 0; `block` enters `phase` 2, which `spin` loops
/// at and `go` leaves for the time-locked `phase` 1. Only a behaviour that
/// ignores the enabled `go` for ever stays at `phase` 2.
fn unfair_phase_world(formula: &str) -> crate::timed_world::World {
    kernel_world(
        &[
            ("block", &["phase"]),
            ("rest", &["x"]),
            ("spin", &["x"]),
            ("go", &["phase", "x"]),
        ],
        "pre Block using v on M::Call::block { self.phase = 0 }\n\
         post Blocked using v on M::Call::block { self.phase = 2 }\n\
         pre Rest using v on M::Call::rest { self.phase = 0 }\n\
         post Rested using v on M::Call::rest { self.x = 0 ms }\n\
         pre Spin using v on M::Call::spin { self.phase = 2 }\n\
         post Spun using v on M::Call::spin { self.x = 0 ms }\n\
         pre Go using v on M::Call::go { self.phase = 2 }\n\
         post Gone using v on M::Call::go { self.phase = 1 and self.x = 0 ms }\n\
         time invariant Busy when { self.phase = 2 } { self.x <= 1 ms }\n\
         time invariant Done when { self.phase = 1 } { self.x <= 0 ms }\n",
        formula,
    )
}

/// FSpec FR-416 "Undefined evaluation" refutes only at a position of an
/// admitted behaviour. By hand: `fair weak go` rejects staying at `phase` 2,
/// and `go` leads into a time-lock, so no admitted behaviour reaches the
/// undefined reading; `rest` for ever is admitted. EN-6 proves, and the
/// FR-245 checker accepts the certificate, for an invariant claim and an
/// eventuality alike. EN-1 declines each (FR-243-AC-7).
#[trace("FSpec-FR-161-AC-16", "FR-239-AC-5", "FR-243-AC-7")]
#[test]
fn an_undefined_reading_only_on_unfair_behaviours_refutes_nothing() {
    for formula in [
        "fair weak M::Call::go; always holds(mod_defined(c.phase))",
        "fair weak M::Call::go; always eventually holds(mod_defined(c.phase))",
    ] {
        let world = unfair_phase_world(formula);
        digital_declines_fairness(&world);
        let certificate = proved(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
        assert_edges_cover(&world, &certificate);
    }
}

/// The same model under `fair weak spin`: looping at `phase` 2 is now fair,
/// so `block` reaches the undefined reading on an admitted behaviour and EN-6
/// refutes there, with a counterexample that replays. EN-1 declines the fair
/// claim over a clock constraint (FR-243-AC-7).
#[trace("FSpec-FR-161-AC-16", "FR-239-AC-5", "FR-243-AC-7")]
#[test]
fn an_undefined_reading_on_a_fair_behaviour_still_refutes() {
    let world = unfair_phase_world("fair weak M::Call::spin; always holds(mod_defined(c.phase))");
    digital_declines_fairness(&world);
    let counterexample = violated(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
    assert!(
        matches!(
            counterexample.kind,
            CounterexampleKind::UndefinedEvaluation(_)
        ),
        "{counterexample:?}"
    );
    assert_eq!(operations(&counterexample), ["block"]);
    let settlement = replay(&world, &counterexample).expect("replays");
    assert!(reproduced(&settlement), "{settlement:?}");
}

/// `rest` loops at `phase` 0 and `block` enters the time-locked `phase` 2,
/// the one value at which `mod_defined` is undefined.
fn locked_undefined_world(formula: &str) -> crate::timed_world::World {
    kernel_world(
        &[("block", &["phase", "x"]), ("rest", &["x"])],
        "pre Block using v on M::Call::block { self.phase = 0 }\n\
         post Blocked using v on M::Call::block { self.phase = 2 and self.x = 0 ms }\n\
         pre Rest using v on M::Call::rest { self.phase = 0 }\n\
         post Rested using v on M::Call::rest { self.x = 0 ms }\n\
         time invariant Done when { self.phase = 2 } { self.x <= 0 ms }\n",
        formula,
    )
}

/// FSpec FR-416 "Undefined evaluation" refutes only at a position of an
/// admitted behaviour. By hand, with no fairness: the one undefined reading is
/// at `phase` 2, a time-lock, and resting at `phase` 0 for ever is admitted
/// and satisfies the claim. EN-6 proves it and the FR-245 checker accepts the
/// certificate, which enters the reading as the reserved automaton state.
#[trace("FSpec-FR-161-AC-16", "FR-239-AC-5")]
#[test]
fn an_undefined_reading_only_at_a_time_lock_is_certified_without_fairness() {
    let world = locked_undefined_world("always eventually holds(mod_defined(c.phase))");
    let certificate = proved(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
    assert_edges_cover(&world, &certificate);
    assert!(certificate
        .nodes
        .iter()
        .any(|node| node.automaton_state == fsl_replay::UNDEFINED_POSITION_STATE));
}

/// A node past an undefined reading is the checker's own reading: relabelling
/// it as a claim automaton state, or claiming the reserved state for a node
/// whose positions are all defined, is rejected, with a fairness and without.
#[trace("FSpec-FR-161-AC-16", "FR-239-AC-5")]
#[test]
fn a_tampered_undefined_position_state_is_rejected() {
    let reserved = fsl_replay::UNDEFINED_POSITION_STATE;
    let worlds = [
        unfair_phase_world("fair weak M::Call::go; always holds(mod_defined(c.phase))"),
        locked_undefined_world("always eventually holds(mod_defined(c.phase))"),
        locked_undefined_world("always eventually holds(true)"),
    ];
    for (index, world) in worlds.iter().enumerate() {
        let mut certificate = proved(claim(world, ZoneCheckLimits::default(), &Cancel::new()));
        let rejects = |tampered: &crate::zone_search::Certificate, what: &str| {
            let verdict = crate::zone_search::check(
                world,
                tampered,
                fsl_replay::CertificateCheckLimits::default(),
            );
            assert!(
                !matches!(verdict, Ok(fsl_replay::ZoneCertificateVerdict::Accepted)),
                "world {index}, {what}: {verdict:?}"
            );
        };
        let defined = certificate
            .nodes
            .iter()
            .map(|node| node.automaton_state)
            .find(|&state| state != reserved)
            .expect("a defined node");
        let past = certificate
            .nodes
            .iter()
            .filter(|node| node.automaton_state == reserved)
            .count();
        assert_eq!(past > 0, index < 2, "world {index}");
        for at in 0..certificate.nodes.len() {
            let original = certificate.nodes[at].automaton_state;
            certificate.nodes[at].automaton_state = if original == reserved {
                defined
            } else {
                reserved
            };
            rejects(&certificate, &format!("node {at}"));
            certificate.nodes[at].automaton_state = original;
        }
        for node in &mut certificate.nodes {
            node.automaton_state = reserved;
        }
        rejects(&certificate, "every node reserved");
    }
}

/// The checker enters an undefined reading with no fairness too, so its
/// component reasons are what refuse a behaviour that stays past one. The
/// proof under `fair weak go` stays at `phase` 2 only unfairly; held to the
/// same claim with no fairness that behaviour is admitted, and no reason
/// stated for the components makes the checker accept it.
#[trace("FSpec-FR-161-AC-16", "FR-239-AC-5")]
#[test]
fn no_component_reason_certifies_a_divergent_undefined_reading() {
    use fsl_replay::{AcceptanceSet, ComponentReason};

    let fair =
        unfair_phase_world("fair weak M::Call::go; always eventually holds(mod_defined(c.phase))");
    let mut certificate = proved(claim(&fair, ZoneCheckLimits::default(), &Cancel::new()));
    let open = unfair_phase_world("always eventually holds(mod_defined(c.phase))");
    let reasons = [
        None,
        Some(ComponentReason::Acyclic),
        Some(ComponentReason::Lacks(AcceptanceSet::Divergence)),
        Some(ComponentReason::Lacks(AcceptanceSet::Position)),
        Some(ComponentReason::Lacks(AcceptanceSet::Automaton(0))),
    ];
    certificate.obligation.kind = fsl_route::deadlock::ObligationKind::Authored(
        crate::zone_search::claim_occurrence(&open),
    );
    for reason in reasons {
        if let Some(reason) = &reason {
            let components = certificate.components.as_mut().expect("a component part");
            components.reasons.fill(reason.clone());
        }
        let verdict = crate::zone_search::check(
            &open,
            &certificate,
            fsl_replay::CertificateCheckLimits::default(),
        );
        assert!(
            matches!(verdict, Ok(fsl_replay::ZoneCertificateVerdict::Rejected(_))),
            "{reason:?}: {verdict:?}"
        );
    }
}

/// FR-125-AC-13: a subject with no clock whose population has no universe is
/// refused for the missing bound, ahead of its empty initial list.
#[trace("FR-125-AC-13")]
#[test]
fn a_timed_claim_over_no_universe_requires_a_bound() {
    let model = crate::timed_world::document(&[], &[("go", &["phase"])]);
    assert_eq!(
        over_no_universe("timed-no-universe", &model, ""),
        requires_bound_on_all_four()
    );
}

/// FR-125-AC-13 with a clock the population's objects own: its clocks cannot
/// be listed without the universe, which is a missing bound, not a bad value.
#[trace("FR-125-AC-13")]
#[test]
fn a_clock_owner_with_no_universe_requires_a_bound() {
    assert_eq!(
        over_no_universe("timed-no-universe-clocked", &locking_document(), LOCKING),
        requires_bound_on_all_four()
    );
}

#[test]
fn zones_certify_a_safety_claim_under_a_resetting_deadline() {
    let items = stalling_items("timed-zone-resetting-deadline", true);
    assert_eq!(label(&items[0]), "proved", "{}", items[0]);
    assert_eq!(label(&items[1]), "proved", "{}", items[1]);
}

#[trace("FR-240-AC-4")]
#[test]
fn digital_invariant_stall_does_not_create_a_divergent_tail() {
    use crate::timed_world::{document, unit_text, DENSE, PACKAGE};

    let unit = unit_text(
        PACKAGE,
        crate::zone_search::TIMED,
        &format!(
            "{DENSE}\
             time invariant Boundary when {{ true }} {{ self.x <= 0 ms }}\n\
             temporal Safe using tt over (c: M::Call) clock \"model-time\" on origin \
             {{ always holds(true) }}\n"
        ),
    );
    let ws = Workspace::new("digital-idle-tail-invariant-boundary");
    let run = analyze(&request_over(
        &ws,
        &unit,
        &document(&["x"], &[]),
        &[rpc_snapshot()],
        json!({"items": [{"claim": "Safe", "options": {"method": "digital-clocks"}}]}),
    ));
    assert_eq!(run.exit, 22, "{}", run.document());
    let item = run.item(0);
    assert_eq!(item["record"]["backend"], "en-1", "{item}");
    assert_eq!(label(&item), "inconclusive", "{item}");
    assert_eq!(
        item["record"]["cause"]["kind"], "no-admitted-behaviour",
        "{item}"
    );
}

/// TC-2290: EN-1's digital-clock route agrees with the zone route on a true
/// bounded eventual-always claim after the two-step subject reaches phase 2.
#[trace("FR-243-AC-5")]
#[test]
fn digital_clocks_prove_a_true_always_inside_eventually() {
    use crate::timed_world::{document, unit_text, DENSE, PACKAGE};

    let body = format!(
        "{DENSE}\
         pre First using v on M::Call::first {{ self.phase = 0 and self.x >= 1 ms }}\n\
         post Firsted using v on M::Call::first {{ self.phase = 1 and self.x = 0 ms }}\n\
         pre Second using v on M::Call::second {{ self.phase = 1 and self.x >= 2 ms }}\n\
         post Seconded using v on M::Call::second {{ self.phase = 2 }}\n\
         time invariant FirstDeadline when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
         time invariant SecondDeadline when {{ self.phase = 1 }} {{ self.x <= 2 ms }}\n\
         temporal TwoStep using tt over (c: M::Call) clock \"model-time\" on origin {{\
             eventually[0 ms, 4 ms] always[0 ms, 1 ms] holds(c.phase = 2) }}\n"
    );
    let unit = unit_text(PACKAGE, crate::zone_search::TIMED, &body);
    let domain = document(
        &["x"],
        &[("first", &["phase", "x"]), ("second", &["phase"])],
    );
    let ws = Workspace::new("digital-clocks-eventually-always");
    let run = analyze(&request_over(
        &ws,
        &unit,
        &domain,
        &[rpc_snapshot()],
        json!({"items": [{"claim": "TwoStep"},
            {"claim": "TwoStep", "options": {"method": "digital-clocks"}}]}),
    ));
    let item = run.item(1);
    assert_eq!(item["record"]["backend"], "en-1", "{item}");
    assert_eq!(label(&item), "proved", "{item}");
    assert_eq!(label(&run.item(0)), "proved", "{}", run.item(0));
    assert_eq!(run.exit, 0, "{}", run.document());
}

/// FR-239-AC-10 and FR-243-AC-8: a false initial position refutes the claim
/// on both the default temporal route and explicit EN-1 digital clocks.
#[trace("FR-239-AC-10", "FR-243-AC-8")]
#[test]
fn an_initial_position_violation_is_refuted_on_both_timed_routes() {
    use crate::timed_world::{document, unit_text, DENSE, PACKAGE};

    let body = format!(
        "{}\
         pre Block using v on M::Call::block {{ self.phase = 0 }}\n\
         post Blocked using v on M::Call::block {{ self.phase = 2 }}\n\
         pre Go using v on M::Call::go {{ self.phase = 0 }}\n\
         post Gone using v on M::Call::go {{ self.phase = 1 }}\n\
         time invariant Locked when {{ self.phase = 2 }} {{ self.x <= 0 ms }}\n\
         temporal InitialPhase using tt over (c: M::Call) clock \"model-time\" on origin {{ always holds(c.phase = 1) }}\n",
        DENSE,
    );
    let unit = unit_text(PACKAGE, crate::zone_search::TIMED, &body);
    let document = document(&["x"], &[("block", &["phase"]), ("go", &["phase"])]);
    let snapshot = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "s0"},
        "observation": "current",
        "model": {"identity": PACKAGE},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": format!("ix://{PACKAGE}/calls"), "complete": true,
            "objects": [{"key": "c", "type": format!("ix://{PACKAGE}/Call"),
                "fields": {"phase": {"integer": "0"}, "inflight": {"boolean": false},
                    "late": {"boolean": false}, "retried": {"boolean": false}}}]}],
    })
    .to_string()
    .into_bytes();
    let ws = Workspace::new("initial-position-refutation");
    let run = analyze(&request_over(
        &ws,
        &unit,
        &document,
        &[snapshot],
        json!({"items": [
            {"claim": "InitialPhase"},
            {"claim": "InitialPhase", "options": {"method": "digital-clocks"}}
        ]}),
    ));
    let items = run.document()["items"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    assert_eq!(items.len(), 2, "analysis result: {:#?}", run.document());

    let outcomes = items.iter().map(label).collect::<Vec<_>>();
    assert_eq!(
        outcomes,
        ["refuted", "refuted"],
        "route records: {items:#?}"
    );
    assert_eq!(items[0]["record"]["backend"], "en-6", "{items:#?}");
    assert_eq!(items[1]["record"]["backend"], "en-1", "{items:#?}");
    assert_eq!(run.exit, 10, "route records: {items:#?}");
}

/// FR-255-AC-49 (TC-721): over a timed model `temporal.limits.max_states`
/// states `zone_check.max_symbolic_states`, and the package route refuses it
/// beside the caller's bound as the source route does.
#[trace("TC-721", "FR-255-AC-49")]
#[test]
fn a_timed_item_stating_a_caller_zone_bound_is_refused_on_both_routes() {
    let ws = Workspace::new("caller-zone-twice");
    let source_path = request_over(
        &ws,
        &direct_package_milliseconds(rpc_unit(
            4,
            "possible Reaches using v over (c: M::Call) { c.phase = 1 }\n",
        )),
        &crate::zone_search::rpc_document(),
        &[rpc_snapshot()],
        json!({"items": [{"claim": "Reaches", "temporal": {"limits": {"max_states": 100}}}]}),
    );
    let source: Value =
        serde_json::from_slice(&std::fs::read(&source_path).expect("source request"))
            .expect("source request JSON");
    let (members, _) = package_selection(&ws, &source["request"]);
    let package_path = ws.write(
        "package-analyze.json",
        json!({"format": "native-analyze/1", "request": members})
            .to_string()
            .as_bytes(),
    );
    for path in [source_path, package_path] {
        let run = analyze_under(
            &path,
            &[(fsl_foundation::Setting::ZoneCheckMaxSymbolicStates, 5)],
        );
        assert_eq!(run.exit, 20, "{}", run.document());
        let document = run.document().to_string();
        assert!(document.contains("items[0]"), "{document}");
        assert!(
            document.contains("zone_check.max_symbolic_states"),
            "{document}"
        );
    }
}
