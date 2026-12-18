// SPDX-License-Identifier: AGPL-3.0-or-later
//! Claim-owned probability profiles survive strict source-free admission.

use crate::analyze_cli_support::{
    analyze, label, package_selection, request_over, Workspace, HANDOFF,
};
use ix_trace_rs::trace;
use serde_json::json;

const LINK: &str = include_str!("../../../tools/fsl-probability-check/tests/fixtures/link.native");
const MODEL: &[u8] =
    include_bytes!("../../../tools/fsl-probability-check/tests/fixtures/link.semantic-ir.json");
const START: &[u8] =
    include_bytes!("../../../tools/fsl-probability-check/tests/fixtures/link.snapshot.json");

/// A second bounded temporal selection cannot change the owning claim's
/// event-position semantics or hide its independently checked certificate.
#[trace("FR-940-AC-39", "FR-940-AC-58")]
#[test]
fn probability_analysis_inputs_keep_the_claim_profile_with_other_profiles_selected() {
    for (name, body, expected, exit) in [
        ("Bounded", "probability >= rational(9,10) [ eventually[0,2] holds(m.delivered) ]", "proved", 0),
        ("Measure", "probability >= rational(9,10) [ steps from holds(true) until holds(m.delivered) within 2 <= 2 ]", "proved", 0),
        ("FalseMeasure", "probability >= rational(99,100) [ steps from holds(true) until holds(m.delivered) within 2 <= 2 ]", "refuted", 10),
    ] {
        let ws = Workspace::new(&format!("probability-analysis-input-{name}"));
        let selected = LINK.replace(
            "profile inf = \"filament.temporal.infinite-trace/v1\";",
            "profile inf = \"filament.temporal.infinite-trace/v1\";\nprofile ev = \"filament.temporal.event-position.false-extension/v1\";\nprofile tm = \"filament.temporal.timed/v1\";",
        );
        let unit = format!("{selected}\nprobabilistic {name} using ev on M over (m:M::Msg) under Even on origin {{ {body} }}\n");
        let path = request_over(&ws, &unit, MODEL, &[START.to_vec()], json!({
            "items": [{"claim": name, "kind": "probabilistic-satisfaction", "probabilistic": {"evidence": "exact"}}]
        }));
        let source = analyze(&path);
        assert_eq!(source.exit, exit, "{name}: {}", source.document());
        assert_eq!(label(&source.item(0)), expected, "{name}: {}", source.document());
        if expected == "proved" {
            assert_eq!(source.item(0)["certificate"]["accepted"], true, "{name}");
        } else {
            assert_eq!(source.item(0)["replay"]["reproduced"], true, "{}", source.document());
        }
        let request: serde_json::Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
        let (members, _) = package_selection(&ws, &request["request"]);
        std::fs::remove_file(ws.path("program.fsl")).unwrap();
        std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources"))).unwrap();
        let package = analyze(&ws.write("package-only.json", json!({"format":"native-analyze/2","accounting_policy":"filament.value.accounting/v2", "request": members}).to_string().as_bytes()));
        assert_eq!(package.exit, source.exit, "{name}: {}", package.document());
        assert_eq!(package.item(0), source.item(0), "{name}");
        assert_eq!(package.document()["diagnostics"], source.document()["diagnostics"], "{name}");
    }
}

/// Named clock-reading claims retain their explicit source output-identity
/// and source-free package boundaries before any item runs.
#[trace("FR-254-AC-16", "FR-254-AC-17")]
#[test]
fn probability_analysis_inputs_refuse_named_two_clock_claims_without_sources() {
    let ws = Workspace::new("probability-analysis-two-clock");
    let unit = crate::timed_world::unit_text(
        "test/timed",
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
        r#"
        dimension Time; unit ms : Time = rational(1,1);
        time M dense unit ms;
        pre Send using v on M::Call::send {
            (self.phase = 0 and self.zebra >= 2 ms)
            or (self.phase = 1 and self.zebra >= 1 ms)
        }
        post Sent using v on M::Call::send { self.phase = pre(self.phase) + 1 and self.zebra = 0 ms }
        time invariant Deadline when { self.phase = 0 } { self.zebra <= 2 ms }
        time invariant Again when { self.phase = 1 } { self.zebra <= 1 ms }
        terminal Done using v on M when { self.phase = 2 };
        probabilistic Q using inf on M over (c:M::Call) under every scheduler on origin {
            expected elapsed until holds(c.phase = 2 and c.zebra = 0 ms and c.alpha >= 3 ms) <= 3 ms
        }
    "#,
    );
    let model = crate::timed_world::document(&["zebra", "alpha"], &[("send", &["phase", "zebra"])]);
    let snapshot = json!({
        "format":"filament.state.snapshot/v1", "identity":{"authority":"test","identity":"start"},
        "observation":"current", "model":{"identity":"test/timed"},
        "anchor":{"kind":"initialization","name":"start"},
        "populations":[{"population":crate::timed_world::ident("calls"),"complete":true,
            "objects":[{"key":"c","type":crate::timed_world::ident("Call"),
                "fields":{"phase":{"integer":"0"},"inflight":{"boolean":false},
                    "late":{"boolean":false},"retried":{"boolean":false}}}]}]
    })
    .to_string()
    .into_bytes();
    let path = request_over(
        &ws,
        &unit,
        &model,
        &[snapshot],
        json!({
            "items":[{"claim":"Q","kind":"probabilistic-satisfaction","probabilistic":{"evidence":"exact"}}]
        }),
    );
    let source = analyze(&path);
    let source_document = source.document();
    assert_eq!(source.exit, 21, "{source_document}");
    assert_eq!(
        source_document["category"], "unsupported",
        "{source_document}"
    );
    assert_eq!(source_document["items"], json!([]), "{source_document}");
    assert!(source_document["result"].is_null(), "{source_document}");
    assert_eq!(
        source_document["diagnostics"][0]["code"], "unsupported_construct",
        "{source_document}"
    );
    assert_eq!(
        source_document["diagnostics"][0]["cause"], "not-yet-implemented",
        "{source_document}"
    );
    assert!(
        source_document["diagnostics"][0]["message"]
            .as_str()
            .is_some_and(|message| {
                message.contains("clock-reading claim named outside its package")
            }),
        "the source output cannot name its unheld rekeyed claim: {source_document}"
    );
    let request: serde_json::Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    let (members, _) = package_selection(&ws, &request["request"]);
    std::fs::remove_file(ws.path("program.fsl")).unwrap();
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources"))).unwrap();
    let package = analyze(
        &ws.write(
            "package-only.json",
            json!({"format":"native-analyze/2","accounting_policy":"filament.value.accounting/v2","request":members})
                .to_string()
                .as_bytes(),
        ),
    );
    let package_document = package.document();
    assert_eq!(package.exit, 21, "{package_document}");
    assert_eq!(
        package_document["category"], "unsupported",
        "{package_document}"
    );
    assert_eq!(package_document["items"], json!([]), "{package_document}");
    assert!(package_document["result"].is_null(), "{package_document}");
    assert_eq!(
        package_document["diagnostics"][0]["code"], "unsupported_construct",
        "{package_document}"
    );
    assert_eq!(
        package_document["diagnostics"][0]["cause"], "not-yet-implemented",
        "{package_document}"
    );
}

/// Reset certification and the General route's original CLI work stop are
/// retained after all source files are removed.
#[trace("FR-940-AC-39")]
#[test]
fn probability_analysis_inputs_keep_reset_proof_and_general_original_limit_without_sources() {
    for general in [false, true] {
        let ws = Workspace::new(if general {
            "probability-analysis-general-longrun"
        } else {
            "probability-analysis-reset-longrun"
        });
        let clocks = if general { &["x", "y"][..] } else { &["x"][..] };
        let mut modifies = vec!["phase"];
        modifies.extend_from_slice(clocks);
        let model = if general {
            crate::timed_world::document(
                &["x", "y"],
                &[
                    ("setup", &["phase", "x"]),
                    ("down", &["phase", "y"]),
                    ("up", &["phase", "x"]),
                ],
            )
        } else {
            crate::timed_world::document(
                clocks,
                &[("up", modifies.as_slice()), ("down", modifies.as_slice())],
            )
        };
        // The persistent-offset General fixture keeps both clocks bounded
        // through their own resets; neither transition is a full reset.
        let body = if general {
            r#"
                dimension Time; unit ms : Time = rational(1,1);
                time M dense unit ms;
                pre Setup using v on M::Call::setup { self.phase = 0 and self.x > 0 ms and self.x < 1 ms }
                post Started using v on M::Call::setup { self.phase = 1 and self.x = 0 ms }
                pre Down using v on M::Call::down { self.phase = 1 and self.y = 1 ms }
                post Downed using v on M::Call::down { self.phase = 2 and self.y = 0 ms }
                pre Up using v on M::Call::up { self.phase = 2 and self.x = 1 ms }
                post Upped using v on M::Call::up { self.phase = 1 and self.x = 0 ms }
                time invariant SetupTime when { self.phase = 0 } { self.x < 1 ms }
                time invariant TrueTime when { self.phase = 1 } { self.y <= 1 ms }
                time invariant FalseTime when { self.phase = 2 } { self.x <= 1 ms }
                probabilistic Q using inf on M over (c:M::Call) under every scheduler on origin {
                    long_run_fraction holds(c.phase = 1) weighted by delay >= rational(1,2)
                }
            "#
        } else {
            r#"
                dimension Time; unit ms : Time = rational(1,1);
                time M dense unit ms;
                pre Up using v on M::Call::up { self.phase = 0 and self.x > 1 ms }
                post Upped using v on M::Call::up { self.phase = 1 and self.x = 0 ms }
                pre Down using v on M::Call::down { self.phase = 1 and self.x >= 1 ms }
                post Downed using v on M::Call::down { self.phase = 0 and self.x = 0 ms }
                time invariant UpTime when { self.phase = 0 } { self.x <= 3 ms }
                time invariant DownTime when { self.phase = 1 } { self.x <= 1 ms }
                probabilistic Q using inf on M over (c:M::Call) under every scheduler on origin {
                    long_run_fraction holds(c.phase = 0) weighted by delay >= rational(1,2)
                }
            "#
        };
        let unit = crate::timed_world::unit_text(
            "test/timed",
            "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
            body,
        );
        let snapshot = json!({
            "format":"filament.state.snapshot/v1", "identity":{"authority":"test","identity":"start"},
            "observation":"current", "model":{"identity":"test/timed"},
            "anchor":{"kind":"initialization","name":"start"},
            "populations":[{"population":crate::timed_world::ident("calls"),"complete":true,
                "objects":[{"key":"c","type":crate::timed_world::ident("Call"),
                    "fields":{"phase":{"integer":"0"},"inflight":{"boolean":false},
                        "late":{"boolean":false},"retried":{"boolean":false}}}]}]
        }).to_string().into_bytes();
        let path = request_over(
            &ws,
            &unit,
            &model,
            &[snapshot],
            json!({
                "items":[{"claim":"Q","kind":"probabilistic-satisfaction","probabilistic":{"evidence":"exact"}}]
            }),
        );
        let source = analyze(&path);
        if general {
            assert_eq!(source.exit, 22, "{}", source.document());
            assert_eq!(
                label(&source.item(0)),
                "incomplete",
                "{}",
                source.document()
            );
            assert_eq!(
                source.item(0)["record"]["cause"],
                json!({
                    "kind":"limit-reached", "limit":"work_units",
                    "setting":"accounting.work_units", "value":1_000_000,
                })
            );
            assert!(
                source.item(0).get("certificate").is_none(),
                "an interrupted General solve establishes no certificate"
            );
            assert!(
                source.item(0)["record"].get("basis").is_none(),
                "an interrupted General solve establishes no truth value"
            );
        } else {
            assert_eq!(source.exit, 0, "{}", source.document());
            assert_eq!(label(&source.item(0)), "proved", "{}", source.document());
            assert_eq!(source.item(0)["certificate"]["accepted"], true);
            assert_eq!(
                source.item(0)["record"]["basis"]["value"],
                json!({"numerator":"1","denominator":"2"})
            );
        }
        let request: serde_json::Value =
            serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
        let (members, _) = package_selection(&ws, &request["request"]);
        std::fs::remove_file(ws.path("program.fsl")).unwrap();
        std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources"))).unwrap();
        let package = analyze(
            &ws.write(
                "package-only.json",
                json!({"format":"native-analyze/2","accounting_policy":"filament.value.accounting/v2","request":members})
                    .to_string()
                    .as_bytes(),
            ),
        );
        assert_eq!(
            package.exit,
            source.exit,
            "general={general}: {}",
            package.document()
        );
        assert_eq!(package.item(0), source.item(0));
        assert_eq!(
            package.document()["diagnostics"],
            source.document()["diagnostics"]
        );
    }
}
