// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public source/package protocol requests share FR-159's reduction precheck.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{analyze, label, package_selection, request_over, Workspace};

/// Preserving safety/liveness and deadlock requests name the unoffered
/// reduction; intervals are refused by the preservation table first.
#[trace(
    "FR-159-AC-2",
    "FR-159-AC-3",
    "FR-159-AC-4",
    "FR-162-AC-1",
    "FR-940-AC-6"
)]
#[test]
fn public_protocol_reduction_prechecks_match_on_source_and_package() {
    for (name, formula, bounded, deadlock, expected_label, expected_form) in [
        (
            "safety",
            "always holds(c.value <= 3)",
            false,
            false,
            "unsupported",
            None,
        ),
        (
            "liveness",
            "eventually holds(c.value = 0)",
            false,
            false,
            "unsupported",
            None,
        ),
        (
            "interval",
            "always (holds(c.value = 0) implies eventually[0,1] holds(c.value = 1))",
            false,
            false,
            "inconclusive",
            Some("safety"),
        ),
        (
            "bounded",
            "always[0,1] holds(c.value <= 3)",
            true,
            false,
            "inconclusive",
            Some("bounded-mltl"),
        ),
        (
            "deadlock",
            "always holds(c.value <= 3)",
            false,
            true,
            "unsupported",
            None,
        ),
        (
            "unoffered-before-constraint",
            "always holds(c.value <= 3)",
            false,
            false,
            "unsupported",
            None,
        ),
        (
            "nonpreserving-before-constraint",
            "always[0,1] holds(c.value <= 3)",
            true,
            false,
            "inconclusive",
            Some("bounded-mltl"),
        ),
    ] {
        let ws = Workspace::new(&format!("protocol-precheck-{name}"));
        let clause = format!("temporal Selection using t0 over (c: M::Counter) clock \"model-steps\" on origin {{ {formula} }}\n");
        let protocol = "protocol SelectionProtocol using pp over (c: M::Counter) on origin { role r on M::Counter; run sequence Main { } finish Done as (d: Boolean) { true }; }\n";
        let body = format!("{protocol}{clause}");
        let unit = crate::counter::unit_text_with_profiles(
            crate::counter::PACKAGE,
            "profile pp = \"filament.protocol.finite-global/v1\";\n",
            &body,
        );
        let mut documents = crate::counter::Documents::new(crate::counter::document(false));
        documents.start("protocol-precheck", &[("a", 0)]);
        let snapshots = documents.snapshots.into_values().collect::<Vec<_>>();
        let binding = json!({"type": "model-binding", "selection": "test/counter"});
        let mut item = json!({"claim": "Selection", "reductions": {"partial_order": true}});
        if name.ends_with("-constraint") {
            item["reductions"]["constraint"] = json!("Absent");
        }
        if deadlock {
            item["claim"] = json!("SelectionProtocol");
            item["temporal"] = json!({"item_kind": "deadlock-freedom"});
        }
        let path = request_over(
            &ws,
            &unit,
            &crate::counter::document(false),
            &snapshots,
            json!({
                "subject": {"protocol": {
                    "protocol": "SelectionProtocol",
                    "over": {"reference": {"population": "ix://test/counter/counters", "key": "a"}},
                    "roles": {"r": binding},
                }},
                "items": [item],
            }),
        );
        if bounded {
            let program = std::fs::read_to_string(ws.path("program.fsl")).expect("program");
            ws.write(
                "program.fsl",
                program
                    .replace(
                        "filament.temporal.infinite-trace/v1",
                        "filament.temporal.event-position.false-extension/v1",
                    )
                    .as_bytes(),
            );
        }
        let source = analyze(&path);
        let request: Value =
            serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("request JSON");
        let (members, _) = package_selection(&ws, &request["request"]);
        let package_path = ws.write(
            "analyze-package.json",
            json!({
                "format": "native-analyze/1", "request": members,
            })
            .to_string()
            .as_bytes(),
        );
        // The package request has only its admitted handoff, not source text.
        std::fs::remove_file(ws.path("program.fsl")).expect("source removed");
        let package = analyze(&package_path);
        assert_eq!(
            package.item(0)["record"],
            source.item(0)["record"],
            "{name}: source={} package={}",
            source.document(),
            package.document()
        );
        for run in [&source, &package] {
            let item = run.item(0);
            assert_eq!(label(&item), expected_label, "{name}: {}", run.document());
            if let Some(form) = expected_form {
                assert_eq!(
                    item["record"]["cause"],
                    json!({
                        "kind": "reduction-not-preserving", "reduction": "partial-order", "form": form,
                    }),
                    "{item}"
                );
                assert_eq!(run.exit, 22, "{item}");
            } else {
                assert_eq!(
                    item["record"]["cause"]["kind"], "unsupported-requested-capability",
                    "{item}"
                );
                assert_eq!(
                    item["record"]["cause"]["reduction"], "partial-order",
                    "{item}"
                );
                assert_eq!(run.exit, 21, "{item}");
            }
            assert!(
                item["exploration"].is_null(),
                "the precheck expands no state: {item}"
            );
            assert!(item["counterexample"].is_null(), "{item}");
        }
        assert_eq!(package.item(0), source.item(0), "{name}");
        assert_eq!(package.exit, source.exit, "{name}");
    }
}
