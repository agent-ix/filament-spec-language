// SPDX-License-Identifier: AGPL-3.0-or-later
//! Item-local availability of source-model operation effects.

use crate::analyze_cli_support::{
    analyze, label, package_selection, request_over, Run, Workspace, HANDOFF,
};
use fsl_package::{BarePackage, BareSupply, ReadEqualityRows, ReadIdentityRows, SourceModelFault};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use ix_trace_rs::trace;
use serde_json::{json, Value};

const LINK: &str = include_str!("../../../tools/fsl-probability-check/tests/fixtures/link.native");
const MODEL: &[u8] =
    include_bytes!("../../../tools/fsl-probability-check/tests/fixtures/link.semantic-ir.json");
const START: &[u8] =
    include_bytes!("../../../tools/fsl-probability-check/tests/fixtures/link.snapshot.json");

fn fixture(name: &str) -> (Workspace, Run, Value, Value) {
    let ws = Workspace::new(name);
    let unit = format!(
        r#"{LINK}
        object O {{ n: Int[1, 3]; population os; operation step(k: Int[1, 3]) modifies self.n; }}
        random O::step(k) ~ {{ 1: 1, 3: 3 }};
        workload W on O {{ weight O::step = 1; }}
        post SourceStep using v on O::step {{ self.n = k }}
        function Healthy using v(n: Int[0, 9]): Boolean pure {{ n <= 9 }}
        probabilistic Reach using inf on M over (m:M::Msg) under Even on origin {{
            probability >= rational(9,10) [ eventually holds(m.delivered) ]
        }}
    "#
    );
    let path = request_over(
        &ws,
        &unit,
        MODEL,
        &[START.to_vec()],
        json!({"items":[
            {"claim":"Healthy","kind":"value-validity","required":true},
            {"claim":"Reach","kind":"probabilistic-satisfaction","probabilistic":{"evidence":"exact"},"required":true},
            {"claim":"Healthy","kind":"value-validity","required":false},
            {"claim":"SourceStep","kind":"operation-contract","required":false}
        ]}),
    );
    let source = analyze(&path);
    assert_eq!(
        source.document()["items"].as_array().map(Vec::len),
        Some(4),
        "{}",
        source.document()
    );
    for at in 0..3 {
        assert_eq!(label(&source.item(at)), "proved", "{}", source.document());
    }
    assert_eq!(source.item(1)["certificate"]["accepted"], true);
    let request: Value = serde_json::from_slice(&std::fs::read(path).expect("source request"))
        .expect("request JSON");
    let (selected, bytes) = package_selection(&ws, &request["request"]);
    let wire: Value = serde_json::from_slice(&bytes).expect("emitted package JSON");
    assert!(wire["operation_effects"]
        .as_array()
        .is_some_and(|rows| !rows.is_empty()));
    (ws, source, selected, wire)
}

fn forget_source(ws: &Workspace) {
    std::fs::remove_file(ws.path("program.fsl")).expect("remove program");
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
        .expect("remove retained sources");
}

/// The optional carrier's absence is admitted, while its dependent source
/// operation retains the exact reader fault and the independent items run.
#[trace("FR-940-AC-77")]
#[test]
fn missing_source_effect_keeps_imported_probability_and_scalar_siblings() {
    let (ws, source, selected, mut wire) = fixture("source-effect-input-missing");
    assert!(wire
        .as_object_mut()
        .expect("package object")
        .remove("operation_effects")
        .is_some());
    let bytes = serde_json::to_vec(&wire).expect("package without optional effects");
    let packages = fsl_model_intake::package_input([MODEL], fixture_bounds(), fixture_storage())
        .expect("Link model admits");
    let limits = fsl_package::V2ReadLimits::bounded(1 << 24);
    let admitted = fsl_package::admit_checked_package(&bytes, &packages, limits)
        .expect("omitting optional operation_effects preserves strict admission");
    let witness_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, witness_storage) = limits.execution_resources(witness_bounds.cancel());
    let identities = ReadIdentityRows::read(
        &std::fs::read(ws.path(&format!("{HANDOFF}/identities.json"))).expect("identity rows"),
        &admitted,
        witness_bounds,
        &witness_storage,
    )
    .expect("identity rows admit");
    let equality = std::fs::read(ws.path(&format!("{HANDOFF}/equality.json")))
        .ok()
        .map(|bytes| {
            ReadEqualityRows::read(&bytes, &admitted, fixture_bounds(), fixture_storage())
                .expect("equality rows admit")
        });
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: equality.as_ref(),
            },
            witness_bounds,
            &witness_storage,
        )
        .expect("the unchanged handoff rows join");
    let fault = bare
        .source_model(fixture_bounds(), fixture_storage())
        .expect_err("the strict source-model reader still requires the actual effect");
    assert!(
        matches!(&fault, SourceModelFault::MissingOperationEffect { operation, .. } if operation == "O::step"),
        "{fault:?}"
    );
    assert_eq!(
        fault.operation_effect_cause(),
        Some("source-operation-effect-missing")
    );
    ws.write(&format!("{HANDOFF}/checked-package.json"), &bytes);
    forget_source(&ws);
    let package = analyze(
        &ws.write(
            "package-only.json",
            json!({"format":"native-analyze/1","request":selected})
                .to_string()
                .as_bytes(),
        ),
    );
    let document = package.document();
    assert_eq!(
        document["items"].as_array().map(Vec::len),
        Some(4),
        "{document}"
    );
    for at in 0..3 {
        assert_eq!(
            package.item(at),
            source.item(at),
            "sibling {at}: {document}"
        );
    }
    let dependent = package.item(3);
    assert!(
        !source.item(3)["request"]["claim"].is_null(),
        "the source operation-contract item owns a consuming occurrence"
    );
    assert_eq!(
        dependent["request"]["claim"],
        source.item(3)["request"]["claim"],
        "consuming occurrence survives: {dependent}"
    );
    assert_eq!(
        dependent["record"]["diagnostic"]["code"], "invalid_package",
        "the original effect-refusal class survives: {dependent}"
    );
    assert_eq!(
        dependent["record"]["diagnostic"]["cause"], "source-operation-effect-missing",
        "{dependent}"
    );
    assert!(
        dependent["record"]["diagnostic"]["detail"]["message"]
            .as_str()
            .is_some_and(|message| message.contains("O::step")),
        "{dependent}"
    );
}

/// Item-local unavailable effects do not relax strict admission of required
/// package facts, which still stops the entire request before any item runs.
#[trace("FR-940-AC-77")]
#[test]
fn malformed_required_package_fact_still_refuses_source_effect_siblings() {
    let (ws, _, selected, mut wire) = fixture("source-effect-input-required-fact");
    assert!(wire
        .as_object_mut()
        .expect("package object")
        .remove("semantic_graph")
        .is_some());
    ws.write(
        &format!("{HANDOFF}/checked-package.json"),
        &serde_json::to_vec(&wire).expect("malformed package bytes"),
    );
    forget_source(&ws);
    let package = analyze(
        &ws.write(
            "package-only.json",
            json!({"format":"native-analyze/1","request":selected})
                .to_string()
                .as_bytes(),
        ),
    );
    let document = package.document();
    assert_eq!(package.exit, 20, "{document}");
    assert_eq!(document["items"], json!([]), "{document}");
    assert_eq!(
        document["diagnostics"][0]["code"], "invalid_package",
        "{document}"
    );
}
