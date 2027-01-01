// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual global items over the source and the producer's admitted handoff.

use super::{
    bound_protocol_subject, keyed_core_snapshots, order_protocol, request_over, Workspace, HANDOFF,
};
use crate::analyze_cli_support::{
    analyze_under, function_invocation, native_with_search_controls, Fr290,
};
use fsl_analyze::analyze::document::{settle_package_run, PackageRun};
use fsl_analyze::model_check::{FingerprintBits, FingerprintOptions, FingerprintSeed};
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::path::Path;

fn package_item(
    ws: &Workspace,
    path: &Path,
    fingerprint: FingerprintOptions,
    spill: Option<u64>,
) -> Value {
    use fsl_package::{BarePackage, BareSupply, ReadEqualityRows, ReadIdentityRows};
    let input = fsl_command::command::prepare_analyze(path, Default::default())
        .unwrap()
        .into_input();
    let compiled = fsl_command::checked_handoff::compile(&ws.path(HANDOFF)).unwrap();
    let read = |name: &str| std::fs::read(ws.path(&format!("{HANDOFF}/{name}.json"))).unwrap();
    let bytes = read("checked-package");
    let identity_bytes = read("identities");
    let equality_bytes = std::fs::read(ws.path("handoff/equality.json")).ok();
    let witness_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, witness_storage) =
        fsl_package::V2ReadLimits::bounded(1 << 24).execution_resources(witness_bounds.cancel());
    let checked = compiled.admitted();
    let identities =
        ReadIdentityRows::read(&identity_bytes, checked, witness_bounds, &witness_storage).unwrap();
    let equality = equality_bytes.as_deref().map(|rows| {
        ReadEqualityRows::read(rows, checked, witness_bounds, &witness_storage).unwrap()
    });
    let bare = BarePackage::new(checked)
        .with_canonical_bytes(&bytes)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: equality.as_ref(),
            },
            witness_bounds,
            &witness_storage,
        )
        .unwrap();
    let mut limits = input.limits;
    limits.model_check_search.fingerprint = Some(fingerprint);
    limits.model_check_search.spill_memory_ceiling_bytes = spill;
    let binding = input.subject.binding(compiled.packages(), &input.documents);
    let run = settle_package_run(
        PackageRun {
            package: &bare,
            package_bytes: &bytes,
            supply: fsl_replay::HandoffSupply {
                dependencies: &[],
                identities: &identity_bytes,
                equality: equality_bytes.as_deref(),
                definition_catalog: &fsl_semantics::library::bundle::DefinitionCatalog::default(),
            },
            subject: input.subject,
            binding,
            items: input.items.as_deref(),
            engines: &fsl_analyze::analyze::Engines::fsl().unwrap(),
            limits,
            certification: Default::default(),
            evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
            invocation: input.invocation,
            source_observation: input.source_observation,
        },
        &mut Fr290,
        &filament_exact::Cancel::new(),
    )
    .unwrap();
    run.document
}

fn seeded(protocol: &str, key: Option<&str>, spill: Option<u64>, fixture: &str) -> Value {
    let ws = Workspace::new("global-seeded");
    let mut extra = json!({"invocation":function_invocation(),"items":[{"claim":"Flow","kind":"global-conformance"}]});
    if let Some(key) = key {
        extra["subject"] = bound_protocol_subject(key);
    }
    let path = request_over(
        &ws,
        &crate::litmus::unit_text(protocol),
        &crate::litmus::resulting_document(),
        &keyed_core_snapshots("1"),
        extra,
    );
    let fingerprint = FingerprintOptions {
        bits: FingerprintBits::Bits64,
        seed: FingerprintSeed::from_hex(&"ab".repeat(32)).unwrap(),
    };
    #[cfg(feature = "test-support")]
    if spill == Some(1024) {
        fsl_replay_base::measurement_support::reset_spill_resident_peak();
    }
    let mut source = native_with_search_controls(&ws, &path, Some(fingerprint), spill);
    #[cfg(feature = "test-support")]
    if spill == Some(1024) {
        let peak = fsl_replay_base::measurement_support::take_spill_resident_peak();
        eprintln!(
            "QSL4938 storage-measure route=native_source owner=spill::Resident fixture={fixture} classification={} configured_ceiling_bytes=1024 max_observed_single_resident_peak_bytes={peak} aggregation=max_observed_on_calling_thread",
            source["items"][0]["record"]["result"].as_str().unwrap_or("unknown"),
        );
        fsl_replay_base::measurement_support::reset_spill_resident_peak();
    }
    let package = package_item(&ws, &path, fingerprint, spill);
    #[cfg(feature = "test-support")]
    if spill == Some(1024) {
        let peak = fsl_replay_base::measurement_support::take_spill_resident_peak();
        eprintln!(
            "QSL4938 storage-measure route=package_replay owner=spill::Resident fixture={fixture} classification={} configured_ceiling_bytes=1024 max_observed_single_resident_peak_bytes={peak} aggregation=max_observed_on_calling_thread",
            package["items"][0]["record"]["result"].as_str().unwrap_or("unknown"),
        );
    }
    for document in [&source, &package] {
        fsl_replay::read_outcome_document(&serde_json::to_vec(document).unwrap())
            .expect("strict global document");
        let item = &document["items"][0];
        assert_eq!(item["accounting"]["fingerprint"]["bits"], 64, "{item}");
        assert_eq!(item["accounting"]["fingerprint"]["seed"], "ab".repeat(32));
        assert_eq!(
            item["accounting"]["spill_memory_ceiling_bytes"],
            json!(spill)
        );
    }
    assert_eq!(source["items"], package["items"]);
    source["items"][0].take()
}

fn inputs(item: &Value) -> u64 {
    item["accounting"]["fingerprint"]["key_inputs"]
        .as_str()
        .unwrap()
        .parse()
        .unwrap()
}

#[trace(
    "FR-126-AC-33",
    "FR-126-AC-34",
    "FR-621-AC-37",
    "FR-896-AC-7",
    "TC-3244",
    "TC-3245"
)]
#[test]
fn global_search_aggregates_unequal_instances_and_preserves_the_later_witness() {
    let clean = order_protocol(true).replace(
        "(placed: Ack) { true }",
        "(placed: Ack) { k.r1 = 0 or placed.ok }",
    );
    let blocked =
        order_protocol(true).replace("(placed: Ack) { true }", "(placed: Ack) { k.r1 = 0 }");
    for protocol in [&clean, &blocked] {
        let p = seeded(protocol, Some("p"), None, "protocol-p");
        let q = seeded(protocol, Some("q"), None, "protocol-q");
        assert!(inputs(&p) > inputs(&q) && inputs(&q) > 0);
        let total = inputs(&p) + inputs(&q);
        let memory = seeded(protocol, None, None, "in-memory");
        let fixture = if protocol == &clean {
            "clean"
        } else {
            "blocked"
        };
        let disk = seeded(protocol, None, Some(1024), fixture);
        for item in [&memory, &disk] {
            assert_eq!(inputs(item), total);
            if protocol == &clean {
                assert_eq!(item["record"]["result"], "inconclusive");
                assert_eq!(
                    item["record"]["cause"]["kind"],
                    "fingerprint-collision-bound"
                );
                assert_eq!(item["record"]["cause"]["fingerprint_key_inputs"], total);
                assert!(item.get("counterexample").is_none());
            } else {
                assert_eq!(item["record"]["result"], "refuted");
                assert_eq!(item["counterexample"], q["counterexample"]);
                assert_eq!(item["replay"]["reproduced"], true);
            }
        }
        assert_eq!(memory["record"], disk["record"]);
    }
    let stopped = seeded(&clean, None, Some(1), "clean-one-byte-denial");
    assert_eq!(inputs(&stopped), 0);
    assert_eq!(stopped["record"]["cause"]["limit"], "spill_memory_bytes");
}

#[trace(
    "FR-126-AC-34",
    "FR-896-AC-2",
    "FR-896-AC-15",
    "FR-1097-AC-17",
    "FR-255-AC-49",
    "TC-3245"
)]
#[test]
fn pending_delivery_reconstructs_the_original_deep_prefix_without_a_finish_step() {
    use crate::analyze_cli_support::package_selection;
    let events = (0..17)
        .map(|i| format!("event Ready{i} by Buyer as (ready{i}: Boolean) {{ ready{i} }};\n"))
        .collect::<String>();
    let protocol = order_protocol(false).replace("send Placed", &format!("{events}send Placed"));
    let ws = Workspace::new("pending-deep");
    let path = crate::analyze_cli_support::litmus_request(
        &ws,
        &protocol,
        json!({
            "evidence": "checked",
            "items": [{"claim": "Flow", "kind": "global-conformance"}],
        }),
    );
    let source: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    let (selected, _) = package_selection(&ws, &source["request"]);
    let package = ws.write(
        "package.json",
        json!({"format":"native-analyze/1","request":selected})
            .to_string()
            .as_bytes(),
    );
    let control = super::analyze(&path).item(0);
    assert_eq!(control["record"]["result"], "refuted", "{control}");
    assert_eq!(control["record"]["replay"]["reproduced"], true);
    assert_eq!(
        control["counterexample"]["prefix"]
            .as_array()
            .unwrap()
            .len(),
        18
    );
    let packaged = super::analyze(&package).item(0);
    assert_eq!(packaged["record"]["result"], control["record"]["result"]);
    assert_eq!(packaged["counterexample"], control["counterexample"]);
    assert_eq!(packaged["record"]["replay"]["reproduced"], true);
    let spill_ceiling = 4096;
    for route in [path, package] {
        let run = analyze_under(
            &route,
            &[(
                fsl_foundation::Setting::ModelCheckSpillMemoryCeilingBytes,
                spill_ceiling,
            )],
        );
        fsl_replay::read_outcome_document(&run.stdout).unwrap();
        let item = run.item(0);
        assert_eq!(
            item["accounting"]["spill_memory_ceiling_bytes"],
            spill_ceiling
        );
        assert_eq!(
            item["record"]["result"], control["record"]["result"],
            "{item}"
        );
        assert_eq!(item["counterexample"], control["counterexample"]);
        assert_eq!(item["record"]["replay"]["reproduced"], true);

        let refused = analyze_under(
            &route,
            &[(fsl_foundation::Setting::ModelCheckSpillMemoryCeilingBytes, 1)],
        )
        .item(0);
        assert_eq!(refused["record"]["result"], "incomplete", "{refused}");
        assert_eq!(refused["record"]["cause"]["limit"], "spill_memory_bytes");
        assert!(refused.get("counterexample").is_none(), "{refused}");
    }
}
