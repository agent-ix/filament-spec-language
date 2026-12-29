// SPDX-License-Identifier: AGPL-3.0-or-later
//! Hyperproperty checks through the command adapter and its wire document.

use ix_trace_rs::trace;
use serde_json::json;

use crate::analyze_cli_support::{analyze, label, request_over, Workspace};
use crate::finite_hyper_request::{canonical_state, OBS_RUN_NAME};
use crate::hyper_world::{
    non_interference, opaque, request_files_over_starts, Vault, EQUAL_INPUTS, STARTS,
};

#[trace("FR-1051-AC-36", "FR-1052-AC-17")]
#[test]
fn closed_hyper_proof_is_uncertified_and_withheld_when_certification_is_required() {
    let declaration = "hyper EventPosition using ep over behaviours (v: V::Vault) \
        forall trace a of V { true }";
    let (unit, model, snapshots) =
        request_files_over_starts(Vault::Secure, false, &STARTS, declaration);
    for required in [false, true] {
        let ws = Workspace::new("closed-hyper-certification");
        let path = request_over(
            &ws,
            &unit,
            &model,
            &snapshots,
            json!({"items": [{"claim": "EventPosition"}], "require_certified": required}),
        );
        let run = analyze(&path);
        let item = run.item(0);
        if required {
            assert_eq!(label(&item), "inconclusive", "{}", run.document());
            assert_eq!(item["record"]["cause"]["kind"], "proof-not-certified");
        } else {
            assert_eq!(label(&item), "proved", "{}", run.document());
            assert_eq!(item["record"]["certification"], "uncertified");
        }
        assert!(item["certificate"].is_null(), "{}", run.document());
    }
}

/// FR-125-AC-21: a single-existential hyper claim with bounded but empty
/// universes reports `NoInstance` rather than refusing the analysis.
#[trace("TC-520", "TC-3219", "FR-125-AC-13", "FR-125-AC-21")]
#[test]
fn qsl_3366_single_existential_over_an_empty_universe_reports_no_instance() {
    let clause = "hyper Possible using inf over behaviours (v: V::Vault) exists trace b of V { eventually always holds(v.l @ b = 1) }";
    let (unit, model, _) = request_files_over_starts(Vault::Secure, false, &STARTS, clause);
    let mut provision = fsl_semantics::model::observation::DocumentProvision::new();
    crate::hyper_world::snapshot(&mut provision, "s0", &[], None, None);
    let bytes = provision.into_values().next().expect("one snapshot");
    let ws = Workspace::new("hyper-wire-single-empty-universe");
    let run = analyze(&request_over(
        &ws,
        &unit,
        &model,
        &[bytes],
        json!({"items": [{"claim": "Possible", "temporal": {"witness_samples": 0}}]}),
    ));
    let item = run.item(0);
    assert_eq!(
        item["record"]["result"],
        "inconclusive",
        "{}",
        run.document()
    );
    assert_eq!(
        item["record"]["cause"]["kind"],
        "no-instance",
        "{}",
        run.document()
    );
}

/// FR-125-AC-21: no initial state takes precedence over an empty universe.
#[trace("TC-520", "TC-3219", "FR-125-AC-13", "FR-125-AC-21")]
#[test]
fn qsl_3366_single_existential_without_initial_state_reports_no_initial_state() {
    let clause = "hyper Possible using inf over behaviours (v: V::Vault) exists trace b of V { eventually always holds(v.l @ b = 1) }";
    let (unit, model, _) = request_files_over_starts(Vault::Secure, false, &STARTS, clause);
    let mut provision = fsl_semantics::model::observation::DocumentProvision::new();
    crate::hyper_world::snapshot(&mut provision, "s0", &[], None, None);
    let bytes = provision.into_values().next().expect("one snapshot");
    let ws = Workspace::new("hyper-wire-single-no-initial-state");
    let run = analyze(&request_over(
        &ws,
        &unit,
        &model,
        &[bytes],
        json!({
            "items": [{"claim": "Possible", "temporal": {"witness_samples": 0}}],
            "subject": {
                "initial_states": [],
                "universes": [{"authority": "test", "identity": "s0"}],
                "proof_bounds": []
            }
        }),
    ));
    let item = run.item(0);
    assert_eq!(
        item["record"]["result"],
        "inconclusive",
        "{}",
        run.document()
    );
    assert_eq!(
        item["record"]["cause"]["kind"],
        "no-initial-state",
        "{}",
        run.document()
    );
}

#[trace("TC-1591", "FR-631-AC-1", "FR-181-AC-1", "FR-163-AC-1")]
#[test]
fn analyze_hyper_single_existential_holds_and_refutes() {
    for (body, expected, exit) in [
        ("eventually always holds(v.l @ b = 1)", "proved", 0),
        ("eventually holds(v.l @ b != v.l @ b)", "refuted", 10),
    ] {
        let clause = format!("hyper Possible using inf over behaviours (v: V::Vault) exists trace b of V {{ {body} }}");
        let (unit, model, snapshots) =
            request_files_over_starts(Vault::Secure, false, &STARTS, &clause);
        let ws = Workspace::new(&format!("hyper-wire-single-{expected}"));
        let run = analyze(&request_over(
            &ws,
            &unit,
            &model,
            &snapshots,
            json!({"invocation": crate::analyze_cli_support::function_invocation(), "items": [{"claim": "Possible", "temporal": {"witness_samples": 0}}]}),
        ));
        assert_eq!(run.exit, exit, "{}", run.document());
        assert_eq!(label(&run.item(0)), expected);
        if exit == 0 {
            assert_eq!(run.item(0)["record"]["certification"], "certified");
            assert!(
                run.item(0)["record"]["evidence"][0]["paths"][0]["loop_entry"].is_string(),
                "{}",
                run.document()
            );
        } else {
            assert_eq!(run.item(0)["counterexample"]["arm"], "trap");
            assert_eq!(run.item(0)["replay"]["reproduced"], true);
        }
    }
}

/// The Counter's state at `value = 3` has no successor; intending it lets a
/// hyper item's derived deadlock-freedom item hold.
const COUNTER_DONE: &str = "terminal Done using v on M when { self.value = 3 };\n";

#[trace("TC-2957", "FR-1000-AC-8")]
#[test]
fn analyze_hyper_hf_binds_a_fixed_reference_across_copies() {
    let body = format!("{COUNTER_DONE}hyper HF using t0 over behaviours (c: M::Counter) forall trace a of M forall trace b of M {{ always holds(c.value @ a <= 3 or c.value @ b <= 3 or c = M::Counter#\"a\") }}");
    let ws = Workspace::new("hyper-wire-fixed-reference");
    let run = analyze(&crate::analyze_cli_support::counter_request(
        &ws,
        &body,
        json!([{"claim": "HF"}]),
    ));
    assert_eq!(run.exit, 0, "{}", run.document());
    assert_eq!(label(&run.item(0)), "proved");
}

#[trace("TC-1591", "FR-631-AC-1", "FR-631-AC-2", "FR-163-AC-1")]
#[test]
fn analyze_hyper_holds_with_a_checked_product_certificate() {
    let (unit, model, snapshots) = request_files_over_starts(
        Vault::Secure,
        false,
        &STARTS,
        &non_interference(EQUAL_INPUTS),
    );
    let ws = Workspace::new("hyper-wire-holds");
    let ordinary = analyze(&request_over(
        &ws,
        &unit,
        &model,
        &snapshots,
        json!({"items": [{"claim": "NonInterference"}]}),
    ));
    let native = ordinary.item(0);
    assert_eq!(ordinary.exit, 0, "{}", ordinary.document());
    assert_eq!(label(&native), "proved");
    assert_eq!(native["record"]["basis"]["type"], "reduced");
    assert_eq!(native["record"]["certification"], "uncertified");
    assert!(native["certificate"].is_null());
    let run = analyze(&request_over(
        &ws,
        &unit,
        &model,
        &snapshots,
        json!({"evidence": "checked", "items": [{"claim": "NonInterference"}]}),
    ));
    assert_eq!(run.exit, 0, "{}", run.document());
    assert_eq!(label(&run.item(0)), "proved");
    assert_eq!(run.item(0)["record"]["basis"]["type"], "reduced");
    assert_eq!(run.item(0)["record"]["certification"], "certified");
    assert_eq!(run.item(0)["certificate"]["accepted"], true);
    assert!(run.item(0)["counterexample"].is_null());
}

/// The admitted universal package form proves the same claim after all source
/// inputs have been removed; recompiling retained source cannot supply a result.
#[trace("FR-940-AC-17", "FR-940-AC-18", "FR-176-AC-1")]
#[test]
fn a_package_hyper_item_does_not_fall_back_to_source() {
    use crate::analyze_cli_support::{
        counter_request, package_selection, request_members, HANDOFF,
    };
    let body = format!("{COUNTER_DONE}hyper Equal using t0 over behaviours (c: M::Counter) \
        forall trace a of M forall trace b of M {{ always holds(c.value @ a <= 3 and c.value @ b <= 3) }}");
    let ws = Workspace::new("hyper-wire-package-source-free");
    let items = json!([{"claim": "Equal"}]);
    let source = analyze(&counter_request(&ws, &body, items.clone()));
    assert_eq!(source.exit, 0, "{}", source.document());
    assert_eq!(label(&source.item(0)), "proved");
    let (members, _) = package_selection(&ws, &request_members(Some(items)));
    // Neither source location can be recompiled to produce the package result.
    ws.write("program.fsl", b"not a native unit");
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
        .expect("remove only the fixture's retained source files");
    let path = ws.write(
        "analyze-package.json",
        json!({"format": "native-analyze/1", "request": members})
            .to_string()
            .as_bytes(),
    );
    let package = analyze(&path);
    let document = package.document();
    assert_eq!(package.exit, 0, "{document}");
    for member in ["record", "certificate", "counterexample", "replay"] {
        assert_eq!(
            package.item(0)[member],
            source.item(0)[member],
            "{member}: {document}"
        );
    }
    assert!(package.item(0)["certificate"].is_null());
    assert_eq!(package.item(0)["record"]["certification"], "uncertified");
}

#[trace("TC-1591", "FR-631-AC-1", "FR-177-AC-1", "FR-163-AC-1")]
#[test]
fn analyze_hyper_forall_exists_holds_and_refutes() {
    for (vault, expected, exit) in [(Vault::Secure, "proved", 0), (Vault::Leaky, "refuted", 10)] {
        let (unit, model, snapshots) =
            request_files_over_starts(vault, false, &STARTS, &opaque(""));
        let ws = Workspace::new(&format!("hyper-wire-forall-exists-{expected}"));
        let run = analyze(&request_over(
            &ws,
            &unit,
            &model,
            &snapshots,
            json!({"evidence": "checked", "items": [{"claim": "Opaque"}]}),
        ));
        assert_eq!(run.exit, exit, "{}", run.document());
        assert_eq!(label(&run.item(0)), expected);
        if exit == 10 {
            assert_eq!(run.item(0)["counterexample"]["kind"], "witness-exhausted");
            assert_eq!(run.item(0)["replay"]["reproduced"], true);
        } else {
            assert_eq!(run.item(0)["certificate"]["accepted"], true);
        }
    }
}

#[trace("TC-1591", "FR-631-AC-1", "FR-178-AC-1", "FR-163-AC-1")]
#[test]
fn analyze_hyper_projected_holds_and_refutes() {
    for (vault, expected, exit) in [
        (Vault::Busy, "proved", 0),
        (Vault::BusyLeaky, "refuted", 10),
    ] {
        let (unit, model, snapshots) = request_files_over_starts(
            vault,
            false,
            &STARTS,
            &crate::hyper_projected_support::aligned(&[]),
        );
        let ws = Workspace::new(&format!("hyper-wire-projected-{expected}"));
        let run = analyze(&request_over(
            &ws,
            &unit,
            &model,
            &snapshots,
            json!({"evidence": "checked", "items": [{"claim": "NonInterference"}]}),
        ));
        assert_eq!(run.exit, exit, "{}", run.document());
        assert_eq!(label(&run.item(0)), expected);
        if exit == 10 {
            assert_eq!(run.item(0)["counterexample"]["kind"], "projected");
            assert_eq!(run.item(0)["replay"]["reproduced"], true);
        } else {
            assert_eq!(run.item(0)["certificate"]["accepted"], true);
        }
    }
}

#[trace("TC-1591", "FR-631-AC-1", "FR-183-AC-1")]
#[test]
fn analyze_hyper_refuted_with_pair() {
    let (unit, model, snapshots) = request_files_over_starts(
        Vault::Leaky,
        false,
        &STARTS,
        &non_interference(EQUAL_INPUTS),
    );
    let ws = Workspace::new("hyper-wire-refuted");
    let ordinary = analyze(&request_over(
        &ws,
        &unit,
        &model,
        &snapshots,
        json!({"items": [{"claim": "NonInterference"}]}),
    ));
    let native = ordinary.item(0);
    assert_eq!(ordinary.exit, 10, "{}", ordinary.document());
    assert_eq!(label(&native), "refuted");
    assert!(native["replay"].is_null());
    let run = analyze(&request_over(
        &ws,
        &unit,
        &model,
        &snapshots,
        json!({"evidence": "checked", "items": [{"claim": "NonInterference"}]}),
    ));
    assert_eq!(run.exit, 10, "{}", run.document());
    let item = run.item(0);
    assert_eq!(label(&item), "refuted");
    let found = &item["counterexample"];
    assert_eq!(found, &native["counterexample"]);
    assert_eq!(found["type"], "hyper-counterexample");
    assert_eq!(found["kind"], "lockstep");
    assert_eq!(found["traces"].as_array().map(Vec::len), Some(2));
    assert_eq!(found["traces"][0]["variable"], "a");
    assert_eq!(found["traces"][1]["variable"], "b");
    assert_eq!(item["replay"]["reproduced"], true);
}

#[trace("TC-1591", "FR-631-AC-3", "FR-184-AC-2")]
#[test]
fn analyze_hyper_witness_budget_is_incomplete() {
    let declaration = "hyper Opaque using inf over behaviours (v: V::Vault) \
        forall trace a of V exists trace b of V { always holds(v.l @ a = v.l @ b) }";
    let (unit, model, snapshots) =
        request_files_over_starts(Vault::Secure, false, &STARTS, declaration);
    let ws = Workspace::new("hyper-wire-witness-budget");
    let run = analyze(&request_over(
        &ws,
        &unit,
        &model,
        &snapshots,
        json!({"items": [{"claim": "Opaque", "temporal": {"limits": {"max_witness_set": 1}}}]}),
    ));
    assert_eq!(label(&run.item(0)), "incomplete", "{}", run.document());
    assert_eq!(run.item(0)["record"]["cause"]["limit"], "max_witness_set");
    assert_eq!(run.exit, 22);
}

/// A clause outside every admitted form (HP-4) is a typed refusal through the
/// command, never a verdict: the existential copy precedes the universal one,
/// so no engine owns it.
#[trace("TC-1591", "FR-631-AC-1", "FR-173-AC-2")]
#[test]
fn analyze_hyper_outside_the_admitted_forms_is_a_typed_refusal() {
    let declaration = "hyper Unowned using inf over behaviours (v: V::Vault) \
        exists trace a of V forall trace b of V { always holds(v.l @ a = v.l @ b) }";
    let (unit, model, snapshots) =
        request_files_over_starts(Vault::Secure, false, &STARTS, declaration);
    let ws = Workspace::new("hyper-wire-unowned");
    let run = analyze(&request_over(
        &ws,
        &unit,
        &model,
        &snapshots,
        json!({"items": [{"claim": "Unowned"}]}),
    ));
    assert_ne!(run.exit, 0, "{}", run.document());
    assert_eq!(label(&run.item(0)), "unsupported", "{}", run.document());
    assert_eq!(
        run.item(0)["record"]["diagnostic"]["code"],
        "unsupported_projection"
    );
    assert_eq!(
        run.item(0)["record"]["diagnostic"]["cause"],
        "unsupported-requested-capability"
    );
    assert!(
        run.item(0)["counterexample"].is_null(),
        "{}",
        run.document()
    );
}

/// FR-173-AC-5 (TC-598): negotiation removes the EN-1 target from an HP-4
/// item while preserving the supported Universal sibling's candidate.
#[trace("TC-598", "FR-173-AC-5")]
#[test]
fn hp4_negotiation_has_no_route_target_and_keeps_its_universal_sibling() {
    let declaration = "hyper Other using inf over behaviours (v: V::Vault) \
        exists trace b of V forall trace a of V { always holds(v.h @ a = v.h @ b) }\n\
        hyper Universal using inf over behaviours (v: V::Vault) \
        forall trace a of V { always holds(v.h @ a = v.h @ a) }";
    let (unit, model, snapshots) =
        request_files_over_starts(Vault::Secure, false, &STARTS, declaration);
    let ws = Workspace::new("hyper-wire-hp4-sibling");
    let run = analyze(&request_over(
        &ws,
        &unit,
        &model,
        &snapshots,
        json!({"evidence": "checked", "items": [{"claim": "Other"}, {"claim": "Universal"}]}),
    ));
    let unsupported = run.item(0);
    assert_eq!(label(&unsupported), "unsupported", "{}", run.document());
    assert_eq!(
        unsupported["record"]["diagnostic"]["cause"],
        "unsupported-requested-capability"
    );
    assert_eq!(unsupported["request"]["candidates"]["backends"], json!([]));
    assert!(unsupported["counterexample"].is_null());

    let supported = run.item(1);
    assert_eq!(label(&supported), "proved", "{}", run.document());
    assert_eq!(
        supported["request"]["candidates"]["backends"],
        json!([fsl_route::tie::EN1])
    );
    assert_eq!(supported["certificate"]["accepted"], true);
}

fn package_hyper_disposition_case(
    workspace_name: &str,
    unsupported_clause: &str,
) -> crate::analyze_cli_support::Run {
    use crate::analyze_cli_support::{package_selection, HANDOFF};

    let declaration = format!(
        "{unsupported_clause}\nhyper Universal using inf over behaviours (v: V::Vault) \
         forall trace a of V {{ always holds(v.h @ a = v.h @ a) }}"
    );
    let (unit, model, snapshots) =
        request_files_over_starts(Vault::Secure, false, &STARTS, &declaration);
    let ws = Workspace::new(workspace_name);
    let source_path = request_over(
        &ws,
        &unit,
        &model,
        &snapshots,
        json!({"items": [{"claim": "Other"}, {"claim": "Universal"}]}),
    );
    let source_document: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&source_path).expect("source request exists"))
            .expect("source request is JSON");
    let (members, _) = package_selection(&ws, &source_document["request"]);
    ws.write("program.fsl", b"not a native unit");
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
        .expect("remove the fixture's retained sources");
    let package_path = ws.write(
        "package-analyze.json",
        json!({"format": "native-analyze/1", "request": members})
            .to_string()
            .as_bytes(),
    );
    analyze(&package_path)
}

fn assert_package_hyper_hp4_has_no_target_and_keeps_universal(
    run: &crate::analyze_cli_support::Run,
) {
    let document = run.document();
    let unsupported = run.item(0);
    assert_eq!(label(&unsupported), "unsupported", "{document}");
    assert_eq!(
        unsupported["record"]["diagnostic"]["cause"], "unsupported-requested-capability",
        "{document}"
    );
    assert!(unsupported["request"].is_null(), "{document}");
    assert!(unsupported["counterexample"].is_null(), "{document}");
    let universal = run.item(1);
    assert_eq!(label(&universal), "proved", "{document}");
    assert_eq!(
        universal["request"]["candidates"]["backends"],
        json!([fsl_route::tie::EN1])
    );
}

/// FR-173-AC-5 / FR-281-AC-3: package negotiation shares the source
/// classifier's existential-before-universal HP-4 disposition.
#[trace("FR-173-AC-5", "FR-281-AC-3")]
#[test]
fn package_hp4_existential_before_universal_has_no_route() {
    let run = package_hyper_disposition_case(
        "hyper-wire-package-hp4-order",
        "hyper Other using inf over behaviours (v: V::Vault) \
         exists trace b of V forall trace a of V { always holds(v.h @ a = v.h @ b) }",
    );
    assert_package_hyper_hp4_has_no_target_and_keeps_universal(&run);
}

/// FR-173-AC-5 / FR-281-AC-3: an existential form outside the safety
/// fragment receives the same package-route disposition as source checking.
#[trace("FR-173-AC-5", "FR-281-AC-3")]
#[test]
fn package_hp4_existential_outside_safety_has_no_route() {
    let run = package_hyper_disposition_case(
        "hyper-wire-package-hp4-safety",
        "hyper Other using inf over behaviours (v: V::Vault) \
         forall trace a of V exists trace b of V { always eventually holds(v.l @ a = v.l @ b) }",
    );
    assert_package_hyper_hp4_has_no_target_and_keeps_universal(&run);
}

/// FR-173-AC-5 / FR-281-AC-3: a projection outside safety receives the same
/// package-route disposition as source checking.
#[trace("FR-173-AC-5", "FR-281-AC-3")]
#[test]
fn package_hp4_projection_outside_safety_has_no_route() {
    let run = package_hyper_disposition_case(
        "hyper-wire-package-hp4-projection",
        "hyper Other using inf over behaviours (v: V::Vault) \
         forall trace a of V forall trace b of V align skip { V::Vault::step } \
         { always eventually holds(v.l @ a = v.l @ b) }",
    );
    assert_package_hyper_hp4_has_no_target_and_keeps_universal(&run);
}

/// FR-173-AC-3 / FR-173-AC-5 / FR-182-AC-1: package negotiation settles a
/// fixed-sample clause with no decided form as V-8; an event-position
/// Universal clause reaches EN-1, while HP-4 keeps its own disposition.
#[trace("FR-173-AC-3", "FR-173-AC-5", "FR-182-AC-1")]
#[test]
fn no_form_and_hp4_hyper_items_settle_v8_and_keep_the_universal_sibling() {
    use crate::analyze_cli_support::{package_selection, HANDOFF};

    let declaration = r#"hyper Other using inf over behaviours (v: V::Vault)
        exists trace b of V forall trace a of V { always holds(v.h @ a = v.h @ b) }
hyper Universal using inf over behaviours (v: V::Vault)
        forall trace a of V { always holds(v.h @ a = v.h @ a) }
hyper EventPosition using ep over behaviours (v: V::Vault)
        forall trace a of V { true }
hyper FixedSample using fs over behaviours (v: V::Vault)
        forall trace a of V { always [0, 1] holds(v.h @ a = v.h @ a) }"#;
    let (unit, model, snapshots) =
        request_files_over_starts(Vault::Secure, false, &STARTS, declaration);
    let unit = unit.replace(
        "profile inf = \"filament.temporal.infinite-trace/v1\";",
        "profile inf = \"filament.temporal.infinite-trace/v1\";\nprofile fs = \"filament.temporal.fixed-sample.false-extension/v1\";",
    );
    let ws = Workspace::new("hyper-wire-fixed-sample-no-form");
    let source_path = request_over(
        &ws,
        &unit,
        &model,
        &snapshots,
        json!({"items": [
            {"claim": "Other"},
            {"claim": "Universal"},
            {"claim": "EventPosition", "temporal": {"max_depth": 1}},
            {"claim": "FixedSample"}
        ]}),
    );
    let source_document: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&source_path).expect("source request exists"))
            .expect("source request is JSON");
    let (members, _) = package_selection(&ws, &source_document["request"]);
    ws.write("program.fsl", b"not a native unit");
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
        .expect("remove the fixture's retained sources");
    let package_path = ws.write(
        "package-analyze.json",
        json!({"format": "native-analyze/1", "request": members})
            .to_string()
            .as_bytes(),
    );
    let run = analyze(&package_path);
    let document = run.document();
    assert_eq!(run.exit, 21, "{document}");
    assert_eq!(
        document["items"].as_array().map(Vec::len),
        Some(5),
        "{document}"
    );
    let hp4 = run.item(0);
    assert_eq!(label(&hp4), "unsupported", "{document}");
    assert_eq!(
        hp4["record"]["diagnostic"]["cause"], "unsupported-requested-capability",
        "{document}"
    );
    assert!(hp4["request"].is_null(), "{document}");
    assert!(hp4["certificate"].is_null(), "{document}");
    assert!(hp4["counterexample"].is_null(), "{document}");
    let universal = run.item(1);
    assert_eq!(label(&universal), "proved", "{document}");
    assert_eq!(
        universal["request"]["candidates"]["backends"],
        json!([fsl_route::tie::EN1])
    );
    let event_position = run.item(2);
    assert_eq!(label(&event_position), "proved", "{document}");
    assert_eq!(
        event_position["request"]["candidates"]["backends"],
        json!([fsl_route::tie::EN1])
    );
    let fixed_sample = run.item(3);
    assert_eq!(label(&fixed_sample), "unsupported", "{document}");
    assert_eq!(
        fixed_sample["record"]["diagnostic"]["cause"], "unsupported-requested-capability",
        "{document}"
    );
    assert!(fixed_sample["request"].is_null(), "{document}");
    assert!(fixed_sample["certificate"].is_null(), "{document}");
    assert!(fixed_sample["counterexample"].is_null(), "{document}");
}

/// through `native-analyze/1`: a step relation over reachable
/// transitions is checked by enumerating the tuples of its executions. Over
/// the vault's `reset`, `h` is unchanged, so two resets from equal `h` agree
/// on it, and the independently checked certificate settles it `proved`;
/// the two resets need not agree on
/// `l`, so that relation settles `refuted` with a replayed step-tuple
/// counterexample.
#[trace("TC-1591", "FR-182-AC-17", "FR-163-AC-10")]
#[test]
fn hyper_step_relation_through_analyze() {
    for (body, expected, exit) in [
        (
            "pre(x.self.h) = pre(y.self.h) implies x.self.h = y.self.h",
            "proved",
            0,
        ),
        ("x.self.l = y.self.l", "refuted", 10),
    ] {
        let relation = format!(
            "relation Det using v over (x: V::Vault::reset, y: V::Vault::reset) {{ {body} }}"
        );
        let (unit, model, snapshots) =
            request_files_over_starts(Vault::Custom(""), true, &STARTS, &relation);
        let ws = Workspace::new(&format!("hyper-wire-step-relation-{expected}"));
        let run = analyze(&request_over(
            &ws,
            &unit,
            &model,
            &snapshots,
            json!({"items": [{"claim": "Det"}]}),
        ));
        assert_eq!(label(&run.item(0)), expected, "{}", run.document());
        assert_eq!(run.exit, exit, "{}", run.document());
        if exit == 0 {
            assert_eq!(run.item(0)["record"]["certification"], "certified");
            assert_eq!(run.item(0)["certificate"]["checker"], "product-closure");
            assert!(run.item(0)["counterexample"].is_null());
        }
        if exit == 10 {
            assert_eq!(run.item(0)["counterexample"]["kind"], "step-tuple");
            assert_eq!(run.item(0)["replay"]["reproduced"], true);
        }
    }
}

/// FR-163 over two models: an infinite-trace HP-2 clause whose traces range
/// over two models settles `proved`, because the checker rebuilds each
/// alias's own model system from the certificate's request as the engine did.
#[trace("TC-1591", "FR-631-AC-1", "FR-163-AC-1")]
#[test]
fn analyze_hyper_two_model_infinite_trace_proof_is_checked() {
    let declaration = "hyper Same using inf over behaviours (v: V::Vault, w: N::Vault) \
                       forall trace a of V forall trace b of N \
                       { always holds(v.h @ a = w.h @ b) }";
    let (unit, model, other, snapshot) =
        crate::hyper_world::two_model_request_files((1, 0), declaration);
    let ws = Workspace::new("hyper-wire-two-model-proved");
    ws.write("other.json", &other);
    let mut models = crate::analyze_cli_support::request_members(None)["models"].clone();
    models.as_array_mut().expect("models").push(
        json!({"format": "semantic-ir/2.0.0", "source": {"file": "other.json",
            "authority": "test", "identity": "vault-other-model", "document": "VaultOther",
            "formal_revision": 1}}),
    );
    let run = analyze(&request_over(
        &ws,
        &unit,
        &model,
        &[snapshot],
        json!({"models": models, "evidence": "checked", "items": [{"claim": "Same"}]}),
    ));
    assert_eq!(label(&run.item(0)), "proved", "{}", run.document());
    assert_eq!(run.exit, 0, "{}", run.document());
    assert_eq!(
        run.item(0)["record"]["certification"],
        "certified",
        "{}",
        run.document()
    );
}

/// FR-173-AC-4 (TC-598): `SavesPower` names the distinct model subjects `S`
/// and `N`; each subject contributes its own deadlock-freedom request item.
#[trace("TC-598", "FR-173-AC-4")]
#[test]
fn analyze_hyper_saves_power_writes_each_alias_subject_and_its_deadlock_item() {
    let declaration = "hyper SavesPower using inf over behaviours (d: S::Vault, e: N::Vault) \
        forall trace s of S forall trace n of N \
        { always holds(d.l @ s = e.l @ n) }";
    let (unit, model, other, snapshot) =
        crate::hyper_world::two_model_request_files((1, 0), declaration);
    let unit = unit.replace("model V =", "model S =").replace("V::", "S::");
    let mut snapshot: serde_json::Value =
        serde_json::from_slice(&snapshot).expect("the two-model snapshot is JSON");
    let other_population = snapshot["populations"]
        .as_array_mut()
        .expect("the snapshot populations")
        .iter_mut()
        .find(|population| population["population"] == "ix://test/vault-other/vaults")
        .expect("the N model population");
    assert_eq!(other_population["objects"][0]["key"], "v");
    other_population["objects"][0]["key"] = json!("n");
    let snapshot = serde_json::to_vec(&snapshot).expect("the distinct two-model snapshot");
    let ws = Workspace::new("hyper-wire-saves-power-derived-subjects");
    ws.write("other.json", &other);
    let mut models = crate::analyze_cli_support::request_members(None)["models"].clone();
    models.as_array_mut().expect("models").push(json!({
        "format": "semantic-ir/2.0.0",
        "source": {"file": "other.json", "authority": "test", "identity": "vault-other-model", "document": "VaultOther", "formal_revision": 1}
    }));
    let run = analyze(&request_over(
        &ws,
        &unit,
        &model,
        &[snapshot],
        json!({"models": models, "items": [{"claim": "SavesPower"}]}),
    ));
    let document = run.document();
    let items = document["items"].as_array().expect("written request items");
    assert_eq!(items.len(), 3, "{}", run.document());
    assert_eq!(items[0]["claim_name"], "SavesPower");
    assert_eq!(
        items[1]["request"]["temporal"]["item_kind"],
        "deadlock-freedom"
    );
    assert_eq!(
        items[2]["request"]["temporal"]["item_kind"],
        "deadlock-freedom"
    );
    assert_eq!(
        items[1]["request"]["claim"]["node"]["package"], "test/vault-other",
        "{document}"
    );
    assert_eq!(
        items[2]["request"]["claim"]["node"]["package"], "test/vault",
        "{document}"
    );
}

/// FR-173-AC-4 (TC-598): `NonInterference` and `Opaque` both name only `V`,
/// so their shared model subject contributes one deadlock-freedom item.
#[trace("TC-598", "FR-173-AC-4")]
#[test]
fn analyze_hyper_noninterference_and_opaque_share_one_deadlock_item() {
    let declarations = format!("{}\n{}", non_interference(EQUAL_INPUTS), opaque(""));
    let (unit, model, snapshots) =
        request_files_over_starts(Vault::Secure, false, &STARTS, &declarations);
    let ws = Workspace::new("hyper-wire-shared-alias-derived-subject");
    let run = analyze(&request_over(
        &ws,
        &unit,
        &model,
        &snapshots,
        json!({"items": [{"claim": "NonInterference"}, {"claim": "Opaque"}]}),
    ));
    let document = run.document();
    let items = document["items"].as_array().expect("written request items");
    assert_eq!(items.len(), 3, "{}", run.document());
    assert_eq!(items[0]["claim_name"], "NonInterference");
    assert_eq!(items[1]["claim_name"], "Opaque");
    assert_eq!(
        items[2]["request"]["temporal"]["item_kind"],
        "deadlock-freedom"
    );
    assert_eq!(
        items[2]["request"]["claim"]["node"]["package"],
        "test/vault"
    );
}

/// FR-173-AC-6 (HP-5) through `native-analyze/1`: under the event-position
/// profile `exists trace b of V { eventually [0, 2] holds(v.l @ b = 1) }`
/// settles `proved` with a closed witness, and the `h` body settles `refuted`
/// with a trap at the initial state; neither is `not-yet-implemented`. The
/// proof settles by the possible family's map (FR-182, FSpec FR-396):
/// `decisive-witness`, on basis `witnessed` with the one initial state's
/// explored source, beside the one instance's witness arm.
#[trace("TC-2243", "FR-173-AC-6")]
#[test]
fn analyze_event_position_single_existential_is_proved_or_trapped() {
    for (body, expected, exit) in [
        ("eventually [0, 2] holds(v.l @ b = 1)", "proved", 0),
        ("eventually [0, 2] holds(v.h @ b = 0)", "refuted", 10),
    ] {
        let clause = format!(
            "hyper Possible using ep over behaviours (v: V::Vault) exists trace b of V {{ {body} }}"
        );
        let (unit, model, snapshots) =
            request_files_over_starts(Vault::Secure, false, &[(1, 0)], &clause);
        let ws = Workspace::new(&format!("hyper-wire-event-position-single-{expected}"));
        let run = analyze(&request_over(
            &ws,
            &unit,
            &model,
            &snapshots,
            json!({"items": [{"claim": "Possible", "temporal": {"witness_samples": 0}}]}),
        ));
        let item = run.item(0);
        assert_ne!(
            item["record"]["diagnostic"]["cause"],
            "not-yet-implemented",
            "{}",
            run.document()
        );
        assert_eq!(run.exit, exit, "{}", run.document());
        assert_eq!(label(&item), expected, "{}", run.document());
        if exit == 0 {
            assert_eq!(item["axes"]["settlement"], "decisive-witness", "{item}");
            assert_eq!(
                item["record"]["basis"],
                json!({"type": "witnessed", "sources": [{"type": "explored"}]}),
                "{item}"
            );
            assert_eq!(
                item["record"]["evidence"].as_array().map(Vec::len),
                Some(1),
                "{item}"
            );
            assert_eq!(item["record"]["evidence"][0]["arm"], "witness", "{item}");
            assert_eq!(
                item["record"]["evidence"][0]["paths"][0]["path"]["steps"]
                    .as_array()
                    .map(Vec::len),
                Some(2),
                "{item}"
            );
        } else {
            assert_eq!(item["counterexample"]["arm"], "trap", "{item}");
        }
    }
}

/// A finite-domain clause uses the admitted trace-population route, rather
/// than the model-product adapter or its former finite-domain refusal.
#[trace("TC-2535")]
#[test]
fn analyze_hyper_over_an_explicit_finite_trace_set_uses_its_population() {
    use crate::analyze_cli_support::{counter_request_with, request_members};
    let header = crate::counter::unit_text("").replace(
        "model M = \"test/counter\";\n",
        "profile ep = \"filament.temporal.event-position.false-extension/v1\";\n\
         model M = \"test/counter\";\n",
    );
    let unit = format!(
        "{header}{}\nrecord Obs {{ inp: Int[0, 3]; res: Int[0, 3]; }}\n\
         hyper Secret using ep over t in Obs bounded 2 \
         forall trace a forall trace b {{ a.res = b.res }}\n",
        crate::counter::CONTRACT,
    );
    let ws = Workspace::new("hyper-wire-finite-trace-set");
    let mut request = request_members(Some(json!([{
        "claim": "Secret",
        "kind": "temporal-satisfaction",
        "traces": {"authority": "test", "identity": "population"}
    }])));
    request["documents"] = json!([
        {"file": "start.json"},
        {"file": "population.json", "identity": {"authority": "test", "identity": "population"}}
    ]);
    request["clocks"] = json!({
        "t": {"kind": "event_position", "sequence_authority": "obs"}
    });
    let path = counter_request_with(&ws, "", request);
    ws.write("program.fsl", unit.as_bytes());
    ws.write(
        "population.json",
        json!({
            "format": "filament.trace-population/1",
            "record_type": "Obs",
            "closure": "closed",
            "traces": [{"identity": "a", "states": [canonical_state(OBS_RUN_NAME, "0", "1")]}]
        })
        .to_string()
        .as_bytes(),
    );
    let run = analyze(&path);
    let document = run.document();
    assert_eq!(run.exit, 0, "{document}");
    assert_eq!(label(&run.item(0)), "proved", "{document}");
    ws.write(
        "population.json",
        json!({
            "format": "filament.trace-population/1",
            "record_type": "Obs",
            "closure": "closed",
            "traces": [
                {"identity": "a", "states": [canonical_state(OBS_RUN_NAME, "0", "1")]},
                {"identity": "b", "states": [canonical_state(OBS_RUN_NAME, "0", "2")]}
            ]
        })
        .to_string()
        .as_bytes(),
    );
    let refuted = analyze(&path);
    assert_eq!(refuted.exit, 10, "{}", refuted.document());
    assert_eq!(label(&refuted.item(0)), "refuted");
    assert_eq!(refuted.item(0)["replay"]["reproduced"], true);
}

/// FR-182: an event-position HP-5 run stopped by its state limit settles
/// incomplete and names the limit it reached.
#[trace("TC-2243", "FR-173-AC-6")]
#[test]
fn a_stopped_event_position_search_names_the_limit_it_reached() {
    let clause = "hyper Possible using ep over behaviours (v: V::Vault) \
        exists trace b of V { eventually [0, 2] holds(v.l @ b = 1) }";
    let (unit, model, snapshots) =
        request_files_over_starts(Vault::Secure, false, &[(1, 0)], clause);
    let ws = Workspace::new("hyper-wire-event-position-limit");
    let run = analyze(&request_over(
        &ws,
        &unit,
        &model,
        &snapshots,
        json!({"items": [{"claim": "Possible", "temporal": {"witness_samples": 0, "limits": {"max_states": 1}}}]}),
    ));
    let item = run.item(0);
    assert_eq!(
        item["record"]["limit_reached"]["limit"], "max_states",
        "{item}"
    );
}
