// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original workload shares and conditional first activation.

use super::*;

/// A0,A1,B begin with shares 1/4,1/4,1/2. Success requires both A identities
/// before B, with probability (1/2)*(1/3)=1/6. B's independent current draw
/// affects activation only; the unconditional held predicate ignores it.
#[trace("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
#[test]
fn general_workload_retains_original_identity_shares_through_ordered_ties() {
    let world =
        timed_world::general_original_share_world(false, ">= rational(1, 10)", "<= rational(1, 4)");
    for name in ["Lower", "Upper"] {
        let proof = general_proof(&world, name, &ratio(1, 6));
        assert_eq!(proof["objective"]["optimization"], "workload");
        rejects_changed_bound(&world, name, &proof);
    }
}

/// Activation has probability 1/2, independent of tie order. Its numerator
/// is 1/12 and denominator 1/2, so the original conditional value is 1/6.
#[trace(
    "FR-196-AC-15",
    "FR-204-AC-46",
    "FSpec-FR-725-AC-15",
    "FSpec-FR-725-AC-20"
)]
#[test]
fn general_each_workload_uses_original_chain_numerator_and_activation_probability() {
    let world =
        timed_world::general_original_share_world(true, ">= rational(1, 10)", "<= rational(1, 4)");
    for name in ["Lower", "Upper"] {
        let proof = general_proof(&world, name, &ratio(1, 6));
        assert_eq!(proof["objective"]["optimization"], "workload");
        assert_eq!(proof["conditional"]["mode"], "ratio");
        rejects_changed_bound(&world, name, &proof);
    }
}

#[trace("FR-204-AC-11", "FR-204-AC-20", "FR-921-AC-33")]
#[test]
fn general_workload_point_and_open_free_proposals_retain_their_objectives() {
    let point =
        timed_world::general_free_share_world(false, ">= rational(1, 10)", "<= rational(1, 4)");
    for name in ["Lower", "Upper"] {
        let proof = general_proof(&point, name, &ratio(1, 6));
        assert_eq!(proof["objective"]["optimization"], "workload");
    }
    let open =
        timed_world::general_free_share_world(true, ">= rational(0, 1)", "<= rational(1, 1)");
    let low = general_proof(&open, "Lower", &ratio(0, 1));
    let high = general_proof(&open, "Upper", &ratio(1, 1));
    assert_eq!(low["objective"]["optimization"], "workload-minimum");
    assert_eq!(high["objective"]["optimization"], "workload-maximum");
}

#[trace("FR-196-AC-15", "FR-204-AC-20", "FR-204-AC-46", "FR-921-AC-33")]
#[test]
fn general_workload_origin_and_each_replay_the_original_strict_refutation() {
    for each in [false, true] {
        let world = timed_world::general_original_share_world(
            each,
            ">= rational(1,4)",
            "<= rational(1,10)",
        );
        for name in ["Lower", "Upper"] {
            let proof = general_refutation(&world, name);
            rejects_changed_bound(&world, name, &proof);
        }
    }
}

#[trace(
    "FR-196-AC-15",
    "FR-204-AC-20",
    "FR-204-AC-46",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-15",
    "FSpec-FR-725-AC-20"
)]
#[test]
fn general_workload_each_rejects_crossed_roles_reweighted_pm2_and_forged_activation() {
    let world =
        timed_world::general_original_share_world(true, ">= rational(1, 10)", "<= rational(1, 4)");
    let record = settle(&world, "Lower");
    assert_eq!(proved_value(&record), ratio(1, 6));
    let proof = document(&record);
    assert!(general_accepted(&world, "Lower", &proof));
    assert!(proof.get("realization").is_none());
    assert_eq!(proof["conditional"]["mode"], "ratio");
    assert_eq!(
        proof["conditional"]["numerator"]["realization"],
        json!({"kind":"corner-limit/v1"})
    );
    let root = proof["values"][0]["state"].clone();
    let mut objective = proof.clone();
    objective["objective"]["optimization"] = json!("workload-minimum");
    assert!(!numerically_checked(&world, "Lower", &objective));
    let mut roles = proof.clone();
    let numerator = roles["conditional"]["numerator"].take();
    roles["conditional"]["numerator"] = roles["conditional"]["denominator"].take();
    roles["conditional"]["denominator"] = numerator;
    assert!(!numerically_checked(&world, "Lower", &roles));
    let mut activation = proof.clone();
    let row = activation["conditional"]["denominator"]["values"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| row["state"] == root)
        .unwrap();
    row["value"] = json!({"numerator":"1","denominator":"1"});
    activation["values"][0]["value"] = json!({"numerator":"1","denominator":"12"});
    assert!(
        !numerically_checked(&world, "Lower", &activation),
        "a self-consistent quotient does not prove the original activation probability1/2"
    );
    let mut zero = proof.clone();
    let row = zero["conditional"]["denominator"]["values"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| row["state"] == root)
        .unwrap();
    row["value"] = json!({"numerator":"0","denominator":"1"});
    zero["values"] = json!([]);
    assert!(
        !numerically_checked(&world, "Lower", &zero),
        "reachable original activation cannot be omitted as vacuity"
    );
    let mut reset_share = proof;
    let row = reset_share["conditional"]["numerator"]["values"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| row["state"] == root)
        .unwrap();
    row["value"] = json!({"numerator":"1","denominator":"8"});
    reset_share["values"][0]["value"] = json!({"numerator":"1","denominator":"4"});
    assert!(
        !numerically_checked(&world, "Lower", &reset_share),
        "reassigning the surviving A its whole operation weight gives the wrong1/4 envelope"
    );
}
