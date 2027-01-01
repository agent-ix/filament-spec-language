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

#[trace("FR-196-AC-15", "FR-204-AC-46", "FSpec-FR-725-AC-15")]
#[test]
fn ordinary_general_each_workload_settles_the_ratio_without_certificate_bytes() {
    let world =
        timed_world::general_original_share_world(true, ">= rational(1, 10)", "<= rational(1, 4)");
    for name in ["Lower", "Upper"] {
        let mut analysis_request = request(&world, name);
        analysis_request.limits.document.bytes = 1;
        let record = settle_in_mode(analysis_request, EvidenceMode::Off);
        let terminal = record.terminal().expect("the workload ratio settles");
        let TerminalValue::Proved {
            basis: ProofBasis::ExactValue { value, entries, .. },
            certification: Certification::Uncertified,
        } = terminal.value().native_value()
        else {
            panic!("ordinary workload ratio: {terminal:?}");
        };
        assert_eq!(value.value(), &ratio(1, 6));
        assert_eq!(entries.len(), 1);
        assert!(entries[0].binding.is_some() && entries[0].instance.is_some());
        assert!(terminal.exact_certificate_document().is_none());
    }
}

#[trace("FR-921-AC-33", "FSpec-FR-725-AC-13")]
#[test]
fn general_workload_point_and_open_free_proposals_retain_their_objectives() {
    let point =
        timed_world::general_free_share_world(false, ">= rational(1, 10)", "<= rational(3, 4)");
    for name in ["Lower", "Upper"] {
        let proof = general_proof(&point, name, &ratio(1, 2));
        assert_eq!(proof["objective"]["optimization"], "workload");
    }
    let open =
        timed_world::general_free_share_world(true, ">= rational(1, 10)", "<= rational(3, 4)");
    let (low, low_key) = general_refutation_with_initial_key(&open, "Lower");
    let (high, high_key) = general_refutation_with_initial_key(&open, "Upper");
    for (proof, key, value) in [(&low, low_key, 0), (&high, high_key, 1)] {
        let encoded = json!(URL_SAFE_NO_PAD.encode(key.as_bytes()));
        let row = proof["values"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["state"] == encoded)
            .unwrap();
        assert_eq!(
            row["value"],
            json!({"numerator":value.to_string(),"denominator":"1"})
        );
    }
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

fn filtered_post_world(unique: bool, every: bool) -> World {
    let package = timed_world::document(&["x", "y"], &[("pulse", &["phase", "x"])]);
    let scheduler = if every { "every scheduler" } else { "One" };
    let bound = if unique { 1 } else { 2 };
    timed_world::world(
        &package,
        PROFILES,
        &format!(
            "{}\
        pre Pulse using v on M::Call::pulse {{ self.x = 1 ms }}\n\
        post Pulsed using v on M::Call::pulse {{ self.x = 0 ms }}\n\
        time invariant TickBound when {{ true }} {{ self.x <= 1 ms }}\n\
        time invariant PostFilter when {{ self.phase >= {bound} }} {{ self.y <= 0 ms }}\n\
        delay M::Call::pulse ~ discrete {{ 1 ms: 1 }};\n\
        workload One on M {{ weight Call::pulse = 1; }}\n\
        probabilistic Filtered using inf on M over (c: M::Call) under {scheduler} on origin {{ \
        long_run_fraction holds(c.y >= 0 ms) weighted by delay >= rational(1,2) }}\n",
            timed_world::DENSE
        ),
    )
}

/// Four bare data posts become one or two actual clock-qualified posts.
/// Markov admission uses these actual posts, preserving the original evidence.
#[trace("FR-187-AC-3", "FR-921-AC-33")]
#[test]
fn general_workload_markov_admission_uses_actual_clock_qualified_posts() {
    for unique in [true, false] {
        let world = filtered_post_world(unique, false);
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        let system = world.system();
        let timed = TimedSystem::new(&system, "M", &exec)
            .unwrap_or_else(|error| std::panic::panic_any(error));
        let origin = initial(&timed, &mut exec);
        let before = wait(&timed, &origin, &ratio(1, 1), &mut exec);
        let raw = system
            .actions(before.discrete(), &mut exec)
            .unwrap_or_else(|error| std::panic::panic_any(error))
            .expect("defined kernel");
        assert_eq!(raw.len(), 1);
        assert_eq!(
            raw[0].draws[0].successors.len(),
            4,
            "phase is unconstrained before clock invariants"
        );
        let actual = timed
            .steps(&before, &mut exec)
            .unwrap_or_else(|error| std::panic::panic_any(error));
        let keys = actual
            .iter()
            .map(|(_, post)| {
                system
                    .state_key(post.discrete(), IdentityLimits::default(), &exec)
                    .unwrap_or_else(|error| std::panic::panic_any(error))
                    .1
            })
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(keys.len(), if unique { 1 } else { 2 });
        if unique {
            general_proof(&world, "Filtered", &ratio(1, 1));
        } else {
            let record = settle(&world, "Filtered");
            let Some(terminal) = record.terminal() else {
                panic!("native Markov refusal: {record:#?}");
            };
            let TerminalValue::Unsupported(fsl_replay::UnavailabilityCause::NotMarkov(cause)) =
                terminal.value()
            else {
                panic!("actual two-post Markov refusal: {record:#?}");
            };
            assert_eq!(cause.post_states, 2);
            assert_eq!(
                cause
                    .post_state_examples
                    .iter()
                    .cloned()
                    .collect::<std::collections::BTreeSet<_>>(),
                keys
            );
            assert_eq!(cause.drawn_transition, raw[0].draws[0].transition);
            assert!(cause.random.is_empty());
        }
    }
    general_proof(&filtered_post_world(false, true), "Filtered", &ratio(1, 1));
}
/// The authored Detour payoff vector becomes a long-run value by classifying
/// its finite result at the original event time, then retaining a constant
/// data predicate on the quiescent idle tail. No deadline creates a position.
#[trace("FR-204-AC-10", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
#[test]
fn general_workload_mixed_race_chooses_each_free_proposal_after_the_given_draw() {
    let package = timed_world::document(
        &["x", "y"],
        &[
            ("A", &["phase", "late", "x"]),
            ("B", &["phase", "x"]),
            ("G", &["phase", "late", "x"]),
            ("L", &["phase", "late", "x"]),
            ("on_time", &["phase"]),
            ("too_late", &["phase", "late"]),
        ],
    );
    let world = timed_world::world(
        &package,
        PROFILES,
        &format!(
            "{}\n\
            pre AReady using v on M::Call::A {{ self.phase = 0 }}\n\
            post ADone using v on M::Call::A {{ self.phase = 2 and self.late and self.x = 0 ms }}\n\
            pre BReady using v on M::Call::B {{ self.phase = 0 and self.x >= 1 ms }}\n\
            post BHalf using v on M::Call::B {{ self.phase = 1 and self.x = 0 ms }}\n\
            pre GReady using v on M::Call::G {{ self.phase = 1 }}\n\
            post GDone using v on M::Call::G {{ self.phase = 2 and self.late and self.x = 0 ms }}\n\
            pre LReady using v on M::Call::L {{ self.phase = 1 }}\n\
            post LDone using v on M::Call::L {{ self.phase = 2 and not self.late and self.x = 0 ms }}\n\
            pre OnTime using v on M::Call::on_time {{ self.phase = 2 and self.y <= 2 ms }}\n\
            post KeepResult using v on M::Call::on_time {{ self.phase = 3 }}\n\
            pre TooLate using v on M::Call::too_late {{ self.phase = 2 and self.y > 2 ms }}\n\
            post ClearResult using v on M::Call::too_late {{ self.phase = 3 and not self.late }}\n\
            time invariant OriginalWindow when {{ self.phase = 0 }} {{ self.x <= 3 ms }}\n\
            time invariant DetourWindow when {{ self.phase = 1 }} {{ self.x <= 1 ms }}\n\
            time invariant ClassifyNow when {{ self.phase = 2 }} {{ self.x <= 0 ms }}\n\
            delay M::Call::A ~ discrete {{ 1 ms: 1, 3 ms: 1 }};\n\
            delay M::Call::G ~ discrete {{ 1 ms: 1 }};\n\
            delay M::Call::L ~ discrete {{ 1 ms: 1 }};\n\
            workload All on M {{ weight Call::A = 1; weight Call::B = 1; \
            weight Call::G = 1; weight Call::L = 1; \
            weight Call::on_time = 1; weight Call::too_late = 1; }}\n\
            probabilistic Lower using inf on M over (c: M::Call) under All on origin {{ \
            long_run_fraction holds(c.late) weighted by delay >= rational(9,20) }}\n\
            probabilistic Upper using inf on M over (c: M::Call) under All on origin {{ \
            long_run_fraction holds(c.late) weighted by delay <= rational(7,10) }}\n",
            timed_world::DENSE
        ),
    );
    for (name, expected, before_draw, optimization) in [
        ("Lower", ratio(3, 8), ratio(1, 2), "workload-minimum"),
        ("Upper", ratio(3, 4), ratio(5, 8), "workload-maximum"),
    ] {
        let (proof, initial) = general_refutation_with_initial_key(&world, name);
        assert_eq!(proof["objective"]["optimization"], optimization);
        let initial = json!(URL_SAFE_NO_PAD.encode(initial.as_bytes()));
        let row = proof["values"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["state"] == initial)
            .unwrap();
        assert_eq!(
            row["value"],
            json!({"numerator":expected.numerator().fixture_to_string(),
            "denominator":expected.denominator().fixture_to_string()})
        );
        let mut forged = proof;
        let row = forged["values"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|row| row["state"] == initial)
            .unwrap();
        row["value"] = json!({"numerator":before_draw.numerator().fixture_to_string(),
            "denominator":before_draw.denominator().fixture_to_string()});
        assert!(
            !numerically_checked(&world, name, &forged),
            "a pre-draw function cannot certify the original row-factored race"
        );
    }
}

#[trace("FR-196-AC-16", "FR-921-AC-33", "FSpec-FR-421-AC-19")]
#[test]
fn general_workload_waiting_physical_end_preserves_both_conditional_extrema() {
    let world = timed_world::general_workload_waiting_lock_world(
        0,
        true,
        ">= rational(3,4)",
        "<= rational(3,4)",
    );
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &exec).unwrap_or_else(|error| std::panic::panic_any(error));
    assert_eq!(
        timed
            .initial(&mut exec)
            .unwrap_or_else(|error| std::panic::panic_any(error))
            .len(),
        1
    );
    for (name, expected, objective) in [
        ("Lower", ratio(1, 2), "workload-minimum"),
        ("Upper", ratio(1, 1), "workload-maximum"),
    ] {
        let (proof, root) = general_refutation_with_initial_key(&world, name);
        assert_eq!(proof["objective"]["optimization"], objective);
        assert_eq!(proof["conditional"]["mode"], "optimum");
        let root = json!(URL_SAFE_NO_PAD.encode(root.as_bytes()));
        let value = proof["values"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["state"] == root)
            .unwrap();
        assert_eq!(
            value["value"],
            json!({"numerator":expected.numerator().fixture_to_string(),"denominator":expected.denominator().fixture_to_string()})
        );
        if name == "Upper" {
            assert!(proof["conditional"]["reset"]["policy"]
                .as_array()
                .unwrap()
                .iter()
                .any(|row| row["choice"]["type"] == "reset"));
        }
        let mut chain = proof.clone();
        chain["objective"]["optimization"] = json!("workload");
        assert!(
            !numerically_checked(&world, name, &chain),
            "the stopping decision has no workload probability"
        );
        let mut vacuous = proof;
        vacuous["conditional"] = json!({"mode":"vacuous"});
        vacuous["values"] = json!([]);
        assert!(
            !numerically_checked(&world, name, &vacuous),
            "finite original activation remains reachable"
        );
    }
}

#[trace("FR-196-AC-16", "FR-921-AC-33", "FSpec-FR-421-AC-19")]
#[test]
fn general_workload_physical_end_observes_initial_activation_before_discard() {
    for (phase, mode) in [(2, "optimum"), (3, "ratio")] {
        let world = timed_world::general_workload_waiting_lock_world(
            phase,
            true,
            ">= rational(1,4)",
            "<= rational(3,4)",
        );
        let proof = general_refutation(&world, "Lower");
        assert_eq!(proof["conditional"]["mode"], mode);
        assert_eq!(
            proof["values"][0]["value"],
            json!({"numerator":"0","denominator":"1"})
        );
        let upper = general_proof(&world, "Upper", &ratio(0, 1));
        assert_eq!(upper["conditional"]["mode"], mode);
        assert_ne!(upper["conditional"]["mode"], "vacuous");
    }
}

#[trace("FR-196-AC-16", "FR-921-AC-33", "FSpec-FR-421-AC-19")]
#[test]
fn general_workload_without_a_waiting_physical_lock_keeps_the_original_chain() {
    let world = timed_world::general_workload_waiting_lock_world(
        0,
        false,
        ">= rational(1,4)",
        "<= rational(3,4)",
    );
    for name in ["Lower", "Upper"] {
        let proof = general_proof(&world, name, &ratio(1, 2));
        assert_eq!(proof["objective"]["optimization"], "workload");
        assert_eq!(proof["conditional"]["mode"], "ratio");
        let root = proof["values"][0]["state"].clone();
        for (part, expected) in [("numerator", ratio(1, 2)), ("denominator", ratio(1, 1))] {
            let value = proof["conditional"][part]["values"]
                .as_array()
                .unwrap()
                .iter()
                .find(|row| row["state"] == root)
                .unwrap();
            assert_eq!(
                value["value"],
                json!({"numerator":expected.numerator().fixture_to_string(),"denominator":expected.denominator().fixture_to_string()})
            );
        }
        let mut optimized = proof;
        optimized["objective"]["optimization"] = json!(if name == "Lower" {
            "workload-minimum"
        } else {
            "workload-maximum"
        });
        assert!(
            !numerically_checked(&world, name, &optimized),
            "a Given-forced zero suffix does not prove a physical end"
        );
    }
}

#[trace("FR-196-AC-16", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
#[test]
fn general_each_given_numerical_zero_does_not_create_a_physical_end() {
    for bounded in [true, false] {
        let world = timed_world::general_given_waiting_lock_world(
            bounded,
            ">= rational(3,4)",
            "<= rational(3,4)",
        );
        let lower = general_refutation(&world, "Lower");
        assert_eq!(lower["conditional"]["mode"], "optimum");
        assert_eq!(
            lower["values"][0]["value"],
            json!({"numerator":"1","denominator":"2"})
        );
        let upper = if bounded {
            general_refutation(&world, "Upper")
        } else {
            general_proof(&world, "Upper", &ratio(1, 2))
        };
        assert_eq!(upper["conditional"]["mode"], "optimum");
        let expected = if bounded { "1" } else { "2" };
        assert_eq!(
            upper["values"][0]["value"],
            json!({"numerator":"1","denominator":expected})
        );
    }
}
