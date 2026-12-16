// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 route coverage of the false-claim corpus: the Routes table of the
//! requirement is read from the spec, and each route needs a corpus entry.
//! A seed's entry names the test that forges its certificate; a not-yet
//! route's entry would carry its hand-derived value (the requirement's
//! "not-yet" clause). The first test keeps the table and the registry
//! honest; the second is the coverage gate itself and names each route that
//! has no entry, which is every route outside the entries landed so far.

use std::collections::BTreeSet;

use ix_trace_rs::trace;

/// A corpus entry: the route, the seed ticket, the file of the test relative
/// to this crate, the test's name, and what the test asserts of the check
/// entry (a rule name its file must mention).
struct Entry {
    route: &'static str,
    ticket: &'static str,
    file: &'static str,
    test: &'static str,
    /// The rule the test pins, "Violated" where the check entry decides the
    /// claim violated and no certificate is forged (R-28), or "Parity" where
    /// a replay route does not reproduce a forged witness (R-21).
    asserts: &'static str,
    /// Whether the test forges a certificate the check entry rejects, or a
    /// witness the replay does not reproduce.
    forged: bool,
}

const CORPUS: &[Entry] = &[
    Entry {
        route: "R-1",
        ticket: "QSL-3501",
        file: "tests/it/false_claim_probability.rs",
        test: "r1_a_bound_reachability_above_its_hand_value_is_rejected_threshold_missed",
        asserts: "ThresholdMissed",
        forged: true,
    },
    Entry {
        route: "R-11",
        ticket: "QSL-3501",
        file: "tests/it/false_claim_probability.rs",
        test: "r11_a_fair_eventual_above_its_hand_minimum_is_rejected_threshold_missed",
        asserts: "ThresholdMissed",
        forged: true,
    },
    Entry {
        route: "R-12",
        ticket: "QSL-3501",
        file: "tests/it/false_claim_probability.rs",
        test: "r12_a_quantile_above_its_hand_mass_is_rejected_threshold_missed",
        asserts: "ThresholdMissed",
        forged: true,
    },
    Entry {
        route: "R-13",
        ticket: "QSL-3414",
        file: "../tools/fsl-probability-check/tests/it/value_bounds.rs",
        test: "a_strict_quantile_upper_of_zero_with_tight_activation_is_rejected",
        asserts: "inequality-fails",
        forged: true,
    },
    Entry {
        route: "R-14",
        ticket: "QSL-3501",
        file: "tests/it/false_claim_probability.rs",
        test: "r14_an_on_each_reachability_above_its_hand_value_is_rejected_threshold_missed",
        asserts: "ThresholdMissed",
        forged: true,
    },
    Entry {
        route: "R-15",
        ticket: "QSL-3501",
        file: "tests/it/false_claim_probability.rs",
        test: "r15_a_long_run_fraction_above_its_hand_value_is_rejected_threshold_missed",
        asserts: "ThresholdMissed",
        forged: true,
    },
    Entry {
        route: "R-16",
        ticket: "QSL-3501",
        file: "tests/it/false_claim_probability.rs",
        test: "r16_a_weighted_long_run_fraction_above_its_hand_value_is_rejected_threshold_missed",
        asserts: "ThresholdMissed",
        forged: true,
    },
    Entry {
        route: "R-21",
        ticket: "QSL-3501",
        file: "tests/it/false_claim_probability.rs",
        test: "r21_an_on_each_refutation_forged_for_a_true_claim_is_not_reproduced",
        asserts: "Parity",
        forged: true,
    },
    Entry {
        route: "R-18",
        ticket: "QSL-3444",
        file: "tests/it/false_claim_timed.rs",
        test:
            "seed_qsl_3444_a_certificate_of_maximum_zero_is_rejected_for_the_strict_two_clock_claim",
        asserts: "InequalityFails",
        forged: true,
    },
    Entry {
        route: "R-27",
        ticket: "QSL-3478",
        file: "tests/it/zone_certificate/false_claim_tests.rs",
        test: "seed_qsl_3478_always_possible_forgery_is_rejected",
        asserts: "RankBroken",
        forged: true,
    },
    Entry {
        route: "R-28",
        ticket: "QSL-3478",
        file: "tests/it/zone_certificate/false_claim_tests.rs",
        test: "seed_qsl_3478_unique_path_is_decided_violated",
        asserts: "Violated",
        forged: false,
    },
    Entry {
        route: "R-29",
        ticket: "QSL-3550",
        file: "tests/it/zone_live_certificate.rs",
        test: "r29_a_strong_fairness_certificate_retargeted_to_the_weakly_fair_claim_is_rejected",
        asserts: "CertificateRule::WitnessFails",
        forged: true,
    },
    Entry {
        route: "R-38",
        ticket: "QSL-923",
        file: "tests/it/false_claim_hyper.rs",
        test: "seed_qsl_923_a_certificate_that_the_lasso_misses_the_acceptance_set_is_rejected",
        asserts: "WitnessFails",
        forged: true,
    },
    Entry {
        route: "R-2",
        ticket: "QSL-3550",
        file: "tests/it/false_claim_profiles.rs",
        test: "r2_a_state_predicate_until_above_its_hand_minimum_is_rejected_threshold_missed",
        asserts: "ThresholdMissed",
        forged: true,
    },
    Entry {
        route: "R-3",
        ticket: "QSL-3550",
        file: "tests/it/false_claim_profiles.rs",
        test: "r3_an_expected_cost_below_its_hand_value_is_rejected_threshold_missed",
        asserts: "ThresholdMissed",
        forged: true,
    },
    Entry {
        route: "R-4",
        ticket: "QSL-3550",
        file: "tests/it/false_claim_profiles.rs",
        test: "r4_a_cyclic_expected_cost_below_its_hand_value_is_rejected_threshold_missed",
        asserts: "ThresholdMissed",
        forged: true,
    },
    Entry {
        route: "R-5",
        ticket: "QSL-3550",
        file: "tests/it/false_claim_profiles.rs",
        test: "r5_a_cyclic_eventual_above_its_hand_value_is_rejected_threshold_missed",
        asserts: "ThresholdMissed",
        forged: true,
    },
    Entry {
        route: "R-6",
        ticket: "QSL-3550",
        file: "tests/it/false_claim_profiles.rs",
        test: "r6_a_cyclic_mdp_eventual_above_its_hand_minimum_is_rejected_threshold_missed",
        asserts: "ThresholdMissed",
        forged: true,
    },
    Entry {
        route: "R-7",
        ticket: "QSL-3550",
        file: "tests/it/false_claim_profiles.rs",
        test: "r7_a_cyclic_state_predicate_above_its_hand_value_is_rejected_threshold_missed",
        asserts: "ThresholdMissed",
        forged: true,
    },
    Entry {
        route: "R-8",
        ticket: "QSL-3550",
        file: "tests/it/false_claim_profiles.rs",
        test: "r8_a_cyclic_mdp_always_above_its_hand_minimum_is_rejected_threshold_missed",
        asserts: "ThresholdMissed",
        forged: true,
    },
    Entry {
        route: "R-9",
        ticket: "QSL-3550",
        file: "tests/it/false_claim_profiles.rs",
        test: "r9_a_cyclic_mdp_expected_cost_below_its_hand_maximum_is_rejected_threshold_missed",
        asserts: "ThresholdMissed",
        forged: true,
    },
    Entry {
        route: "R-10",
        ticket: "QSL-3550",
        file: "tests/it/false_claim_profiles.rs",
        test: "r10_a_bounded_fair_eventual_above_its_hand_minimum_is_rejected_threshold_missed",
        asserts: "ThresholdMissed",
        forged: true,
    },
    Entry {
        route: "R-19",
        ticket: "QSL-3550",
        file: "tests/it/false_claim_witnesses.rs",
        test: "r19_a_witness_forged_for_a_true_probability_claim_is_not_reproduced",
        asserts: "Parity",
        forged: true,
    },
    Entry {
        route: "R-19",
        ticket: "QSL-4498",
        file: "tests/it/false_claim_witnesses.rs",
        test: "r19_a_witness_naming_a_satisfying_initial_state_is_rejected_threshold_missed",
        asserts: "ThresholdMissed",
        forged: true,
    },
    Entry {
        route: "R-20",
        ticket: "QSL-3550",
        file: "tests/it/false_claim_witnesses.rs",
        test: "r20_an_undefined_witness_forged_at_a_defined_read_is_not_reproduced",
        asserts: "Parity",
        forged: true,
    },
    Entry {
        route: "R-17",
        ticket: "QSL-3550",
        file: "tests/it/false_claim_timed.rs",
        test: "r17_a_digital_certificate_for_a_delivery_bound_above_its_hand_value_is_rejected",
        asserts: "ThresholdMissed",
        forged: true,
    },
    Entry {
        route: "R-22",
        ticket: "QSL-3550",
        file: "tests/it/false_claim_zone.rs",
        test: "r22_a_clause_certificate_forged_for_a_nondeterministic_flip_is_rejected_successor_missing",
        asserts: "SuccessorMissing",
        forged: true,
    },
    Entry {
        route: "R-23",
        ticket: "QSL-3550",
        file: "tests/it/false_claim_zone.rs",
        test: "r23_a_deadlock_freedom_certificate_capped_below_the_deadlock_is_rejected_initial_missing",
        asserts: "InitialMissing",
        forged: true,
    },
    Entry {
        route: "R-24",
        ticket: "QSL-3550",
        file: "tests/it/false_claim_zone.rs",
        test: "r24_a_divergence_part_forged_for_a_time_locked_state_is_rejected_witness_fails",
        asserts: "WitnessFails",
        forged: true,
    },
    Entry {
        route: "R-26",
        ticket: "QSL-3550",
        file: "tests/it/zone_certificate/false_claim_tests.rs",
        test: "r26_possible_certificate_of_the_refuted_claim_is_decided_violated",
        asserts: "Violated",
        forged: false,
    },
    Entry {
        route: "R-33",
        ticket: "QSL-3550",
        file: "tests/it/closure_certificate/false_claim.rs",
        test: "r33_a_closure_for_a_violated_monitored_clause_is_rejected_bad_state",
        asserts: "BadState",
        forged: true,
    },
    Entry {
        route: "R-39",
        ticket: "QSL-3550",
        file: "tests/it/relation_certificate/false_claim.rs",
        test: "r39_a_closure_forged_for_a_false_relation_is_rejected_violating_member",
        asserts: "ViolatingMember",
        forged: true,
    },
    Entry {
        route: "R-25",
        ticket: "QSL-3550",
        file: "tests/it/timed_refinement_certificate.rs",
        test: "a_forged_initial_position_is_an_initial_mismatch",
        asserts: "InitialMismatch",
        forged: true,
    },
    Entry {
        route: "R-30",
        ticket: "QSL-3550",
        file: "tests/it/false_claim_zone.rs",
        test: "r30_a_free_delay_certificate_forged_for_a_guard_that_fails_at_delay_zero_is_rejected",
        asserts: "SuccessorMissing",
        forged: true,
    },
    Entry {
        route: "R-31",
        ticket: "QSL-3550",
        file: "tests/it/false_claim_zone.rs",
        test: "r31_a_task_product_closure_over_a_reachable_deadline_miss_is_rejected_bad_state",
        asserts: "BadState",
        forged: true,
    },
    Entry {
        route: "R-32",
        ticket: "QSL-3550",
        file: "tests/it/state_graph_certificate/false_claim.rs",
        test: "r32_a_rank_certificate_forged_for_a_state_that_cannot_win_is_rejected_rank_broken",
        asserts: "RankBroken",
        forged: true,
    },
    Entry {
        route: "R-41",
        ticket: "QSL-3550",
        file: "tests/it/hyper_replay/false_claim.rs",
        test: "r41_a_match_witness_forged_for_unequal_inputs_is_refused_hyper_unmatched",
        asserts: "HyperUnmatched",
        forged: true,
    },
    Entry {
        route: "R-49",
        ticket: "QSL-3550",
        file: "tests/it/lasso_replay/false_claim.rs",
        test: "r49_a_lasso_forged_for_a_true_claim_is_not_reproduced_verdicts",
        asserts: "Verdicts",
        forged: true,
    },
    Entry {
        route: "R-52",
        ticket: "QSL-3550",
        file: "tests/it/zone_replay.rs",
        test: "a_violation_on_time_locked_behaviour_does_not_reproduce",
        asserts: "Inconclusive",
        forged: true,
    },
    Entry {
        route: "R-45",
        ticket: "QSL-3550",
        file: "tests/it/schedulability/false_claim.rs",
        test: "r45_a_schedule_forged_for_a_missed_deadline_disagrees_over_bound",
        asserts: "OverBound",
        forged: true,
    },
    Entry {
        route: "R-53",
        ticket: "QSL-3550",
        file: "tests/it/task_product/false_claim.rs",
        test: "r53_a_miss_forged_for_a_schedulable_task_is_refused_at_the_miss_step",
        asserts: "no enabled step with this action",
        forged: true,
    },
    Entry {
        route: "R-44",
        ticket: "QSL-3550",
        file: "tests/it/refinement_certificate.rs",
        test: "a_false_relation_is_rejected_with_its_step_verdict",
        asserts: "CertificateRule::StepFails",
        forged: true,
    },
    Entry {
        route: "R-46",
        ticket: "QSL-3550",
        file: "tests/it/hybrid_provider/false_claim.rs",
        test: "r46_an_enclosure_forged_for_a_false_bound_is_rejected_by_rule_d",
        asserts: "certificate-rejected",
        forged: true,
    },
    Entry {
        route: "R-47",
        ticket: "QSL-3550",
        file: "tests/it/hybrid_provider/false_claim.rs",
        test: "r47_an_honest_run_forged_as_a_refutation_is_not_reproduced",
        asserts: "NotReproduced",
        forged: true,
    },
    Entry {
        route: "R-48",
        ticket: "QSL-3550",
        file: "tests/it/hybrid_provider/false_claim.rs",
        test: "r48_a_trace_starting_off_the_initial_state_is_statically_inconsistent",
        asserts: "StaticCheck::Initial",
        forged: true,
    },
    Entry {
        route: "R-58",
        ticket: "QSL-3550",
        file: "tests/it/refinement_replay/false_claim.rs",
        test: "r58_a_stutter_failure_forged_for_a_true_refinement_is_not_reproduced",
        asserts: "Verdicts",
        forged: true,
    },
    Entry {
        route: "R-59",
        ticket: "QSL-3550",
        file: "tests/it/timed_refinement/false_claim.rs",
        test: "r59_an_abstract_guard_failure_forged_for_a_true_timed_refinement_is_not_reproduced",
        asserts: "Verdicts",
        forged: true,
    },
    Entry {
        route: "R-60",
        ticket: "QSL-3550",
        file: "tests/it/timed_refinement/false_claim.rs",
        test: "r60_a_guard_failure_forged_for_a_true_free_delay_refinement_is_not_reproduced",
        asserts: "Verdicts",
        forged: true,
    },
    Entry {
        route: "R-35",
        ticket: "QSL-3550",
        file: "tests/it/liveness.rs",
        test: "a_certificate_valid_only_over_the_plain_graph_is_rejected_over_the_stutter_closure",
        asserts: "CertificateRule::WitnessFails",
        forged: true,
    },
    Entry {
        route: "R-36",
        ticket: "QSL-3550",
        file: "tests/it/protocol_counted_steps.rs",
        test: "a_closure_with_a_fair_uncounted_cycle_is_rejected_as_a_proof",
        asserts: "CertificateRule::WitnessFails",
        forged: true,
    },
    Entry {
        route: "R-37",
        ticket: "QSL-3550",
        file: "tests/it/protocol_counted_steps.rs",
        test: "a_component_certificate_with_a_fair_uncounted_cycle_is_rejected_as_a_proof",
        asserts: "CertificateRule::WitnessFails",
        forged: true,
    },
    Entry {
        route: "R-51",
        ticket: "QSL-3550",
        file: "tests/it/protocol_bounded_lasso/false_claim.rs",
        test: "r51_a_lasso_forged_for_a_true_protocol_claim_is_not_reproduced_verdicts",
        asserts: "assert_clause_holds",
        forged: true,
    },
    Entry {
        route: "R-56",
        ticket: "QSL-3550",
        file: "tests/it/relation_claims/false_claim.rs",
        test: "r56_a_step_tuple_forged_for_a_true_relation_is_not_reproduced",
        asserts: "ModelTraceObservation::Inconclusive",
        forged: true,
    },
    Entry {
        route: "R-63",
        ticket: "QSL-3683",
        file: "tests/it/qsl_3680_timed_windows.rs",
        test: "on_each_timed_window_checker_refuses_a_forged_route",
        asserts: "ObjectiveMismatch",
        forged: true,
    },
    Entry {
        route: "R-62",
        ticket: "QSL-3550",
        file: "tests/it/operation_contract/false_claim.rs",
        test: "r62_a_counterexample_forged_for_a_preserved_invariant_is_not_reproduced",
        asserts: "Ok(None)",
        forged: true,
    },
    Entry {
        route: "R-54",
        ticket: "QSL-3550",
        file: "tests/it/state_graph/false_claim.rs",
        test: "r54_a_trap_forged_for_a_true_always_possible_claim_is_not_reproduced",
        asserts: "DisagreementCause::Verdicts",
        forged: true,
    },
    Entry {
        route: "R-55",
        ticket: "QSL-3550",
        file: "tests/it/hyper_replay/false_claim.rs",
        test: "r55_a_lockstep_tuple_forged_for_a_secure_vault_is_not_reproduced_verdicts",
        asserts: "DisagreementCause::Verdicts",
        forged: true,
    },
    Entry {
        route: "R-57",
        ticket: "QSL-3550",
        file: "../fsl-replay/tests/it/hyper_finite_replay/false_claim.rs",
        test: "r57_a_refutation_forged_for_a_deterministic_population_is_not_reproduced",
        asserts: "replay_finite_hyper_refutation",
        forged: true,
    },
    Entry {
        route: "R-34",
        ticket: "QSL-3550",
        file: "tests/it/component_certificate.rs",
        test: "r34_a_weak_fairness_certificate_retargeted_to_the_unfair_claim_is_rejected",
        asserts: "CertificateRule::WitnessFails",
        forged: true,
    },
    Entry {
        route: "R-40",
        ticket: "QSL-3550",
        file: "tests/it/package_hyper_analysis.rs",
        test: "universal_package_proof_matches_source_without_source",
        asserts: "CertificateRule::SuccessorMissing",
        forged: true,
    },
    Entry {
        route: "R-42",
        ticket: "QSL-3550",
        file: "../fsl-replay/tests/it/vault_world/tp4/false_claim.rs",
        test: "r42_a_refutation_template_built_onto_a_false_bounded_query_is_rejected",
        asserts: "ProofStepInvalid",
        forged: true,
    },
    Entry {
        route: "R-43",
        ticket: "QSL-3550",
        file: "../fsl-replay/tests/it/refinement_smt/false_claim.rs",
        test: "r43_a_stutter_refutation_written_for_a_false_refinement_is_rejected_at_its_extraction",
        asserts: "ProofStepInvalid",
        forged: true,
    },
    Entry {
        route: "R-50",
        ticket: "QSL-3550",
        file: "tests/it/lasso_replay/false_claim.rs",
        test: "r50_a_lasso_forged_for_a_true_claim_is_not_reproduced_from_the_package_bytes",
        asserts: "DisagreementCause::Verdicts",
        forged: true,
    },
    Entry {
        route: "R-61",
        ticket: "QSL-3550",
        file: "tests/it/refinement_protocol/false_claim.rs",
        test: "r61_an_assumption_lasso_offered_for_the_established_refinement_is_not_reproduced",
        asserts: "DisagreementCause::Verdicts",
        forged: true,
    },
    Entry {
        route: "R-64",
        ticket: "QSL-4491",
        file: "../fsl-replay/tests/it/plan_certificate.rs",
        test: "r64_the_plan_checker_rejects_a_false_infeasibility_certificate",
        asserts: "PlanCertificateRule::Closure",
        forged: true,
    },
    Entry {
        route: "R-1",
        ticket: "QSL-4498",
        file: "tests/it/false_claim_probability.rs",
        test: "r1_a_reachability_a_later_initial_state_misses_is_rejected_threshold_missed",
        asserts: "ThresholdMissed",
        forged: true,
    },
    Entry {
        route: "R-13",
        ticket: "QSL-4498",
        file: "tests/it/false_claim_probability.rs",
        test: "r13_a_value_bound_a_later_initial_state_misses_is_rejected_threshold_missed",
        asserts: "ThresholdMissed",
        forged: true,
    },
];

fn spec() -> String {
    let directory = concat!(env!("CARGO_MANIFEST_DIR"), "/../spec/functional");
    let path = std::fs::read_dir(directory)
        .expect("the spec directory reads")
        .map(|entry| entry.expect("a directory entry").path())
        .find(|path| {
            path.file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| name.starts_with("FR-1051-"))
        })
        .expect("the FR-1051 spec exists");
    std::fs::read_to_string(path).expect("the FR-1051 spec reads")
}

/// The route numbers the Routes table names, in table order: `R-1 to R-16`
/// is a range, `R-17, R-18` a list and `R-32` one route.
fn table_routes() -> Vec<u32> {
    let spec = spec();
    let table = spec
        .split("### Routes")
        .nth(1)
        .and_then(|rest| rest.split("###").next())
        .expect("the spec has a Routes section");
    let number = |text: &str| -> u32 {
        text.trim()
            .strip_prefix("R-")
            .and_then(|digits| digits.parse().ok())
            .unwrap_or_else(|| panic!("a route id: {text:?}"))
    };
    let mut routes = Vec::new();
    for row in table.lines().filter(|line| line.starts_with("| R-")) {
        let ids = row.split('|').nth(1).expect("the id cell");
        for token in ids.split(',') {
            match token.split_once(" to ") {
                Some((first, last)) => routes.extend(number(first)..=number(last)),
                None => routes.push(number(token)),
            }
        }
    }
    routes
}

/// The Routes table names R-1 to R-64 once each, every corpus entry names a
/// route of the table, and each entry's test exists in its file as a test
/// whose file mentions the rule the entry says it asserts.
#[trace("FR-1051-AC-16")]
#[test]
fn the_routes_table_names_sixty_four_routes_and_the_corpus_names_only_them() {
    let routes = table_routes();
    assert_eq!(routes, (1..=64).collect::<Vec<_>>());
    let table: BTreeSet<String> = routes.iter().map(|route| format!("R-{route}")).collect();
    for entry in CORPUS {
        assert!(
            table.contains(entry.route),
            "{} is not a route of the table",
            entry.route
        );
        assert!(
            entry.ticket.starts_with("QSL-"),
            "{}: a ticket",
            entry.route
        );
        let path = format!("{}/{}", env!("CARGO_MANIFEST_DIR"), entry.file);
        let source = std::fs::read_to_string(&path)
            .unwrap_or_else(|error| panic!("{}: {path} reads: {error}", entry.route));
        assert!(
            source.contains(&format!("#[test]\nfn {}(", entry.test)),
            "{}: {} is not a test of {}",
            entry.route,
            entry.test,
            entry.file
        );
        assert!(
            source.contains(entry.asserts),
            "{}: {} does not mention {}",
            entry.route,
            entry.file,
            entry.asserts
        );
    }
    let named: BTreeSet<_> = CORPUS
        .iter()
        .map(|entry| (entry.route, entry.test))
        .collect();
    assert_eq!(
        named.len(),
        CORPUS.len(),
        "each corpus entry is listed once"
    );
    assert_eq!(
        CORPUS.iter().filter(|entry| entry.forged).count(),
        65,
        "every entry forges a certificate or a witness except R-26 and R-28, which are decided violated"
    );
}

/// FR-1051-AC-16's gate: every route of the table has a corpus entry. It
/// fails naming each route without one.
#[trace("FR-1051-AC-16")]
#[test]
fn every_route_of_the_routes_table_has_a_corpus_entry() {
    let covered: BTreeSet<String> = CORPUS.iter().map(|entry| entry.route.to_owned()).collect();
    let missing: Vec<String> = table_routes()
        .into_iter()
        .map(|route| format!("R-{route}"))
        .filter(|route| !covered.contains(route))
        .collect();
    assert!(
        missing.is_empty(),
        "routes with no corpus entry: {}",
        missing.join(", ")
    );
}
