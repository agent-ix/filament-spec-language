// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;
#[trace("TC-1405", "FR-201-AC-45")]
#[test]
fn probability_proof_document_round_trips() {
    let limits = super::super::tests::limits();
    let mut document = super::super::tests::document();
    document.identity = ObligationIdentity::new(
        document.identity.node().clone(),
        Some(crate::ModelIdentity::new("model".to_owned())),
        document.identity.ordinal(),
    );
    document.optimization = ProbabilityObjective::Minimum;
    document.values[0].value = rational(3);
    document.reward = Some(ProbabilityRewardObjective {
        model: document.identity.node().clone(),
        name: fsl_replay_base::test_support::fixture_identifier("cost"),
        unit: Some(
            filament_exact::UnitId::from_compound_terms(
                vec![(document.identity.node().clone(), fixture_integer_value(2))],
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
            .unwrap(),
        ),
    });
    let proof = ProbabilityProofDocument {
        document,
        cyclic_mdp: true,
        fair_mdp: false,
        fairness: Vec::new(),
        positive_infinity_values: Vec::new(),
    };
    let cancel = Cancel::new();
    let bytes = write_probability_proof_document(&proof, limits, &cancel).unwrap();
    super::super::tests::assert_backend_provider_schema(&bytes);
    let read = read_probability_proof_document(&bytes, limits, &cancel).unwrap();
    assert_eq!(read, proof);
    assert!(read.is_cyclic_mdp_reward());
    assert_eq!(
        write_probability_proof_document(&read, limits, &cancel).unwrap(),
        bytes
    );
    assert!(matches!(
        read_probability_certificate(&bytes, limits, &cancel),
        Err(ProbabilityDocumentError::Unsupported)
    ));
}

#[trace(
    "TC-1405",
    "FR-201-AC-45",
    "FR-1042-AC-19",
    "FR-1042-AC-25",
    "FR-1042-AC-26"
)]
#[test]
fn value_bounds_probability_proof_round_trips_with_expected_side_policy_and_document() {
    let limits = super::super::tests::limits();
    let mut base = super::super::tests::document();
    base.identity = crate::ObligationIdentity::new(
        crate::fixture_node(1),
        Some(crate::ModelIdentity::new("model".to_owned())),
        0,
    );
    let proof = ProbabilityProofDocument {
        document: base,
        cyclic_mdp: false,
        fair_mdp: false,
        fairness: Vec::new(),
        positive_infinity_values: Vec::new(),
    };
    let cancel = Cancel::new();
    let bytes = write_value_bounds_proof_document(
        &proof,
        crate::probability_certificate::SubsystemBoundKind::Upper,
        crate::BoundMembers {
            ranking: false,
            policy: true,
        },
        limits,
        &cancel,
        None,
    )
    .unwrap();
    super::super::tests::assert_backend_provider_schema(&bytes);
    let mut expected = proof;
    expected.document.ranking.clear();
    let decoded = read_value_bounds_probability_proof_document(&bytes, limits, &cancel).unwrap();
    assert_eq!(
        decoded,
        ValueBoundsProbabilityProofDocument {
            document: expected,
            side: SubsystemBoundKind::Upper,
            policy: None,
        }
    );
}

#[trace("FR-1042-AC-19", "FR-1042-AC-25", "FR-1042-AC-26")]
#[test]
fn value_bounds_probability_proof_reader_refuses_unknown_and_missing_members_at_wire_locus() {
    let limits = super::super::tests::limits();
    let cancel = Cancel::new();
    let mut base = super::super::tests::document();
    base.identity = crate::ObligationIdentity::new(
        crate::fixture_node(1),
        Some(crate::ModelIdentity::new("model".to_owned())),
        0,
    );
    let proof = ProbabilityProofDocument {
        document: base,
        cyclic_mdp: false,
        fair_mdp: false,
        fairness: Vec::new(),
        positive_infinity_values: Vec::new(),
    };
    let bytes = write_value_bounds_proof_document(
        &proof,
        SubsystemBoundKind::Upper,
        crate::BoundMembers {
            ranking: false,
            policy: true,
        },
        limits,
        &cancel,
        None,
    )
    .unwrap();
    let mut unknown: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    unknown["unexpected"] = serde_json::json!(true);
    let unknown = super::super::canonical(&unknown, limits.bytes).unwrap();
    assert!(
        matches!(read_value_bounds_probability_proof_document(&unknown, limits, &cancel), Err(ProbabilityDocumentError::UnknownMember { locus }) if locus.path == vec![ProbabilityDocumentPathSegment::Member("unexpected".into())])
    );

    let mut missing: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    missing.as_object_mut().unwrap().remove("objective");
    let missing = super::super::canonical(&missing, limits.bytes).unwrap();
    assert!(
        matches!(read_value_bounds_probability_proof_document(&missing, limits, &cancel), Err(ProbabilityDocumentError::MissingMemberAt { locus }) if locus.path == vec![ProbabilityDocumentPathSegment::Member("objective".into())])
    );
}

fn key(n: u8) -> ProbabilityProductKey {
    ProbabilityProductKey::from_canonical_bytes(vec![n])
}

fn minimum_reward_trap_graph(
    dead_end: bool,
) -> (CheckerGraph, super::super::super::reward::RewardGraph) {
    let edge = |target, probability| ProbabilityEdge {
        target: key(target),
        probability: rational(probability),
    };
    let graph = CheckerGraph {
        initial: key(0),
        initial_states: vec![key(0)],
        states: BTreeMap::from([
            (
                key(0),
                CheckerState {
                    terminal: None,
                    choices: vec![vec![edge(1, 1), edge(2, 0)], vec![edge(2, 1)]],
                },
            ),
            (
                key(1),
                CheckerState {
                    terminal: Some(true),
                    choices: Vec::new(),
                },
            ),
            (
                key(2),
                CheckerState {
                    terminal: dead_end.then_some(false),
                    choices: if dead_end {
                        Vec::new()
                    } else {
                        vec![vec![edge(2, 1), edge(1, 0)]]
                    },
                },
            ),
        ]),
        scheduler_actions: BTreeMap::new(),
        actions_by_state: None,
    };
    let reward = super::super::super::reward::RewardGraph {
        objective: ProbabilityRewardObjective {
            model: crate::fixture_node(1),
            name: fsl_replay_base::test_support::fixture_identifier("cost"),
            unit: None,
        },
        costs: BTreeMap::from([
            (
                key(0),
                vec![vec![rational(1), rational(0)], vec![rational(2)]],
            ),
            (key(1), Vec::new()),
            (
                key(2),
                if dead_end {
                    Vec::new()
                } else {
                    vec![vec![rational(0), rational(0)]]
                },
            ),
        ]),
    };
    (graph, reward)
}

fn check_minimum_reward_rows(
    graph: &CheckerGraph,
    reward: &super::super::super::reward::RewardGraph,
    finite_rows: &[ExactProbabilityValue],
    infinity_rows: &[ProbabilityProductKey],
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let cancel = Cancel::new();
    let cx_bounds = ProbabilityBounds::new(&super::super::tests::limits(), &cancel);
    let cx_check = ProbabilityCheck::start(&cx_bounds);
    let mut cx = Context::new(super::super::tests::limits(), &cancel, &cx_check, None);
    check_expected_reward_exact(ExpectedRewardInput {
        graph,
        objective: ProbabilityObjective::Minimum,
        bound: &Bound::AtLeast(rational(1)),
        reward,
        finite_rows,
        infinity_rows,
        ranking_rows: &[(key(0), 2), (key(1), 0), (key(2), 1)],
        bytes: b"minimum-reward-infinity-proof",
        cx: &mut cx,
    })
}

#[trace("FR-201-AC-44", "FR-201-AC-45")]
#[test]
fn minimum_expected_reward_zero_cost_traps_check_infinity_kind_before_progress() {
    for dead_end in [false, true] {
        let (graph, reward) = minimum_reward_trap_graph(dead_end);
        let row = |state, value| ExactProbabilityValue {
            state: key(state),
            value: rational(value),
        };
        let finite = [row(0, 1), row(1, 0)];
        let accepted = check_minimum_reward_rows(&graph, &reward, &finite, &[key(2)]);
        let Ok(ExactProbabilityCertificateCheck::Accepted(accepted)) = accepted else {
            panic!("the genuine trap marker must certify minimum one: {accepted:?}");
        };
        assert_eq!(accepted.value(), &rational(1));
        let forged = [row(0, 1), row(1, 0), row(2, 0)];
        assert!(matches!(
            check_minimum_reward_rows(&graph, &reward, &forged, &[]),
            Ok(ExactProbabilityCertificateCheck::Rejected(rejection))
                if rejection.rule == ProbabilityCertificateRule::InequalityFails
                    && rejection.at == ProbabilityCertificateLocus::ProductState(key(2))
        ));
        assert!(matches!(
            check_minimum_reward_rows(&graph, &reward, &finite, &[]),
            Err(ProbabilityDocumentError::MalformedMember("values"))
        ));
        // Moving the marker retains complete, disjoint coverage.
        assert!(matches!(
            check_minimum_reward_rows(&graph, &reward, &forged[1..], &[key(0)]),
            Ok(ExactProbabilityCertificateCheck::Rejected(rejection))
                if rejection.rule == ProbabilityCertificateRule::InequalityFails
                    && rejection.at == ProbabilityCertificateLocus::ProductState(key(0))
        ));
    }
}

/// FSpec-FR-412-AC-45: a zero-cost non-target closed component cannot
/// support a finite maximum expected-reward proof, even with a positive rank.
#[trace("FR-203-AC-24", "FSpec-FR-412-AC-45")]
#[test]
fn maximum_expected_reward_zero_reward_self_loop_breaks_progress_rank() {
    let key = key(0);
    let graph = CheckerGraph {
        initial: key.clone(),
        initial_states: vec![key.clone()],
        states: BTreeMap::from([(
            key.clone(),
            CheckerState {
                terminal: None,
                choices: vec![vec![ProbabilityEdge {
                    target: key.clone(),
                    probability: rational(1),
                }]],
            },
        )]),
        scheduler_actions: BTreeMap::new(),
        actions_by_state: None,
    };
    let reward = super::super::super::reward::RewardGraph {
        objective: ProbabilityRewardObjective {
            model: crate::fixture_node(1),
            name: fsl_replay_base::test_support::fixture_identifier("cost"),
            unit: None,
        },
        costs: BTreeMap::from([(key.clone(), vec![vec![rational(0)]])]),
    };
    let finite_rows = [ExactProbabilityValue {
        state: key.clone(),
        value: rational(0),
    }];
    let cancel = Cancel::new();
    let cx_bounds = ProbabilityBounds::new(&super::super::tests::limits(), &cancel);
    let cx_check = ProbabilityCheck::start(&cx_bounds);
    let mut cx = Context::new(super::super::tests::limits(), &cancel, &cx_check, None);
    assert!(matches!(
        check_expected_reward_exact(
            ExpectedRewardInput {
                graph: &graph,
                objective: ProbabilityObjective::Maximum,
                bound: &Bound::AtMost(rational(0)),
                reward: &reward,
                finite_rows: &finite_rows,
                infinity_rows: &[],
                ranking_rows: &[(key.clone(), 1)],
                bytes: b"finite-zero-reward-proof",
                cx: &mut cx,
            },
        ),
        Ok(ExactProbabilityCertificateCheck::Rejected(rejection))
            if rejection.rule == ProbabilityCertificateRule::RankBroken
                && rejection.at == ProbabilityCertificateLocus::ProductState(key)
    ));
}

/// Rank completion accounts for the unnamed frontier independently of
/// admission of the named rows, and stops before retaining another key.
#[trace("TC-3151", "FR-1042-AC-8", "FSpec-FR-412-AC-5")]
#[test]
fn partial_boundary_rank_completion_obeys_work_storage_and_cancellation() {
    use filament_exact::CancelCause;

    let named = CheckerGraph {
        initial_states: vec![key(0)],
        initial: key(0),
        states: BTreeMap::from([
            (
                key(0),
                CheckerState {
                    terminal: None,
                    choices: vec![vec![ProbabilityEdge {
                        target: key(1),
                        probability: rational(1),
                    }]],
                },
            ),
            (
                key(1),
                CheckerState {
                    terminal: Some(true),
                    choices: Vec::new(),
                },
            ),
        ]),
        scheduler_actions: Default::default(),
        actions_by_state: None,
    };
    let ranking = vec![(key(0), 1), (key(1), 0)];
    let expanded = BTreeSet::from([key(0), key(1)]);
    let limits = super::super::tests::limits();
    let cancel = Cancel::new();
    let prefix_bounds = ProbabilityBounds::new(&limits, &cancel);
    let prefix_check = ProbabilityCheck::start(&prefix_bounds);
    let mut prefix = Context::new(limits, &cancel, &prefix_check, None);
    prefix.expanded = Some(expanded.clone());
    assert_eq!(
        offered_ranks(&named, ranking.clone(), &mut prefix).unwrap(),
        Some(BTreeMap::from([(key(0), 1), (key(1), 0)]))
    );
    let prefix_storage = prefix.storage;

    let frontier = CheckerGraph {
        initial_states: vec![key(0)],
        initial: key(0),
        states: BTreeMap::from([
            (
                key(0),
                CheckerState {
                    terminal: None,
                    choices: vec![vec![
                        ProbabilityEdge {
                            target: key(1),
                            probability: fraction(1, 2),
                        },
                        ProbabilityEdge {
                            target: key(2),
                            probability: fraction(1, 2),
                        },
                    ]],
                },
            ),
            (
                key(1),
                CheckerState {
                    terminal: Some(true),
                    choices: Vec::new(),
                },
            ),
            (
                key(2),
                CheckerState {
                    terminal: Some(false),
                    choices: Vec::new(),
                },
            ),
        ]),
        scheduler_actions: Default::default(),
        actions_by_state: None,
    };
    let complete_bounds = ProbabilityBounds::new(&limits, &cancel);
    let complete_check = ProbabilityCheck::start(&complete_bounds);
    let mut complete = Context::new(limits, &cancel, &complete_check, None);
    complete.expanded = Some(expanded.clone());
    assert_eq!(
        offered_ranks(&frontier, ranking.clone(), &mut complete).unwrap(),
        Some(BTreeMap::from([(key(0), 1), (key(1), 0), (key(2), 0)]))
    );
    assert!(
        complete.storage > prefix_storage,
        "the boundary rank owns additional storage"
    );

    let mut storage_limits = limits;
    storage_limits.storage_bytes = prefix_storage;
    let bounded_bounds = ProbabilityBounds::new(&storage_limits, &cancel);
    let bounded_check = ProbabilityCheck::start(&bounded_bounds);
    let mut bounded = Context::new(storage_limits, &cancel, &bounded_check, None);
    bounded.expanded = Some(expanded.clone());
    assert!(
        matches!(offered_ranks(&frontier, ranking.clone(), &mut bounded), Err(ProbabilityDocumentError::Limit { limit: ProbabilityDocumentLimit::StorageBytes, bound, .. }) if bound == prefix_storage)
    );
    assert_eq!(
        bounded.storage, prefix_storage,
        "denial precedes cloning the boundary key"
    );

    let cancel = Cancel::new();
    let requested = cancel.clone();
    let mut visits = 0;
    let first_boundary_visit = ranking.len() + named.states.len() + 1;
    let mut observe = |phase| {
        if matches!(phase, CyclicMdpProbabilityPhase::Rows) {
            visits += 1;
            if visits == first_boundary_visit {
                requested.cancel(CancelCause::Requested);
            }
        }
    };
    let interrupted_bounds = ProbabilityBounds::new(&limits, &cancel);
    let interrupted_check = ProbabilityCheck::start(&interrupted_bounds);
    let mut interrupted = Context::new(limits, &cancel, &interrupted_check, Some(&mut observe));
    interrupted.expanded = Some(expanded);
    assert!(matches!(
        offered_ranks(&frontier, ranking, &mut interrupted),
        Err(ProbabilityDocumentError::Cancelled(CancelCause::Requested))
    ));
    assert_eq!(
        visits, first_boundary_visit,
        "cancellation is requested during the boundary visit"
    );
}
fn fraction(n: i64, d: i64) -> Rational {
    fixture_rational(n, d)
}
fn fixture(objective: ProbabilityObjective) -> (CheckerGraph, Values) {
    let edge = |state, n, d| ProbabilityEdge {
        target: key(state),
        probability: fraction(n, d),
    };
    let states = BTreeMap::from([
        (
            key(0),
            CheckerState {
                terminal: None,
                choices: vec![
                    vec![edge(3, 1, 2), edge(1, 1, 2)],
                    vec![edge(3, 1, 4), edge(1, 3, 4)],
                ],
            },
        ),
        (
            key(1),
            CheckerState {
                terminal: None,
                choices: vec![vec![edge(2, 2, 3), edge(0, 1, 3)]],
            },
        ),
        (
            key(2),
            CheckerState {
                terminal: Some(true),
                choices: vec![],
            },
        ),
        (
            key(3),
            CheckerState {
                terminal: Some(false),
                choices: vec![],
            },
        ),
    ]);
    let (s, t) = match objective {
        ProbabilityObjective::Minimum => (fraction(2, 5), fraction(4, 5)),
        ProbabilityObjective::Maximum => (fraction(2, 3), fraction(8, 9)),
        _ => unreachable!(),
    };
    (
        CheckerGraph {
            initial_states: vec![key(0)],
            initial: key(0),
            states,
            scheduler_actions: Default::default(),
            actions_by_state: None,
        },
        BTreeMap::from([
            (key(0), s),
            (key(1), t),
            (key(2), rational(1)),
            (key(3), rational(0)),
        ]),
    )
}
#[trace("TC-1404", "FR-201-AC-40", "FR-201-AC-41")]
#[test]
fn equal_positive_ranks_progress_through_zero_and_attractor_witnesses_hold() {
    for objective in [ProbabilityObjective::Minimum, ProbabilityObjective::Maximum] {
        let (graph, values) = fixture(objective);
        let cancel = Cancel::new();
        let cx_bounds = ProbabilityBounds::new(&super::super::tests::limits(), &cancel);
        let cx_check = ProbabilityCheck::start(&cx_bounds);
        let mut cx = Context::new(super::super::tests::limits(), &cancel, &cx_check, None);
        let sums = sums(&graph, &values, None, &mut cx).unwrap();
        assert_eq!(
            equality_failure(&graph, &values, &sums, objective, &mut cx).unwrap(),
            None
        );
        let offered = BTreeMap::from([(key(0), 1), (key(1), 1), (key(2), 0), (key(3), 0)]);
        assert_eq!(
            progress_failure(&graph, &values, &sums, &offered, objective, &mut cx).unwrap(),
            None
        );
        let derived = derive_ranks(&graph, &values, &sums, objective, &mut cx).unwrap();
        assert_eq!(
            progress_failure(&graph, &values, &sums, &derived, objective, &mut cx).unwrap(),
            None
        );
        let broken = BTreeMap::from([(key(0), 0), (key(1), 1), (key(2), 0), (key(3), 0)]);
        assert!(
            progress_failure(&graph, &values, &sums, &broken, objective, &mut cx)
                .unwrap()
                .is_some()
        );
    }
}
#[trace("TC-1404", "FR-201-AC-40", "FR-201-AC-41")]
#[test]
fn probability_zero_edges_do_not_progress_and_non_target_one_needs_positive_rank() {
    let cancel = Cancel::new();
    let cx_bounds = ProbabilityBounds::new(&super::super::tests::limits(), &cancel);
    let cx_check = ProbabilityCheck::start(&cx_bounds);
    let mut cx = Context::new(super::super::tests::limits(), &cancel, &cx_check, None);
    let graph = CheckerGraph {
        initial_states: vec![key(0)],
        initial: key(0),
        actions_by_state: None,
        states: BTreeMap::from([
            (
                key(0),
                CheckerState {
                    terminal: None,
                    choices: vec![vec![
                        ProbabilityEdge {
                            target: key(0),
                            probability: rational(1),
                        },
                        ProbabilityEdge {
                            target: key(1),
                            probability: rational(0),
                        },
                    ]],
                },
            ),
            (
                key(1),
                CheckerState {
                    terminal: Some(true),
                    choices: vec![],
                },
            ),
        ]),
        scheduler_actions: Default::default(),
    };
    let values = BTreeMap::from([(key(0), rational(1)), (key(1), rational(1))]);
    let action_sums = sums(&graph, &values, None, &mut cx).unwrap();
    for objective in [ProbabilityObjective::Minimum, ProbabilityObjective::Maximum] {
        assert!(progress_failure(
            &graph,
            &values,
            &action_sums,
            &BTreeMap::from([(key(0), 1), (key(1), 0)]),
            objective,
            &mut cx
        )
        .unwrap()
        .is_some());
    }
    let mut graph = graph;
    graph.states.get_mut(&key(0)).unwrap().choices[0] = vec![ProbabilityEdge {
        target: key(1),
        probability: rational(1),
    }];
    let action_sums = sums(&graph, &values, None, &mut cx).unwrap();
    for objective in [ProbabilityObjective::Minimum, ProbabilityObjective::Maximum] {
        assert_eq!(
            progress_failure(
                &graph,
                &values,
                &action_sums,
                &BTreeMap::from([(key(0), 1), (key(1), 0)]),
                objective,
                &mut cx
            )
            .unwrap(),
            None
        );
        assert!(progress_failure(
            &graph,
            &values,
            &action_sums,
            &BTreeMap::from([(key(0), 0), (key(1), 0)]),
            objective,
            &mut cx
        )
        .unwrap()
        .is_some());
    }
}
