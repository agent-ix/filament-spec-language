// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use fsl_replay_base::test_support::prelude::*;

fn limits() -> ProbabilityDocumentLimits {
    ProbabilityDocumentLimits {
        bytes: 1_000_000,
        storage_bytes: 8_000_000,
        states: 100,
        edges: 100,
        scalar_bits: 128,
        state_edge_visits: 10_000_000,
    }
}

#[test]
fn unnamed_shifted_successor_uses_negative_level() {
    let root = ProbabilityProductKey::from_canonical_bytes(vec![1]);
    let retained = ProbabilityProductKey::from_canonical_bytes(vec![2]);
    let omitted = ProbabilityProductKey::from_canonical_bytes(vec![3]);
    let half = crate::exec_fixture::fixture_rational(1, 2);
    let mut states = BTreeMap::new();
    states.insert(
        root.clone(),
        State {
            terminal: None,
            activation_terminal: None,
            rank: 1,
            choices: vec![vec![
                ProbabilityEdge {
                    target: retained.clone(),
                    probability: half.fixture_copy(),
                },
                ProbabilityEdge {
                    target: omitted.clone(),
                    probability: half,
                },
            ]],
            actions: vec![None],
            activated: true,
        },
    );
    states.insert(
        retained.clone(),
        State {
            terminal: Some(super::super::rational(0)),
            activation_terminal: None,
            rank: 0,
            choices: Vec::new(),
            actions: Vec::new(),
            activated: true,
        },
    );
    states.insert(
        omitted,
        State {
            terminal: Some(super::super::rational(0)),
            activation_terminal: None,
            rank: 0,
            choices: Vec::new(),
            actions: Vec::new(),
            activated: true,
        },
    );
    let graph = Graph {
        initial: root.clone(),
        initials: vec![(0, root.clone())],
        states,
    };
    let mut document = MeasureProbabilityDocument {
        identity: ObligationIdentity::new(
            fsl_replay_base::test_support::fixture_key(
                "partial",
                vec![filament_exact::PathSegment::Text("lower".into())],
                0,
            ),
            None,
            0,
        ),
        payoff: MeasurePayoffKind::Shifted,
        // `retained` is named at its decided value 0; `omitted` is not
        // named, so it counts as `-level` (FR-1042 "Document").
        values: vec![
            ExactProbabilityValue {
                state: root.clone(),
                value: crate::exec_fixture::fixture_rational(-1, 5),
            },
            ExactProbabilityValue {
                state: retained.clone(),
                value: crate::exec_fixture::fixture_rational(0, 1),
            },
        ],
        ranking: vec![(root.clone(), 1), (retained.clone(), 0)],
        objective: MeasureObjective {
            kind: "steps",
            window: 1,
            reward: None,
            comparison: Some(MeasureComparison::Lt),
            threshold: None,
            level: Some(crate::exec_fixture::fixture_rational(2, 5)),
            optimization: ProbabilityObjective::Minimum,
            fairness: Vec::new(),
            timed: None,
        },
        conditional: None,
    };
    let floor =
        fsl_replay_base::test_support::fixture_neg(document.objective.level.as_ref().unwrap());
    let own_bounds = ProbabilityBounds::new(&limits(), &Cancel::new());
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let result = checked_values(
        &document,
        &graph,
        limits(),
        &Cancel::new(),
        meter,
        Some(&floor),
    )
    .unwrap();
    assert!(matches!(result, Ok(values) if values.get(&root) == Some(&document.values[0].value)));
    document.values[0].value = crate::exec_fixture::fixture_rational(0, 1);
    let own_bounds = ProbabilityBounds::new(&limits(), &Cancel::new());
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let result = checked_values(
        &document,
        &graph,
        limits(),
        &Cancel::new(),
        meter,
        Some(&floor),
    )
    .unwrap();
    assert!(matches!(
        result,
        Err(ExactProbabilityCertificateCheck::Rejected(_))
    ));
    // With `retained` unnamed too, both successors count as `-level`, so
    // `-1/5` is no longer below the sum.
    document.values.truncate(1);
    document.ranking.truncate(1);
    document.values[0].value = crate::exec_fixture::fixture_rational(-1, 5);
    let own_bounds = ProbabilityBounds::new(&limits(), &Cancel::new());
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let result = checked_values(
        &document,
        &graph,
        limits(),
        &Cancel::new(),
        meter,
        Some(&floor),
    )
    .unwrap();
    assert!(matches!(
        result,
        Err(ExactProbabilityCertificateCheck::Rejected(
            ProbabilityCertificateRejection {
                rule: ProbabilityCertificateRule::InequalityFails,
                ..
            }
        ))
    ));
}
