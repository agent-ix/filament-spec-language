// SPDX-License-Identifier: AGPL-3.0-or-later
//! Hand-derived scalar pairs against native source transitions.
use crate::long_run_certificate::produce;
use crate::long_run_support::limits;
use crate::prob_world::{Model, Operation, World};
use filament_exact::{Cancel, Integer, Rational, Value};
use fsl_analyze::analyze::{claim_binding, claim_identity};
use fsl_eval::simulation::{model::ModelSystem, TransitionSystem};
use fsl_replay::{
    CertificateRole, ExactProbabilityCertificateCheck, ExactProbabilityValue, LongRunClassPair,
    LongRunOptimization, LongRunPolicyChoice, LongRunPolicyRow, ProbabilityCertificateLocus,
    ProbabilityCertificateRule, ProductAction, Schedule,
};
use ix_trace_rs::trace;
use std::collections::BTreeMap;

fn q(n: i64, d: i64) -> Rational {
    Rational::new(Integer::from(n), Integer::from(d)).unwrap()
}
struct Edge {
    name: &'static str,
    from: usize,
    to: usize,
    other: Option<usize>,
    weight: i64,
}
fn e(name: &'static str, from: usize, to: usize, weight: i64) -> Edge {
    Edge {
        name,
        from,
        to,
        other: None,
        weight,
    }
}
fn world(edges: &[Edge], predicate: &str, lower: &str, upper: &str) -> World {
    let package = "test/scalar-zero-pairs";
    let mut body = String::new();
    for (i, edge) in edges.iter().enumerate() {
        let post = if let Some(other) = edge.other {
            body += &format!(
                "random Node::{}(coin) ~ {{ true: 1, false: 1 }};\n",
                edge.name
            );
            format!(
                "(coin and self.phase = {}) or (not coin and self.phase = {other})",
                edge.to
            )
        } else {
            format!("self.phase = {}", edge.to)
        };
        body += &format!("pre G{i} using v on M::Node::{} {{ self.phase = {} }}\npost P{i} using v on M::Node::{} {{ {post} }}\nreward cost on Node::{} = {};\n", edge.name, edge.from, edge.name, edge.name, edge.weight);
    }
    for (name, pred, bound) in [
        ("Control", "true", ">= rational(3,4)"),
        ("Min", predicate, lower),
        ("Max", predicate, upper),
    ] {
        body += &format!("probabilistic {name} using inf on M over (s: M::Node) under every scheduler on origin {{ long_run_fraction holds({pred}) weighted by cost {bound} }}\n");
    }
    World::new(&Model {
        package,
        object: "Node",
        population: "nodes",
        key: "s",
        integers: vec![("Phase", 0, 2)],
        fields: vec![("phase", format!("ix://{package}/Phase"))],
        operations: edges
            .iter()
            .map(|edge| Operation {
                name: edge.name,
                parameters: if edge.other.is_some() {
                    vec![("coin", crate::prob_world::BOOLEAN.to_owned())]
                } else {
                    vec![]
                },
                modifies: vec!["phase"],
                deletes: false,
            })
            .collect(),
        body,
        initial: serde_json::json!({"phase":{"integer":"0"}}),
    })
}
fn phase(state: &fsl_eval::simulation::model::ModelSimState) -> usize {
    let object = state
        .state()
        .populations
        .values()
        .next()
        .unwrap()
        .values()
        .next()
        .unwrap();
    let Value::Integer(value) = object.fields.values().next().unwrap() else {
        panic!("phase is integer")
    };
    value.to_string().parse().unwrap()
}
struct Golden<'a> {
    positive: (i64, i64),
    bias: &'a [(i64, i64)],
    policy: &'a [&'a str],
    zero: (i64, i64),
    zero_bias: &'a [(usize, i64, i64)],
    witness: &'a [(usize, &'a str)],
    combined: (i64, i64),
    accepts: bool,
}
fn check_pair(world: &World, predicate: &[bool], name: &str, golden: Golden<'_>) {
    let system = ModelSystem::new(world.subject().simulation).unwrap();
    let binding = claim_binding(&system, world.claim(name))
        .unwrap()
        .unwrap()
        .reference;
    let mut pending = vec![system.try_initial().unwrap().remove(0)];
    let mut keys = BTreeMap::new();
    let mut schedules = BTreeMap::new();
    while let Some(state) = pending.pop() {
        let at = phase(&state);
        if keys.contains_key(&at) {
            continue;
        }
        keys.insert(
            at,
            fsl_replay::model_state_product_key(
                Some(&binding),
                &system.state_key(&state, Default::default()).unwrap().0,
            )
            .unwrap(),
        );
        for action in system.actions(&state).unwrap().unwrap() {
            let operation = action.identity.operation.clone();
            schedules.insert(
                (at, operation),
                Schedule::of(&system, &action.identity).unwrap(),
            );
            pending.extend(
                action
                    .draws
                    .into_iter()
                    .flat_map(|draw| draw.successors.into_iter().map(|(_, state)| state)),
            );
        }
    }
    assert_eq!(keys.len(), predicate.len());
    let rows = |values: &[(usize, i64, i64)]| {
        let mut rows = values
            .iter()
            .map(|(at, n, d)| ExactProbabilityValue {
                state: keys[at].clone(),
                value: q(*n, *d),
            })
            .collect::<Vec<_>>();
        rows.sort_by(|a, b| a.state.cmp(&b.state));
        rows
    };
    let policy = |choices: &[(usize, &str)]| {
        let mut rows = choices
            .iter()
            .map(|(at, operation)| {
                let schedule = schedules
                    .iter()
                    .find(|((state, name), _)| state == at && name.ends_with(*operation))
                    .unwrap()
                    .1
                    .clone();
                LongRunPolicyRow {
                    state: keys[at].clone(),
                    choice: LongRunPolicyChoice::Deterministic(ProductAction::Identity(schedule)),
                }
            })
            .collect::<Vec<_>>();
        rows.sort_by(|a, b| a.state.cmp(&b.state));
        rows
    };
    let mut document = fsl_replay::read_weighted_long_run_probability_certificate(
        &produce(world, "Control"),
        limits(),
        &Cancel::new(),
    )
    .unwrap();
    document.certificate.identity = claim_identity(world.claim(name)).unwrap();
    document.certificate.optimization = if name == "Min" {
        LongRunOptimization::Minimum
    } else {
        LongRunOptimization::Maximum
    };
    document.certificate.predicate_states = predicate
        .iter()
        .enumerate()
        .filter(|(_, p)| **p)
        .map(|(at, _)| keys[&at].clone())
        .collect();
    document.certificate.predicate_states.sort();
    document.certificate.values = rows(
        &(0..keys.len())
            .map(|at| (at, golden.combined.0, golden.combined.1))
            .collect::<Vec<_>>(),
    );
    assert_eq!(document.certificate.components.len(), 1);
    let component = &mut document.certificate.components[0];
    component.value = q(golden.positive.0, golden.positive.1);
    component.gain = q(0, 1);
    component.bias = rows(
        &golden
            .bias
            .iter()
            .enumerate()
            .map(|(at, (n, d))| (at, *n, *d))
            .collect::<Vec<_>>(),
    );
    component.policy = Some(policy(
        &golden
            .policy
            .iter()
            .enumerate()
            .map(|(at, op)| (at, *op))
            .collect::<Vec<_>>(),
    ));
    component.zero_weight = Some(LongRunClassPair {
        value: q(golden.zero.0, golden.zero.1),
        gain: q(0, 1),
        bias: rows(golden.zero_bias),
        policy: policy(golden.witness),
    });
    let bytes = fsl_replay::write_weighted_long_run_probability_certificate(
        &document,
        limits(),
        &Cancel::new(),
    )
    .unwrap();
    assert_eq!(
        fsl_replay::read_weighted_long_run_probability_certificate(
            &bytes,
            limits(),
            &Cancel::new()
        )
        .unwrap(),
        document
    );
    let checked = world
        .checker()
        .check_document_as(
            world.package.checked().probabilistic_model().claims(),
            &document.certificate.identity,
            &bytes,
            CertificateRole::Claim,
            limits(),
            &Cancel::new(),
        )
        .unwrap();
    if golden.accepts {
        assert!(
            matches!(checked, ExactProbabilityCertificateCheck::Accepted(_)),
            "{name}: {checked:?}"
        );
    } else {
        assert!(
            matches!(checked, ExactProbabilityCertificateCheck::Rejected(ref r) if r.rule == ProbabilityCertificateRule::ThresholdMissed && r.at == ProbabilityCertificateLocus::ProductState(keys[&0].clone())),
            "{name}: components must reach the threshold check: {checked:?}"
        );
    }
}

#[trace("FR-199-AC-6", "FR-201-AC-92", "FSpec-FR-412-AC-33")]
#[test]
fn scalar_zero_pair_two_loop_golden_bounds_reach_the_actual_initial_threshold() {
    let world = world(
        &[
            e("a0", 0, 0, 0),
            e("a1", 0, 1, 1),
            e("b0", 1, 1, 0),
            e("b1", 1, 0, 1),
        ],
        "s.phase = 1",
        ">= rational(1,4)",
        "<= rational(3,4)",
    );
    for (name, zero, witness) in [("Min", 0, (0, "a0")), ("Max", 1, (1, "b0"))] {
        check_pair(
            &world,
            &[false, true],
            name,
            Golden {
                positive: (1, 2),
                bias: &[(0, 1), (1, 2)],
                policy: &["a1", "b1"],
                zero: (zero, 1),
                zero_bias: &[(0, 0, 1), (1, 0, 1)],
                witness: &[witness],
                combined: (zero, 1),
                accepts: false,
            },
        );
    }
}
#[trace("FR-199-AC-6", "FR-201-AC-92", "FSpec-FR-412-AC-46")]
#[test]
fn scalar_zero_pair_split_zero_checks_local_stationary_fraction() {
    let mut a = e("a", 0, 0, 0);
    a.other = Some(1);
    let world = world(
        &[
            a,
            e("b", 1, 0, 0),
            e("bp", 1, 2, 1),
            e("d", 2, 2, 0),
            e("dp", 2, 0, 1),
        ],
        "s.phase = 1 or s.phase = 2",
        ">= rational(1,4)",
        "<= rational(3,4)",
    );
    for (name, zero, witness, accepts) in [
        ("Min", (1, 3), vec![(0, "a"), (1, "b")], true),
        ("Max", (1, 1), vec![(2, "d")], false),
    ] {
        check_pair(
            &world,
            &[false, true, true],
            name,
            Golden {
                positive: (1, 1),
                bias: &[(0, 1), (0, 1), (0, 1)],
                policy: &["a", "bp", "dp"],
                zero,
                zero_bias: &[(0, 0, 1), (1, 2, 3), (2, 0, 1)],
                witness: &witness,
                combined: zero,
                accepts,
            },
        );
    }
}
#[trace("FR-199-AC-6", "FR-201-AC-92", "FSpec-FR-412-AC-47")]
#[test]
fn scalar_zero_pair_positive_cycle_keeps_the_positive_attaining_class() {
    let world = world(
        &[
            e("u1", 0, 1, 1),
            e("u0", 0, 2, 0),
            e("v", 1, 0, 2),
            e("w", 2, 0, 0),
        ],
        "s.phase = 0",
        ">= rational(1,3)",
        "<= rational(1,2)",
    );
    for (name, combined) in [("Min", (1, 3)), ("Max", (1, 2))] {
        check_pair(
            &world,
            &[true, false, false],
            name,
            Golden {
                positive: (1, 3),
                bias: &[(0, 1), (-2, 3), (0, 1)],
                policy: &["u1", "v", "w"],
                zero: (1, 2),
                zero_bias: &[(0, 0, 1), (2, -1, 2)],
                witness: &[(0, "u0"), (2, "w")],
                combined,
                accepts: true,
            },
        );
    }
}
#[trace("FR-199-AC-6", "FR-201-AC-92", "FSpec-FR-412-AC-47")]
#[test]
fn scalar_zero_pair_via_c_excludes_positive_transient_state_and_allows_signed_offset() {
    let world = world(
        &[
            e("a0", 0, 0, 0),
            e("a1", 0, 2, 1),
            e("b0", 1, 1, 0),
            e("b1", 1, 2, 1),
            e("ca", 2, 0, 1),
            e("cb", 2, 1, 1),
        ],
        "s.phase = 1",
        ">= rational(1,4)",
        "<= rational(3,4)",
    );
    for (name, positive, bias, policy, witness, combined) in [
        (
            "Min",
            (0, 1),
            vec![(0, 1), (1, 1), (0, 1)],
            vec!["a1", "b1", "ca"],
            (0, "a0"),
            0,
        ),
        (
            "Max",
            (1, 2),
            vec![(-1, 2), (1, 2), (0, 1)],
            vec!["a1", "b1", "cb"],
            (1, "b0"),
            1,
        ),
    ] {
        check_pair(
            &world,
            &[false, true, false],
            name,
            Golden {
                positive,
                bias: &bias,
                policy: &policy,
                zero: (combined, 1),
                zero_bias: &[(0, 0, 1), (1, 0, 1)],
                witness: &[witness],
                combined: (combined, 1),
                accepts: false,
            },
        );
    }
}
#[trace("FR-199-AC-6", "FR-201-AC-92", "FSpec-FR-412-AC-47")]
#[test]
fn scalar_zero_pair_zero_exit_has_no_transient_zero_row() {
    let world = world(
        &[
            e("sx", 0, 1, 0),
            e("xy", 1, 2, 1),
            e("ys", 2, 0, 1),
            e("yy", 2, 2, 0),
        ],
        "s.phase = 2",
        ">= rational(1,2)",
        "<= rational(3,4)",
    );
    for (name, combined, accepts) in [("Min", (1, 2), true), ("Max", (1, 1), false)] {
        check_pair(
            &world,
            &[false, false, true],
            name,
            Golden {
                positive: (1, 2),
                bias: &[(0, 1), (0, 1), (1, 2)],
                policy: &["sx", "xy", "ys"],
                zero: (1, 1),
                zero_bias: &[(2, 0, 1)],
                witness: &[(2, "yy")],
                combined,
                accepts,
            },
        );
    }
}
