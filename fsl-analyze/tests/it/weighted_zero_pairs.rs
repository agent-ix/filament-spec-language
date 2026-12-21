// SPDX-License-Identifier: AGPL-3.0-or-later
//! Hand-derived scalar pairs against native source transitions.
use crate::long_run_certificate::produce;
use crate::long_run_support::limits;
use crate::prob_world::{Model, Operation, World};
use filament_exact::{Cancel, Rational, Value};
use fsl_analyze::analyze::{claim_binding, claim_identity};
use fsl_eval::simulation::{model::ModelSystem, TransitionSystem};
use fsl_replay::{
    CertificateRole, ExactProbabilityCertificateCheck, ExactProbabilityValue, LongRunClassPair,
    LongRunOptimization, LongRunPolicyChoice, LongRunPolicyRow, ProbabilityCertificateLocus,
    ProbabilityCertificateRule, ProductAction, Schedule,
};
use fsl_replay_base::test_support::{fixture_rational, FixtureCheckedCopy, FixtureContext};
use ix_trace_rs::trace;
use std::collections::BTreeMap;

fn q(n: i64, d: i64) -> Rational {
    fixture_rational(n, d)
}
struct Edge {
    name: &'static str,
    from: usize,
    to: usize,
    other: Option<usize>,
    weight: i64,
    reference_argument: bool,
}
fn e(name: &'static str, from: usize, to: usize, weight: i64) -> Edge {
    Edge {
        name,
        from,
        to,
        other: None,
        weight,
        reference_argument: false,
    }
}
fn world(edges: &[Edge], predicate: &str, lower: &str, upper: &str) -> World {
    world_at(edges, predicate, lower, upper, 0)
}
fn world_at(edges: &[Edge], predicate: &str, lower: &str, upper: &str, initial: usize) -> World {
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
                parameters: if edge.reference_argument {
                    vec![("peer", format!("ix://{package}/Node"))]
                } else if edge.other.is_some() {
                    vec![("coin", crate::prob_world::BOOLEAN.to_owned())]
                } else {
                    vec![]
                },
                modifies: vec!["phase"],
                deletes: false,
            })
            .collect(),
        body,
        initial: serde_json::json!({"phase":{"integer":initial.to_string()}}),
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
    let Value::Integer(value) = &**object.fields.values().next().unwrap() else {
        panic!("phase is integer")
    };
    usize::try_from(value.to_u64().unwrap()).unwrap()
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
fn check_pair(world: &World, predicate: &[bool], name: &str, golden: Golden<'_>) -> Vec<u8> {
    let root = crate::route::TestRoot::new();
    let exec = fsl_engine_probabilistic::exact_probabilistic::ItemExec::new(
        root.exec(),
        fsl_replay::ExactProbLimits::default().max_state_edge_visits,
    );
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut exec.ctx_mut(),
    )
    .unwrap();
    let binding = claim_binding(&system, world.claim(name), &exec)
        .unwrap_or_else(|_| panic!("the claim binding admits"))
        .unwrap()
        .reference;
    let mut pending = vec![system.try_initial(&mut exec.ctx_mut()).unwrap().remove(0)];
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
                &system.state_key(&state, Default::default(), &exec.ctx()).unwrap().0,
            )
            .unwrap(),
        );
        for action in system.actions(&state, &mut exec.ctx_mut()).unwrap().unwrap() {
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
                    .find(|((state, name), _)| {
                        state == at
                            && name
                                .split(|c: char| !c.is_alphanumeric() && c != '_')
                                .any(|part| part == *operation)
                    })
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
    let reread = fsl_replay::read_weighted_long_run_probability_certificate(
        &bytes,
        limits(),
        &Cancel::new(),
    )
    .unwrap();
    assert_eq!(
        fsl_replay::write_weighted_long_run_probability_certificate(
            &reread,
            limits(),
            &Cancel::new()
        )
        .unwrap(),
        bytes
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
    let encoded: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    let rejected = |value: &serde_json::Value, rule, at| {
        let result = world
            .checker()
            .check_document_as(
                world.package.checked().probabilistic_model().claims(),
                &document.certificate.identity,
                &serde_json::to_vec(value).unwrap(),
                CertificateRole::Claim,
                limits(),
                &Cancel::new(),
            )
            .unwrap();
        assert!(
            matches!(result, ExactProbabilityCertificateCheck::Rejected(ref r) if r.rule == rule && r.at == at),
            "{name}: {result:?}"
        );
    };
    let mut native_body = encoded.clone();
    let LongRunPolicyChoice::Deterministic(action) =
        &document.certificate.components[0].policy.as_ref().unwrap()[0].choice
    else {
        panic!("deterministic golden action");
    };
    assert!(matches!(action, ProductAction::Identity(_)));
    native_body["components"][0]["policy"][0]["choice"] =
        serde_json::from_slice(&action.to_bytes().unwrap()).unwrap();
    rejected(
        &native_body,
        ProbabilityCertificateRule::Malformed,
        ProbabilityCertificateLocus::Member("policy"),
    );
    for alteration in ["missing", "duplicate", "reversed"] {
        let mut changed = encoded.clone();
        let bias = changed["components"][0]["zero_weight"]["bias"]
            .as_array_mut()
            .unwrap();
        match alteration {
            "missing" => {
                bias.pop();
            }
            "duplicate" => bias.push(bias[0].clone()),
            _ if bias.len() > 1 => bias.reverse(),
            _ => continue,
        }
        rejected(
            &changed,
            ProbabilityCertificateRule::Malformed,
            ProbabilityCertificateLocus::Member("components"),
        );
    }
    for alteration in ["missing", "duplicate", "reversed"] {
        let mut changed = encoded.clone();
        let policy = changed["components"][0]["zero_weight"]["policy"]
            .as_array_mut()
            .unwrap();
        match alteration {
            "missing" => {
                policy.pop();
            }
            "duplicate" => policy.push(policy[0].clone()),
            _ if policy.len() > 1 => policy.reverse(),
            _ => continue,
        }
        rejected(
            &changed,
            ProbabilityCertificateRule::Malformed,
            ProbabilityCertificateLocus::Member("policy"),
        );
    }
    if keys.len() > golden.zero_bias.len() {
        let mut changed = encoded.clone();
        let extra = encoded["components"][0]["bias"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| {
                !encoded["components"][0]["zero_weight"]["bias"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|zero| zero["state"] == row["state"])
            })
            .unwrap()
            .clone();
        changed["components"][0]["zero_weight"]["bias"]
            .as_array_mut()
            .unwrap()
            .push(extra);
        rejected(
            &changed,
            ProbabilityCertificateRule::Malformed,
            ProbabilityCertificateLocus::Member("components"),
        );
    }
    if golden.witness.len() < golden.zero_bias.len() {
        let mut changed = encoded.clone();
        changed["components"][0]["zero_weight"]["policy"] =
            encoded["components"][0]["policy"].clone();
        rejected(
            &changed,
            ProbabilityCertificateRule::Malformed,
            ProbabilityCertificateLocus::Member("policy"),
        );
    }
    {
        let mut changed = encoded.clone();
        let primary = encoded["components"][0]["policy"].as_array().unwrap();
        let witness = changed["components"][0]["zero_weight"]["policy"]
            .as_array_mut()
            .unwrap();
        let (row, replacement) = witness
            .iter_mut()
            .find_map(|row| {
                primary
                    .iter()
                    .find(|primary| {
                        primary["state"] == row["state"] && primary["choice"] != row["choice"]
                    })
                    .map(|primary| (row, primary["choice"].clone()))
            })
            .expect("each fixture has a positive primary action at a zero witness state");
        row["choice"] = replacement;
        rejected(
            &changed,
            ProbabilityCertificateRule::Malformed,
            ProbabilityCertificateLocus::Member("policy"),
        );
    }
    if golden.positive == (1, 3) {
        // The true-weight equations can hold for this policy although its
        // sole recurrent class has zero denominator. Positive recurrence is
        // a separate obligation, located at the least parent key.
        let mut changed = fsl_replay::read_weighted_long_run_probability_certificate(
            &bytes, limits(), &Cancel::new(),
        ).unwrap();
        let component = &mut changed.certificate.components[0];
        component.value = q(9, 10);
        component.bias = rows(&[(0, 0, 1), (1, -9, 5), (2, 0, 1)]);
        component.policy = Some(policy(&[(0, "u0"), (1, "v"), (2, "w")]));
        let value = serde_json::from_slice(
            &fsl_replay::write_weighted_long_run_probability_certificate(
                &changed,
                limits(),
                &Cancel::new(),
            )
            .unwrap(),
        )
        .unwrap();
        rejected(
            &value,
            ProbabilityCertificateRule::InequalityFails,
            ProbabilityCertificateLocus::ProductState(keys.values().min().unwrap().clone()),
        );
    }
    if keys.len() == 2 && golden.witness.len() == 1 {
        let mut changed = fsl_replay::read_weighted_long_run_probability_certificate(
            &bytes, limits(), &Cancel::new(),
        ).unwrap();
        let component = &mut changed.certificate.components[0];
        component.value = q(0, 1);
        component.bias = rows(&[(0, 0, 1), (1, 0, 1)]);
        component.policy = Some(policy(&[(0, "a0"), (1, "b0")]));
        let value = serde_json::from_slice(
            &fsl_replay::write_weighted_long_run_probability_certificate(
                &changed,
                limits(),
                &Cancel::new(),
            )
            .unwrap(),
        )
        .unwrap();
        rejected(
            &value,
            ProbabilityCertificateRule::InequalityFails,
            ProbabilityCertificateLocus::ProductState(keys.values().min().unwrap().clone()),
        );
        let mut changed = encoded.clone();
        changed["components"][0]["zero_weight"]["value"] =
            serde_json::json!({"numerator":"1","denominator":"2"});
        rejected(
            &changed,
            ProbabilityCertificateRule::InequalityFails,
            ProbabilityCertificateLocus::ProductState(
                keys[&if name == "Min" { 0 } else { 1 }].clone(),
            ),
        );
        let mut changed = fsl_replay::read_weighted_long_run_probability_certificate(
            &bytes, limits(), &Cancel::new(),
        ).unwrap();
        changed.certificate.components[0]
            .zero_weight
            .as_mut()
            .unwrap()
            .policy = policy(&[if name == "Min" { (1, "b0") } else { (0, "a0") }]);
        let value = serde_json::from_slice(
            &fsl_replay::write_weighted_long_run_probability_certificate(
                &changed,
                limits(),
                &Cancel::new(),
            )
            .unwrap(),
        )
        .unwrap();
        rejected(
            &value,
            ProbabilityCertificateRule::InequalityFails,
            ProbabilityCertificateLocus::ProductState(
                keys[&if name == "Min" { 1 } else { 0 }].clone(),
            ),
        );
    }
    bytes
}

#[trace("FR-201-AC-92", "FSpec-FR-412-AC-33")]
#[test]
fn scalar_zero_pair_native_policy_wire_matches_the_owned_schema() {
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
    let bytes = check_pair(
        &world,
        &[false, true],
        "Min",
        Golden {
            positive: (1, 2),
            bias: &[(0, 1), (1, 2)],
            policy: &["a1", "b1"],
            zero: (0, 1),
            zero_bias: &[(0, 0, 1), (1, 0, 1)],
            witness: &[(0, "a0")],
            combined: (0, 1),
            accepts: false,
        },
    );
    crate::provider_schema_support::assert_valid(
        &crate::provider_schema_support::provider_definition("ProbabilityCertificate"),
        &serde_json::from_slice(&bytes).unwrap(),
        "native scalar weighted certificate",
    );
    let encoded: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    let choice = &encoded["components"][0]["policy"][0]["choice"];
    assert_eq!(choice["type"], "transition");
    assert!(choice["operation"]
        .as_str()
        .unwrap()
        .starts_with("ix://test/scalar-zero-pairs/Node/"));
    assert_eq!(choice["receiver"]["identity"], "73");
    let identity = claim_identity(world.claim("Min")).unwrap();
    for incorrect in ["unknown-operation", "untyped-receiver"] {
        let mut changed = encoded.clone();
        let choice = &mut changed["components"][0]["policy"][0]["choice"];
        match incorrect {
            "unknown-operation" => {
                choice["operation"] = serde_json::json!("ix://unknown/operation")
            }
            _ => choice["receiver"]["identity"] = serde_json::json!("s"),
        }
        let checked = world
            .checker()
            .check_document_as(
                world.package.checked().probabilistic_model().claims(),
                &identity,
                &serde_json::to_vec(&changed).unwrap(),
                CertificateRole::Claim,
                limits(),
                &Cancel::new(),
            )
            .unwrap();
        assert!(
            matches!(checked, ExactProbabilityCertificateCheck::Rejected(ref r)
            if r.rule == ProbabilityCertificateRule::Malformed && r.at == ProbabilityCertificateLocus::Member("policy")),
            "{incorrect}: {checked:?}"
        );
    }
}

#[trace(
    "FR-201-AC-92",
    "FSpec-FR-412-AC-33",
    "FSpec-FR-412-AC-46",
    "FSpec-FR-412-AC-47"
)]
#[test]
fn scalar_zero_pair_pinned_transport_vectors_match_the_owned_schema() {
    let vectors = crate::published_fspec::json(
        "proposals/backend-provider-v1/long-run-component-vectors.json",
    );
    let schema = crate::provider_schema_support::provider_definition("ProbabilityCertificate");
    let cases = vectors["cases"].as_array().unwrap();
    assert!(!cases.is_empty());
    for case in cases {
        let mut value = vectors["base"].clone();
        value["components"] = case["components"].clone();
        assert_eq!(
            schema.is_valid(&value),
            case["valid"].as_bool().unwrap(),
            "{}",
            case["id"]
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
        ">= rational(1,2)",
        "<= rational(1,2)",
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
        assert_actual_refutation(&world, name, zero);
    }
}

fn assert_actual_refutation(world: &World, name: &str, expected: i64) {
    use fsl_analyze::analyze::{
        analyze_items, exact_probabilistic_item, AnalyzeLimits, DeadlineSupply, Engines,
    };
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut admission = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let records = analyze_items(
        &Engines::fsl().unwrap(),
        vec![exact_probabilistic_item(
            fsl_foundation::RequestIndex::new(0),
            world.request(name, fsl_replay::ModelCheckLimits::default()),
        )],
        &Cancel::new(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut admission,
    )
    .unwrap();
    let terminal = records[0].terminal().unwrap();
    assert!(
        matches!(terminal.value(), fsl_replay::TerminalValue::Refuted),
        "{name}: {:?}",
        terminal.value()
    );
    let witness = records[0]
        .probabilistic_counterexample
        .as_ref()
        .unwrap()
        .evidence();
    let bytes = witness.subsystem.as_ref().unwrap().as_bytes();
    let document =
        fsl_replay::read_weighted_long_run_probability_certificate(bytes, limits(), &Cancel::new())
            .unwrap();
    assert_eq!(document.certificate.values[0].value, q(expected, 1));
    assert!(document
        .certificate
        .components
        .iter()
        .all(|component| component.value == q(expected, 1)));
    assert!(matches!(
        world
            .checker()
            .replay_witness(
                &witness.item,
                witness,
                &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
                &Cancel::new()
            )
            .unwrap(),
        fsl_replay::ProbabilityWitnessReplay::Reproduced(_)
    ));
    // FR-412: the scheduled-witness route checks no zero-weight pair, so an
    // extra pair on the honest refutation is malformed at `components`.
    let mut tampered = document;
    let mut copied = fsl_replay::read_weighted_long_run_probability_certificate(
        bytes, limits(), &Cancel::new(),
    ).unwrap();
    let copied = copied.certificate.components.remove(0);
    let component = &mut tampered.certificate.components[0];
    component.zero_weight = Some(LongRunClassPair {
        value: copied.value,
        gain: q(0, 1),
        bias: copied.bias,
        policy: copied.policy.unwrap_or_default(),
    });
    let fixture = FixtureContext::new();
    let copy_reference = |reference: &filament_exact::ObjectReference| {
        reference.checked_copy(fixture.bounds(), fixture.storage()).unwrap()
    };
    use fsl_replay::ProbabilisticSchedulerChoice;
    assert!(witness.paths.is_empty());
    let forged = fsl_replay::ProbabilisticCounterexample {
        item: witness.item.clone(),
        binding: witness.binding.as_ref().map(copy_reference),
        instance: witness.instance.as_ref().map(copy_reference),
        initial: witness.initial.clone(),
        initial_key: witness.initial_key.clone(),
        scheduler: witness.scheduler.iter().map(|(state, choice)| {
            let choice = match choice {
                ProbabilisticSchedulerChoice::Deterministic(action) =>
                    ProbabilisticSchedulerChoice::Deterministic(action.clone()),
                ProbabilisticSchedulerChoice::Randomized(choices) =>
                    ProbabilisticSchedulerChoice::Randomized(choices.iter().map(|(action, weight)|
                        (action.clone(), weight.fixture_copy())).collect()),
            };
            (state.clone(), choice)
        }).collect(),
        paths: Vec::new(),
        subsystem: Some(Box::new(fsl_replay::subsystem_from_weighted_long_run(
            &tampered, limits(), &Cancel::new(),
        ).unwrap())),
    };
    let refused = world.checker().replay_witness(
        &forged.item,
        &forged,
        &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
        &Cancel::new(),
    );
    assert!(
        matches!(
            refused,
            Err(fsl_replay::ProbabilityWitnessError::CertificateRejected(ref r))
                if r.rule == ProbabilityCertificateRule::Malformed
                    && r.at == ProbabilityCertificateLocus::Member("components")
        ),
        "{name}: extra zero_weight on a refutation: {refused:?}"
    );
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

#[trace("FR-120-AC-39", "FR-120-AC-40", "FR-201-AC-92")]
#[test]
fn scalar_zero_pair_transition_arguments_use_the_shared_typed_reference_writer() {
    let mut a1 = e("a1", 0, 1, 1);
    a1.reference_argument = true;
    let world = world(
        &[e("a0", 0, 0, 0), a1, e("b0", 1, 1, 0), e("b1", 1, 0, 1)],
        "s.phase = 1",
        ">= rational(1,4)",
        "<= rational(3,4)",
    );
    let bytes = produce(&world, "Control");
    let encoded: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    crate::provider_schema_support::assert_valid(
        &crate::provider_schema_support::provider_definition("ProbabilityCertificate"),
        &encoded,
        "ordinary weighted policy with a reference argument",
    );
    let index = encoded["components"][0]["policy"]
        .as_array()
        .unwrap()
        .iter()
        .position(|row| {
            row["choice"]["arguments"]
                .as_array()
                .is_some_and(|args| args.len() == 1)
        })
        .unwrap();
    assert_eq!(
        encoded["components"][0]["policy"][index]["choice"]["arguments"][0]["identity"],
        "73"
    );
    let document = fsl_replay::read_weighted_long_run_probability_certificate(
        &bytes,
        limits(),
        &Cancel::new(),
    )
    .unwrap();
    assert_eq!(
        fsl_replay::write_weighted_long_run_probability_certificate(
            &document,
            limits(),
            &Cancel::new()
        )
        .unwrap(),
        bytes
    );
    assert!(matches!(
        world
            .checker()
            .check_document_as(
                world.package.checked().probabilistic_model().claims(),
                &document.certificate.identity,
                &bytes,
                CertificateRole::Claim,
                limits(),
                &Cancel::new()
            )
            .unwrap(),
        ExactProbabilityCertificateCheck::Accepted(_)
    ));
    let mut changed = encoded;
    changed["components"][0]["policy"][index]["choice"]["arguments"][0]["identity"] =
        serde_json::json!("s");
    let checked = world
        .checker()
        .check_document_as(
            world.package.checked().probabilistic_model().claims(),
            &document.certificate.identity,
            &serde_json::to_vec(&changed).unwrap(),
            CertificateRole::Claim,
            limits(),
            &Cancel::new(),
        )
        .unwrap();
    assert!(
        matches!(checked,ExactProbabilityCertificateCheck::Rejected(ref r) if r.rule==ProbabilityCertificateRule::Malformed && r.at==ProbabilityCertificateLocus::Member("policy")),
        "{checked:?}"
    );
}

#[trace("FR-199-AC-6", "FR-201-AC-92")]
#[test]
fn scalar_zero_pair_actual_refutation_routes_to_the_positive_attainer_or_zero_tie() {
    for zero_tie in [false, true] {
        let mut edges = vec![
            e("a0", 0, 0, 1),
            e("a1", 0, 1, 1),
            e("b0", 1, 1, 0),
            e("b1", 1, 0, 2),
            e("b2", 1, 0, 1),
        ];
        if zero_tie {
            edges.push(e("a2", 0, 0, 0));
        }
        let world = world_at(
            &edges,
            "s.phase = 1",
            ">= rational(1,2)",
            "<= rational(1,2)",
            1,
        );
        assert_actual_refutation(&world, "Min", 0);
    }
}
#[trace("FR-199-AC-6", "FR-201-AC-92", "FSpec-FR-412-AC-46")]
#[test]
fn scalar_zero_pair_coverage_of_every_component_is_decided_before_any_equation() {
    let world = world(
        &[
            e("s1", 0, 1, 0),
            e("s2", 0, 2, 0),
            e("p1", 1, 1, 1),
            e("z1", 1, 1, 0),
            e("p2", 2, 2, 1),
            e("z2", 2, 2, 0),
        ],
        "s.phase = 1 or s.phase = 2",
        ">= rational(1,4)",
        "<= rational(99,100)",
    );
    let honest_bytes = produce(&world, "Min");
    let honest = fsl_replay::read_weighted_long_run_probability_certificate(
        &honest_bytes,
        limits(),
        &Cancel::new(),
    )
    .unwrap();
    assert_eq!(honest.certificate.components.len(), 2);
    assert!(honest
        .certificate
        .components
        .iter()
        .all(|component| component.zero_weight.is_some()));
    let check = |document: &fsl_replay::WeightedLongRunProbabilityDocument| {
        let bytes = fsl_replay::write_weighted_long_run_probability_certificate(
            document,
            limits(),
            &Cancel::new(),
        )
        .unwrap();
        world
            .checker()
            .check_document_as(
                world.package.checked().probabilistic_model().claims(),
                &document.certificate.identity,
                &bytes,
                CertificateRole::Claim,
                limits(),
                &Cancel::new(),
            )
            .unwrap()
    };
    let malformed = |checked: &ExactProbabilityCertificateCheck| {
        matches!(checked, ExactProbabilityCertificateCheck::Rejected(r)
            if r.rule == ProbabilityCertificateRule::Malformed
                && r.at == ProbabilityCertificateLocus::Member("components"))
    };
    for (bad_gain, missing) in [(0, 1), (1, 0)] {
        let mut document = fsl_replay::read_weighted_long_run_probability_certificate(
            &honest_bytes, limits(), &Cancel::new(),
        ).unwrap();
        document.certificate.components[bad_gain].gain = q(1, 1);
        document.certificate.components[missing].zero_weight = None;
        let checked = check(&document);
        assert!(
            malformed(&checked),
            "bad gain in {bad_gain}, missing pair in {missing}: {checked:?}"
        );
    }
    let mut document = honest;
    document.certificate.components[0].gain = q(1, 1);
    let checked = check(&document);
    assert!(
        matches!(&checked, ExactProbabilityCertificateCheck::Rejected(r)
            if r.rule == ProbabilityCertificateRule::InequalityFails),
        "complete coverage keeps the numerical rejection: {checked:?}"
    );
}
