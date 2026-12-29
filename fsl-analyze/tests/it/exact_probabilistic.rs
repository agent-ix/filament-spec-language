// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-196 (TC-631, TC-641): EN-5's probabilistic product, over ADR-024 §7's
//! and ADR-028 §15's models (see [`crate::prob_world`]).

use crate::route::TestRoot;
use fsl_analyze::analyze::claim_identity;
use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use filament_exact::{Cancel, CancelCause, Rational, StorageBox, Value};
use filament_semantic_value::catalog::UndefinedReason;
use fsl_analyze::exact_probabilistic::{
    backward_induction, build_product, decide_bounded_event, decide_fair_long_run_mdp,
    decide_fair_reachability, decide_fair_reachability_threshold, free_delays_choice,
    maximal_fair_end_components, Accumulator, Amount, ExactProbLimits, ExtRational, FhObjective,
    FhResult, FormulaState, FreeDelay, FreeDelayRow, MeasurePhase, MonitorState, MonitorVerdict,
    PredicateRole, ProbBuild, ProbEdge, ProbKey, ProbProduct, ProbStateId, ProductAction,
    ProductKind, ProductRefusal, ProductRequest, ProductStop, UnboundedObjective, UnboundedOutcome,
    UndefinedRead,
};
use fsl_engine_probabilistic::exact_probabilistic::{ItemExec, Q};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{
    canonical_json, reference_canonical_text, value_json, ModelSystem, ScheduledIdentity,
};
use fsl_eval::simulation::ExplorationLimits;
use fsl_eval::simulation::TransitionSystem;
use fsl_eval::temporal::UndefinedCause;
use fsl_replay::{DigitalProductKeyRead as _, ModelCheckLimit, ModelCheckLimits};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
use ix_trace_rs::trace;

use crate::prob_world::{self, item_exec, World};

fn ratio(numerator: i64, denominator: i64) -> Rational {
    fixture_rational(numerator, denominator)
}

fn boxed<T>(value: T) -> StorageBox<T> {
    StorageBox::admitted(value, fixture_bounds(), fixture_storage())
        .expect("fixture storage admits the value")
}

fn copy_identity(identity: &ScheduledIdentity) -> ScheduledIdentity {
    fsl_replay_base::product_action::copy_identity(identity, fixture_bounds(), fixture_storage())
        .expect("the scheduled identity copies within fixture limits")
}

fn dyadic(value: &fsl_analyze::exact_probabilistic::Dyadic) -> Rational {
    value
        .rational(&item_exec(&ExactProbLimits::default()))
        .expect("the dyadic endpoint fits the fixture bounds")
        .as_ref()
        .fixture_copy()
}

fn integer_of(value: &Value) -> i64 {
    match value {
        Value::Integer(integer) => integer.fixture_to_string().parse().expect("small"),
        other => panic!("not an integer: {other:?}"),
    }
}

fn boolean_of(value: &Value) -> bool {
    match value {
        Value::Boolean(flag) => *flag,
        other => panic!("not a Boolean: {other:?}"),
    }
}

fn built(world: &World, claim: &str) -> ProbProduct {
    match build_product(
        world.request(claim, ModelCheckLimits::default()),
        &item_exec(&ExactProbLimits::default()),
        &Cancel::new(),
        crate::prob_world::native_operations::NativeProbabilityOperations,
    ) {
        Ok(ProbBuild::Built(product)) => product,
        other => panic!("{claim}: expected a product, got {other:?}"),
    }
}

fn fair_free_delays_fixture() -> (
    ProbProduct,
    Vec<bool>,
    ProbStateId,
    ScheduledIdentity,
    ScheduledIdentity,
    ScheduledIdentity,
    ProbStateId,
    ProbStateId,
) {
    const CLAIM: &str = "probabilistic WeakFair using inf on M over (w: M::W) \
         under every scheduler fair weak W::go on origin \
         { probability >= rational(1,2) [ eventually holds(w.g) ] }";
    let world = World::new(&prob_world::fair_free_delays(CLAIM));
    let product = built(&world, "WeakFair");
    let start = start(&product);
    let identity = |operation: &str| {
        copy_identity(
            product
                .outgoing(start)
                .iter()
                .filter_map(|edge| edge.action.as_ref())
                .find(|identity| identity.operation.contains(operation))
                .unwrap_or_else(|| {
                    panic!("the product has {operation}: {:?}", product.outgoing(start))
                }),
        )
    };
    let draw = identity("draw");
    let go = identity("go");
    let wait = identity("wait");
    let target = product
        .labels
        .iter()
        .map(|labels| labels[0])
        .collect::<Vec<_>>();
    let goal = product
        .outgoing(start)
        .iter()
        .find(|edge| edge.action.as_deref() == Some(&go) && target[edge.to.index()])
        .expect("go reaches the target")
        .to;
    let failure = product
        .outgoing(start)
        .iter()
        .find(|edge| edge.action.as_deref() == Some(&go) && !target[edge.to.index()])
        .expect("go also reaches its non-target outcome")
        .to;
    (product, target, start, draw, go, wait, goal, failure)
}

fn free_delay_edge(
    from: ProbStateId,
    to: ProbStateId,
    draw: &ScheduledIdentity,
    draw_delay: u64,
    action: &ScheduledIdentity,
    action_delay: u64,
    probability: Rational,
) -> ProbEdge {
    ProbEdge {
        from,
        choice: ProductAction::FreeDelays(boxed(vec![FreeDelayRow {
            given: vec![(copy_identity(draw), draw_delay)],
            free: vec![(copy_identity(action), FreeDelay::Tick(action_delay))],
        }])),
        action: Some(boxed(copy_identity(action))),
        draw: None,
        to,
        probability: boxed(probability),
        elapsed: boxed(ratio(0, 1)),
        rewards: boxed(Vec::new()),
    }
}

fn replace_outgoing(product: &mut ProbProduct, state: ProbStateId, edges: Vec<ProbEdge>) {
    let first = product
        .edges
        .iter()
        .position(|edge| edge.from == state)
        .expect("the state has outgoing edges");
    let end = product
        .edges
        .iter()
        .rposition(|edge| edge.from == state)
        .map(|index| index + 1)
        .expect("the state has outgoing edges");
    product.edges.splice(first..end, edges);
}

/// FR-254-AC-3 (TC-709): an exact request for the strict-guard timed RPC is
/// decided by the exact timed route over clock regions, never admitted as
/// untimed.
#[trace("TC-709", "FR-254-AC-3")]
#[trace("TC-639", "FR-204-AC-2")]
#[test]
fn exact_request_over_strict_guard_timed_rpc_is_decided_over_regions() {
    let document =
        crate::timed_world::document(&["x"], &[("send", &["phase"]), ("reply", &["phase"])]);
    let body = format!(
        "{}\
         pre Waiting using v on M::Call::send {{ self.phase = 0 }}\n\
         post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
         pre StrictReply using v on M::Call::reply {{ self.phase = 1 and self.x > 3 ms }}\n\
         post Replied using v on M::Call::reply {{ self.phase = 2 }}\n\
         delay M::Call::send ~ discrete {{ 0 ms: 1 }};\n\
         delay M::Call::reply ~ discrete {{ 1 ms: 1 }};\n\
         workload Even on M {{ weight Call::send = 1; weight Call::reply = 1; }}\n\
         probabilistic StrictExact using ev on M over (c: M::Call) under Even on origin\n\
             with alpha 0.4, beta 0.4, indifference 0.005\n\
             {{ probability <= 0.01 [ eventually[0 ms, 4 ms] holds(c.phase = 2) ] }}\n",
        crate::timed_world::DENSE,
    );
    let world = crate::timed_world::world(
        &document,
        "profile ev = \"filament.temporal.timed/v1\";\n",
        &body,
    );
    let claim = crate::claims::claim_ref(world.package.checker_record(), "StrictExact");
    let refusal = build_product(
        ProductRequest {
            subject: ModelSubject {
                simulation: world.request(),
                proof_bounds: Vec::new(),
            },
            claim,
            limits: ExactProbLimits::default(),
        },
        &item_exec(&ExactProbLimits::default()),
        &Cancel::new(),
        crate::prob_world::native_operations::NativeProbabilityOperations,
    );
    // FR-204-AC-2: the strict guard `x > 3 ms` is read through clock regions.
    assert!(
        matches!(refusal, Ok(ProbBuild::Built(_))),
        "the strict-guard request builds a product: {refusal:?}"
    );
}

/// FR-196-AC-13: a timed product's undefined key keeps its pre-read monitor,
/// model state, and digital clock/deadline control after the actual delay.
#[trace("FR-196-AC-13", "TC-641")]
#[test]
fn a_timed_undefined_read_keeps_its_complete_pre_read_product_key() {
    let mut document: serde_json::Value =
        serde_json::from_slice(&crate::timed_world::document(&["x"], &[("drop", &[])]))
            .expect("the timed fixture emits JSON");
    let operation = &mut document["types"][1]["operations"][0];
    operation["params"] = serde_json::json!([{
        "identity": crate::timed_world::ident("Call/drop/b"),
        "name": "b",
        "typeRef": crate::timed_world::ident("Phase"),
        "presence": "required",
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"generated": {
            "generatorIdentity": crate::timed_world::ident("Call/drop/b"),
            "generatorVersion": "1.0.0",
            "inputIdentities": [crate::timed_world::ident("Call/drop/b")]
        }}
    }]);
    operation["frame"]["deletes"] = serde_json::json!([crate::timed_world::ident("Call")]);
    let body = format!(
        "{}\
         post Drop using v on M::Call::drop {{ (b = 0 and count(o in M::calls where true) = 0) or (b = 1 and count(o in M::calls where true) = 1) }}\n\
         random Call::drop(b) ~ {{ 0: 1, 1: 1 }};\n\
         delay M::Call::drop ~ discrete {{ 1 ms: 1 }};\n\
         workload Even on M {{ weight Call::drop = 1; }}\n\
         probabilistic UndefinedTimed using timed on M over (c: M::Call) under Even on origin\n\
             with alpha 0.4, beta 0.4, indifference 0.005\n\
             {{ probability >= 0.5 [ always[0 ms, 3 ms] holds(c.phase = 0) ] }}\n",
        crate::timed_world::DENSE,
    );
    let world = crate::timed_world::world(
        &document.to_string().into_bytes(),
        "profile timed = \"filament.temporal.timed/v1\";\n",
        &body,
    );
    let claim = crate::claims::claim_ref(world.package.checker_record(), "UndefinedTimed");
    let request = ProductRequest {
        subject: ModelSubject {
            simulation: world.request(),
            proof_bounds: Vec::new(),
        },
        claim,
        limits: ExactProbLimits::default(),
    };
    let ProbBuild::Undefined(path) = build_product(
        request,
        &item_exec(&ExactProbLimits::default()),
        &Cancel::new(),
        crate::prob_world::native_operations::NativeProbabilityOperations,
    )
    .expect("the timed product reports its undefined read") else {
        panic!("the timed product returns an undefined path");
    };
    let [step] = path.steps.as_slice() else {
        panic!(
            "one delayed drop reaches the undefined read: {:?}",
            path.steps
        );
    };
    assert_eq!(path.position, 1);
    assert_eq!(path.probability.as_ref(), &ratio(1, 2));
    assert_eq!(step.probability.as_ref(), &ratio(1, 2));
    assert_eq!(step.elapsed.as_ref(), &ratio(1, 1));
    assert_eq!(step.target, path.key);
    assert!(matches!(path.read, UndefinedRead::Atom(_)));
    assert!(
        path.key.monitor.is_some(),
        "the bounded control is retained"
    );
    assert!(path.key.accumulator.is_none());
    assert!(path.key.pending.is_none());
    let timed_key = path
        .key
        .certificate_state
        .as_ref()
        .expect("the product key carries its independently checkable timed state");
    // The key reads through the public typed item and carries one clock for each
    // place of the timed subject (the check `digital_key_clocks` made, which now
    // belongs to the checker; the placement by identity is covered in-crate).
    let input = fsl_replay::DigitalProductKeyInput::read(timed_key)
        .expect("the pre-read key is a digital product key");
    let system = world.system();
    let root = TestRoot::new();
    let exec = root.exec();
    let timed =
        fsl_eval::simulation::model::TimedSystem::new(&system, &claim.subject().alias, &exec)
            .expect("a timed subject");
    assert!(
        !input.clocks.is_empty() && input.clocks.len() == timed.places().len(),
        "the pre-read key carries the delayed clock valuation"
    );
}

fn refused(world: &World, claim: &str) -> ProductRefusal {
    match build_product(
        world.request(claim, ModelCheckLimits::default()),
        &item_exec(&ExactProbLimits::default()),
        &Cancel::new(),
        crate::prob_world::native_operations::NativeProbabilityOperations,
    ) {
        Err(refusal) => refusal,
        other => panic!("{claim}: expected a refusal, got {other:?}"),
    }
}

/// FR-195-AC-4: EN-4 refuses each exact-only class with its first applicable
/// cause, while a confidence-bounded quantile claim passes negotiation.
#[trace("TC-630", "FR-195-AC-4")]
#[test]
fn the_statistical_gate_returns_each_exact_only_cause() {
    use fsl_analyze::statistical::require_statistical;
    use fsl_replay::statistical::StatisticalRefusal;

    let workload = World::new(&prob_world::link(
        "probabilistic Cost using ev on M over (m: M::Msg) under Even on origin { expected accumulate cost until holds(m.delivered) <= rational(6, 5) }\n\
         probabilistic Bounded using ev on M over (m: M::Msg) under Even on origin { probability >= 0.5 [ eventually[0, 2] holds(m.delivered) ] }\n\
         probabilistic P95 using ev on M over (m: M::Msg) under Steady on origin with alpha 0.01, beta 0.01, indifference 0.01 { quantile 0.95 of (accumulate cost from holds(m.attempts = 0) until holds(m.delivered) within 2) <= 3 }\n\
         workload Steady on M { weight Msg::send_a = 1; weight Msg::send_b = 1; }",
    ));
    let every = World::new(&prob_world::process(
        "probabilistic FairTerminates using inf on M over (p: M::Proc) under every scheduler on origin { probability >= 0.99 [ eventually holds(p.done) ] }",
    ));

    assert!(matches!(
        require_statistical(every.claim("FairTerminates")),
        Err(fsl_replay::statistical::StatisticalRefusal::EveryScheduler)
    ));
    assert!(matches!(
        require_statistical(workload.claim("Cost")),
        Err(StatisticalRefusal::ExactOnlyForm)
    ));
    assert!(matches!(
        require_statistical(workload.claim("Bounded")),
        Err(StatisticalRefusal::MissingConfidence)
    ));
    assert!(matches!(require_statistical(workload.claim("P95")), Ok(())));
}

/// FR-195-AC-8: simultaneous EN-4 gates select the specified first refusal,
/// before claim reduction or sampler admission; the confidence-bounded P95
/// passes the gate and proceeds as far as the deliberately invalid sampler.
#[trace("TC-630", "FR-195-AC-8")]
#[test]
fn statistical_gate_precedence_precedes_claim_reduction_and_sampling() {
    use filament_semantic_value::selection::DefinitionRef;
    use fsl_analyze::statistical::{check_statistical, StatisticalRequest};
    use fsl_replay::statistical::{StatisticalLimits, StatisticalMethod, StatisticalRefusal};

    let workload = World::new(&prob_world::link(
        "probabilistic Cost using ev on M over (m: M::Msg) under Even on origin { expected accumulate cost until holds(m.delivered) <= rational(6, 5) }\n\
         probabilistic Bounded using ev on M over (m: M::Msg) under Even on origin { probability >= 0.5 [ eventually[0, 2] holds(m.delivered) ] }\n\
         probabilistic P95 using ev on M over (m: M::Msg) under Steady on origin with alpha 0.01, beta 0.01, indifference 0.01 { quantile 0.95 of (accumulate cost from holds(m.attempts = 0) until holds(m.delivered) within 2) <= 3 }\n\
         workload Steady on M { weight Msg::send_a = 1; weight Msg::send_b = 1; }",
    ));
    let every = World::new(&prob_world::process(
        "probabilistic FairTerminates using inf on M over (p: M::Proc) under every scheduler on origin { probability >= 0.99 [ eventually holds(p.done) ] }",
    ));
    let invalid_sampler = DefinitionRef::new("agent-ix", "not-a-sampler/v1").unwrap();

    for (world, name, expected) in [
        (&every, "FairTerminates", StatisticalRefusal::EveryScheduler),
        (&workload, "Cost", StatisticalRefusal::ExactOnlyForm),
        (&workload, "Bounded", StatisticalRefusal::MissingConfidence),
    ] {
        let refusal = check_statistical(
            StatisticalRequest {
                workers: 1,
                subject: world.subject(),
                claim: world.claim(name),
                method: StatisticalMethod::Okamoto,
                seed: 7,
                sampler: invalid_sampler.clone(),
                limits: StatisticalLimits::default(),
                max_witnesses: 1,
                symmetry: Vec::new(),
                timed_sampling: fsl_replay::statistical::TimedSampling::default(),
            },
            &mut TestRoot::new().exec(),
        );
        assert!(matches!(
            (&refusal, &expected),
            (
                Err(StatisticalRefusal::EveryScheduler),
                StatisticalRefusal::EveryScheduler
            ) | (
                Err(StatisticalRefusal::ExactOnlyForm),
                StatisticalRefusal::ExactOnlyForm
            ) | (
                Err(StatisticalRefusal::MissingConfidence),
                StatisticalRefusal::MissingConfidence
            )
        ));
    }

    let passed_gate = check_statistical(
        StatisticalRequest {
            workers: 1,
            subject: workload.subject(),
            claim: workload.claim("P95"),
            method: StatisticalMethod::Okamoto,
            seed: 7,
            sampler: invalid_sampler.clone(),
            limits: StatisticalLimits::default(),
            max_witnesses: 1,
            symmetry: Vec::new(),
            timed_sampling: fsl_replay::statistical::TimedSampling::default(),
        },
        &mut TestRoot::new().exec(),
    );
    assert!(matches!(
        passed_gate,
        Err(StatisticalRefusal::GeneratorMismatch { supplied }) if supplied == invalid_sampler
    ));
}

/// FR-195-AC-5: EN-5 advertises only exact unbounded probabilistic evidence,
/// and FR-192 maps each EN-4 gate refusal to unsupported with its cause.
#[trace("TC-630", "FR-195-AC-5")]
#[test]
fn exact_probability_manifest_and_statistical_refusal_settlement_are_exact() {
    use fsl_analyze::exact_probabilistic::manifest;
    use fsl_analyze::statistical::manifest as statistical_manifest;
    use fsl_foundation::bound::DomainKind;
    use fsl_replay::settle::settle_statistical_refusal;
    use fsl_replay::statistical::StatisticalRefusal;
    use fsl_replay::{StatisticalRequestRefusal, TerminalValue, UnavailabilityCause};
    use fsl_route::{EvidenceKind, Mode, ProviderOrigin};

    let exact = manifest::descriptor(ProviderOrigin::Linked).unwrap();
    assert_eq!(
        exact.advertises().collect::<Vec<_>>(),
        [(
            filament_checked::model::capability::Capability::ProbabilisticSatisfaction,
            Mode::Unbounded,
        )]
    );
    assert_eq!(
        exact.evidence_kinds(),
        &BTreeSet::from([EvidenceKind::Exact])
    );
    assert_eq!(
        exact.domains(),
        Some(&BTreeSet::from([
            DomainKind::Population,
            DomainKind::Integer
        ]))
    );
    assert_eq!(
        statistical_manifest::descriptor(ProviderOrigin::Linked)
            .unwrap()
            .evidence_kinds(),
        &BTreeSet::from([EvidenceKind::Statistical])
    );

    for (refusal, cause) in [
        (
            StatisticalRefusal::EveryScheduler,
            StatisticalRequestRefusal::EveryScheduler,
        ),
        (
            StatisticalRefusal::ExactOnlyForm,
            StatisticalRequestRefusal::ExactOnlyForm,
        ),
        (
            StatisticalRefusal::MissingConfidence,
            StatisticalRequestRefusal::MissingConfidence,
        ),
    ] {
        let settled = settle_statistical_refusal(refusal, &FixtureContext::new().exec())
            .expect("request refusal settles");
        assert!(matches!(
            settled.value(),
            TerminalValue::Unsupported(UnavailabilityCause::StatisticalRequest(actual))
                if actual == &cause
        ));
        assert_eq!(settled.diagnostic(), None);
    }
}

/// FR-195-AC-6 (TC-1163): exact claims have a claim-occurrence-keyed
/// probabilistic requirement with its exact evidence and full record shape.
#[trace("TC-1163")]
#[test]
fn exact_probabilistic_requirement_records_keep_occurrence_and_evidence() {
    use filament_checked::model::capability::Capability;
    use filament_semantic_value::bound::DomainKey;
    use fsl_foundation::bound::DomainKind;
    use fsl_semantics::check::RequirementRecord;
    use fsl_semantics::family::{ClaimEvidence, ClaimExtent};
    use std::collections::BTreeMap;

    let world = World::new(&prob_world::process(
        "probabilistic FairTerminates using inf on M over (p: M::Proc) under every scheduler on origin { probability >= 0.99 [ eventually holds(p.done) ] }",
    ));
    let claim = world.claim("FairTerminates");
    let occurrence = claim
        .claim()
        .occurrence()
        .expect("the package claim occurrence");
    let boolean = crate::fixture_ids::node_key([99]);
    let record = RequirementRecord::model_claim(
        fsl_semantics::check::probabilistic_claim_requirements(
            claim.claim(),
            occurrence.node().clone(),
        ),
        boolean.clone(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the fixture requirement is admitted");
    let requirements = record.requirements();
    assert_eq!(requirements.kind(), Capability::ProbabilisticSatisfaction);
    assert_eq!(requirements.evidence(), Some(ClaimEvidence::Exact));
    assert_eq!(
        requirements.extent(),
        &ClaimExtent::from_domains(BTreeMap::from([(
            DomainKey::Node {
                node: occurrence.node().clone(),
                path: Vec::new()
            },
            DomainKind::InfiniteTrace,
        )]))
    );
    assert_eq!(record.result_bound().node(), boolean);
    assert!(record.conversion_context().is_none());
    assert!(record.path_condition().is_empty());
}

/// The probabilities of `edges`, summed.
fn total(edges: &[ProbEdge]) -> Rational {
    edges.iter().fold(ratio(0, 1), |sum, edge| {
        fixture_add(&sum, &edge.probability)
    })
}

/// The one state of `product` with no incoming edge and every initial state
/// of the subject: the product has one.
fn start(product: &ProbProduct) -> ProbStateId {
    let [(_, _, state)] = &product.initial[..] else {
        panic!("one initial state: {:?}", product.initial);
    };
    *state
}

/// Each state's breadth-first depth from `from`, by its index.
fn depths(product: &ProbProduct, from: ProbStateId) -> BTreeMap<usize, usize> {
    let mut depth = BTreeMap::from([(from.index(), 0)]);
    let mut queue = VecDeque::from([from]);
    while let Some(at) = queue.pop_front() {
        let here = depth[&at.index()];
        for edge in product.outgoing(at) {
            if let Entry::Vacant(slot) = depth.entry(edge.to.index()) {
                slot.insert(here + 1);
                queue.push_back(edge.to);
            }
        }
    }
    depth
}

/// Each distinct retained value, including values without unbounded ordering.
fn distinct<T: Eq>(items: Vec<T>) -> Vec<T> {
    let mut unique = Vec::new();
    for item in items {
        if !unique.contains(&item) {
            unique.push(item);
        }
    }
    unique
}

fn assert_distinct<T: Eq + std::fmt::Debug>(actual: Vec<T>, expected: Vec<T>) {
    assert_eq!(actual.len(), expected.len());
    assert!(
        expected.iter().all(|value| actual.contains(value)),
        "{actual:?} vs {expected:?}"
    );
}

fn is_decided(product: &ProbProduct, state: ProbStateId) -> bool {
    product.states[state.index()]
        .monitor
        .is_some_and(MonitorState::is_decided)
}

fn measure_event_terminals(product: &ProbProduct, threshold: &Rational) -> Vec<Option<Q>> {
    product
        .states
        .iter()
        .map(|key| match (key.monitor, key.accumulator.as_ref()) {
            (
                Some(MonitorState::Measure {
                    phase:
                        MeasurePhase::Complete | MeasurePhase::Censored | MeasurePhase::Unactivated,
                    ..
                }),
                Some(Accumulator::Reward { activated, amount })
                | Some(Accumulator::Steps { activated, amount }),
            ) => {
                let holds = *activated
                    && matches!(amount, Amount::Exact(value) if !fixture_less(threshold, value));
                Some(boxed(if holds { ratio(1, 1) } else { ratio(0, 1) }))
            }
            _ => None,
        })
        .collect()
}

fn quantile_margin_terminals(
    product: &ProbProduct,
    threshold: &Rational,
    level: &Rational,
) -> Vec<Option<Q>> {
    product
        .states
        .iter()
        .map(|key| match (key.monitor, key.accumulator.as_ref()) {
            (
                Some(MonitorState::Measure {
                    phase:
                        MeasurePhase::Complete | MeasurePhase::Censored | MeasurePhase::Unactivated,
                    ..
                }),
                Some(Accumulator::Reward { activated, amount })
                | Some(Accumulator::Steps { activated, amount }),
            ) => {
                let contribution = if *activated {
                    let event =
                        matches!(amount, Amount::Exact(value) if !fixture_less(threshold, value));
                    fixture_sub(&if event { ratio(1, 1) } else { ratio(0, 1) }, level)
                } else {
                    ratio(0, 1)
                };
                Some(boxed(contribution))
            }
            _ => None,
        })
        .collect()
}

fn selected_operation(product: &ProbProduct, state: ProbStateId, choice: usize) -> String {
    let mut identities = Vec::new();
    for edge in product.outgoing(state) {
        let identity = edge.action.as_ref().expect("a model action");
        if !identities.iter().any(|seen| seen == identity) {
            identities.push(identity.clone());
        }
    }
    identities
        .get(choice)
        .expect("the policy selects an enabled action")
        .operation
        .clone()
}

const NO_FAULT: &str = "probabilistic NoFault using ev on M over (n: M::Node) under Steady \
     on origin { probability >= 0.999 [ always[0,1000] holds(n.healthy) ] }";

/// Checks FR-197-AC-3 (TC-632 step 3): exact backward induction keeps the
/// §15.1 rational while it fits, then outward dyadic rounding encloses it.
#[trace("TC-632", "FR-197-AC-3")]
#[test]
fn no_fault_uses_exact_then_dyadic_backward_induction() {
    let world = World::new(&prob_world::no_fault(NO_FAULT));
    let product = built(&world, "NoFault");
    let start = start(&product);
    let exact = decide_bounded_event(
        &product,
        &filament_checked::model::probabilistic::Bound::AtLeast(ratio(999, 1000)),
        &ExactProbLimits {
            max_rational_bits: 23_254,
            ..ExactProbLimits::default()
        },
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("acyclic bounded product");
    let FhResult::Exact { values, .. } = exact else {
        panic!("the published rational budget keeps NoFault exact");
    };
    let context = FixtureContext::new();
    let expected = ratio(9_999_999, 10_000_000)
        .pow(
            &fixture_integer_value(1000),
            context.bounds(),
            context.storage(),
        )
        .expect("the exact rational fits the fixture bounds");
    assert_eq!(values[start.index()].as_ref(), &expected);

    let bounded = decide_bounded_event(
        &product,
        &filament_checked::model::probabilistic::Bound::AtLeast(ratio(999, 1000)),
        &ExactProbLimits {
            max_rational_bits: 1024,
            ..ExactProbLimits::default()
        },
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("dyadic fallback");
    let FhResult::Bounds {
        lower,
        upper,
        precision_bits,
        ..
    } = bounded
    else {
        panic!("the interval clears the threshold at 64 bits");
    };
    let start_lower = dyadic(&lower[start.index()]);
    let start_upper = dyadic(&upper[start.index()]);
    assert!(!fixture_less(&expected, &start_lower));
    assert!(!fixture_less(&start_upper, &expected));
    assert!(fixture_less(&ratio(999, 1000), &start_lower));
    assert_eq!(precision_bits, 64);
    let maximum_width = fixture_rational(2 * 1001, 1_i128 << 64);
    let width = fixture_sub(&start_upper, &start_lower);
    assert!(!fixture_less(&maximum_width, &width));
}

/// Checks FR-196-AC-1 (TC-631 step 1): §15.1's `NoFault` product is a DTMC whose
/// undecided states hold the healthy model state at one position each, at
/// most 1,001 of them, plus one accepting and one rejecting decided state.
/// Every undecided state's outgoing probabilities sum to 1, and every path
/// reaches a decided state within 1,001 positions.
#[trace("TC-631", "FR-196-AC-1")]
#[test]
fn the_no_fault_product_is_a_layered_dtmc_with_two_decided_states() {
    let world = World::new(&prob_world::no_fault(NO_FAULT));
    let product = built(&world, "NoFault");
    assert_eq!(product.kind, ProductKind::Dtmc);
    let decided: BTreeSet<MonitorVerdict> = product
        .decided
        .iter()
        .map(|(_, verdict)| *verdict)
        .collect();
    assert_eq!(product.decided.len(), 2);
    assert_eq!(
        decided,
        BTreeSet::from([MonitorVerdict::Accept, MonitorVerdict::Reject])
    );
    let undecided: Vec<ProbStateId> = product
        .ids()
        .filter(|state| !product.outgoing(*state).is_empty())
        .collect();
    assert!(
        undecided.len() <= 1001,
        "{} undecided states",
        undecided.len()
    );
    assert_eq!(
        undecided.len() + product.decided.len(),
        product.states.len()
    );
    // One position each: the monitor state differs at every undecided state.
    let monitors: BTreeSet<_> = undecided
        .iter()
        .map(|state| product.states[state.index()].monitor)
        .collect();
    assert_eq!(monitors.len(), undecided.len());
    for state in &undecided {
        let edges = product.outgoing(*state);
        assert_eq!(edges.len(), 2, "tick draws fault or not");
        assert_eq!(total(edges), ratio(1, 1));
        let faulty = edges
            .iter()
            .find(|edge| boolean_of(&edge.draw.as_ref().expect("a draw")[0]));
        assert_eq!(
            faulty.map(|edge| edge.probability.clone()),
            Some(boxed(ratio(1, 10_000_000)))
        );
    }
    for (state, _) in &product.decided {
        assert!(
            product.outgoing(*state).is_empty(),
            "a decided state is absorbing"
        );
    }
    let depth = depths(&product, start(&product));
    assert_eq!(
        depth.len(),
        product.states.len(),
        "every state is reachable"
    );
    let deepest = depth.values().copied().max().expect("states");
    assert!(
        deepest <= 1001,
        "every path is decided within {deepest} positions"
    );
    let accept = product
        .decided
        .iter()
        .find(|(_, verdict)| *verdict == MonitorVerdict::Accept)
        .expect("an accepting state");
    assert_eq!(depth[&accept.0.index()], 1000);
}

const P95: &str = "probabilistic P95 using ev on M over (s: M::Server) under Steady on origin \
     { quantile 0.95 of (accumulate duration from holds(s.phase = 1) until holds(s.phase = 2) \
     within 10) <= 5 }\n\
     probabilistic P95Two using ev on M over (s: M::Server) under Steady on origin \
     { quantile 0.95 of (accumulate duration from holds(s.phase = 1) until holds(s.phase = 2) \
     within 10) <= 2 }\n\
     probabilistic P95Every using ev on M over (s: M::Server) under every scheduler on origin \
     { quantile 0.95 of (accumulate duration from holds(s.phase = 1) until holds(s.phase = 2) \
     within 10) <= 5 }\n\
     probabilistic P95EveryTwo using ev on M over (s: M::Server) under every scheduler on origin \
     { quantile 0.95 of (accumulate duration from holds(s.phase = 1) until holds(s.phase = 2) \
     within 10) <= 2 }";

/// Checks FR-196-AC-2 (TC-631 step 2): §15.2's product for `P95` at 5 carries the
/// `duration` accumulator, which takes the values 0, 1, 2, 3, 4 and the one
/// value above the threshold; the activation flag is set from position 1.
/// The edge for `attempt` with `d = 3`, `outcome = Ok` carries `343/5000`.
#[trace("TC-631", "FR-196-AC-2")]
#[test]
fn the_p95_product_accumulates_duration_and_saturates_above_the_threshold() {
    let world = World::new(&prob_world::service(P95));
    let product = built(&world, "P95");
    assert_eq!(product.kind, ProductKind::Dtmc);
    let held = distinct(
        product
            .states
            .iter()
            .map(|key| match &key.accumulator {
                Some(Accumulator::Reward { activated, amount }) => (*activated, amount.clone()),
                other => panic!("a reward accumulator: {other:?}"),
            })
            .collect(),
    );
    let exact = |value| (true, Amount::Exact(boxed(ratio(value, 1))));
    assert_distinct(
        held,
        distinct(vec![
            (false, Amount::Exact(boxed(ratio(0, 1)))),
            exact(0),
            exact(1),
            exact(2),
            exact(3),
            exact(4),
            (true, Amount::AboveBound),
        ]),
    );
    // Position 0 is not activated; the step into position 1 activates.
    let first = start(&product);
    assert!(matches!(
        product.states[first.index()].accumulator,
        Some(Accumulator::Reward {
            activated: false,
            ..
        })
    ));
    let [request] = product.outgoing(first) else {
        panic!("only `request` is enabled at Idle");
    };
    assert_eq!(request.probability.as_ref(), &ratio(1, 1));
    let busy = request.to;
    assert_eq!(
        product.states[busy.index()].monitor,
        Some(MonitorState::Measure {
            remaining: 9,
            phase: MeasurePhase::Active
        })
    );
    assert_eq!(
        product.states[busy.index()].accumulator,
        Some(Accumulator::Reward {
            activated: true,
            amount: Amount::Exact(boxed(ratio(0, 1)))
        })
    );
    assert_eq!(total(product.outgoing(busy)), ratio(1, 1));
    let three_ok = product
        .outgoing(busy)
        .iter()
        .find(|edge| {
            let draw = edge.draw.as_ref().expect("a draw");
            integer_of(&draw[0]) == 3 && boolean_of(&draw[1])
        })
        .expect("attempt with d = 3 and ok");
    assert_eq!(three_ok.probability.as_ref(), &ratio(343, 5000));
    let (name, reward) = &three_ok.rewards[0];
    assert_eq!((name.as_str(), integer_of(reward)), ("duration", 3));
    let done = &product.states[three_ok.to.index()];
    assert_eq!(
        done.monitor,
        Some(MonitorState::Measure {
            remaining: 8,
            phase: MeasurePhase::Complete
        })
    );
    assert_eq!(
        done.accumulator,
        Some(Accumulator::Reward {
            activated: true,
            amount: Amount::Exact(boxed(ratio(3, 1)))
        })
    );
    assert!(product.outgoing(three_ok.to).is_empty());
    // 12 is above the threshold 5; equal to it would stay exact.
    let twelve_ok = product
        .outgoing(busy)
        .iter()
        .find(|edge| integer_of(&edge.draw.as_ref().expect("a draw")[0]) == 12)
        .expect("attempt with d = 12");
    assert_eq!(
        product.states[twelve_ok.to.index()].accumulator,
        Some(Accumulator::Reward {
            activated: true,
            amount: Amount::AboveBound
        })
    );
}

/// Checks FR-197-AC-2 (TC-632 step 2): exact §15.2 probabilities and the
/// XF-2 transformation agree under `Steady` and every scheduler.
#[trace("TC-632", "FR-197-AC-2")]
#[test]
fn p95_probabilities_match_the_exact_scheduler_transform() {
    let world = World::new(&prob_world::service(P95));
    let limits = ExactProbLimits::default();
    let quantile = ratio(19, 20);
    for (workload_name, every_name, threshold, expected) in [
        ("P95", "P95Every", ratio(5, 1), ratio(24_233, 25_000)),
        ("P95Two", "P95EveryTwo", ratio(2, 1), ratio(4_491, 5_000)),
    ] {
        let workload_product = built(&world, workload_name);
        let every_product = built(&world, every_name);
        assert_eq!(workload_product.kind, ProductKind::Dtmc);
        assert_eq!(every_product.kind, ProductKind::Mdp);

        let workload_result = backward_induction(
            &workload_product,
            &measure_event_terminals(&workload_product, &threshold),
            FhObjective::Min,
            &quantile,
            limits.max_rational_bits,
            limits.precision_bits,
            limits.max_precision_bits,
            &item_exec(&limits),
        )
        .expect("the bounded workload measure is acyclic");
        let FhResult::Exact {
            values: workload_values,
            ..
        } = workload_result
        else {
            panic!("the §15.2 workload probability remains exact");
        };
        let workload_initial = start(&workload_product);
        let probability = &workload_values[workload_initial.index()];
        assert_eq!(probability.as_ref(), &expected, "{workload_name}");

        let every_result = backward_induction(
            &every_product,
            &quantile_margin_terminals(&every_product, &threshold, &quantile),
            FhObjective::Min,
            &ratio(0, 1),
            limits.max_rational_bits,
            limits.precision_bits,
            limits.max_precision_bits,
            &item_exec(&limits),
        )
        .expect("the XF-2 bounded scheduler product is acyclic");
        let FhResult::Exact {
            values: every_values,
            ..
        } = every_result
        else {
            panic!("the §15.2 scheduler transform remains exact");
        };
        let every_initial = start(&every_product);
        let transformed = &every_values[every_initial.index()];
        assert_eq!(
            transformed.as_ref(),
            &fixture_sub(&expected, &quantile),
            "{every_name}"
        );

        let workload_holds = !fixture_less(probability, &quantile);
        let every_holds = !fixture_less(transformed, &ratio(0, 1));
        assert_eq!(every_holds, workload_holds, "{every_name}");
    }
}

const THRESHOLDS: &str = "probabilistic Four using ev on M over (s: M::Server) under Steady \
     on origin { quantile 0.95 of (accumulate duration from holds(s.phase = 1) \
     until holds(s.phase = 2) within 10) <= 4 }\n\
     probabilistic Three using ev on M over (s: M::Server) under Steady \
     on origin { quantile 0.95 of (accumulate duration from holds(s.phase = 1) \
     until holds(s.phase = 2) within 10) >= 3 }";

/// Checks FR-196 "Behavior": an amount equal to the claim's threshold stays exact,
/// and one above it is the one value above it, whichever way the comparison
/// goes.
#[trace("TC-631", "FR-196-AC-2")]
#[test]
fn an_amount_equal_to_the_threshold_stays_exact() {
    let world = World::new(&prob_world::service(THRESHOLDS));
    let amounts = |claim: &str| {
        distinct(
            built(&world, claim)
                .states
                .iter()
                .filter_map(|key| match &key.accumulator {
                    Some(Accumulator::Reward {
                        activated: true,
                        amount,
                    }) => Some(amount.clone()),
                    _ => None,
                })
                .collect(),
        )
    };
    let exact = |value| Amount::Exact(boxed(ratio(value, 1)));
    // 1 + 3 and 3 + 1 reach 4 exactly; 3 + 3 and any 12 are above it.
    assert_distinct(
        amounts("Four"),
        distinct(vec![
            exact(0),
            exact(1),
            exact(2),
            exact(3),
            exact(4),
            Amount::AboveBound,
        ]),
    );
    // At threshold 3, 4 is above and 3 is not.
    assert_distinct(
        amounts("Three"),
        distinct(vec![
            exact(0),
            exact(1),
            exact(2),
            exact(3),
            Amount::AboveBound,
        ]),
    );
}

const DELIVER: &str = "probabilistic Deliver using ev on M over (m: M::Msg) under every scheduler \
     on origin { probability >= 0.97 [ eventually[0,2] holds(m.delivered) ] }\n\
     probabilistic DeliverMax using ev on M over (m: M::Msg) under every scheduler \
     on origin { probability <= 0.97 [ eventually[0,2] holds(m.delivered) ] }\n\
     probabilistic DeliverFair using ev on M over (m: M::Msg) \
     under every scheduler fair weak Msg::send_a \
     on origin { probability >= 0.97 [ eventually[0,2] holds(m.delivered) ] }\n\
     probabilistic DeliverEven using ev on M over (m: M::Msg) under Even \
     on origin { probability >= 0.97 [ eventually[0,2] holds(m.delivered) ] }";

/// The edges of `edges` taking the operation named `operation`, with the
/// probability of each draw by its `lost` value.
fn sends(edges: &[ProbEdge], operation: &str) -> BTreeMap<bool, Rational> {
    edges
        .iter()
        .filter(|edge| {
            edge.action
                .as_ref()
                .is_some_and(|action| action.operation.contains(operation))
        })
        .map(|edge| {
            let draw = edge.draw.as_ref().expect("a draw");
            (
                boolean_of(&draw[0]),
                edge.probability.as_ref().fixture_copy(),
            )
        })
        .collect()
}

/// Checks FR-197-AC-1 (TC-632 step 1): §15.4's `Deliver` scheduler extrema,
/// selected actions and workload values match the published exact vectors.
#[trace("TC-632", "FR-197-AC-1")]
#[test]
fn deliver_backward_induction_matches_the_published_scheduler_vectors() {
    let world = World::new(&prob_world::link(DELIVER));
    let limits = ExactProbLimits::default();
    let minimum_product = built(&world, "Deliver");
    let maximum_product = built(&world, "DeliverMax");
    let workload_product = built(&world, "DeliverEven");
    let initial = start(&minimum_product);
    let lost = minimum_product
        .outgoing(initial)
        .iter()
        .find(|edge| edge.draw.as_ref().is_some_and(|draw| boolean_of(&draw[0])))
        .expect("the first send can be lost")
        .to;

    use fsl_analyze::exact_probabilistic::{
        decide_bounded_event_observing_sparse_work, product_construction_counts,
        reset_product_construction_counts,
    };
    for optimized in [false, true] {
        reset_product_construction_counts();
        let decide = |product: &ProbProduct,
                      bound: &filament_checked::model::probabilistic::Bound| {
            if optimized {
                decide_bounded_event_observing_sparse_work(
                    product,
                    bound,
                    &limits,
                    &item_exec(&limits),
                    None,
                )
            } else {
                decide_bounded_event(product, bound, &limits, &item_exec(&limits))
            }
        };
        let FhResult::Exact {
            values: minimum,
            policy: minimum_policy,
        } = decide(
            &minimum_product,
            &filament_checked::model::probabilistic::Bound::AtLeast(ratio(97, 100)),
        )
        .expect("the bounded scheduler product is acyclic")
        else {
            panic!("the §15.4 minimum remains exact");
        };
        assert_eq!(minimum[initial.index()].as_ref(), &ratio(24, 25));
        assert_eq!(minimum[lost.index()].as_ref(), &ratio(4, 5));
        assert!(selected_operation(
            &minimum_product,
            initial,
            minimum_policy[initial.index()].expect("the initial state has actions"),
        )
        .contains("send_b"));
        assert!(selected_operation(
            &minimum_product,
            lost,
            minimum_policy[lost.index()].expect("the post-loss state has actions"),
        )
        .contains("send_b"));

        let FhResult::Exact {
            values: maximum, ..
        } = decide(
            &maximum_product,
            &filament_checked::model::probabilistic::Bound::AtMost(ratio(97, 100)),
        )
        .expect("the bounded scheduler product is acyclic")
        else {
            panic!("the §15.4 maximum remains exact");
        };
        assert_eq!(maximum[initial.index()].as_ref(), &ratio(99, 100));

        let FhResult::Exact {
            values: workload, ..
        } = decide(
            &workload_product,
            &filament_checked::model::probabilistic::Bound::AtLeast(ratio(97, 100)),
        )
        .expect("the workload product is acyclic")
        else {
            panic!("the §15.4 workload values remain exact");
        };
        let workload_initial = start(&workload_product);
        let workload_lost = workload_product
            .outgoing(workload_initial)
            .iter()
            .find(|edge| edge.draw.as_ref().is_some_and(|draw| boolean_of(&draw[0])))
            .expect("the first workload send can be lost")
            .to;
        assert_eq!(
            workload[workload_initial.index()].as_ref(),
            &ratio(391, 400)
        );
        assert_eq!(workload[workload_lost.index()].as_ref(), &ratio(17, 20));
        let counts = product_construction_counts();
        assert_eq!(counts.prefix_rows > 0, optimized);
        if optimized {
            assert_eq!(counts.bounded_passes, 3);
            assert_eq!(counts.interval_retries, 0);
        }
    }
}

/// FR-200-AC-4 (TC-635): bounded decisions are unchanged by fairness, while
/// the checked fairness set accompanies the output.
#[trace("TC-635", "FR-200-AC-4", "FSpec-FR-411-AC-11")]
#[test]
fn fair_deliver_keeps_the_24_over_25_minimum_and_records_weak_fairness() {
    let world = World::new(&prob_world::link(DELIVER));
    let ordinary = built(&world, "Deliver");
    let fair = built(&world, "DeliverFair");
    let fair_claim = crate::claims::claim_ref(world.package.checker_record(), "DeliverFair");
    let checked_fairness = fair_claim.fairness().clone();
    let result = fsl_analyze::exact_probabilistic::decide_fair_bounded_event(
        &fair,
        &filament_checked::model::probabilistic::Bound::AtLeast(ratio(97, 100)),
        &ExactProbLimits::default(),
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("bounded event is unchanged under fairness");
    let fsl_analyze::exact_probabilistic::FhResult::Exact { values, .. } = result.outcome else {
        panic!("bounded result remains exact");
    };
    assert_eq!(values[start(&ordinary).index()].as_ref(), &ratio(24, 25));
    assert_eq!(values[start(&fair).index()].as_ref(), &ratio(24, 25));
    assert_eq!(fair.fairness, checked_fairness);
    assert_eq!(result.fairness, fair.fairness);
}

/// FR-200-AC-3 (TC-635): the fair infimum is the slow-repair limit, while a
/// k=1 exact randomized witness mixes both repairs equally and refutes .9995.
#[trace("TC-635", "FR-200-AC-3")]
#[test]
fn fair_availability_uses_long_run_limit_and_randomized_refutation() {
    const CLAIM: &str = "probabilistic AvailFair using inf on M over (s: M::Server) \
         under every scheduler fair strong Server::repair_fast on origin \
         { long_run_fraction holds(s.up) >= rational(9995, 10000) }";
    let world = World::new(&prob_world::avail2(CLAIM));
    let product = built(&world, "AvailFair");
    let components = maximal_fair_end_components(
        &product,
        &product.fairness,
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("well-formed checked fairness");
    assert_eq!(components.len(), 1, "{components:?}");
    assert_eq!(components[0].states.len(), 2);
    assert_eq!(components[0].actions.len(), 3);

    let predicate = product
        .labels
        .iter()
        .map(|labels| labels[0])
        .collect::<Vec<_>>();
    let result = decide_fair_long_run_mdp(
        &product,
        &predicate,
        None,
        &filament_checked::model::probabilistic::Bound::AtLeast(ratio(9995, 10000)),
        &ExactProbLimits::default(),
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("exact fair long-run decision");
    assert_eq!(result.components[0].rho.as_ref(), &ratio(1000, 1001));
    assert_eq!(
        result.values[start(&product).index()],
        fsl_analyze::exact_probabilistic::ExtRational::Finite(boxed(ratio(1000, 1001)))
    );
    let witness = result.witness.as_ref().expect("the threshold is refuted");
    assert_eq!(witness.k, 1);
    assert_eq!(
        witness.values[start(&product).index()],
        fsl_analyze::exact_probabilistic::ExtRational::Finite(boxed(ratio(1400, 1401)))
    );
    let down = product
        .ids()
        .find(|state| !predicate[state.index()])
        .expect("down state");
    let randomized = match witness.policy[down.index()]
        .as_ref()
        .expect("down scheduler choice")
    {
        fsl_analyze::exact_probabilistic::SchedulerChoice::Randomized(choices) => choices,
        other => panic!("expected a randomized fair witness, got {other:?}"),
    };
    assert_eq!(randomized.len(), 2);
    assert!(randomized
        .iter()
        .all(|(_, probability)| probability.as_ref() == &ratio(1, 2)));
    let mut names = randomized
        .iter()
        .map(|(choice, _)| {
            product
                .outgoing(down)
                .iter()
                .filter_map(|edge| edge.action.as_ref())
                .fold(Vec::<String>::new(), |mut names, action| {
                    if !names.contains(&action.operation) {
                        names.push(action.operation.clone());
                    }
                    names
                })
                .get(choice.0)
                .expect("selected action index")
                .clone()
        })
        .collect::<Vec<_>>();
    names.sort();
    assert!(names[0].contains("repair_fast"));
    assert!(names[1].contains("repair_slow"));
    assert_eq!(result.fairness, product.fairness);

    let records = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        fsl_analyze::analyze::analyze_items(
            &fsl_analyze::analyze::Engines::fsl().expect("FSL engines"),
            vec![fsl_analyze::analyze::exact_probabilistic_item(
                fsl_foundation::RequestIndex::new(0),
                world.request("AvailFair", ModelCheckLimits::default()),
                crate::route::value_limits(),
            )],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    let record = &records[0];
    let terminal = record.terminal().unwrap_or_else(|| {
        panic!(
            "fair long-run result did not settle: {:?}",
            record.settlement
        )
    });
    assert!(
        matches!(terminal.value(), fsl_replay::TerminalValue::Refuted),
        "terminal: {terminal:?}"
    );
    let witness = record
        .probabilistic_counterexample
        .as_ref()
        .expect("fair long-run refutation has randomized witness evidence");
    let randomized = witness
        .evidence()
        .scheduler
        .iter()
        .find_map(|(_, choice)| match choice {
            fsl_replay::ProbabilisticSchedulerChoice::Randomized(distribution)
                if distribution.len() == 2
                    && distribution.iter().all(|(_, p)| p == &ratio(1, 2)) =>
            {
                Some(distribution)
            }
            _ => None,
        })
        .expect("the witness randomizes two alternatives equally");
    let names = randomized
        .iter()
        .map(|(choice, _)| {
            let bytes = choice.to_bytes().expect("scheduled choice encodes");
            String::from_utf8_lossy(&bytes).into_owned()
        })
        .collect::<Vec<_>>();
    assert!(
        names.iter().any(|name| name.contains("repair_fast")),
        "{names:?}"
    );
    assert!(
        names.iter().any(|name| name.contains("repair_slow")),
        "{names:?}"
    );
    let subsystem = witness
        .evidence()
        .subsystem
        .as_ref()
        .expect("the exact induced long-run chain is certified");
    let certificate = fsl_replay::read_long_run_probability_certificate(
        subsystem.as_bytes(),
        crate::long_run_support::limits(),
        &Cancel::new(),
    )
    .expect("the independent checker accepted the induced-chain document");
    assert!(certificate
        .values
        .iter()
        .all(|row| row.value == ratio(1400, 1401)));
}

/// FR-198-AC-2 under FR-200: a zero-reward wait MEC collapses while retaining
/// its positive-reward exit, yielding a finite maximum of five.
#[trace("TC-633", "FR-198-AC-2")]
#[test]
fn fair_max_expected_reward_preserves_zero_reward_mec_exits() {
    const CLAIM: &str = "probabilistic CostFair using inf on M over (p: M::Proc) \
         under every scheduler fair strong Proc::exit on origin \
         { expected accumulate cost until holds(p.done) <= 5 }";
    let world = World::new(&prob_world::zero_reward_exit(CLAIM));
    let product = built(&world, "CostFair");
    let target = product
        .labels
        .iter()
        .map(|labels| labels[0])
        .collect::<Vec<_>>();
    let result = fsl_analyze::exact_probabilistic::decide_fair_expected_reward(
        &product,
        &target,
        "cost",
        UnboundedObjective::Max,
        &ExactProbLimits::default(),
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("the strong-fair expected maximum is finite");
    assert_eq!(
        result.values[start(&product).index()],
        fsl_analyze::exact_probabilistic::ExtRational::Finite(boxed(ratio(5, 1)))
    );
    let action = match result.policy.as_ref().expect("a fair scheduler")[start(&product).index()]
        .as_ref()
        .expect("a live choice")
    {
        fsl_analyze::exact_probabilistic::SchedulerChoice::Deterministic(
            fsl_analyze::exact_probabilistic::ActionChoice(index),
        ) => *index,
        other => panic!("expected the exit action, got {other:?}"),
    };
    let mut operations = Vec::new();
    for edge in product.outgoing(start(&product)) {
        if let Some(identity) = edge.action.as_ref() {
            if !operations.iter().any(|seen| seen == identity) {
                operations.push(identity.clone());
            }
        }
    }
    assert!(operations[action].operation.contains("exit"));
}

/// `zero_reward_exit` with a `back` from `done` to the live state, so the
/// target lies in one end component with the live state's zero-reward `wait`.
/// By hand: reward stops at the first target visit, and strong fairness to
/// `exit` forces that visit, so the fair maximum is the one `exit`, 5, at the
/// live state and 0 at the target.
#[trace("TC-635")]
#[test]
fn fair_max_expected_reward_stops_at_a_target_that_leads_back() {
    const CLAIM: &str = "probabilistic CostBack using inf on M over (p: M::Proc) \
         under every scheduler fair strong Proc::exit on origin \
         { expected accumulate cost until holds(p.done) <= 5 }";
    let mut model = prob_world::zero_reward_exit(CLAIM);
    model.operations.push(prob_world::Operation {
        name: "back",
        parameters: vec![],
        modifies: vec!["done"],
        deletes: false,
    });
    model.body = model.body.replace(
        "terminal Done using v on M when { self.done };\n",
        "pre Done_back using v on M::Proc::back { self.done }\n\
         post Back using v on M::Proc::back { self.done = false }\n",
    );
    let world = World::new(&model);
    let product = built(&world, "CostBack");
    let target = product
        .labels
        .iter()
        .map(|labels| labels[0])
        .collect::<Vec<_>>();
    let result = fsl_analyze::exact_probabilistic::decide_fair_expected_reward(
        &product,
        &target,
        "cost",
        UnboundedObjective::Max,
        &ExactProbLimits::default(),
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("the strong-fair expected maximum is finite");
    let finite =
        |value| fsl_analyze::exact_probabilistic::ExtRational::Finite(boxed(ratio(value, 1)));
    assert!(target.contains(&true));
    assert_eq!(result.values[start(&product).index()], finite(5));
    for (state, is_target) in target.iter().enumerate() {
        if *is_target {
            assert_eq!(result.values[state], finite(0));
        }
    }
}

/// FR-200 FS-8: an unfair wait MEC collapses to a proper route into the fair
/// recurrent component instead of becoming a closed policy class.
#[trace("TC-635")]
#[test]
fn fair_long_run_routes_away_from_a_nonfair_mec() {
    const CLAIM: &str = "probabilistic FairEscape using inf on M over (p: M::Proc) \
         under every scheduler fair strong Proc::go_fair on origin \
         { long_run_fraction holds(p.fair) >= rational(9, 10) }";
    let world = World::new(&prob_world::fair_longrun_escape(CLAIM));
    let product = built(&world, "FairEscape");
    let fair_components = maximal_fair_end_components(
        &product,
        &product.fairness,
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("well-formed checked fairness");
    assert_eq!(fair_components.len(), 1);
    assert_eq!(fair_components[0].states.len(), 1);
    assert!(fair_components[0].actions[0]
        .1
        .operation
        .contains("continue_fair"));
    let predicate = product
        .labels
        .iter()
        .map(|labels| labels[0])
        .collect::<Vec<_>>();
    let result = decide_fair_long_run_mdp(
        &product,
        &predicate,
        None,
        &filament_checked::model::probabilistic::Bound::AtLeast(ratio(9, 10)),
        &ExactProbLimits::default(),
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("fair long-run routes through the non-fair MEC");
    assert_eq!(
        result.values[start(&product).index()],
        fsl_analyze::exact_probabilistic::ExtRational::Finite(boxed(ratio(1, 1)))
    );
    assert_eq!(
        result.gain_bias[0].bias,
        vec![(fair_components[0].states[0], boxed(ratio(0, 1)))]
    );
}

/// Checks FR-196-AC-3 (TC-631 step 3): §15.4's `Deliver` over every scheduler is an
/// MDP with two actions at each live state, whose draws carry 9/10 and 1/10
/// (`send_a`) and 4/5 and 1/5 (`send_b`); under `Even` it is a DTMC with
/// FR-187-AC-2's probabilities.
#[trace("TC-631", "FR-196-AC-3")]
#[test]
fn deliver_is_an_mdp_over_every_scheduler_and_a_dtmc_under_a_workload() {
    let world = World::new(&prob_world::link(DELIVER));
    let mdp = built(&world, "Deliver");
    assert_eq!(mdp.kind, ProductKind::Mdp);
    let first = start(&mdp);
    let edges = mdp.outgoing(first);
    assert_eq!(edges.len(), 4);
    assert_eq!(
        sends(edges, "send_a"),
        BTreeMap::from([(false, ratio(9, 10)), (true, ratio(1, 10))])
    );
    assert_eq!(
        sends(edges, "send_b"),
        BTreeMap::from([(false, ratio(4, 5)), (true, ratio(1, 5))])
    );
    // Each action's draws sum to 1: the scheduler chooses among actions.
    for operation in ["send_a", "send_b"] {
        let draws: Vec<ProbEdge> = edges
            .iter()
            .filter(|edge| {
                edge.action
                    .as_ref()
                    .is_some_and(|action| action.operation.contains(operation))
            })
            .cloned()
            .collect();
        assert_eq!(total(&draws), ratio(1, 1), "{operation}");
    }
    // Delivering decides the event; losing leaves a live state with the same
    // two actions.
    let lost = edges
        .iter()
        .find(|edge| boolean_of(&edge.draw.as_ref().expect("a draw")[0]))
        .expect("a lost draw");
    assert_eq!(mdp.outgoing(lost.to).len(), 4);
    let delivered = edges
        .iter()
        .find(|edge| !boolean_of(&edge.draw.as_ref().expect("a draw")[0]))
        .expect("a delivered draw");
    assert!(is_decided(&mdp, delivered.to));
    assert!(mdp
        .decided
        .contains(&(delivered.to, MonitorVerdict::Accept)));

    let dtmc = built(&world, "DeliverEven");
    assert_eq!(dtmc.kind, ProductKind::Dtmc);
    let edges = dtmc.outgoing(start(&dtmc));
    assert_eq!(edges.len(), 4);
    assert_eq!(total(edges), ratio(1, 1));
    assert_eq!(
        sends(edges, "send_a"),
        BTreeMap::from([(false, ratio(9, 20)), (true, ratio(1, 20))])
    );
    assert_eq!(
        sends(edges, "send_b"),
        BTreeMap::from([(false, ratio(2, 5)), (true, ratio(1, 10))])
    );
}

const CLOSING: &str = "probabilistic Late using ev on M over (m: M::Msg) under every scheduler \
     on origin { probability >= 0.5 [ eventually[0,5] holds(m.delivered) ] }\n\
     probabilistic Safe using ev on M over (m: M::Msg) under every scheduler \
     on origin { probability >= 0.5 \
     [ always[0,5] (holds(m.delivered) implies holds(m.attempts < 3)) ] }";

/// Checks FR-196 "Behavior": a terminal model state closes a bounded event under
/// the profile's false extension (FR-126), into the decided state, with no
/// model step; an event the false extension violates is rejected there and
/// one it keeps is accepted.
#[trace("TC-631")]
#[test]
fn a_terminal_state_closes_a_bounded_event_by_false_extension() {
    let world = World::new(&prob_world::link(CLOSING));
    for (claim, verdict) in [
        ("Late", MonitorVerdict::Reject),
        ("Safe", MonitorVerdict::Accept),
    ] {
        let product = built(&world, claim);
        let closing: Vec<&ProbEdge> = product
            .edges
            .iter()
            .filter(|edge| matches!(edge.choice, ProductAction::TerminalStutter))
            .collect();
        assert!(!closing.is_empty(), "{claim}: a terminal state closes");
        for edge in &closing {
            assert_eq!(edge.probability.as_ref(), &ratio(1, 1), "{claim}");
            assert!(edge.action.is_none() && edge.draw.is_none(), "{claim}");
            let [(name, cost)] = &edge.rewards[..] else {
                panic!("{claim}: the stutter step carries every reward");
            };
            assert_eq!((name.as_str(), integer_of(cost)), ("cost", 0));
            assert_eq!(
                product.states[edge.to.index()].monitor,
                Some(MonitorState::Formula(FormulaState::Decided(verdict))),
                "{claim}"
            );
            assert!(product.outgoing(edge.to).is_empty(), "{claim}");
        }
    }
}

const HEALTH: &str = "probabilistic Steadily using ev on M over (n: M::Node) under Steady \
     on origin { probability >= 0.99 [ always[0,2] holds(n.healthy) ] }\n\
     probabilistic Anyhow using ev on M over (n: M::Node) under every scheduler \
     on origin { probability >= 0.99 [ always[0,2] holds(n.healthy) ] }";

fn loose_health() -> World {
    World::new(&prob_world::health(
        "self.healthy = (pre(self.healthy) and not fault)",
        "true: 1, false: 9999999",
        true,
        HEALTH,
    ))
}

fn blocked_health() -> World {
    World::new(&prob_world::health(
        "not fault and self.healthy = pre(self.healthy) and self.spare = pre(self.spare)",
        "true: 1, false: 1",
        true,
        HEALTH,
    ))
}

/// Checks FR-196-AC-4 (TC-631 step 4): FR-187-AC-3's `Health` variant with two
/// post-states per draw builds, over every scheduler, an intermediate state
/// per draw with two probability-1 actions, and the monitor does not advance
/// on it; under a workload the build stops with `NotMarkov`; the variant with
/// no post-state stops with `NotMarkov` under both. Two builds of one request
/// are equal.
#[trace("TC-631", "FR-196-AC-4")]
#[test]
fn a_draw_with_several_post_states_leads_to_an_intermediate_state() {
    let world = loose_health();
    let product = built(&world, "Anyhow");
    assert_eq!(product.kind, ProductKind::Mdp);
    let first = start(&product);
    let draws = product.outgoing(first);
    let [healthy, faulty] = draws else {
        panic!("two draws of `tick`: {draws:?}");
    };
    assert_eq!(healthy.probability.as_ref(), &ratio(9_999_999, 10_000_000));
    assert_eq!(faulty.probability.as_ref(), &ratio(1, 10_000_000));
    let source = &product.states[first.index()];
    for (draw, post_healthy) in [(healthy, true), (faulty, false)] {
        let intermediate = &product.states[draw.to.index()];
        let pending = intermediate.pending.as_ref().expect("a pending draw");
        assert!(pending.identity.operation.contains("tick"));
        assert_eq!(boolean_of(&pending.random[0]), !post_healthy);
        // The monitor and the accumulator are the source's: nothing advanced.
        assert_eq!(intermediate.monitor, source.monitor);
        assert_eq!(intermediate.accumulator, source.accumulator);
        assert_eq!(intermediate.model, source.model);
        let resolutions = product.outgoing(draw.to);
        assert_eq!(resolutions.len(), 2, "one per `spare`");
        assert_eq!(total(resolutions), ratio(2, 1));
        for edge in resolutions {
            assert_eq!(edge.probability.as_ref(), &ratio(1, 1));
            assert!(edge.action.is_none() && edge.draw.is_none());
            let ProductAction::PostState(target) = &edge.choice else {
                panic!("a resolution names its post-state: {:?}", edge.choice);
            };
            assert_eq!(**target, product.states[edge.to.index()]);
            let reached = &product.states[edge.to.index()];
            assert!(reached.pending.is_none());
            // It advanced once: a fault is a bad prefix, health is position 1.
            let verdict = if post_healthy {
                assert_ne!(reached.monitor, source.monitor);
                None
            } else {
                Some(MonitorVerdict::Reject)
            };
            assert_eq!(
                reached.monitor.is_some_and(MonitorState::is_decided),
                verdict.is_some()
            );
            if let Some(verdict) = verdict {
                assert!(product.decided.contains(&(edge.to, verdict)));
            }
        }
    }
    let again = built(&world, "Anyhow");
    assert_eq!(product.states, again.states);
    assert_eq!(format!("{product:?}"), format!("{again:?}"));

    let ProductRefusal::NotMarkov(loose) = refused(&world, "Steadily") else {
        panic!("a workload needs one post-state");
    };
    assert_eq!(loose.post_states, 2);
    let mut expected_posts = product
        .outgoing(healthy.to)
        .iter()
        .map(|edge| {
            fsl_eval::simulation::StateKey::from_canonical_bytes(
                product.states[edge.to.index()].model.clone(),
            )
        })
        .collect::<Vec<_>>();
    expected_posts.sort();
    assert_eq!(loose.post_state_examples, expected_posts);
    assert_eq!(loose.post_state_examples.len(), 2);
    assert_ne!(loose.post_state_examples[0], loose.post_state_examples[1]);
    assert!(loose.transition.operation.contains("tick"));
    assert_eq!(
        loose.random.iter().map(boolean_of).collect::<Vec<_>>(),
        [false]
    );

    let blocked = blocked_health();
    for claim in ["Steadily", "Anyhow"] {
        let ProductRefusal::NotMarkov(none) = refused(&blocked, claim) else {
            panic!("{claim}: a draw with no post-state is not Markov");
        };
        assert_eq!(none.post_states, 0, "{claim}");
        assert!(none.post_state_examples.is_empty(), "{claim}");
        assert_eq!(
            none.random.iter().map(boolean_of).collect::<Vec<_>>(),
            [true],
            "{claim}"
        );
    }
}

const COIN: &str = "probabilistic Dropped using ev on M over (c: M::Coin) under Even on origin \
     { probability >= 0.5 [ always[0,3] holds(c.v = 0) ] }";

/// Checks FR-196-AC-5 (TC-641 step 1): when the claim reads a value that is
/// undefined at a product state of positive probability, the build stops at
/// the first such state in breadth-first order and returns the path to it.
/// The spec's `Coin` divides by `1 - c.v`; S3 types neither `/` in a model
/// unit nor a population name in a claim's predicate, so this `Coin` is
/// dropped when `b = 0` and the claim's `c.v` then reads `absent-key`
/// undefined. The path is `drop` with `b = 0`, probability 1/2, at
/// position 1.
#[trace("TC-641", "FR-196-AC-5", "FR-196-AC-12")]
#[test]
fn an_undefined_state_stops_the_build_with_its_path() {
    let world = World::new(&prob_world::coin(COIN));
    let ProbBuild::Undefined(path) = build_product(
        world.request("Dropped", ModelCheckLimits::default()),
        &item_exec(&ExactProbLimits::default()),
        &Cancel::new(),
        crate::prob_world::native_operations::NativeProbabilityOperations,
    )
    .expect("the build ends with a refutation") else {
        panic!("an undefined path");
    };
    let [step] = &path.steps[..] else {
        panic!("one step: {:?}", path.steps);
    };
    assert!(step
        .action
        .as_ref()
        .is_some_and(|action| action.operation.contains("drop")));
    assert_eq!(
        step.draw
            .as_ref()
            .map(|draw| draw.iter().map(integer_of).collect::<Vec<_>>()),
        Some(vec![0])
    );
    assert_eq!(step.probability.as_ref(), &ratio(1, 2));
    assert_eq!(path.probability.as_ref(), &ratio(1, 2));
    assert_eq!(path.position, 1);
    assert_eq!(step.target, path.key);
    assert!(step.resolved.is_none());
    assert_eq!(path.binding, path.key.binding);
    assert!(path.key.pending.is_none());
    assert!(matches!(path.read, UndefinedRead::Atom(_)));
    assert!(matches!(
        path.cause,
        UndefinedCause::Family(ref record) if record.reason == UndefinedReason::AbsentKey
    ));
}

const ARMED: &str = "probabilistic Armed using ev on M over (c: M::Coin) under Even on origin \
     { probability >= 0.5 [ always[0,3] holds(c.armed = c.armed) ] }";

/// Checks FR-196-AC-5 (TC-641 step 1): the path to an undefined state lists every
/// model step from the initial state, in order, with the product of their
/// probabilities and the position, the step count.
#[trace("TC-641", "FR-196-AC-5")]
#[test]
fn the_undefined_path_lists_every_step_in_order() {
    let world = World::new(&prob_world::armed_coin(ARMED));
    let ProbBuild::Undefined(path) = build_product(
        world.request("Armed", ModelCheckLimits::default()),
        &item_exec(&ExactProbLimits::default()),
        &Cancel::new(),
        crate::prob_world::native_operations::NativeProbabilityOperations,
    )
    .expect("the build ends with a refutation") else {
        panic!("an undefined path");
    };
    let operations: Vec<bool> = path
        .steps
        .iter()
        .map(|step| {
            step.action
                .as_ref()
                .is_some_and(|action| action.operation.contains("Coin/arm"))
        })
        .collect();
    assert_eq!(
        operations,
        [true, false],
        "`arm`, then `drop`: {:?}",
        path.steps
    );
    assert_eq!(path.steps[0].probability.as_ref(), &ratio(1, 1));
    assert_eq!(path.steps[1].probability.as_ref(), &ratio(1, 2));
    assert_eq!(
        path.steps[1]
            .draw
            .as_ref()
            .map(|draw| draw.iter().map(integer_of).collect::<Vec<_>>()),
        Some(vec![0])
    );
    assert_eq!(path.probability.as_ref(), &ratio(1, 2));
    assert_eq!(path.position, 2);
    assert!(path.steps.iter().all(|step| step.resolved.is_none()));
}

const GHOST: &str = "probabilistic Ghost using ev on M over (c: M::Coin) under Even on origin \
     { probability >= 0.5 [ always[0,3] holds(c.v = 0) ] }\n\
     probabilistic GhostSteps using ev on M over (c: M::Coin) under Even on origin \
     { probability >= 0.5 [ steps from holds(c.v = 0) until holds(c.v = 1) within 3 <= 3 ] }\n\
     probabilistic GhostFrom using inf on M over (c: M::Coin) under Even on origin \
     { probability >= 0.5 [ holds(c.v = 0) until holds(c.v = 1) ] }\n\
     probabilistic GhostTarget using inf on M over (c: M::Coin) under Even on origin \
     { probability >= 0.5 [ eventually holds(c.v = 0) ] }";

/// Checks FR-196 "Behavior": the claim's `over` instances are the keys some
/// initial state holds (FR-125), and a state at which a predicate is undefined
/// for an instance ends the build. The first initial snapshot has no object at
/// the second instance's key, which only the second snapshot holds, so its
/// predicate is undefined at position 0 of the first, with no step to it.
#[trace("TC-641", "FR-196-AC-13")]
#[test]
fn an_instance_undefined_at_an_initial_state_ends_at_position_zero() {
    let model = prob_world::coin(GHOST);
    let world = World::with_object_initials(
        &model,
        &["c", "ghost"],
        &[
            serde_json::json!({"objects": {"c": model.initial, "ghost": null}}),
            model.initial.clone(),
        ],
    );
    let ProbBuild::Undefined(path) = build_product(
        world.request("Ghost", ModelCheckLimits::default()),
        &item_exec(&ExactProbLimits::default()),
        &Cancel::new(),
        crate::prob_world::native_operations::NativeProbabilityOperations,
    )
    .expect("the build ends with a refutation") else {
        panic!("an undefined path");
    };
    assert!(path.steps.is_empty());
    assert_eq!(path.position, 0);
    assert_eq!(path.initial, 0);
    assert_eq!(path.probability.as_ref(), &ratio(1, 1));
    assert_eq!(path.binding, path.key.binding);
    assert!(path
        .key
        .monitor
        .is_some_and(|monitor| matches!(monitor, MonitorState::Formula(FormulaState::Running(_)))));
    assert!(path.key.accumulator.is_none());
    assert!(path.key.pending.is_none());
    assert!(!path.key.model.is_empty());
    assert!(matches!(path.read, UndefinedRead::Atom(_)));
    assert!(matches!(
        &path.binding,
        Some(binding) if binding.key == "ghost"
    ));
    let ProbBuild::Undefined(path) = build_product(
        world.request("GhostSteps", ModelCheckLimits::default()),
        &item_exec(&ExactProbLimits::default()),
        &Cancel::new(),
        crate::prob_world::native_operations::NativeProbabilityOperations,
    )
    .expect("the initial measure read is undefined") else {
        panic!("an undefined measure read");
    };
    assert_eq!(path.position, 0);
    assert_eq!(path.initial, 0);
    assert!(matches!(
        path.key.monitor,
        Some(MonitorState::Measure {
            remaining: 3,
            phase: MeasurePhase::Inactive
        })
    ));
    assert_eq!(
        path.key.accumulator,
        Some(Accumulator::Steps {
            activated: false,
            amount: Amount::Exact(boxed(ratio(0, 1)))
        })
    );
    assert!(path.key.pending.is_none());
    // An unbounded form names the role of the predicate that has no value.
    for (claim, role) in [
        ("GhostFrom", PredicateRole::From),
        ("GhostTarget", PredicateRole::Target),
    ] {
        let ProbBuild::Undefined(path) = build_product(
            world.request(claim, ModelCheckLimits::default()),
            &item_exec(&ExactProbLimits::default()),
            &Cancel::new(),
            crate::prob_world::native_operations::NativeProbabilityOperations,
        )
        .expect("the build ends with a refutation") else {
            panic!("{claim}: an undefined path");
        };
        assert_eq!(path.read, UndefinedRead::Predicate(role), "{claim}");
    }
}

const STUTTER: &str = "probabilistic Steps using ev on M over (m: M::Msg) under Even on origin \
     { probability >= 0.5 [ steps from holds(m.attempts = 0) until holds(m.delivered and m.attempts = 0) \
     within 4 <= 10 ] }\n\
     probabilistic Cost using ev on M over (m: M::Msg) under every scheduler on origin \
     { probability >= 0.5 [ accumulate cost from holds(m.attempts = 0) \
     until holds(m.delivered and m.attempts = 0) within 4 >= 1 ] }";

/// Checks FR-196 "Behavior": a bounded measure continues on the terminal stutter
/// steps through its window, each a step of zero reward, and the window's end
/// decides it: here `B` never holds, so the measure ends censored.
#[trace("TC-631")]
#[test]
fn a_measure_continues_on_the_stutter_steps_to_the_end_of_its_window() {
    let world = World::new(&prob_world::link(STUTTER));
    for (claim, kind) in [("Steps", ProductKind::Dtmc), ("Cost", ProductKind::Mdp)] {
        let product = built(&world, claim);
        assert_eq!(product.kind, kind, "{claim}");
        let stutters: Vec<&ProbEdge> = product
            .edges
            .iter()
            .filter(|edge| matches!(edge.choice, ProductAction::TerminalStutter))
            .collect();
        assert!(!stutters.is_empty(), "{claim}");
        for edge in &stutters {
            let remaining = |state: ProbStateId| match product.states[state.index()].monitor {
                Some(MonitorState::Measure { remaining, .. }) => remaining,
                other => panic!("{claim}: a measure: {other:?}"),
            };
            assert_eq!(remaining(edge.to) + 1, remaining(edge.from), "{claim}");
            assert_eq!(edge.probability.as_ref(), &ratio(1, 1), "{claim}");
            // A stutter step adds a step to `steps` and nothing to `cost`.
            let (before, after) = (
                &product.states[edge.from.index()].accumulator,
                &product.states[edge.to.index()].accumulator,
            );
            match (before, after, claim) {
                (
                    Some(Accumulator::Steps {
                        amount: Amount::Exact(before),
                        ..
                    }),
                    Some(Accumulator::Steps { amount, .. }),
                    "Steps",
                ) => {
                    if remaining(edge.to) == 0 {
                        assert_eq!(*amount, Amount::Censored);
                    } else {
                        assert_eq!(
                            *amount,
                            Amount::Exact(boxed(fixture_add(before, &ratio(1, 1))))
                        );
                    }
                }
                (
                    Some(Accumulator::Reward { amount: before, .. }),
                    Some(Accumulator::Reward { amount, .. }),
                    "Cost",
                ) => {
                    if remaining(edge.to) == 0 {
                        assert_eq!(*amount, Amount::Censored);
                    } else {
                        assert_eq!(amount, before);
                    }
                }
                other => panic!("{claim}: {other:?}"),
            }
        }
        let ended: Vec<_> = product
            .states
            .iter()
            .filter(|key| key.monitor.is_some_and(MonitorState::is_decided))
            .collect();
        assert!(!ended.is_empty(), "{claim}");
        for key in ended {
            assert!(
                matches!(
                    key.monitor,
                    Some(MonitorState::Measure {
                        remaining: 0,
                        phase: MeasurePhase::Censored
                    })
                ),
                "{claim}: {:?}",
                key.monitor
            );
        }
    }
}

const SPREAD: &str = "probabilistic Merge using inf on M over (n: M::Node) under every scheduler \
     on origin { probability >= 0.5 [ eventually holds(n.healthy) ] }\n\
     probabilistic Plain using inf on M over (n: M::Node) under Steady \
     on origin { probability >= 0.5 [ eventually holds(n.healthy) ] }";

const REWARDS: &str = "probabilistic Spread using ev on M over (s: M::Server) \
     under every scheduler on origin { long_run_fraction holds(s.phase = 0) >= 0.5 }";

/// Checks FR-196 "Behavior": over every scheduler, draws of one action that reach
/// the same post-state with the same rewards are one edge with their summed
/// probability and no draw; draws whose rewards differ stay apart, and under
/// a workload every draw is its own edge.
#[trace("TC-631")]
#[test]
fn draws_to_one_post_state_are_one_edge_over_every_scheduler() {
    let model = prob_world::health(
        "self.healthy = pre(self.healthy)",
        "true: 1, false: 3",
        false,
        SPREAD,
    );
    let world = World::new(&model);
    let merged = built(&world, "Merge");
    let first = start(&merged);
    let [edge] = merged.outgoing(first) else {
        panic!("one edge: {:?}", merged.outgoing(first));
    };
    assert_eq!(
        (edge.to, edge.probability.clone(), edge.draw.is_none()),
        (first, boxed(ratio(1, 1)), true)
    );
    assert!(edge.action.is_some());
    let plain = built(&world, "Plain");
    let edges = plain.outgoing(start(&plain));
    assert_eq!(edges.len(), 2);
    assert_distinct(
        distinct(edges.iter().map(|edge| edge.probability.clone()).collect()),
        vec![boxed(ratio(1, 4)), boxed(ratio(3, 4))],
    );
    assert!(edges.iter().all(|edge| edge.draw.is_some()));

    let service = World::new(&prob_world::service(REWARDS));
    let product = built(&service, "Spread");
    let by_edges: Vec<(usize, bool)> = product
        .ids()
        .map(|state| product.outgoing(state))
        .filter(|edges| edges.len() > 1)
        .map(|edges| (edges.len(), edges.iter().all(|edge| edge.draw.is_none())))
        .collect();
    // From attempt 0 the outcome decides the next state: six draws, six
    // edges. From attempt 1 both outcomes reach the same state, so the two
    // draws of one `d` are one edge.
    assert!(by_edges.contains(&(6, false)), "{by_edges:?}");
    assert!(by_edges.contains(&(3, true)), "{by_edges:?}");
    let merged_edge = product
        .edges
        .iter()
        .filter(|edge| edge.draw.is_none())
        .find(|edge| integer_of(&edge.rewards[0].1) == 3)
        .expect("a merged edge for d = 3");
    assert_eq!(merged_edge.probability.as_ref(), &ratio(7, 100));
}

const REACH: &str =
    "probabilistic Terminates using inf on M over (p: M::Proc) under every scheduler \
     on origin { probability >= 0.99 [ eventually holds(p.done) ] }\n\
     probabilistic FairTerminates using inf on M over (p: M::Proc) \
     under every scheduler fair strong Proc::flip \
     on origin { probability >= 0.99 [ eventually holds(p.done) ] }\n\
     probabilistic WeakFairTerminates using inf on M over (p: M::Proc) \
     under every scheduler fair weak Proc::flip \
     on origin { probability >= 0.99 [ eventually holds(p.done) ] }\n\
     probabilistic FairMax using inf on M over (p: M::Proc) \
     under every scheduler fair strong Proc::wait \
     on origin { probability <= 0.99 [ eventually holds(p.done) ] }\n\
     probabilistic Unless using inf on M over (p: M::Proc) under Even on origin \
     { probability >= 0.9 [ holds(not p.done) until holds(p.done) ] }";

/// Checks FR-196 "Behavior", exact-only forms: an unbounded reachability claim uses
/// the MDP or DTMC itself as the product, with the claim's predicates as
/// state labels and no monitor, accumulator or pending draw in any key. The
/// fairness set belongs to the claim, not the product.
#[trace("TC-631")]
#[test]
fn an_unbounded_form_labels_the_model_states() {
    let world = World::new(&prob_world::process(REACH));
    let product = built(&world, "Terminates");
    assert_eq!(product.kind, ProductKind::Mdp);
    for key in &product.states {
        assert!(key.monitor.is_none() && key.accumulator.is_none() && key.pending.is_none());
    }
    assert_eq!(product.states.len(), 2);
    assert!(product.decided.is_empty());
    assert_eq!(product.labels, [[false], [true]]);
    let live = start(&product);
    let edges = product.outgoing(live);
    let flip: Vec<&ProbEdge> = edges
        .iter()
        .filter(|edge| {
            edge.action
                .as_ref()
                .is_some_and(|a| a.operation.contains("flip"))
        })
        .collect();
    let wait: Vec<&ProbEdge> = edges
        .iter()
        .filter(|edge| {
            edge.action
                .as_ref()
                .is_some_and(|a| a.operation.contains("wait"))
        })
        .collect();
    assert_eq!(flip.len(), 2);
    assert_eq!(wait.len(), 1);
    // `wait` repeats the state; `flip` ends it with probability 1/2.
    assert_eq!(
        (wait[0].to, wait[0].probability.clone()),
        (live, boxed(ratio(1, 1)))
    );
    for edge in &flip {
        assert_eq!(edge.probability.as_ref(), &ratio(1, 2));
        let heads = boolean_of(&edge.draw.as_ref().expect("a draw")[0]);
        assert_eq!(edge.to == live, !heads);
    }
    let done = flip.iter().find(|edge| edge.to != live).expect("done").to;
    let [stutter] = product.outgoing(done) else {
        panic!("the terminal state only stutters");
    };
    assert!(matches!(stutter.choice, ProductAction::TerminalStutter));
    assert_eq!(
        (stutter.to, stutter.probability.clone()),
        (done, boxed(ratio(1, 1)))
    );

    let fair = built(&world, "FairTerminates");
    assert_eq!(fair.states, product.states);
    assert_eq!(fair.labels, product.labels);
    assert_eq!(fair.edges.len(), product.edges.len());

    let until = built(&world, "Unless");
    assert_eq!(until.kind, ProductKind::Dtmc);
    // `A` then `B`: not yet done, then done.
    assert_eq!(until.labels, [[true, false], [false, true]]);
}

/// FR-200-AC-1 (TC-635): fairness removes the live wait component for both
/// weak and strong fairness to `flip`, making termination's infimum one.
#[trace("TC-635", "FR-200-AC-1")]
#[test]
fn fair_coin_has_no_nonterminal_fair_end_component() {
    let world = World::new(&prob_world::process(REACH));
    for name in ["FairTerminates", "WeakFairTerminates"] {
        let product = built(&world, name);
        let target = product
            .labels
            .iter()
            .map(|labels| labels[0])
            .collect::<Vec<_>>();
        let components = maximal_fair_end_components(
            &product,
            &product.fairness,
            &item_exec(&ExactProbLimits::default()),
        )
        .expect("well-formed checked fairness");
        assert!(
            components
                .iter()
                .all(|component| component.states.iter().all(|state| target[state.index()])),
            "only target terminal stutter components may remain globally: {name}: {components:?}"
        );
        let result = decide_fair_reachability(
            &product,
            None,
            &target,
            UnboundedObjective::Min,
            &ExactProbLimits::default(),
            &item_exec(&ExactProbLimits::default()),
        )
        .expect("exact fair reachability");
        assert!(
            result.components.is_empty(),
            "the non-target restriction has no fair end component"
        );
        assert_eq!(
            result.values[start(&product).index()],
            fsl_analyze::exact_probabilistic::ExtRational::Finite(boxed(ratio(1, 1))),
            "target={target:?}, product labels={:?}, fair states={:?}",
            product.labels,
            result.components
        );
        assert_eq!(result.fairness, product.fairness);
    }
    let plain = built(&world, "Terminates");
    let target = plain
        .labels
        .iter()
        .map(|labels| labels[0])
        .collect::<Vec<_>>();
    let plain_min = fsl_analyze::exact_probabilistic::decide_reachability(
        &plain,
        &target,
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("exact unrestricted reachability");
    assert_eq!(
        plain_min.values[start(&plain).index()],
        fsl_analyze::exact_probabilistic::ExtRational::Finite(boxed(ratio(0, 1)))
    );

    let maximizing = built(&world, "FairMax");
    let components = maximal_fair_end_components(
        &maximizing,
        &maximizing.fairness,
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("well-formed fairness");
    assert!(components.iter().any(|component| {
        component.states.contains(&start(&maximizing))
            && component
                .actions
                .iter()
                .any(|(_, action)| action.operation.contains("wait"))
    }));
    let target = maximizing
        .labels
        .iter()
        .map(|labels| labels[0])
        .collect::<Vec<_>>();
    let maximum = decide_fair_reachability(
        &maximizing,
        None,
        &target,
        UnboundedObjective::Max,
        &ExactProbLimits::default(),
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("fair maximum reachability");
    assert_eq!(
        maximum.values[start(&maximizing).index()],
        fsl_analyze::exact_probabilistic::ExtRational::Finite(boxed(ratio(1, 1)))
    );
    let flip_index = match maximum.policy[start(&maximizing).index()]
        .as_ref()
        .expect("a maximizing action")
    {
        fsl_analyze::exact_probabilistic::SchedulerChoice::Deterministic(
            fsl_analyze::exact_probabilistic::ActionChoice(index),
        ) => *index,
        other => panic!("the positive-value state takes FR-198's policy: {other:?}"),
    };
    let mut operations = Vec::new();
    for edge in maximizing.outgoing(start(&maximizing)) {
        if let Some(action) = edge.action.as_ref() {
            if !operations.iter().any(|seen| seen == action) {
                operations.push(action.clone());
            }
        }
    }
    assert!(operations[flip_index].operation.contains("flip"));
}

/// FR-200-AC-11 (TC-635): row dispatch is transparent to weak fairness, and
/// exact fair components and policies project onto their parent FreeDelays state.
#[trace("TC-635", "FR-200-AC-11")]
#[test]
fn fair_freedelays_weak_minimum_and_component_projection() {
    let (mut product, target, state, draw, go, wait, goal, _) = fair_free_delays_fixture();
    replace_outgoing(
        &mut product,
        state,
        vec![
            free_delay_edge(state, goal, &draw, 1, &go, 1, ratio(1, 1)),
            free_delay_edge(state, state, &draw, 1, &wait, 1, ratio(1, 1)),
        ],
    );

    let result = decide_fair_reachability(
        &product,
        None,
        &target,
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("one-row weak-fair exact reachability");
    assert_eq!(result.values.len(), product.states.len());
    assert_eq!(
        result.values[state.index()],
        ExtRational::Finite(boxed(ratio(1, 1))),
        "weak fairness to go must not be reset at the evaluator's row dispatch"
    );
    assert!(result.components.iter().all(|component| {
        component
            .states
            .iter()
            .all(|state| state.index() < product.states.len())
            && component
                .actions
                .iter()
                .all(|(state, _)| state.index() < product.states.len())
    }));
    let row_choices = match result.policy[product.states.len()]
        .as_ref()
        .expect("one policy entry for the row")
    {
        fsl_analyze::exact_probabilistic::SchedulerChoice::Deterministic(
            fsl_analyze::exact_probabilistic::ActionChoice(index),
        ) => vec![(*index, boxed(ratio(1, 1)))],
        fsl_analyze::exact_probabilistic::SchedulerChoice::Randomized(choices) => choices
            .iter()
            .map(
                |(fsl_analyze::exact_probabilistic::ActionChoice(index), probability)| {
                    (*index, probability.clone())
                },
            )
            .collect(),
    };
    assert_eq!(
        row_choices
            .iter()
            .fold(ratio(0, 1), |sum, (_, probability)| fixture_add(
                &sum,
                probability
            )),
        ratio(1, 1)
    );
    let mut go_probability = ratio(0, 1);
    let mut wait_probability = ratio(0, 1);
    for (index, probability) in row_choices {
        let mut policy_indices = vec![None; product.states.len() + 1];
        policy_indices[product.states.len()] = Some(index);
        let Some(ProductAction::FreeDelays(rows)) = free_delays_choice(
            &product,
            state,
            &policy_indices,
            &item_exec(&ExactProbLimits::default()),
        )
        .expect("fixture policy reads within bounds") else {
            panic!("the row policy selects a FreeDelays row choice");
        };
        let [row] = rows.as_slice() else {
            panic!("a row choice maps to one FreeDelays row: {rows:?}");
        };
        assert_eq!(row.given, vec![(copy_identity(&draw), 1)]);
        match row.free.as_slice() {
            [(identity, FreeDelay::Tick(1))] if identity == &go => {
                go_probability = fixture_add(&go_probability, &probability)
            }
            [(identity, FreeDelay::Tick(1))] if identity == &wait => {
                wait_probability = fixture_add(&wait_probability, &probability)
            }
            other => panic!("the row policy maps to go or wait: {other:?}"),
        }
    }
    assert!(fixture_less(&ratio(0, 1), &go_probability));
    assert_eq!(fixture_add(&go_probability, &wait_probability), ratio(1, 1));

    let mut without_fairness = product.clone();
    without_fairness.fairness.clear();
    let result = decide_fair_reachability(
        &without_fairness,
        None,
        &target,
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("unrestricted exact reachability");
    assert_eq!(result.values.len(), without_fairness.states.len());
    assert_eq!(
        result.values[state.index()],
        ExtRational::Finite(boxed(ratio(0, 1)))
    );
    let stay_component = result
        .components
        .iter()
        .find(|component| component.states.contains(&state))
        .expect("the stay loop is a fair end component without constraints");
    assert_eq!(stay_component.states, vec![state]);
    let [(action_state, action)] = stay_component.actions.as_slice() else {
        panic!(
            "the stay component has one action: {:?}",
            stay_component.actions
        );
    };
    assert_eq!(*action_state, state);
    assert_eq!(&**action, &wait);
}

/// FR-200-AC-11 (TC-635): two given rows retain their separate probabilities
/// through fair interval solving and the row-indexed policy.
#[trace("TC-635", "FR-200-AC-11")]
#[test]
fn fair_freedelays_multirow_interval_projects_bounds_and_policy() {
    let (mut product, target, state, draw, go, _, goal, failure) = fair_free_delays_fixture();
    replace_outgoing(
        &mut product,
        state,
        vec![
            free_delay_edge(state, goal, &draw, 1, &go, 1, ratio(1, 8)),
            free_delay_edge(state, failure, &draw, 1, &go, 1, ratio(3, 8)),
            free_delay_edge(state, goal, &draw, 3, &go, 1, ratio(1, 8)),
            free_delay_edge(state, failure, &draw, 3, &go, 1, ratio(3, 8)),
        ],
    );

    let UnboundedOutcome::Bounds {
        lower,
        upper,
        policy,
        ..
    } = decide_fair_reachability_threshold(
        &product,
        &target,
        &ratio(1, 5),
        &ExactProbLimits {
            precision_bits: 4,
            max_precision_bits: 16,
            max_rational_bits: 1,
            ..ExactProbLimits::default()
        },
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("valid two-row fair interval product")
    else {
        panic!("the fair interval route returns bounds for the multi-row product");
    };

    assert_eq!(lower.len(), product.states.len());
    assert_eq!(upper.len(), product.states.len());
    for index in 0..product.states.len() {
        let expected = if index == state.index() {
            ratio(1, 4)
        } else if target[index] {
            ratio(1, 1)
        } else {
            ratio(0, 1)
        };
        assert!(
            !fixture_less(&expected, &dyadic(&lower[index])),
            "lower[{index}]={:?}",
            lower[index]
        );
        assert!(
            !fixture_less(&dyadic(&upper[index]), &expected),
            "upper[{index}]={:?}",
            upper[index]
        );
    }
    assert!(!fixture_less(&dyadic(&lower[state.index()]), &ratio(1, 5)));
    assert_eq!(policy.len(), product.states.len() + 2);
    assert!(policy[product.states.len()..].iter().all(Option::is_some));
    assert_eq!(
        free_delays_choice(
            &product,
            state,
            &policy,
            &item_exec(&ExactProbLimits::default())
        )
        .expect("fixture policy reads within bounds"),
        Some(ProductAction::FreeDelays(boxed(vec![
            FreeDelayRow {
                given: vec![(copy_identity(&draw), 1)],
                free: vec![(copy_identity(&go), FreeDelay::Tick(1))],
            },
            FreeDelayRow {
                given: vec![(draw, 3)],
                free: vec![(go, FreeDelay::Tick(1))],
            },
        ])))
    );
}

/// FSpec FR-411-AC-10 and FR-412-AC-7: EN-5 emits a fair-MDP certificate
/// for the fair Coin process and its independent checker accepts value one.
#[trace("FSpec-FR-411-AC-10", "FSpec-FR-412-AC-7")]
#[test]
fn fair_coin_analysis_emits_independently_checked_value_one() {
    use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
    use fsl_foundation::RequestIndex;
    use fsl_replay::TerminalValue;

    let world = World::new(&prob_world::process(REACH));
    let records = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &Engines::fsl().expect("FSL engines"),
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                world.request("FairTerminates", ModelCheckLimits::default()),
                crate::route::value_limits(),
            )],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    let record = records.into_iter().next().expect("one analyzed claim");
    let terminal = record
        .terminal()
        .unwrap_or_else(|| panic!("fair claim did not settle: {:?}", record.settlement));
    assert!(matches!(terminal.value(), TerminalValue::Proved { .. }));
    let bytes = terminal
        .exact_certificate_document()
        .expect("independently checked exact certificate");
    let certificate = fsl_replay::read_probability_proof_document(
        bytes,
        fsl_replay::ProbabilityDocumentLimits::for_exact(&ExactProbLimits::default()),
        &Cancel::new(),
    )
    .expect("strict fair-MDP certificate");
    assert!(certificate.is_fair_mdp());
    assert_eq!(certificate.document().values.len(), 2);
    assert!(certificate
        .document()
        .values
        .iter()
        .all(|entry| entry.value == ratio(1, 1)));
}

/// FR-196-AC-9: malformed product-key octets and shape alternatives are
/// refused by the strict reader before the value rows can reach membership.
#[trace("TC-631", "FR-196-AC-9")]
#[test]
fn malformed_product_key_admission_stops_before_certificate_membership() {
    use base64::Engine as _;
    use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
    use fsl_foundation::RequestIndex;
    use fsl_replay::{ProbabilityDocumentError, ProbabilityDocumentLimits};

    let world = World::new(&prob_world::process(REACH));
    let records = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &Engines::fsl().expect("the exact engines are admitted"),
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                world.request("FairTerminates", ModelCheckLimits::default()),
                crate::route::value_limits(),
            )],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    let bytes = records[0]
        .terminal()
        .expect("the fair exact claim settles")
        .exact_certificate_document()
        .expect("the independent checker accepted the valid document");
    let original: serde_json::Value = serde_json::from_slice(bytes).expect("canonical document");
    let encoded = original["values"][0]["state"]
        .as_str()
        .expect("a product-key member");
    let product_key = base64::engine::general_purpose::URL_SAFE_NO_PAD
        .decode(encoded)
        .expect("canonical base64url");
    let key: serde_json::Value =
        serde_json::from_slice(&product_key).expect("canonical product-key array");
    assert_eq!(key.as_array().expect("eight key members").len(), 8);

    let limits = ProbabilityDocumentLimits::for_exact(&ExactProbLimits::default());
    let reject = |name: &str, offered: Vec<u8>, expected: fn(&ProbabilityDocumentError) -> bool| {
        let mut forged = original.clone();
        forged["values"][0]["state"] =
            serde_json::json!(base64::engine::general_purpose::URL_SAFE_NO_PAD.encode(offered));
        forged["values"]
            .as_array_mut()
            .unwrap()
            .sort_by(|left, right| {
                base64::engine::general_purpose::URL_SAFE_NO_PAD
                    .decode(left["state"].as_str().unwrap())
                    .unwrap()
                    .cmp(
                        &base64::engine::general_purpose::URL_SAFE_NO_PAD
                            .decode(right["state"].as_str().unwrap())
                            .unwrap(),
                    )
            });
        let wire = serde_json::to_vec(&forged).expect("canonical outer document");
        let result = fsl_replay::read_probability_proof_document(&wire, limits, &Cancel::new());
        assert!(
            matches!(&result, Err(actual) if expected(actual)),
            "{name} must be refused by key admission before membership: {result:?}"
        );
    };

    let mut extra = key.clone();
    extra.as_array_mut().unwrap().push(serde_json::json!(0));
    extra
        .as_array_mut()
        .unwrap()
        .push(serde_json::json!("extra"));
    reject(
        "unknown/extra key member",
        serde_json::to_vec(&extra).unwrap(),
        |actual| matches!(actual, ProbabilityDocumentError::Unsupported),
    );
    let mut wrong_root_type = key.clone();
    wrong_root_type
        .as_array_mut()
        .unwrap()
        .push(serde_json::json!("not-an-integer-root"));
    reject(
        "wrong root-index type",
        serde_json::to_vec(&wrong_root_type).unwrap(),
        |actual| matches!(actual, ProbabilityDocumentError::Malformed),
    );
    let mut missing = key.clone();
    missing.as_array_mut().unwrap().pop();
    reject(
        "missing key member",
        serde_json::to_vec(&missing).unwrap(),
        |actual| matches!(actual, ProbabilityDocumentError::Unsupported),
    );
    let mut wrong_model_domain = key.clone();
    wrong_model_domain[4][0] = serde_json::json!("foreign-state-domain");
    reject(
        "incorrect model-key domain",
        serde_json::to_vec(&wrong_model_domain).unwrap(),
        |actual| matches!(actual, ProbabilityDocumentError::Malformed),
    );
    let mut inconsistent_activation = key.clone();
    inconsistent_activation[3] = serde_json::json!("active");
    reject(
        "activation without an instance",
        serde_json::to_vec(&inconsistent_activation).unwrap(),
        |actual| matches!(actual, ProbabilityDocumentError::Unsupported),
    );
    let mut wrong_control = key.clone();
    wrong_control[6] = serde_json::json!(["steps", false, "0"]);
    reject(
        "accumulator on an exact-only claim",
        serde_json::to_vec(&wrong_control).unwrap(),
        |actual| matches!(actual, ProbabilityDocumentError::Unsupported),
    );
    let mut noncanonical_number = product_key.clone();
    let raw = String::from_utf8(noncanonical_number.clone()).unwrap();
    let changed = raw.replace("\"ordinal\":0", "\"ordinal\":-0");
    assert_ne!(changed, raw, "the model identity contains its ordinal zero");
    noncanonical_number = changed.into_bytes();
    reject(
        "noncanonical numeric key octets",
        noncanonical_number,
        |actual| matches!(actual, ProbabilityDocumentError::Noncanonical),
    );
    let mut noncanonical = product_key;
    noncanonical.insert(1, b' ');
    reject("non-JCS product-key octets", noncanonical, |actual| {
        matches!(actual, ProbabilityDocumentError::Noncanonical)
    });
}

/// FR-1041-AC-1/2/4: W has `wait` at s and a fair coin `go` to terminal g/f;
/// the minimum and maximum are both 1/2, while malformed Bellman, rank and
/// fairness records are rejected at their specified locations.
#[trace("TC-3150", "FR-1041-AC-1", "FR-1041-AC-2", "FR-1041-AC-4")]
#[test]
fn fair_eventual_w_exact_minimum_maximum_and_forgery_vectors() {
    use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
    use fsl_eval::simulation::model::ModelSystem;
    use fsl_foundation::RequestIndex;
    use fsl_replay::{
        ExactProbabilityCertificateCheck, ProbabilityCertificateLocus, ProbabilityCertificateRule,
        ProbabilityDocumentError, ProofBasis, TerminalValue,
    };

    const CLAIMS: &str = "probabilistic FairMin using inf on M over (w: M::W) \
         under every scheduler fair strong W::go on origin \
         { probability >= rational(1,2) [ eventually holds(w.g) ] }\n\
         probabilistic FairMax using inf on M over (w: M::W) \
         under every scheduler fair strong W::go on origin \
         { probability <= rational(1,2) [ eventually holds(w.g) ] }\n\
         probabilistic WeakFairMin using inf on M over (w: M::W) \
         under every scheduler fair weak W::go on origin \
         { probability >= rational(1,2) [ eventually holds(w.g) ] }\n\
         probabilistic AboveMax using inf on M over (w: M::W) \
         under every scheduler fair strong W::go on origin \
         { probability <= rational(2,5) [ eventually holds(w.g) ] }\n\
         probabilistic NoFairMin using inf on M over (w: M::W) under every scheduler on origin \
         { probability >= rational(1,2) [ eventually holds(w.g) ] }";
    let world = World::new(&prob_world::fair_bounds_w(CLAIMS));
    let records = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &Engines::fsl().expect("EN-5 is admitted"),
            ["FairMin", "FairMax", "WeakFairMin", "AboveMax", "NoFairMin"]
                .into_iter()
                .enumerate()
                .map(|(index, name)| {
                    exact_probabilistic_item(
                        RequestIndex::new(index),
                        world.request(name, ModelCheckLimits::default()),
                        crate::route::value_limits(),
                    )
                })
                .collect(),
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    let min = records[0].terminal().expect("AC-1 minimum settles");
    let TerminalValue::Proved {
        basis: ProofBasis::ExactValue { value, .. },
        ..
    } = min.value()
    else {
        panic!("the fair minimum is exact: {:#?}", records[0]);
    };
    assert_eq!(value.value(), &ratio(1, 2));
    let TerminalValue::Proved {
        basis: ProofBasis::ExactValue { value, .. },
        ..
    } = records[1].terminal().expect("AC-4 maximum settles").value()
    else {
        panic!("the fair maximum is exact: {:#?}", records[1]);
    };
    assert_eq!(value.value(), &ratio(1, 2));
    assert!(matches!(
        records[3]
            .terminal()
            .unwrap_or_else(|| panic!("lower maximum bound record: {:#?}", records[3]))
            .value(),
        TerminalValue::Refuted
    ));
    assert!(matches!(
        records[4]
            .terminal()
            .expect("the fairness-empty minimum settles")
            .value(),
        TerminalValue::Refuted
    ));
    let TerminalValue::Proved {
        basis: ProofBasis::ExactValue { value, .. },
        ..
    } = records[2]
        .terminal()
        .expect("weak fair minimum settles")
        .value()
    else {
        panic!("the weak fair minimum is exact: {:#?}", records[2]);
    };
    assert_eq!(value.value(), &ratio(1, 2));

    let limits = fsl_replay::ProbabilityDocumentLimits::for_exact(&ExactProbLimits::default());
    let _system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec())
        .expect("checked W model");
    let subject = world.checker();
    let identity = claim_identity(world.claim("FairMin")).expect("AC-1 identity");
    let check = |bytes: &[u8]| {
        subject.check_document(
            world.package.checked().probabilistic_model().claims(),
            &identity,
            bytes,
            limits,
            &Cancel::new(),
        )
    };
    let min_bytes = records[0]
        .terminal()
        .unwrap()
        .exact_certificate_document()
        .expect("AC-1 fair-minimum document");
    let min_check = check(min_bytes).expect("the strict reader checks AC-1 document");
    assert!(matches!(
        min_check,
        ExactProbabilityCertificateCheck::Accepted(_)
    ));
    let max_identity = claim_identity(world.claim("FairMax")).expect("AC-4 identity");
    let max_bytes = records[1]
        .terminal()
        .unwrap()
        .exact_certificate_document()
        .expect("AC-4 fair-maximum document");
    assert!(matches!(
        subject.check_document(
            world.package.checked().probabilistic_model().claims(),
            &max_identity,
            max_bytes,
            limits,
            &Cancel::new(),
        ),
        Ok(ExactProbabilityCertificateCheck::Accepted(_))
    ));
    let weak_bytes = records[2]
        .terminal()
        .unwrap()
        .exact_certificate_document()
        .expect("AC-1 weak-fair document");
    let weak_doc: serde_json::Value = serde_json::from_slice(weak_bytes).unwrap();
    let strong_doc: serde_json::Value = serde_json::from_slice(min_bytes).unwrap();
    assert_ne!(
        strong_doc["objective"]["fairness"],
        weak_doc["objective"]["fairness"]
    );
    let weak_identity = claim_identity(world.claim("WeakFairMin")).expect("weak fairness identity");
    assert!(matches!(
        subject.check_document(
            world.package.checked().probabilistic_model().claims(),
            &weak_identity,
            weak_bytes,
            limits,
            &Cancel::new(),
        ),
        Ok(ExactProbabilityCertificateCheck::Accepted(_))
    ));
    let parsed = fsl_replay::read_probability_proof_document(min_bytes, limits, &Cancel::new())
        .expect("strict AC-1 document read");
    let document = parsed.document();
    assert_eq!(document.values.len(), 3);
    let mut values = document
        .values
        .iter()
        .map(|row| row.value.fixture_copy())
        .collect::<Vec<_>>();
    values.sort_by(|left, right| {
        if fixture_less(left, right) {
            std::cmp::Ordering::Less
        } else if fixture_less(right, left) {
            std::cmp::Ordering::Greater
        } else {
            std::cmp::Ordering::Equal
        }
    });
    assert_eq!(values, vec![ratio(0, 1), ratio(1, 2), ratio(1, 1)]);
    let mut ranks = document
        .ranking
        .iter()
        .map(|(_, rank)| *rank)
        .collect::<Vec<_>>();
    ranks.sort();
    assert_eq!(ranks, vec![0, 0, 1]);

    let base: serde_json::Value =
        serde_json::from_slice(min_bytes).expect("canonical AC-1 document JSON");
    let values = base["values"].as_array().unwrap();
    let state_key = |row: &serde_json::Value| {
        use base64::Engine;
        fsl_replay::ProbabilityProductKey::from_canonical_bytes(
            base64::engine::general_purpose::URL_SAFE_NO_PAD
                .decode(row["state"].as_str().unwrap())
                .unwrap(),
        )
    };
    let s = values
        .iter()
        .find(|row| row["value"] == serde_json::json!({"numerator":"1","denominator":"2"}))
        .expect("s carries the literal 1/2 value");
    let s_key = state_key(s);
    let f = values
        .iter()
        .find(|row| row["value"] == serde_json::json!({"numerator":"0","denominator":"1"}))
        .expect("f carries the literal zero value");
    let f_key = state_key(f);
    let reject_at = |bytes: &[u8], rule, key: fsl_replay::ProbabilityProductKey| match check(bytes)
        .expect("a well-shaped forged value is rejected by the checker")
    {
        ExactProbabilityCertificateCheck::Rejected(rejection) => {
            assert_eq!(rejection.rule, rule);
            assert_eq!(rejection.at, ProbabilityCertificateLocus::ProductState(key));
        }
        other => panic!("forged AC-2 values must be rejected: {other:?}"),
    };
    for numerator in ["0", "1"] {
        let mut forged = base.clone();
        let row = forged["values"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|row| row["state"] == s["state"])
            .unwrap();
        row["value"] = if numerator == "0" {
            serde_json::json!({"numerator":"0","denominator":"1"})
        } else {
            serde_json::json!({"numerator":"1","denominator":"4"})
        };
        reject_at(
            &serde_json::to_vec(&forged).unwrap(),
            ProbabilityCertificateRule::RankBroken,
            s_key.clone(),
        );
    }
    let mut forged_f = base.clone();
    let row = forged_f["values"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| row["state"] == f["state"])
        .unwrap();
    row["value"] = serde_json::json!({"numerator":"1","denominator":"2"});
    reject_at(
        &serde_json::to_vec(&forged_f).unwrap(),
        ProbabilityCertificateRule::InequalityFails,
        f_key,
    );

    let mut without_fairness = base.clone();
    without_fairness["objective"]["fairness"] = serde_json::json!([]);
    let without_fairness_result = check(&serde_json::to_vec(&without_fairness).unwrap());
    assert!(
        matches!(without_fairness_result, Err(ProbabilityDocumentError::ObjectiveMismatch)),
        "removing the fairness record is rejected as objective mismatch: {without_fairness_result:?}"
    );
    let mut changed = serde_json::from_slice::<serde_json::Value>(min_bytes).unwrap();
    changed["objective"]["fairness"][0]["target"]["declaration"]["package"] =
        serde_json::json!("test/foreign-model");
    assert!(matches!(
        check(&serde_json::to_vec(&changed).unwrap()),
        Err(ProbabilityDocumentError::ObjectiveMismatch)
    ));
    let mut duplicate = serde_json::from_slice::<serde_json::Value>(min_bytes).unwrap();
    let row = duplicate["objective"]["fairness"][0].clone();
    duplicate["objective"]["fairness"]
        .as_array_mut()
        .unwrap()
        .push(row);
    let malformed = check(&serde_json::to_vec(&duplicate).unwrap())
        .expect("duplicate fairness rows are a checked malformed rejection");
    assert!(matches!(
        malformed,
        ExactProbabilityCertificateCheck::Rejected(ref rejection)
            if rejection.rule == ProbabilityCertificateRule::Malformed
                && rejection.at == ProbabilityCertificateLocus::Member("objective")
    ));
}

/// FSL FR-1042-AC-22 / FSpec FR-412-AC-13: EN-5 encloses the exact fair
/// minimum 1/2 under a one-bit rational budget and the independent reader
/// accepts both emitted value-bound documents.
#[trace("TC-3212", "FR-1042-AC-22", "FSpec-FR-412-AC-13")]
#[test]
fn fair_eventual_value_bounds_are_independently_checked() {
    use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
    use fsl_eval::simulation::model::ModelSystem;
    use fsl_foundation::RequestIndex;
    use fsl_replay::{ExactProbabilityCertificateCheck, ProofBasis, TerminalValue};

    const CLAIMS: &str = "probabilistic FairBound using inf on M over (w: M::W) \
         under every scheduler fair strong W::go on origin \
         { probability >= rational(2,5) [ eventually holds(w.g) ] }";
    let world = World::new(&prob_world::fair_bounds_w(CLAIMS));
    assert!(matches!(
        world.claim("FairBound").form(),
        filament_checked::model::probabilistic::ProbForm::Reach {
            target: filament_checked::model::probabilistic::ReachTarget::Eventually(_),
            ..
        }
    ));
    let mut request = world.request("FairBound", ModelCheckLimits::default());
    request.limits.max_rational_bits = 1;
    request.limits.max_precision_bits = 16;
    let limits = request.limits;
    let record = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &Engines::fsl().expect("EN-5 is admitted"),
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                request,
                crate::route::value_limits(),
            )],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    let terminal = record
        .terminal()
        .unwrap_or_else(|| panic!("the fair claim settles: {record:#?}"));
    let TerminalValue::Proved {
        basis: ProofBasis::ValueBounds { lower, upper, .. },
        ..
    } = terminal.value()
    else {
        panic!("the fair value is enclosed by checked bounds: {record:#?}");
    };
    let lower_value = lower.value();
    let upper_value = match upper {
        fsl_replay::ExactBound::Finite(value) => value.value(),
        fsl_replay::ExactBound::Infinity => panic!("finite upper bound"),
    };
    assert!(!fixture_less(&ratio(1, 2), lower_value) && !fixture_less(upper_value, &ratio(1, 2)));
    assert!(!fixture_less(lower_value, &ratio(2, 5)));

    let _system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec())
        .expect("checked fair model");
    let subject = world.checker();
    let identity = claim_identity(world.claim("FairBound")).expect("claim identity");
    let doc_limits = fsl_replay::ProbabilityDocumentLimits::for_interval(&limits);
    for (bytes, role) in [
        (
            terminal
                .exact_certificate_document()
                .expect("lower document"),
            fsl_replay::CertificateRole::Claim,
        ),
        (
            terminal
                .exact_counterpart_document()
                .expect("upper document"),
            fsl_replay::CertificateRole::Counterpart,
        ),
    ] {
        assert!(matches!(
            subject.check_document_as(
                world.package.checked().probabilistic_model().claims(),
                &identity,
                bytes,
                role,
                doc_limits,
                &Cancel::new(),
            ),
            Ok(ExactProbabilityCertificateCheck::Accepted(_))
        ));
    }
    for bytes in [
        terminal.exact_certificate_document(),
        terminal.exact_counterpart_document(),
    ] {
        let document: serde_json::Value =
            serde_json::from_slice(bytes.expect("value-bound document")).expect("canonical JSON");
        assert_eq!(
            document["objective"]["base"]["profile"],
            "filament.probability-objective/cyclic-mdp-fair-eventual/v1"
        );
    }
    let mut forged: serde_json::Value = serde_json::from_slice(
        terminal
            .exact_certificate_document()
            .expect("lower document"),
    )
    .expect("canonical lower JSON");
    let rows = forged["values"].as_array_mut().expect("base values");
    let old = rows[0]["value"].clone();
    rows[0]["value"]["numerator"] = serde_json::json!("1");
    rows[0]["value"]["denominator"] = serde_json::json!("3");
    assert_ne!(rows[0]["value"], old);
    assert!(matches!(
        subject.check_document_as(
            world.package.checked().probabilistic_model().claims(),
            &identity,
            &serde_json::to_vec(&forged).unwrap(),
            fsl_replay::CertificateRole::Claim,
            doc_limits,
            &Cancel::new(),
        ),
        Ok(ExactProbabilityCertificateCheck::Rejected(_))
    ));
}

/// FSL FR-1042-AC-4 / FSpec FR-412-AC-20: the upper fair bound's `go` hint
/// selects a policy action with rank progress; a `wait` hint is rejected, and
/// omitting the hint lets the checker find the satisfying action itself.
#[trace("TC-3212", "FR-1042-AC-4", "FSpec-FR-412-AC-20")]
#[test]
fn fair_eventual_upper_policy_hint_is_optional_but_independently_checked() {
    use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
    use fsl_eval::simulation::{model::ModelSystem, TransitionSystem};
    use fsl_foundation::RequestIndex;
    use fsl_replay::{
        ExactProbabilityCertificateCheck, ProbabilityCertificateRule, ProofBasis, TerminalValue,
    };

    const CLAIMS: &str = "probabilistic FairBound using inf on M over (w: M::W) \
         under every scheduler fair strong W::go on origin \
         { probability >= rational(2,5) [ eventually holds(w.g) ] }";
    let world = World::new(&prob_world::fair_bounds_w(CLAIMS));
    let mut request = world.request("FairBound", ModelCheckLimits::default());
    request.limits.max_rational_bits = 1;
    request.limits.max_precision_bits = 16;
    let limits = request.limits;
    let record = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &Engines::fsl().expect("EN-5 is admitted"),
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                request,
                crate::route::value_limits(),
            )],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    let TerminalValue::Proved {
        basis: ProofBasis::ValueBounds { upper, .. },
        ..
    } = record.terminal().expect("the interval settles").value()
    else {
        panic!("the fair exact value is enclosed: {record:#?}");
    };
    assert!(match upper {
        fsl_replay::ExactBound::Finite(value) => !fixture_less(value.value(), &ratio(1, 2)),
        fsl_replay::ExactBound::Infinity => false,
    });
    let upper_bytes = record
        .terminal()
        .unwrap()
        .exact_counterpart_document()
        .expect("upper value-bound document");
    let lower_bytes = record
        .terminal()
        .unwrap()
        .exact_certificate_document()
        .expect("lower value-bound document");
    let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec())
        .expect("checked fair model");
    let subject = world.checker();
    let identity = claim_identity(world.claim("FairBound")).expect("claim identity");
    let doc_limits = fsl_replay::ProbabilityDocumentLimits::for_interval(&limits);
    let check = |bytes: &[u8], role| {
        subject.check_document_as(
            world.package.checked().probabilistic_model().claims(),
            &identity,
            bytes,
            role,
            doc_limits,
            &Cancel::new(),
        )
    };
    let initial = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .into_iter()
        .next()
        .expect("one literal initial w state");
    let actions = system
        .actions(&initial, &mut TestRoot::new().exec())
        .expect("initial actions expand")
        .expect("initial actions are decided");
    let transition = |name: &str| {
        let expected = format!("ix://test/fair-bounds-w/W/{name}");
        let action = actions
            .iter()
            .find(|action| {
                serde_json::from_str::<serde_json::Value>(&action.identity.operation)
                    .ok()
                    .and_then(|identity| {
                        identity
                            .get("node")
                            .and_then(|node| node.as_str())
                            .map(str::to_owned)
                    })
                    .as_deref()
                    == Some(expected.as_str())
            })
            .unwrap_or_else(|| panic!("the literal {name} action is enabled"));
        system
            .scheduled_identity_key(&action.identity)
            .expect("scheduled transition identity is canonical")
    };
    let go = serde_json::from_slice::<serde_json::Value>(&transition("go"))
        .expect("go transition identity is canonical JSON");
    let wait = serde_json::from_slice::<serde_json::Value>(&transition("wait"))
        .expect("wait transition identity is canonical JSON");
    let mut upper: serde_json::Value =
        serde_json::from_slice(upper_bytes).expect("upper value-bound JSON is canonical");
    assert_eq!(
        upper["objective"]["base"]["profile"],
        "filament.probability-objective/cyclic-mdp-fair-eventual/v1"
    );
    assert_eq!(upper["objective"]["base"]["optimization"], "minimum");
    let targets = upper["objective"]["base"]["targets"]
        .as_array()
        .expect("the base objective lists its literal target product states")
        .clone();
    let ranking = upper["ranking"].as_array().expect("upper ranking rows");
    let root = ranking
        .iter()
        .find(|row| row["rank"] == serde_json::json!(1))
        .expect("s has the literal progressing rank 1")["state"]
        .clone();
    let mut lower: serde_json::Value =
        serde_json::from_slice(lower_bytes).expect("lower value-bound JSON is canonical");
    let set_root_value = |document: &mut serde_json::Value| {
        let rows = document["values"]
            .as_array_mut()
            .expect("literal value rows");
        let row = rows
            .iter_mut()
            .find(|row| row["state"] == root)
            .expect("the same initial product state is named in the values");
        row["value"] = serde_json::json!({"numerator": "1", "denominator": "2"});
    };
    set_root_value(&mut lower);
    set_root_value(&mut upper);
    for row in upper["values"].as_array().unwrap() {
        let expected = if row["state"] == root {
            serde_json::json!({"numerator": "1", "denominator": "2"})
        } else if targets.iter().any(|target| target == &row["state"]) {
            serde_json::json!({"numerator": "1", "denominator": "1"})
        } else {
            serde_json::json!({"numerator": "0", "denominator": "1"})
        };
        assert_eq!(row["value"], expected);
    }
    assert_eq!(upper["ranking"].as_array().unwrap().len(), 3);
    for row in upper["ranking"].as_array().unwrap() {
        assert_eq!(row["rank"], if row["state"] == root { 1 } else { 0 });
    }
    assert!(lower.get("ranking").is_none());
    assert!(lower.get("policy").is_none());
    let lower_replay = subject
        .check_document_as(
            world.package.checked().probabilistic_model().claims(),
            &identity,
            &serde_json::to_vec(&lower).unwrap(),
            fsl_replay::CertificateRole::Claim,
            doc_limits,
            &Cancel::new(),
        )
        .expect("literal lower bound is checked");
    assert!(matches!(
        lower_replay,
        ExactProbabilityCertificateCheck::Accepted(_)
    ));
    let upper_replay = subject
        .check_document_as(
            world.package.checked().probabilistic_model().claims(),
            &identity,
            &serde_json::to_vec(&upper).unwrap(),
            fsl_replay::CertificateRole::Counterpart,
            doc_limits,
            &Cancel::new(),
        )
        .expect("literal upper bound is checked");
    assert!(matches!(
        upper_replay,
        ExactProbabilityCertificateCheck::Accepted(_)
    ));
    upper["policy"] = serde_json::json!([{"state": root, "choice": go}]);
    let supplied_go = subject.check_document_as(
        world.package.checked().probabilistic_model().claims(),
        &identity,
        &serde_json::to_vec(&upper).unwrap(),
        fsl_replay::CertificateRole::Counterpart,
        doc_limits,
        &Cancel::new(),
    );
    assert!(
        matches!(
            supplied_go,
            Ok(ExactProbabilityCertificateCheck::Accepted(_))
        ),
        "the explicit go policy satisfies the upper bound: {supplied_go:?}"
    );
    upper["policy"][0]["choice"] = wait;
    let refused = check(
        &serde_json::to_vec(&upper).unwrap(),
        fsl_replay::CertificateRole::Counterpart,
    )
    .expect("a canonical but non-progressing policy is a checked rejection");
    assert!(matches!(
        refused,
        ExactProbabilityCertificateCheck::Rejected(ref rejection)
            if rejection.rule == ProbabilityCertificateRule::RankBroken
    ));
}

/// FR-412-AC-7 and FR-1041-AC-1/5: a forged value-one certificate with a
/// locally valid Bellman equation and progress rank must still be rejected
/// when an independently reconstructed fair end component can avoid target.
#[trace("FSpec-FR-412-AC-7")]
#[test]
fn fair_mdp_checker_rejects_a_fair_non_target_end_component() {
    use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
    use fsl_foundation::RequestIndex;
    use fsl_replay::{write_probability_proof_document, ExactProbabilityCertificateCheck};

    let claims = format!(
        "{REACH}\
         probabilistic FairWait using inf on M over (p: M::Proc) \
         under every scheduler fair strong Proc::wait on origin \
         {{ probability >= 0.99 [ eventually holds(p.done) ] }}\n"
    );
    let world = World::new(&prob_world::process(&claims));
    let valid = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &Engines::fsl().expect("FSL engines"),
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                world.request("FairTerminates", ModelCheckLimits::default()),
                crate::route::value_limits(),
            )],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    let genuine = valid[0]
        .terminal()
        .expect("the fair Coin proof settles")
        .exact_certificate()
        .expect("the independent checker accepted the fair Coin certificate");
    let system = fsl_eval::simulation::model::ModelSystem::new(
        world.subject().simulation,
        &mut TestRoot::new().exec(),
    )
    .expect("the checked model is admitted");
    let subject = world.checker();
    let item =
        claim_identity(world.claim("FairWait")).expect("the fair-loop claim identity is canonical");
    let limits = fsl_replay::ProbabilityDocumentLimits::for_exact(&ExactProbLimits::default());
    let forged =
        fsl_analyze::analyze::probability_proof_document(
            &system,
            world.claim("FairWait"),
            &item,
            genuine,
            limits,
            &crate::prob_world::item_exec(
                &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
            ),
        )
        .expect("the claim-shaped value-one candidate has valid local equations and ranks");
    assert!(forged.is_fair_mdp());
    assert!(forged
        .document()
        .values
        .iter()
        .all(|entry| entry.value == ratio(1, 1)));
    let bytes = write_probability_proof_document(&forged, limits, &Cancel::new())
        .expect("the forged fair-MDP document is well-formed");
    let checked = subject.check_document(
        world.package.checked().probabilistic_model().claims(),
        &item,
        &bytes,
        limits,
        &Cancel::new(),
    );
    assert!(
        matches!(checked, Ok(ExactProbabilityCertificateCheck::Rejected(_))),
        "a fair wait self-loop is a non-target fair end component: {checked:?}"
    );
}

/// A terminal stutter-only component is fair when it remains in the
/// non-target graph, despite having no scheduled identities.
#[trace("TC-635", "FR-200-AC-5")]
#[test]
fn non_target_terminal_stutter_belongs_to_fair_reachability_u() {
    const CLAIM: &str = "probabilistic TerminalFair using inf on M over (t: M::TerminalFair) \
         under every scheduler fair strong TerminalFair::proceed on origin \
         { probability >= 0.5 [ eventually holds(t.done) ] }";
    let world = World::new(&prob_world::fair_terminal_stutter(CLAIM));
    let product = built(&world, "TerminalFair");
    let target = product
        .labels
        .iter()
        .map(|labels| labels[0])
        .collect::<Vec<_>>();
    let result = decide_fair_reachability(
        &product,
        None,
        &target,
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("non-target terminal stutter is a fair end component");
    let terminal_stutter = result
        .components
        .iter()
        .find(|component| component.actions.is_empty())
        .expect("terminal stutter is included in U");
    assert!(terminal_stutter
        .states
        .iter()
        .any(|state| !target[state.index()]));
    assert_eq!(
        result.values[start(&product).index()],
        fsl_analyze::exact_probabilistic::ExtRational::Finite(boxed(ratio(0, 1)))
    );
    let initial = start(&product);
    let selected = match result.policy[initial.index()]
        .as_ref()
        .expect("the initial state has a fair scheduler choice")
    {
        fsl_analyze::exact_probabilistic::SchedulerChoice::Deterministic(
            fsl_analyze::exact_probabilistic::ActionChoice(index),
        ) => vec![*index],
        fsl_analyze::exact_probabilistic::SchedulerChoice::Randomized(choices) => choices
            .iter()
            .filter(|(_, probability)| fixture_less(&ratio(0, 1), probability))
            .map(|(choice, _)| choice.0)
            .collect(),
    };
    let mut actions = Vec::new();
    for edge in product.outgoing(initial) {
        if let Some(identity) = edge.action.as_ref() {
            if !actions.iter().any(|seen| seen == identity) {
                actions.push(identity.clone());
            }
        }
    }
    assert!(selected
        .iter()
        .any(|index| actions[*index].operation.contains("abandon")));
}

/// Expected-reward minimization ranges over fair schedulers: `free` alone is
/// an unfair recurrent choice, so the unit-cost fair exit is required.
#[test]
fn fair_expected_reward_minimum_excludes_an_unfair_free_bottom_class() {
    const CLAIM: &str = "probabilistic FairMinimum using inf on M over (p: M::Proc) \
         under every scheduler fair strong Proc::costly on origin \
         { expected accumulate cost until holds(p.done) <= 1 }";
    let world = World::new(&prob_world::fair_min_reward(CLAIM));
    let product = built(&world, "FairMinimum");
    let target = product
        .labels
        .iter()
        .map(|labels| labels[0])
        .collect::<Vec<_>>();
    let unrestricted = fsl_analyze::exact_probabilistic::decide_expected_reward(
        &product,
        &target,
        "cost",
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("FR-198 minimum over the same fixture");
    assert_eq!(
        unrestricted.values[start(&product).index()],
        fsl_analyze::exact_probabilistic::ExtRational::Finite(boxed(ratio(1, 1)))
    );
    let unrestricted_choice =
        unrestricted.policy[start(&product).index()].expect("the live FR-198 state has a policy");
    let mut unrestricted_actions = Vec::new();
    for edge in product.outgoing(start(&product)) {
        if let Some(identity) = edge.action.as_ref() {
            if !unrestricted_actions.iter().any(|seen| seen == identity) {
                unrestricted_actions.push(identity.clone());
            }
        }
    }
    assert!(unrestricted_actions[unrestricted_choice]
        .operation
        .contains("costly"));
    let result = fsl_analyze::exact_probabilistic::decide_fair_expected_reward(
        &product,
        &target,
        "cost",
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("fair minimum uses the unit-cost exit");
    assert_eq!(
        result.values[start(&product).index()],
        fsl_analyze::exact_probabilistic::ExtRational::Finite(boxed(ratio(1, 1)))
    );
    let policy = result
        .policy
        .as_ref()
        .expect("the result carries a fair witness");
    let selected = match policy[start(&product).index()]
        .as_ref()
        .expect("the initial state has a scheduler choice")
    {
        fsl_analyze::exact_probabilistic::SchedulerChoice::Deterministic(
            fsl_analyze::exact_probabilistic::ActionChoice(index),
        ) => *index,
        other => panic!("the fair expected-reward minimum is deterministic: {other:?}"),
    };
    let mut actions = Vec::new();
    for edge in product.outgoing(start(&product)) {
        if let Some(identity) = edge.action.as_ref() {
            if !actions.iter().any(|seen| seen == identity) {
                actions.push(identity.clone());
            }
        }
    }
    assert!(
        actions[selected].operation.contains("costly"),
        "{actions:?}"
    );
}

/// FR-200-AC-2 and FR-1041-AC-3: a strong-fair scheduler can reach the stuck
/// state, where `stall` is the only action and the fairness constraint is
/// disabled; the cyclic refutation is emitted and independently replayed.
#[trace("TC-635", "FR-200-AC-2")]
#[test]
fn coin2_stall_is_a_fair_end_component_and_witness() {
    const CLAIM: &str = "probabilistic StuckFair using inf on M over (p: M::Proc) \
         under every scheduler fair strong Proc::flip on origin \
         { probability >= 0.99 [ eventually holds(p.done) ] }\n\
         probabilistic RewardFair using inf on M over (p: M::Proc) \
         under every scheduler fair strong Proc::flip on origin \
         { expected accumulate cost until holds(p.done) <= 3 }";
    let world = World::new(&prob_world::process_coin2(CLAIM));
    let product = built(&world, "StuckFair");
    let components = maximal_fair_end_components(
        &product,
        &product.fairness,
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("well-formed checked fairness");
    let component = components
        .iter()
        .find(|component| {
            component
                .actions
                .iter()
                .any(|(_, identity)| identity.operation.contains("stall"))
        })
        .expect("the stuck fair component is present");
    assert_eq!(component.states.len(), 1);
    assert_eq!(component.actions.len(), 1);
    assert!(component.actions[0].1.operation.contains("stall"));

    let target = product
        .labels
        .iter()
        .map(|labels| labels[0])
        .collect::<Vec<_>>();
    let result = decide_fair_reachability(
        &product,
        None,
        &target,
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("exact fair reachability");
    assert_eq!(
        result.values[start(&product).index()],
        fsl_analyze::exact_probabilistic::ExtRational::Finite(boxed(ratio(0, 1)))
    );
    let analyzed = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        fsl_analyze::analyze::analyze_items(
            &fsl_analyze::analyze::Engines::fsl().expect("FSL engines"),
            vec![fsl_analyze::analyze::exact_probabilistic_item(
                fsl_foundation::RequestIndex::new(0),
                world.request("StuckFair", ModelCheckLimits::default()),
                crate::route::value_limits(),
            )],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    let record = analyzed.first().expect("one fair refutation");
    let terminal = record.terminal().unwrap_or_else(|| {
        panic!(
            "cyclic fair refutation did not settle: {:?}",
            record.settlement
        )
    });
    assert!(matches!(
        terminal.value(),
        fsl_replay::TerminalValue::Refuted
    ));
    match &world.claim("StuckFair").form() {
        filament_checked::model::probabilistic::ProbForm::Reach {
            bound: filament_checked::model::probabilistic::Bound::AtLeast(value),
            target: filament_checked::model::probabilistic::ReachTarget::Eventually(_),
        } => assert_eq!(value, &ratio(99, 100)),
        other => panic!("unexpected FR-1041 claim shape: {other:?}"),
    }
    let accepted = record
        .probabilistic_counterexample
        .as_ref()
        .expect("the independent fair replay accepted a counterexample")
        .evidence();
    assert!(
        accepted.paths.is_empty(),
        "the witness uses the cyclic subsystem"
    );
    let system = fsl_eval::simulation::model::ModelSystem::new(
        world.subject().simulation,
        &mut TestRoot::new().exec(),
    )
    .expect("coin2 model system");
    let initial = &system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")[0];
    let identity = system
        .actions(initial, &mut TestRoot::new().exec())
        .expect("initial actions")
        .expect("resolved actions")
        .into_iter()
        .find(|action| action.identity.operation.contains("stall"))
        .expect("stall is enabled")
        .identity;
    let stall = fsl_replay::Schedule::of(&system, &identity).expect("canonical stall schedule");
    assert!(accepted.scheduler.iter().any(|(key, choice)| {
        key == &accepted.initial_key
            && matches!(choice, fsl_replay::ProbabilisticSchedulerChoice::Deterministic(action) if action == &fsl_replay::ProductAction::Identity(stall.clone()))
    }));

    let wait = system
        .actions(initial, &mut TestRoot::new().exec())
        .expect("initial actions")
        .expect("resolved actions")
        .into_iter()
        .find(|action| action.identity.operation.contains("wait"))
        .expect("wait is enabled");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let unfair_item = fsl_analyze::analyze::exact_probabilistic_item_witness_tampered(
        fsl_foundation::RequestIndex::new(0),
        world.request("StuckFair", ModelCheckLimits::default()),
        move |witness| {
            let schedule = fsl_replay::Schedule::of(&system, &wait.identity).unwrap();
            let row = witness
                .scheduler
                .iter_mut()
                .find(|(key, _)| key == &witness.initial_key)
                .expect("initial scheduler row");
            row.1 = fsl_replay::ProbabilisticSchedulerChoice::Deterministic(
                fsl_replay::ProductAction::Identity(schedule),
            );
        },
        crate::route::value_limits(),
    );
    let unfair = {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        fsl_analyze::analyze::analyze_items(
            &fsl_analyze::analyze::Engines::fsl().expect("FSL engines"),
            vec![unfair_item],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    assert!(
        !matches!(
            unfair.terminal().map(|terminal| terminal.value()),
            Some(fsl_replay::TerminalValue::Refuted)
        ),
        "the strong-fairness checker rejects a wait-only cycle"
    );
    let live = start(&product);
    let selected = match result.policy[live.index()].as_ref().expect("live choice") {
        fsl_analyze::exact_probabilistic::SchedulerChoice::Deterministic(
            fsl_analyze::exact_probabilistic::ActionChoice(index),
        ) => *index,
        other => panic!("expected the exact reachability action, got {other:?}"),
    };
    let mut identities = Vec::new();
    for edge in product.outgoing(live) {
        if let Some(identity) = edge.action.as_ref() {
            if !identities.iter().any(|seen| seen == identity) {
                identities.push(identity.clone());
            }
        }
    }
    assert!(identities[selected].operation.contains("stall"));
    assert!(component.states.contains(&component.actions[0].0));

    let reward_product = built(&world, "RewardFair");
    let target = reward_product
        .labels
        .iter()
        .map(|labels| labels[0])
        .collect::<Vec<_>>();
    let maximum = fsl_analyze::exact_probabilistic::decide_fair_expected_reward(
        &reward_product,
        &target,
        "cost",
        UnboundedObjective::Max,
        &ExactProbLimits::default(),
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("the fair reward maximum is unbounded");
    assert_eq!(
        maximum.values[start(&reward_product).index()],
        fsl_analyze::exact_probabilistic::ExtRational::PlusInfinity
    );
    assert!(
        maximum.policy.is_some(),
        "the result carries a fair scheduler"
    );
    let stuck = component.actions[0].0;
    let operation_choices = |state| {
        let mut choices = Vec::new();
        for edge in reward_product.outgoing(state) {
            if let Some(identity) = edge.action.as_ref() {
                if !choices.iter().any(|seen| seen == identity) {
                    choices.push(identity.clone());
                }
            }
        }
        choices
    };
    let reward_policy = maximum.policy.as_ref().expect("a fair scheduler");
    let selected = match reward_policy[stuck.index()]
        .as_ref()
        .expect("stuck scheduler choice")
    {
        fsl_analyze::exact_probabilistic::SchedulerChoice::Deterministic(
            fsl_analyze::exact_probabilistic::ActionChoice(index),
        ) => vec![*index],
        fsl_analyze::exact_probabilistic::SchedulerChoice::Randomized(choices) => choices
            .iter()
            .filter(|(_, probability)| fixture_less(&ratio(0, 1), probability))
            .map(|(choice, _)| choice.0)
            .collect(),
    };
    assert!(selected
        .iter()
        .any(|index| operation_choices(stuck)[*index].operation.contains("stall")));
    let minimum = fsl_analyze::exact_probabilistic::decide_fair_expected_reward(
        &reward_product,
        &target,
        "cost",
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("the fair reward minimum uses FR-198");
    let fr198_minimum = fsl_analyze::exact_probabilistic::decide_expected_reward(
        &reward_product,
        &target,
        "cost",
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("the FR-198 minimum is exact");
    assert_eq!(minimum.values, fr198_minimum.values);
    assert!(
        minimum.policy.is_some(),
        "the result carries a fair scheduler"
    );
}

/// FR-1041-AC-3 (TC-2110 step 3): a fair minimum uses the exact values
/// s=0/u=0/g=1/f=0. The refutation witness chooses `drift` into u's fair
/// loop, while replay rejects a forged wait-only cycle at s.
#[trace(
    "FSpec-TC-2110",
    "FR-1041-AC-3",
    "FSpec-FR-411-AC-10",
    "FSpec-FR-412-AC-13"
)]
#[test]
fn fair_minimum_replays_drift_into_a_zero_value_fair_component() {
    use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
    use fsl_foundation::RequestIndex;
    use fsl_replay::{ProbabilisticSchedulerChoice, TerminalValue};

    const CLAIMS: &str = "probabilistic DriftRefuted using inf on M over (w: M::W) \
         under every scheduler fair strong W::go on origin \
         { probability >= rational(1,4) [ eventually holds(w.g) ] }";
    let world = World::new(&prob_world::fair_drift(CLAIMS));

    let refuted = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &Engines::fsl().expect("FSL engines"),
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                world.request("DriftRefuted", ModelCheckLimits::default()),
                crate::route::value_limits(),
            )],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    assert!(matches!(
        refuted
            .terminal()
            .expect("the AC-3 threshold settles")
            .value(),
        TerminalValue::Refuted
    ));
    match &world.claim("DriftRefuted").form() {
        filament_checked::model::probabilistic::ProbForm::Reach {
            bound: filament_checked::model::probabilistic::Bound::AtLeast(value),
            target: filament_checked::model::probabilistic::ReachTarget::Eventually(_),
        } => assert_eq!(value, &ratio(1, 4)),
        other => panic!("unexpected AC-3 checked form: {other:?}"),
    }
    let witness = refuted
        .probabilistic_counterexample
        .as_ref()
        .expect("strict replay accepted the fair counterexample")
        .evidence();
    assert!(witness.paths.is_empty());
    let system = fsl_eval::simulation::model::ModelSystem::new(
        world.subject().simulation,
        &mut TestRoot::new().exec(),
    )
    .expect("checked W model");
    let subject = world.checker();
    let initial = &system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")[0];
    let actions = system
        .actions(initial, &mut TestRoot::new().exec())
        .expect("initial actions")
        .expect("resolved initial actions");
    let schedule = |name: &str| {
        let identity = actions
            .iter()
            .find(|action| action.identity.operation.contains(name))
            .unwrap_or_else(|| panic!("{name} is enabled at s"));
        fsl_replay::Schedule::of(&system, &identity.identity).expect("canonical schedule")
    };
    let drift = schedule("drift");
    let wait = schedule("wait");
    assert!(witness.scheduler.iter().any(|(key, choice)| {
        key == &witness.initial_key
            && matches!(choice, ProbabilisticSchedulerChoice::Deterministic(action) if action == &fsl_replay::ProductAction::Identity(drift.clone()))
    }), "the replayed scheduler takes drift from s into u");

    let binding = crate::prob_world::fixture_claim_binding(&system, world.claim("DriftRefuted"))
        .expect("the W receiver is bound");
    let key_for = |state: &fsl_eval::simulation::model::ModelSimState| {
        let bytes = system
            .state_key(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &TestRoot::new().exec(),
            )
            .expect("canonical W state")
            .0;
        fsl_replay::model_state_product_key(Some(&binding.reference), &bytes)
            .expect("complete fair-minimum key")
    };
    let post_for = |name: &str| {
        let action = actions
            .iter()
            .find(|action| action.identity.operation.contains(name))
            .unwrap_or_else(|| panic!("{name} is enabled at s"));
        let [draw] = action.draws.as_slice() else {
            panic!("{name} has one admitted draw");
        };
        let [(_, post)] = draw.successors.as_slice() else {
            panic!("{name} has one admitted successor");
        };
        post
    };
    let s = key_for(initial);
    let u_state = post_for("drift");
    let u = key_for(u_state);
    let g = key_for(post_for("go"));
    let f = key_for(post_for("fail"));
    let loop_identity = system
        .actions(u_state, &mut TestRoot::new().exec())
        .expect("u actions")
        .expect("resolved u actions")
        .into_iter()
        .find(|action| action.identity.operation.contains("loop"))
        .expect("u has its loop")
        .identity;
    let loop_schedule =
        fsl_replay::Schedule::of(&system, &loop_identity).expect("canonical u-loop schedule");
    assert!(witness.scheduler.iter().any(|(key, choice)| {
        key == &u
            && matches!(choice, ProbabilisticSchedulerChoice::Deterministic(action) if action == &fsl_replay::ProductAction::Identity(loop_schedule.clone()))
    }), "replay reconstructs the u loop after drift");
    let mut exact_values = vec![
        fsl_replay::ExactProbabilityValue {
            state: s.clone(),
            value: ratio(0, 1),
        },
        fsl_replay::ExactProbabilityValue {
            state: u.clone(),
            value: ratio(0, 1),
        },
        fsl_replay::ExactProbabilityValue {
            state: g.clone(),
            value: ratio(1, 1),
        },
        fsl_replay::ExactProbabilityValue {
            state: f.clone(),
            value: ratio(0, 1),
        },
    ];
    exact_values.sort_by(|left, right| left.state.cmp(&right.state));
    let exact = fsl_replay::ExactProbabilityCertificate {
        values: exact_values,
    };
    let limits = fsl_replay::ProbabilityDocumentLimits::for_exact(&ExactProbLimits::default());
    let item = claim_identity(world.claim("DriftRefuted")).expect("canonical FR-1041 identity");
    let proof =
        fsl_analyze::analyze::probability_proof_document(
            &system,
            world.claim("DriftRefuted"),
            &item,
            &exact,
            limits,
            &crate::prob_world::item_exec(
                &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
            ),
        )
        .expect("the fair-MDP builder accepts the literal exact values");
    assert!(proof.is_fair_mdp());
    let bytes = fsl_replay::write_probability_proof_document(&proof, limits, &Cancel::new())
        .expect("canonical exact fair-MDP certificate");
    let certificate = fsl_replay::read_probability_proof_document(&bytes, limits, &Cancel::new())
        .expect("independent reader accepts the fair-MDP certificate");
    assert!(
        matches!(
            subject.check_document(world.package.checked().probabilistic_model().claims(),
                &item,
                &bytes,
                limits,
                &Cancel::new(),
            )
            .expect("independent fair-MDP value/rank checker"),
            fsl_replay::ExactProbabilityCertificateCheck::Rejected(ref rejection)
                if rejection.rule == fsl_replay::ProbabilityCertificateRule::ThresholdMissed
        ),
        "the exact rows and fair ranks pass before the asserted 1/4 bound is compared"
    );
    let checked_values = &certificate.document().values;
    let value = |key: &fsl_replay::ProbabilityProductKey| {
        &checked_values
            .iter()
            .find(|entry| &entry.state == key)
            .expect("the checker documents this complete state")
            .value
    };
    assert_eq!(value(&s), &ratio(0, 1));
    assert_eq!(value(&u), &ratio(0, 1));
    assert_eq!(value(&g), &ratio(1, 1));
    assert_eq!(value(&f), &ratio(0, 1));
    let rank = |key: &fsl_replay::ProbabilityProductKey| {
        certificate
            .document()
            .ranking
            .iter()
            .find(|(state, _)| state == key)
            .map(|(_, rank)| *rank)
            .expect("rank for each fair-minimum state")
    };
    assert_eq!(rank(&s), 1);
    assert_eq!(rank(&u), 0);
    assert_eq!(rank(&g), 0);
    assert_eq!(rank(&f), 0);
    let mut forged_rank =
        fsl_replay::read_probability_proof_document(&bytes, limits, &Cancel::new())
            .expect("the genuine proof reads for independent tampering");
    forged_rank
        .document_mut()
        .ranking
        .iter_mut()
        .find(|(key, _)| key == &s)
        .expect("the producer supplies s rank")
        .1 = 0;
    let forged_rank_bytes =
        fsl_replay::write_probability_proof_document(&forged_rank, limits, &Cancel::new())
            .expect("the forged rank is syntactically admitted");
    assert!(
        matches!(
            subject.check_document(world.package.checked().probabilistic_model().claims(),
                &item,
                &forged_rank_bytes,
                limits,
                &Cancel::new(),
            )
            .expect("forged fair-rank check"),
            fsl_replay::ExactProbabilityCertificateCheck::Rejected(ref rejection)
                if rejection.rule == fsl_replay::ProbabilityCertificateRule::RankBroken
                    && rejection.at == fsl_replay::ProbabilityCertificateLocus::ProductState(s.clone())
        ),
        "s is zero-valued but is not itself in the independently reconstructed U"
    );

    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let forged_wait = fsl_analyze::analyze::exact_probabilistic_item_witness_tampered(
        RequestIndex::new(0),
        world.request("DriftRefuted", ModelCheckLimits::default()),
        move |witness| {
            let row = witness
                .scheduler
                .iter_mut()
                .find(|(key, _)| key == &witness.initial_key)
                .expect("initial action row");
            row.1 = ProbabilisticSchedulerChoice::Deterministic(
                fsl_replay::ProductAction::Identity(wait.clone()),
            );
        },
        crate::route::value_limits(),
    );
    let forged = {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &Engines::fsl().expect("FSL engines"),
            vec![forged_wait],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    assert!(
        !matches!(
            forged.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Refuted)
        ),
        "the independent fairness checker rejects the wait-only cycle"
    );
}

/// `each` fairness creates an obligation for every scheduled identity,
/// including the receiver component of an otherwise shared operation.
#[test]
fn fair_each_refines_one_operation_into_per_receiver_identities() {
    const CLAIM: &str = "probabilistic EachIdentity using inf on M over (p: M::Proc) \
         under every scheduler fair strong each Proc::wait on origin \
         { probability >= 0.5 [ eventually holds(p.done) ] }";
    let fixture = prob_world::process(CLAIM);
    let world = World::symmetric_objects(&fixture, &["a", "b"]);
    let product = built(&world, "EachIdentity");
    assert_eq!(product.fairness.len(), 1);
    assert_eq!(
        product.fairness[0].granularity(),
        filament_semantic_value::fairness::FairnessGranularity::Each
    );

    let components = maximal_fair_end_components(
        &product,
        &product.fairness,
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("checked per-identity fairness");
    let wait_identities = components
        .iter()
        .flat_map(|component| component.actions.iter())
        .filter(|(_, identity)| identity.operation.contains("wait"))
        .map(|(_, identity)| &identity.receiver)
        .collect::<BTreeSet<_>>();
    assert_eq!(wait_identities.len(), 2, "{components:?}");
}

#[trace("TC-635", "FR-200-AC-6")]
#[test]
fn fair_weak_each_refines_one_operation_into_per_receiver_identities() {
    const CLAIM: &str = "probabilistic WeakEachIdentity using inf on M over (p: M::Pair) \
         under every scheduler fair weak each Pair::tick on origin \
         { probability >= 0.5 [ eventually holds(p.live) ] }";
    let fixture = prob_world::pair_tick(CLAIM);
    let world = World::symmetric_objects(&fixture, &["a", "b"]);
    let product = built(&world, "WeakEachIdentity");
    let components = maximal_fair_end_components(
        &product,
        &product.fairness,
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("checked per-identity weak fairness");
    let wait_identities = components
        .iter()
        .flat_map(|component| component.actions.iter())
        .filter(|(_, identity)| identity.operation.contains("tick"))
        .map(|(_, identity)| &identity.receiver)
        .collect::<BTreeSet<_>>();
    assert_eq!(wait_identities.len(), 2, "{components:?}");
}

/// A randomized split reaches either of two distinct fair bottom SCCs; the
/// witness is checked against both components.
#[trace("TC-635", "FR-200-AC-7")]
#[test]
fn fair_witness_validates_multiple_bottom_sccs() {
    const CLAIM: &str = "probabilistic SplitFair using inf on M over (s: M::Split) \
         under every scheduler fair strong Split::step on origin \
         { probability >= 0.5 [ eventually holds(s.right) ] }";
    let world = World::new(&prob_world::fair_two_bottoms(CLAIM));
    let product = built(&world, "SplitFair");
    let components = maximal_fair_end_components(
        &product,
        &product.fairness,
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("two disjoint fair end components");
    assert_eq!(components.len(), 2, "{components:?}");
    assert!(
        components.iter().all(|component| component
            .actions
            .iter()
            .any(|(_, identity)| identity.operation.contains("step"))),
        "components={components:?} states={:?} edges={:?}",
        product.states,
        product.edges
    );

    let target = product
        .labels
        .iter()
        .map(|labels| labels[0])
        .collect::<Vec<_>>();
    let result = decide_fair_reachability(
        &product,
        None,
        &target,
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("the returned scheduler is checked over every bottom SCC");
    assert_eq!(
        result.values[start(&product).index()],
        fsl_analyze::exact_probabilistic::ExtRational::Finite(boxed(ratio(1, 2)))
    );
    let bottom_states = components
        .iter()
        .map(|component| *component.states.first().expect("a bottom state"))
        .collect::<BTreeSet<_>>();
    assert_eq!(bottom_states.len(), 2);
    let mut reachable = BTreeSet::from([start(&product)]);
    let mut pending = VecDeque::from([start(&product)]);
    while let Some(state) = pending.pop_front() {
        for edge in product.outgoing(state) {
            if reachable.insert(edge.to) {
                pending.push_back(edge.to);
            }
        }
    }
    for bottom in bottom_states {
        assert!(reachable.contains(&bottom));
        assert!(result.policy[bottom.index()].is_some());
    }
}

const COST: &str = "probabilistic Cost using ev on M over (m: M::Msg) under Even on origin \
     { expected accumulate cost until holds(m.delivered or m.attempts = 2) <= rational(6, 5) }";

/// Checks FR-196 "Behavior", expected reward: the DTMC itself is the product, the
/// target is the one state label and each send carries its `cost` on its
/// edge; the stutter step of a terminal state carries cost 0.
#[trace("TC-631", "FR-196-AC-9")]
#[test]
fn an_expected_reward_product_keeps_rewards_on_edges() {
    let world = World::new(&prob_world::link(COST));
    let product = built(&world, "Cost");
    assert_eq!(product.kind, ProductKind::Dtmc);
    assert!(
        product.states.iter().all(|key| {
            key.monitor.is_none() && key.accumulator.is_none() && key.pending.is_none()
        }),
        "exact-only expected-reward keys retain actual null controls"
    );
    let cost = |edge: &ProbEdge| {
        let [(name, value)] = &edge.rewards[..] else {
            panic!("one reward: {:?}", edge.rewards);
        };
        assert_eq!(name.as_str(), "cost");
        integer_of(value)
    };
    let first = start(&product);
    assert_eq!(product.labels[first.index()], [false]);
    let sends = product.outgoing(first);
    assert_eq!(sends.len(), 4);
    assert!(sends.iter().all(|edge| cost(edge) == 1));
    let stutters: Vec<&ProbEdge> = product
        .edges
        .iter()
        .filter(|edge| matches!(edge.choice, ProductAction::TerminalStutter))
        .collect();
    assert!(!stutters.is_empty());
    assert!(stutters.iter().all(|edge| cost(edge) == 0));
    for edge in stutters {
        assert_eq!(
            product.labels[edge.from.index()],
            [true],
            "terminal states hold B"
        );
        assert_eq!(edge.to, edge.from);
    }
}

const LONG_RUN: &str =
    "probabilistic LongRun using ev on M over (s: M::Server) under Steady on origin \
     { long_run_fraction holds(s.phase = 0) >= 0.5 }";

/// Checks FR-196 "Behavior", long-run fraction: the DTMC itself is the product with
/// the predicate as the state label and no control in any key.
#[trace("TC-631", "FR-196-AC-9")]
#[test]
fn a_long_run_fraction_product_is_the_chain_with_labels() {
    let world = World::new(&prob_world::service(LONG_RUN));
    let product = built(&world, "LongRun");
    assert_eq!(product.kind, ProductKind::Dtmc);
    assert_eq!(product.labels.len(), product.states.len());
    for state in product.ids() {
        let edges = product.outgoing(state);
        assert_eq!(total(edges), ratio(1, 1), "state {state:?}");
        let key = &product.states[state.index()];
        assert!(key.monitor.is_none() && key.accumulator.is_none() && key.pending.is_none());
    }
    // The chain cycles through Idle: some state is labelled and some is not.
    let idle = product.labels.iter().filter(|label| label[0]).count();
    assert!(idle >= 1 && idle < product.labels.len());
}

const MEASURES: &str = "probabilistic Steps using ev on M over (s: M::Server) under Steady on origin \
     { probability >= 0.5 [ steps from holds(s.phase = 1) until holds(s.phase = 2) within 10 <= 1 ] }\n\
     probabilistic Count using ev on M over (s: M::Server) under Steady on origin \
     { probability >= 0.5 [ fraction holds(s.phase = 1) over [0, 2] >= rational(1, 2) ] }\n\
     probabilistic Weighted using ev on M over (s: M::Server) under Steady on origin \
     { probability >= 0.5 [ fraction holds(s.phase = 1 and s.attempts = 1) over [0, 2] \
     weighted by duration >= rational(1, 2) ] }\n\
     probabilistic Short using ev on M over (s: M::Server) under Steady on origin \
     { probability >= 0.5 [ steps from holds(s.phase = 1) until holds(s.phase = 2) within 1 <= 5 ] }";

/// Checks FR-196 "Behavior", bounded measures: a `steps` measure counts one per
/// step and saturates above its threshold; a fraction counts the included
/// positions, each decided at the step that leaves it, and a weighted
/// fraction keeps both sums exactly; a measure whose window ends first is
/// censored.
#[trace("TC-631")]
#[test]
fn steps_and_fractions_accumulate_exactly_through_their_windows() {
    let world = World::new(&prob_world::service(MEASURES));

    let steps = built(&world, "Steps");
    let held = distinct(
        steps
            .states
            .iter()
            .map(|key| match &key.accumulator {
                Some(Accumulator::Steps { activated, amount }) => (*activated, amount.clone()),
                other => panic!("a steps accumulator: {other:?}"),
            })
            .collect(),
    );
    let exact = |value| (true, Amount::Exact(boxed(ratio(value, 1))));
    assert_distinct(
        held,
        distinct(vec![
            (false, Amount::Exact(boxed(ratio(0, 1)))),
            exact(0),
            exact(1),
            (true, Amount::AboveBound),
        ]),
    );

    let count = built(&world, "Count");
    let complete: BTreeSet<(u64, u64)> = count
        .states
        .iter()
        .filter(|key| key.monitor == Some(MonitorState::Fraction { remaining: 0 }))
        .map(|key| match key.accumulator {
            Some(Accumulator::CountFraction {
                true_count,
                position_count,
            }) => (true_count, position_count),
            ref other => panic!("a count accumulator: {other:?}"),
        })
        .collect();
    assert_eq!(complete, BTreeSet::from([(1, 3), (2, 3)]));
    assert!(count
        .ids()
        .filter(|state| is_decided(&count, *state))
        .all(|state| count.outgoing(state).is_empty()));

    let weighted = built(&world, "Weighted");
    let sums = distinct(
        weighted
            .states
            .iter()
            .filter(|key| key.monitor == Some(MonitorState::Fraction { remaining: 0 }))
            .map(|key| match &key.accumulator {
                Some(Accumulator::WeightedFraction {
                    true_sum,
                    total_sum,
                }) => (true_sum.clone(), total_sum.clone()),
                other => panic!("a weighted accumulator: {other:?}"),
            })
            .collect(),
    );
    assert!(
        sums.contains(&(boxed(ratio(0, 1)), boxed(ratio(1, 1)))),
        "{sums:?}"
    );
    assert!(
        sums.contains(&(boxed(ratio(3, 1)), boxed(ratio(4, 1)))),
        "{sums:?}"
    );

    // `within 1` ends the window after one step: a measure activated at
    // position 1 and not ended is censored.
    let short = built(&world, "Short");
    let censored: Vec<_> = short
        .states
        .iter()
        .filter(|key| {
            matches!(
                key.monitor,
                Some(MonitorState::Measure {
                    phase: MeasurePhase::Censored,
                    ..
                })
            )
        })
        .collect();
    assert!(!censored.is_empty());
    for key in censored {
        assert_eq!(
            key.accumulator,
            Some(Accumulator::Steps {
                activated: true,
                amount: Amount::Censored
            })
        );
    }
}

/// The explored prefix and the solver's completion of a build whose successor
/// `max_states` denied.
fn partial(result: Result<ProbBuild, ProductRefusal>) -> (ProbProduct, ProbProduct) {
    match result {
        Ok(ProbBuild::Partial {
            product,
            lower_product,
        }) => (product, lower_product),
        other => panic!("expected a partial product: {other:?}"),
    }
}

/// FR-196 "The partial product": no edge of the prefix leaves it, and the
/// completion keeps the prefix's states and edges, adds one rejecting state
/// and sends each omitted edge to it with no row renormalized, each row
/// staying together in source order. The added state of an exact-only form
/// (no monitor) is absorbing by one probability-1 terminal stutter to itself;
/// that of a monitored form has no edge.
fn assert_completion(product: &ProbProduct, lower: &ProbProduct) {
    let (states, edges) = (product.states.len(), product.edges.len());
    assert!(product
        .edges
        .iter()
        .all(|edge| edge.from.index() < states && edge.to.index() < states));
    assert_eq!(lower.states.len(), states + 1);
    assert_eq!(lower.states[..states], product.states[..]);
    assert!(lower
        .decided
        .iter()
        .any(|(state, verdict)| state.index() == states && *verdict == MonitorVerdict::Reject));
    assert!(lower.edges.len() > edges, "an edge was omitted");
    let (sink, prefix): (Vec<_>, Vec<_>) = lower
        .edges
        .iter()
        .partition(|edge| edge.from.index() == states);
    if lower.states[states].monitor.is_none() {
        let [stutter] = sink[..] else {
            panic!("the exact-only added state has one stutter: {sink:?}");
        };
        assert!(matches!(stutter.choice, ProductAction::TerminalStutter));
        assert_eq!(
            (stutter.to.index(), stutter.probability.clone()),
            (states, boxed(ratio(1, 1)))
        );
        assert!(stutter.rewards.is_empty(), "the stutter carries no reward");
    } else {
        assert!(sink.is_empty(), "the monitored added state has no edge");
    }
    let (omitted, kept): (Vec<&ProbEdge>, Vec<&ProbEdge>) = prefix
        .into_iter()
        .partition(|edge| edge.to.index() == states);
    assert_eq!(format!("{kept:?}"), format!("{:?}", product.edges));
    for (kept_edge, original_edge) in kept.into_iter().zip(&product.edges) {
        let mut kept_payload = String::new();
        let mut original_payload = String::new();
        edge_lines(&mut kept_payload, kept_edge);
        edge_lines(&mut original_payload, original_edge);
        assert_eq!(kept_payload, original_payload);
    }
    assert!(!omitted.is_empty(), "an edge was omitted");
    assert!(
        lower
            .edges
            .windows(2)
            .all(|pair| pair[0].from <= pair[1].from),
        "the edges are ordered by source"
    );
    // A DTMC row is a state's; an MDP row is one action's of a state.
    let row = |edge: &ProbEdge| {
        let action = (lower.kind == ProductKind::Mdp).then(|| format!("{:?}", edge.choice));
        (edge.from, action)
    };
    let mut seen = BTreeSet::new();
    for run in lower.edges.chunk_by(|left, right| row(left) == row(right)) {
        let mass = run.iter().fold(ratio(0, 1), |mass, edge| {
            fixture_add(&mass, &edge.probability)
        });
        assert_eq!(mass, ratio(1, 1), "row {:?}", row(&run[0]));
        assert!(seen.insert(row(&run[0])), "a row is split: {:?}", run[0]);
    }
}

/// Checks FR-196 "Behavior": reaching `max_transitions` or
/// `max_automaton_states`, an initial state's key past `max_states`, or a
/// cancellation stops the build and names it; a successor key past
/// `max_states` leaves the explored prefix as a partial product.
#[trace("TC-631")]
#[test]
fn a_budget_or_a_cancellation_stops_the_build() {
    let world = World::new(&prob_world::no_fault(NO_FAULT));
    let stopped = |limits: ModelCheckLimits| match build_product(
        world.request("NoFault", limits),
        &item_exec(&ExactProbLimits::default()),
        &Cancel::new(),
        crate::prob_world::native_operations::NativeProbabilityOperations,
    ) {
        Err(ProductRefusal::Stopped(stop)) => stop,
        other => panic!("expected a stop: {other:?}"),
    };
    let defaults = ModelCheckLimits::default();
    let states = |max_states| ModelCheckLimits {
        limits: ExplorationLimits {
            max_states,
            ..defaults.limits
        },
        ..defaults
    };
    let (product, lower) = partial(build_product(
        world.request("NoFault", states(5)),
        &item_exec(&ExactProbLimits::default()),
        &Cancel::new(),
        crate::prob_world::native_operations::NativeProbabilityOperations,
    ));
    assert_eq!(product.states.len(), 5);
    // The rejecting state and four positions fit. The fourth position's
    // healthy successor is denied; its faulty one reuses the rejecting state.
    assert_eq!((product.edges.len(), lower.edges.len()), (7, 8));
    assert_completion(&product, &lower);
    // Two live objects are two initial keys: the second has no state to give.
    let pair = World::with_objects(&prob_world::process(BINDINGS), &["p", "q"]);
    let initial_stop = match build_product(
        pair.request("Terminates", states(1)),
        &item_exec(&ExactProbLimits::default()),
        &Cancel::new(),
        crate::prob_world::native_operations::NativeProbabilityOperations,
    ) {
        Err(ProductRefusal::Stopped(stop)) => stop,
        other => panic!("expected a stop: {other:?}"),
    };
    assert_eq!(
        initial_stop,
        ProductStop::Limit {
            limit: ModelCheckLimit::ExactProbMaxStates,
            value: 1
        }
    );
    let ProductStop::Limit { limit, value } = initial_stop else {
        unreachable!("matched above");
    };
    assert_eq!((limit.setting(), value), ("exact_prob.max_states", 1));
    assert_eq!(
        stopped(ModelCheckLimits {
            limits: ExplorationLimits {
                max_transitions: 3,
                ..defaults.limits
            },
            ..defaults
        }),
        ProductStop::Limit {
            limit: ModelCheckLimit::ExactProbMaxTransitions,
            value: 3
        }
    );
    assert_eq!(
        stopped(ModelCheckLimits {
            max_automaton_states: 2,
            ..defaults
        }),
        ProductStop::Limit {
            limit: ModelCheckLimit::ExactProbMaxAutomatonStates,
            value: 2
        }
    );
    let setting_of = |limits: ModelCheckLimits| match stopped(limits) {
        ProductStop::Limit { limit, value } => (limit.setting(), value),
        other => panic!("expected a limit stop: {other:?}"),
    };
    assert_eq!(
        setting_of(ModelCheckLimits {
            limits: ExplorationLimits {
                max_transitions: 3,
                ..defaults.limits
            },
            ..defaults
        }),
        ("exact_prob.max_transitions", 3)
    );
    assert_eq!(
        setting_of(ModelCheckLimits {
            max_automaton_states: 2,
            ..defaults
        }),
        ("exact_prob.max_automaton_states", 2)
    );
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let root = TestRoot::with_cancel(&cancel);
    let item = ItemExec::new(
        root.exec(),
        ExactProbLimits::default().max_state_edge_visits,
    );
    assert!(matches!(
        build_product(
            world.request("NoFault", defaults),
            &item,
            &cancel,
            crate::prob_world::native_operations::NativeProbabilityOperations
        ),
        Err(ProductRefusal::Stopped(ProductStop::Cancelled(
            CancelCause::Requested
        )))
    ));
}

const NEGOTIATED: &str = "probabilistic Seeded using ev on M over (p: M::Proc) under Even \
     on origin with alpha 0.01, beta 0.01, indifference 0.002 \
     { probability >= 0.9 [ always[0,3] holds(not p.done) ] }\n\
     probabilistic Reached using inf on M over (p: M::Proc) under Even \
     on origin with alpha 0.01, beta 0.01, indifference 0.002 \
     { probability >= 0.9 [ eventually holds(p.done) ] }\n\
     probabilistic Anywhere using ev on M over (p: M::Proc) under every scheduler \
     on origin with alpha 0.01, beta 0.01, indifference 0.002 \
     { probability >= 0.9 [ always[0,3] holds(not p.done) ] }\n\
     probabilistic Unseeded using ev on M over (p: M::Proc) under Even on origin \
     { probability >= 0.9 [ always[0,3] holds(not p.done) ] }";

/// FR-195-AC-4 (TC-630 step 4): a claim only exact evidence decides is
/// refused at negotiation, before any sample, with the cause that names why:
/// `EveryScheduler` for `FairTerminates`, `ExactOnlyForm` for an
/// expected-reward claim under a workload, `MissingConfidence` for a bounded
/// event with no confidence parameters; a statistical claim passes.
#[trace("TC-630", "FR-195-AC-4")]
#[test]
fn statistical_evidence_is_refused_for_a_claim_only_exact_evidence_decides() {
    use fsl_analyze::statistical::require_statistical;
    use fsl_replay::statistical::StatisticalRefusal;

    let process = World::new(&prob_world::process(&format!("{REACH}\n{NEGOTIATED}")));
    let verdict = |claim: &str| require_statistical(process.claim(claim));
    // The gate refuses exactly the claims `exact_only` marks.
    for name in [
        "FairTerminates",
        "Terminates",
        "Anywhere",
        "Reached",
        "Unless",
        "Unseeded",
        "Seeded",
    ] {
        assert_eq!(
            verdict(name).is_err(),
            fsl_semantics::check::claim_exact_only(process.claim(name).claim()),
            "{name}"
        );
    }
    assert!(matches!(
        verdict("FairTerminates"),
        Err(StatisticalRefusal::EveryScheduler)
    ));
    assert!(matches!(
        verdict("Terminates"),
        Err(StatisticalRefusal::EveryScheduler)
    ));
    assert!(matches!(
        verdict("Anywhere"),
        Err(StatisticalRefusal::EveryScheduler)
    ));
    // A form only EN-5 decides is refused whatever its scheduler and
    // confidence say.
    assert!(matches!(
        verdict("Reached"),
        Err(StatisticalRefusal::ExactOnlyForm)
    ));
    assert!(matches!(
        verdict("Unless"),
        Err(StatisticalRefusal::ExactOnlyForm)
    ));
    assert!(matches!(
        verdict("Unseeded"),
        Err(StatisticalRefusal::MissingConfidence)
    ));
    assert!(matches!(verdict("Seeded"), Ok(())));

    let link = World::new(&prob_world::link(COST));
    assert!(matches!(
        require_statistical(link.claim("Cost")),
        Err(StatisticalRefusal::ExactOnlyForm)
    ));
}

const ACTIVATED_AT_TERMINAL: &str = "probabilistic Late using ev on M over (m: M::Msg) under Even \
     on origin { probability >= 0.5 [ steps from holds(m.delivered) \
     until holds(not m.delivered) within 4 <= 10 ] }";

const HORIZON: &str =
    "probabilistic Idle using ev on M over (s: M::Server) under Steady on origin \
     { probability >= 0.5 [ steps from holds(s.phase = 1 and s.attempts = 2) \
     until holds(s.phase = 2) within 3 <= 5 ] }\n\
     probabilistic Source using ev on M over (s: M::Server) under Steady on origin \
     { probability >= 0.5 [ fraction holds(s.phase = 0) over [0, 2] >= rational(1, 2) ] }";

/// Checks FR-196 "Behavior" (TC-631): a `steps` measure whose `A` never holds ends
/// every path at `Measure{remaining: 0, phase: Unactivated}` with accumulator
/// `Steps{activated: false, amount: 0}`, decided and not expanded; a `steps`
/// measure activated at a terminal model state counts each stutter step up to
/// its horizon; a fraction reads its predicate at the position the step
/// leaves, not at the position it reaches.
#[trace("TC-631")]
#[test]
fn an_unactivated_measure_ends_decided_and_a_fraction_reads_the_source() {
    let world = World::new(&prob_world::service(HORIZON));
    let idle = built(&world, "Idle");
    let ended: Vec<_> = idle
        .states
        .iter()
        .filter(|key| key.monitor.is_some_and(MonitorState::is_decided))
        .collect();
    assert!(!ended.is_empty());
    for key in ended {
        assert_eq!(
            key.monitor,
            Some(MonitorState::Measure {
                remaining: 0,
                phase: MeasurePhase::Unactivated
            })
        );
        assert_eq!(
            key.accumulator,
            Some(Accumulator::Steps {
                activated: false,
                amount: Amount::Exact(boxed(ratio(0, 1)))
            })
        );
    }
    // Every path ends there, and a decided state is not expanded.
    for state in idle.ids() {
        assert_eq!(
            idle.outgoing(state).is_empty(),
            is_decided(&idle, state),
            "{:?}",
            idle.states[state.index()]
        );
    }

    // Idle holds only at the first position; the positions reached never do.
    let source = built(&world, "Source");
    let complete = distinct(
        source
            .states
            .iter()
            .filter(|key| key.monitor == Some(MonitorState::Fraction { remaining: 0 }))
            .map(|key| match key.accumulator {
                Some(Accumulator::CountFraction {
                    true_count,
                    position_count,
                }) => (true_count, position_count),
                ref other => panic!("a count accumulator: {other:?}"),
            })
            .collect(),
    );
    assert_eq!(complete, [(1, 3)]);

    // `Late` activates where the message is delivered, a terminal model
    // state: each stutter step from there adds one step until the window
    // ends censored.
    let late = World::new(&prob_world::link(ACTIVATED_AT_TERMINAL));
    let product = built(&late, "Late");
    let steps = |state: ProbStateId| match &product.states[state.index()] {
        ProbKey {
            monitor: Some(MonitorState::Measure { remaining, .. }),
            accumulator: Some(Accumulator::Steps { activated, amount }),
            ..
        } => (*remaining, *activated, amount.clone()),
        other => panic!("a steps measure: {other:?}"),
    };
    let activated_terminal: Vec<ProbStateId> = product
        .edges
        .iter()
        .filter(|edge| matches!(edge.choice, ProductAction::TerminalStutter))
        .map(|edge| edge.from)
        .filter(|state| {
            let (_, activated, amount) = steps(*state);
            activated && amount == Amount::Exact(boxed(ratio(0, 1)))
        })
        .collect();
    assert!(!activated_terminal.is_empty());
    for start in activated_terminal {
        let mut chain = vec![steps(start)];
        let mut at = start;
        while let [edge] = product.outgoing(at) {
            assert!(matches!(edge.choice, ProductAction::TerminalStutter));
            at = edge.to;
            chain.push(steps(at));
        }
        let remaining = chain[0].0;
        let expected: Vec<_> = (0..=remaining)
            .map(|taken| {
                let amount = if taken == remaining {
                    Amount::Censored
                } else {
                    Amount::Exact(boxed(ratio(i64::try_from(taken).expect("small"), 1)))
                };
                (remaining - taken, true, amount)
            })
            .collect();
        assert_eq!(chain, expected);
    }
}

const LOOSE_COST: &str = "reward cost on Node::tick = 2;\n\
     probabilistic Cost using ev on M over (n: M::Node) under every scheduler on origin \
     { probability >= 0.5 [ accumulate cost from holds(n.healthy) \
     until holds(not n.healthy) within 3 >= 5 ] }";

/// Checks FR-196 "Behavior", SCH-2: a draw with several post-states advances the
/// accumulator once, at the resolution, with the draw's rewards; the edge
/// that took the draw carries them, and the resolution edges carry every
/// reward at 0.
#[trace("TC-631")]
#[test]
fn a_resolution_advances_the_accumulator_with_the_draws_rewards() {
    let world = World::new(&prob_world::health(
        "self.healthy = (pre(self.healthy) and not fault)",
        "true: 1, false: 9999999",
        true,
        LOOSE_COST,
    ));
    let product = built(&world, "Cost");
    let held = distinct(
        product
            .states
            .iter()
            .filter(|key| key.monitor.is_some_and(MonitorState::is_decided))
            .filter_map(|key| match &key.accumulator {
                Some(Accumulator::Reward { amount, .. }) => Some(amount.clone()),
                _ => None,
            })
            .collect(),
    );
    // A fault at the first tick ends at 2, at the second at 4; a third tick
    // without a fault is above 5.
    for value in [2, 4] {
        assert!(
            held.contains(&Amount::Exact(boxed(ratio(value, 1)))),
            "{value}: {held:?}"
        );
    }
    let cost = |edge: &ProbEdge| {
        let [(name, value)] = &edge.rewards[..] else {
            panic!("one reward: {:?}", edge.rewards);
        };
        assert_eq!(name.as_str(), "cost");
        integer_of(value)
    };
    let mut draws = 0;
    for edge in &product.edges {
        match &edge.choice {
            ProductAction::Identity(_) => {
                draws += 1;
                assert_eq!(cost(edge), 2);
            }
            ProductAction::PostState(_) => assert_eq!(cost(edge), 0),
            ProductAction::TerminalStutter => {}
            other => panic!("an untimed product has no digital action: {other:?}"),
        }
    }
    assert!(draws > 0);
}

const BINDINGS: &str = "probabilistic Terminates using inf on M over (p: M::Proc) \
     under every scheduler on origin \
     { probability >= 0.99 [ eventually holds(p.done) ] }";

/// Checks FR-196-AC-10 (TC-631): over a population of two live objects, a
/// claim `over` the object type builds two initial product states for the
/// subject's one initial state, one per binding; the same model state under
/// the same monitor state and the two bindings is two product states whose
/// keys differ in `binding`, and the two have different labels.
#[trace("TC-631", "FR-196-AC-10")]
#[test]
fn each_over_binding_has_its_own_states() {
    let world = World::with_objects(&prob_world::process(BINDINGS), &["p", "q"]);
    let product = built(&world, "Terminates");
    let [(initial_a, first, a), (initial_b, second, b)] = &product.initial[..] else {
        panic!("one initial state per binding: {:?}", product.initial);
    };
    assert_eq!(initial_a, initial_b, "both start at the one initial state");
    assert_ne!(a, b);
    assert!(first.is_some() && second.is_some() && first != second);
    assert_eq!(product.states[a.index()].binding, *first);
    assert_eq!(product.states[b.index()].binding, *second);
    let (x, y) = (&product.states[a.index()], &product.states[b.index()]);
    assert_eq!((&x.model, &x.monitor), (&y.model, &y.monitor));
    assert_ne!(x, y);
    // One model state, two readings: where `p` is done and `q` is not.
    let differing = product.ids().any(|left| {
        product.ids().any(|right| {
            let (x, y) = (
                &product.states[left.index()],
                &product.states[right.index()],
            );
            x.model == y.model
                && x.monitor == y.monitor
                && x.binding != y.binding
                && x != y
                && product.labels[left.index()] != product.labels[right.index()]
        })
    });
    assert!(differing);
}

/// FR-196-AC-10 (TC-631): each of two subject initial states is represented
/// once per live binding, and equal model and monitor states under those
/// bindings have different product keys.
#[trace("TC-631", "FR-196-AC-10")]
#[test]
fn each_over_binding_has_its_own_initial_for_every_subject_initial() {
    let model = prob_world::process(BINDINGS);
    let world = World::with_object_initials(
        &model,
        &["p", "q"],
        &[
            serde_json::json!({"done": {"boolean": true}}),
            serde_json::json!({"done": {"boolean": true}}),
        ],
    );
    let product = built(&world, "Terminates");

    assert_eq!(product.initial.len(), 4, "two bindings per subject initial");
    for subject_initial in [0, 1] {
        let entries: Vec<_> = product
            .initial
            .iter()
            .filter(|(initial, _, _)| *initial == subject_initial)
            .collect();
        let [(left_initial, left_binding, left_state), (right_initial, right_binding, right_state)] =
            entries.as_slice()
        else {
            panic!("two binding initials for subject state {subject_initial}: {entries:?}");
        };
        assert_eq!(*left_initial, *right_initial);
        let (Some(left_binding), Some(right_binding)) = (left_binding, right_binding) else {
            panic!("each initial carries its over binding: {entries:?}");
        };
        assert_ne!(left_binding, right_binding);

        let (left_key, right_key) = (
            &product.states[left_state.index()],
            &product.states[right_state.index()],
        );
        assert_eq!(
            (&left_key.model, &left_key.monitor),
            (&right_key.model, &right_key.monitor)
        );
        assert_eq!(left_key.binding.as_ref(), Some(left_binding));
        assert_eq!(right_key.binding.as_ref(), Some(right_binding));
        assert_ne!(left_key, right_key, "binding changes the product key");
    }
}

/// FR-203-AC-23: exact reachability checks every admitted product root in both
/// claim directions, including distinct monitor states for the same binding.
#[trace("FR-203-AC-23")]
#[trace("FR-203-AC-26")]
#[test]
fn exact_reachability_accepts_all_product_initial_roots() {
    let claims = "probabilistic Lower using inf on M over (p: M::Proc) under every scheduler on origin { probability >= 0.9 [ eventually holds(true) ] }\n\
         probabilistic Upper using inf on M over (p: M::Proc) under every scheduler on origin { probability <= 0.1 [ eventually holds(false) ] }\n\
         probabilistic Failing using inf on M over (p: M::Proc) under every scheduler on origin { probability >= 0.9 [ eventually holds(false) ] }";
    let model = prob_world::process_coin2(claims);
    let world = World::with_object_initials(
        &model,
        &["p", "q"],
        &[
            serde_json::json!({"done": {"boolean": true}, "stuck": {"boolean": false}}),
            serde_json::json!({"done": {"boolean": true}, "stuck": {"boolean": true}}),
        ],
    );
    let records = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        fsl_analyze::analyze::analyze_items(
            &fsl_analyze::analyze::Engines::fsl().expect("the FSL engine registers"),
            ["Lower", "Upper", "Failing"]
                .into_iter()
                .enumerate()
                .map(|(index, name)| {
                    fsl_analyze::analyze::exact_probabilistic_item(
                        fsl_foundation::RequestIndex::new(index),
                        world.request(name, ModelCheckLimits::default()),
                        crate::route::value_limits(),
                    )
                })
                .collect(),
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    assert!(matches!(
        records[0]
            .terminal()
            .unwrap_or_else(|| panic!("exact item did not settle: {:?}", records[0].settlement))
            .value(),
        fsl_replay::TerminalValue::Proved { .. }
    ));
    assert!(matches!(
        records[1]
            .terminal()
            .unwrap_or_else(|| panic!("exact item did not settle: {:?}", records[1].settlement))
            .value(),
        fsl_replay::TerminalValue::Proved { .. }
    ));
    assert!(
        matches!(
            records[2]
                .terminal()
                .unwrap_or_else(|| panic!("exact item did not settle: {:?}", records[2].settlement))
                .value(),
            fsl_replay::TerminalValue::Refuted
        ),
        "unexpected subsystem result: {:?}",
        records[2].settlement
    );
    let bytes = records[1]
        .terminal()
        .expect("the upper claim settles")
        .exact_certificate_document()
        .expect("accepted claim retains its independently checked document");
    let document = fsl_replay::read_probability_proof_document(
        bytes,
        fsl_replay::ProbabilityDocumentLimits::for_exact(&ExactProbLimits::default()),
        &Cancel::new(),
    )
    .expect("the exact document remains independently readable");
    let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec())
        .expect("the subject admits");
    let claim = world.claim("Upper");
    let over = claim.over().expect("the upper claim binds over objects");
    let filament_exact::ValueType::Reference(object) = over.1 else {
        panic!("object reference binding");
    };
    let fixture = FixtureContext::new();
    let instances = system
        .claim_instances(over.1, fixture.bounds(), fixture.storage())
        .expect("both bindings are admitted");
    assert_eq!(instances.as_slice().len(), 2);
    let mut expected = Vec::new();
    for initial in system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the initial states construct")
    {
        let model_key = system
            .state_key(&initial, Default::default(), &TestRoot::new().exec())
            .expect("the initial state has a canonical key")
            .0;
        for instance in instances.as_slice() {
            let reference =
                prob_world::fixture_written_reference(&system, object, instance, &fixture);
            expected.push(
                fsl_replay::model_state_product_key(Some(&reference), &model_key)
                    .expect("the checker root key admits"),
            );
        }
    }
    assert_eq!(expected.len(), 4, "two bindings per subject initial");
    for root in expected {
        assert!(document
            .document()
            .values
            .iter()
            .any(|row| row.state == root));
    }
}

/// FR-203-AC-24: expected-reward values are retained under every admitted
/// binding and every distinct product initial state, then accepted by replay.
#[trace("FR-203-AC-24")]
#[test]
fn exact_expected_reward_checks_every_product_initial_root() {
    let claims = "probabilistic Lower using inf on M over (p: M::Proc) under every scheduler on origin { expected accumulate cost until holds(p.done) >= rational(0, 1) }\n\
                  probabilistic Upper using inf on M over (p: M::Proc) under every scheduler on origin { expected accumulate cost until holds(p.done) <= rational(1, 1) }";
    let model = prob_world::process_coin2(claims);
    let world = World::with_object_initials(
        &model,
        &["p", "q"],
        &[
            serde_json::json!({"done": {"boolean": true}, "stuck": {"boolean": false}}),
            serde_json::json!({"done": {"boolean": true}, "stuck": {"boolean": true}}),
        ],
    );
    let records = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        fsl_analyze::analyze::analyze_items(
            &fsl_analyze::analyze::Engines::fsl().expect("the FSL engine registers"),
            ["Lower", "Upper"]
                .into_iter()
                .enumerate()
                .map(|(index, name)| {
                    fsl_analyze::analyze::exact_probabilistic_item(
                        fsl_foundation::RequestIndex::new(index),
                        world.request(name, ModelCheckLimits::default()),
                        crate::route::value_limits(),
                    )
                })
                .collect(),
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    for record in &records {
        let terminal = record.terminal();
        assert!(
            matches!(
                terminal.map(|terminal| terminal.value()),
                Some(fsl_replay::TerminalValue::Proved { .. })
            ),
            "unexpected result: {:?}; settlement: {:?}",
            terminal.map(|terminal| terminal.value()),
            record.settlement
        );
    }
    let bytes = records[1]
        .terminal()
        .expect("the upper claim settles")
        .exact_certificate_document()
        .expect("accepted claim retains its independently checked document");
    let document = fsl_replay::read_probability_proof_document(
        bytes,
        fsl_replay::ProbabilityDocumentLimits::for_exact(&ExactProbLimits::default()),
        &Cancel::new(),
    )
    .expect("the exact expected-reward document remains independently readable");
    let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec())
        .expect("the subject admits");
    let claim = world.claim("Upper");
    let over = claim.over().expect("the claim binds over objects");
    let filament_exact::ValueType::Reference(object) = &over.1 else {
        panic!("the binding names an object type");
    };
    let fixture = FixtureContext::new();
    let instances = system
        .claim_instances(over.1, fixture.bounds(), fixture.storage())
        .expect("both bindings admit");
    assert_eq!(instances.as_slice().len(), 2);
    let mut expected = Vec::new();
    for initial in system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the initial states construct")
    {
        let model_key = system
            .state_key(&initial, Default::default(), &TestRoot::new().exec())
            .expect("initial key")
            .0;
        for instance in instances.as_slice() {
            let reference =
                prob_world::fixture_written_reference(&system, object, instance, &fixture);
            expected.push(
                fsl_replay::model_state_product_key(Some(&reference), &model_key)
                    .expect("root key admits"),
            );
        }
    }
    assert_eq!(expected.len(), 4);
    for root in expected {
        assert!(document
            .document()
            .values
            .iter()
            .any(|row| row.state == root));
    }
}

/// FR-203-AC-24: a finite minimum root can prove a lower expected-reward
/// bound even when another admitted root has positive-infinite expectation.
#[trace("FR-203-AC-24", "FR-201-AC-45", "FSpec-FR-412-AC-45")]
#[test]
fn exact_expected_reward_lower_bound_covers_mixed_finite_and_infinite_roots() {
    let claim = "probabilistic Lower using inf on M over (p: M::Proc) under every scheduler on origin { expected accumulate cost until holds(p.done) >= rational(0, 1) }";
    let model = prob_world::process_coin2(claim);
    let finite = serde_json::json!({"done": {"boolean": true}, "stuck": {"boolean": false}});
    let infinite = serde_json::json!({"done": {"boolean": false}, "stuck": {"boolean": true}});
    for (initials, finite_index) in [
        ([finite.clone(), infinite.clone()], 0),
        ([infinite, finite], 1),
    ] {
        let world = World::with_object_initials(&model, &["p"], &initials);
        let record = {
            let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
                fsl_analyze::analyze::DeadlineSupply::Unbounded,
            );
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            let analysis_root = crate::route::TestRoot::new();
            fsl_analyze::analyze::analyze_items(
                &fsl_analyze::analyze::Engines::fsl().expect("the FSL engine registers"),
                vec![fsl_analyze::analyze::exact_probabilistic_item(
                    fsl_foundation::RequestIndex::new(0),
                    world.request("Lower", ModelCheckLimits::default()),
                    crate::route::value_limits(),
                )],
                analysis_root.bounds().cancel(),
                &analysis_root.exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        }
        .remove(0);
        let terminal = record.terminal().unwrap_or_else(|| {
            panic!(
                "the mixed-root claim did not settle: {:?}",
                record.settlement
            )
        });
        assert!(
            matches!(terminal.value(), fsl_replay::TerminalValue::Proved { .. }),
            "unexpected result: {:?}; settlement: {:?}",
            terminal.value(),
            record.settlement
        );
        let bytes = terminal
            .exact_certificate_document()
            .expect("the mixed-root proof retains its independently checked document");
        let document = fsl_replay::read_probability_proof_document(
            bytes,
            fsl_replay::ProbabilityDocumentLimits::for_exact(&ExactProbLimits::default()),
            &Cancel::new(),
        )
        .expect("the mixed-root document remains independently readable");
        let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec())
            .expect("the subject admits");
        let claim = world.claim("Lower");
        let reference = prob_world::fixture_claim_binding(&system, claim)
            .expect("the original over-binding admits")
            .reference;
        let fsl_replay::TerminalValue::Proved {
            basis: fsl_replay::ProofBasis::ExactValue { value, entries, .. },
            ..
        } = terminal.value()
        else {
            panic!(
                "the finite extremum has an exact basis: {:?}",
                terminal.value()
            );
        };
        assert_eq!(value.value(), &ratio(0, 1));
        assert_eq!(
            entries.len(),
            1,
            "only the genuine finite root has a numeric entry"
        );
        assert_eq!(entries[0].initial, finite_index);
        assert_eq!(entries[0].binding.as_ref(), Some(&reference));
        assert!(entries[0].instance.is_none());
        assert!(
            matches!(&entries[0].value, fsl_replay::ExactOrBounds::Exact { value } if value.value() == &ratio(0, 1))
        );
        let mut roots = Vec::new();
        for initial in system
            .try_initial(&mut TestRoot::new().exec())
            .expect("the initial states construct")
        {
            let model_key = system
                .state_key(&initial, Default::default(), &TestRoot::new().exec())
                .expect("the initial state has a canonical key")
                .0;
            let root = fsl_replay::model_state_product_key(Some(&reference), &model_key)
                .expect("the checker root key admits");
            roots.push(root);
        }
        assert_eq!(roots.len(), 2);
        let finite_roots = roots
            .iter()
            .filter(|root| {
                document
                    .document()
                    .values
                    .iter()
                    .any(|row| &row.state == *root)
            })
            .collect::<Vec<_>>();
        let infinite_roots = roots
            .iter()
            .filter(|root| document.positive_infinity_values().contains(*root))
            .collect::<Vec<_>>();
        assert_eq!(finite_roots.len(), 1);
        assert_eq!(infinite_roots.len(), 1);

        let subject = world.checker();
        let identity = claim_identity(world.claim("Lower")).expect("claim identity");
        let claim_rows = world.package.checked().probabilistic_model().claims();
        let limits = fsl_replay::ProbabilityDocumentLimits::for_exact(&ExactProbLimits::default());
        let omitted = fsl_replay::read_probability_proof_document(bytes, limits, &Cancel::new())
            .expect("the genuine proof reads for independent tampering")
            .with_positive_infinity_values(Vec::new());
        let omitted =
            fsl_replay::write_probability_proof_document(&omitted, limits, &Cancel::new())
                .expect("the omitted-marker document has a valid wire shape");
        assert!(matches!(
            subject.check_document_as(
                claim_rows,
                &identity,
                &omitted,
                fsl_replay::CertificateRole::Claim,
                limits,
                &Cancel::new(),
            ),
            Ok(fsl_replay::ExactProbabilityCertificateCheck::Rejected(_))
        ));

        let injected = document.with_positive_infinity_values(vec![(*finite_roots[0]).clone()]);
        let injected =
            fsl_replay::write_probability_proof_document(&injected, limits, &Cancel::new())
                .expect("the injected-marker document has a valid wire shape");
        assert!(matches!(
            subject.check_document_as(
                claim_rows,
                &identity,
                &injected,
                fsl_replay::CertificateRole::Claim,
                limits,
                &Cancel::new(),
            ),
            Ok(fsl_replay::ExactProbabilityCertificateCheck::Rejected(_))
        ));
    }
}

/// FR-203-AC-25: each admitted product root receives its exact long-run value,
/// and the checker settles lower and upper directions across both roots.
#[trace("FR-203-AC-25")]
#[test]
fn exact_long_run_fraction_checks_every_product_initial_root() {
    let claims = "probabilistic Lower using ev on M over (s: M::Server) under Steady on origin { long_run_fraction holds(s.phase = 0) >= rational(1, 100) }\n\
                  probabilistic Upper using ev on M over (s: M::Server) under Steady on origin { long_run_fraction holds(s.phase = 0) <= rational(99, 100) }";
    let model = prob_world::service(claims);
    let world = World::with_object_initials(
        &model,
        &["s"],
        &[
            serde_json::json!({"phase": {"integer": "0"}, "attempts": {"integer": "0"}}),
            serde_json::json!({"phase": {"integer": "1"}, "attempts": {"integer": "0"}}),
        ],
    );
    let records = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        fsl_analyze::analyze::analyze_items(
            &fsl_analyze::analyze::Engines::fsl().expect("the FSL engine registers"),
            ["Lower", "Upper"]
                .into_iter()
                .enumerate()
                .map(|(index, name)| {
                    fsl_analyze::analyze::exact_probabilistic_item(
                        fsl_foundation::RequestIndex::new(index),
                        world.request(name, ModelCheckLimits::default()),
                        crate::route::value_limits(),
                    )
                })
                .collect(),
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    for record in &records {
        assert!(
            matches!(
                record.terminal().expect("the exact item settles").value(),
                fsl_replay::TerminalValue::Proved { .. }
            ),
            "unexpected result: {:?}; settlement: {:?}",
            record.terminal().map(|t| t.value()),
            record.settlement
        );
    }
    let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec())
        .expect("the subject admits");
    let binding = crate::prob_world::fixture_claim_binding(&system, world.claim("Upper"));
    let reference = binding.as_ref().map(|binding| &binding.reference);
    let mut roots = Vec::new();
    for initial in system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the initial states construct")
    {
        let model_key = system
            .state_key(&initial, Default::default(), &TestRoot::new().exec())
            .expect("the initial state has a canonical key")
            .0;
        let root = fsl_replay::model_state_product_key(reference, &model_key)
            .expect("the checker root key admits");
        roots.push(root);
    }
    for record in &records {
        let bytes = record
            .terminal()
            .expect("the exact long-run claim settles")
            .exact_certificate_document()
            .expect("the accepted claim retains its independently checked document");
        let document = fsl_replay::read_long_run_probability_certificate(
            bytes,
            fsl_replay::ProbabilityDocumentLimits::for_exact(&ExactProbLimits::default()),
            &Cancel::new(),
        )
        .expect("the exact long-run document remains independently readable");
        for root in &roots {
            assert!(document.values.iter().any(|row| row.state == *root));
        }
    }
}

/// Checks FR-196 "Behavior": a build of exactly its size completes, one state
/// fewer leaves a partial product of that many states, and one edge fewer stops
/// the build.
#[trace("TC-631")]
#[test]
fn a_budget_equal_to_the_product_size_completes() {
    let world = World::new(&prob_world::no_fault(NO_FAULT));
    let product = built(&world, "NoFault");
    let (states, edges) = (product.states.len(), product.edges.len());
    assert_eq!((states, edges), (1002, 2000));
    let defaults = ModelCheckLimits::default();
    let with = |max_states, max_transitions| ModelCheckLimits {
        limits: ExplorationLimits {
            max_states,
            max_transitions,
        },
        ..defaults
    };
    let ran = |limits| {
        build_product(
            world.request("NoFault", limits),
            &item_exec(&ExactProbLimits::default()),
            &Cancel::new(),
            crate::prob_world::native_operations::NativeProbabilityOperations,
        )
    };
    assert!(matches!(ran(with(states, edges)), Ok(ProbBuild::Built(_))));
    let (prefix, lower) = partial(ran(with(states - 1, edges)));
    assert_eq!(prefix.states.len(), states - 1);
    assert_eq!(prefix.states[..], product.states[..states - 1]);
    // Every state that has an edge is admitted, so the completion holds all of
    // them and only those into the denied state are omitted.
    assert_eq!(lower.edges.len(), edges);
    assert_completion(&prefix, &lower);
    assert!(matches!(
        ran(with(states, edges - 1)),
        Err(ProductRefusal::Stopped(ProductStop::Limit {
            limit: ModelCheckLimit::ExactProbMaxTransitions,
            ..
        }))
    ));
}

/// TC-631: an unbounded exact claim retains real None monitor and accumulator
/// members in its key; exhausting the state budget keeps the complete initial
/// key alone and manufactures no truncated or default key. This does not cover FR-196-AC-9's
/// timed-key clock/deadline retention or malformed-key admission negatives.
#[trace("TC-631")]
#[test]
fn exact_unbounded_keys_keep_none_and_a_state_budget_keeps_only_complete_keys() {
    let world = World::new(&prob_world::process(REACH));
    let product = built(&world, "Terminates");
    let initial = &product.states[start(&product).index()];
    assert_eq!(initial.monitor, None);
    assert_eq!(initial.accumulator, None);

    let limits = ModelCheckLimits {
        limits: ExplorationLimits {
            max_states: 1,
            ..ModelCheckLimits::default().limits
        },
        ..ModelCheckLimits::default()
    };
    let (prefix, lower) = partial(build_product(
        world.request("Terminates", limits),
        &item_exec(&ExactProbLimits::default()),
        &Cancel::new(),
        crate::prob_world::native_operations::NativeProbabilityOperations,
    ));
    assert_eq!(prefix.states, std::slice::from_ref(initial));
    // The completion has every edge of the initial state, those to a denied
    // successor redirected, and the added state's own stutter.
    assert_eq!(
        lower.edges.len(),
        product.outgoing(start(&product)).len() + 1
    );
    assert_completion(&prefix, &lower);
}

/// FR-196-AC-17: the admitted event-position profile builds its formula
/// monitor into EN-5's bounded product. A raw model self-cycle at the first
/// loss therefore has a distinct remaining-horizon key, while the exact
/// eventual and always values match their independent finite-horizon cases.
#[trace("TC-631", "FR-196-AC-17", "FR-196-AC-9", "FR-201-AC-11")]
#[test]
fn bounded_event_position_formulas_use_formula_keys_and_exact_extrema() {
    use base64::Engine as _;
    use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
    use fsl_foundation::RequestIndex;
    use fsl_replay::{ModelCheckLimits, ProofBasis, TerminalValue};

    let eventual = World::new(&prob_world::Model {
        package: "test/bounded-event-position",
        object: "T",
        population: "ts",
        key: "x",
        integers: vec![],
        fields: vec![("delivered", prob_world::BOOLEAN.into())],
        operations: vec![prob_world::Operation {
            name: "step",
            parameters: vec![("outcome", prob_world::BOOLEAN.into())],
            modifies: vec!["delivered"],
            deletes: false,
        }],
        body: "pre Active using v on M::T::step { not self.delivered }\n\
               post Stepped using v on M::T::step { self.delivered = outcome }\n\
               random T::step(outcome) ~ { true: 1, false: 1 };\n\
               terminal Done using v on M when { self.delivered };\n\
               workload Steady on M { weight T::step = 1; }\n\
               probabilistic WithinTwo using ev on M over (t: M::T) under Steady on origin { probability >= rational(3, 4) [ eventually[0, 2] holds(t.delivered) ] }"
            .to_owned(),
        initial: serde_json::json!({"delivered": {"boolean": false}}),
    });
    let product = built(&eventual, "WithinTwo");
    let initial_id = start(&product);
    let initial = &product.states[initial_id.index()];
    assert!(matches!(
        initial.monitor,
        Some(MonitorState::Formula(FormulaState::Running(_)))
    ));
    let loss = product
        .outgoing(initial_id)
        .iter()
        .find(|edge| product.states[edge.to.index()].model == initial.model)
        .expect("the undelivered half-probability branch returns to the same model state");
    assert_eq!(loss.probability.as_ref(), &ratio(1, 2));
    let one_loss = &product.states[loss.to.index()];
    assert_ne!(
        initial, one_loss,
        "remaining horizon is part of the full key"
    );
    assert_ne!(initial.monitor, one_loss.monitor);
    assert!(matches!(
        one_loss.monitor,
        Some(MonitorState::Formula(FormulaState::Running(_)))
    ));

    let always = World::new(&prob_world::Model {
        package: "test/bounded-always",
        object: "T",
        population: "ts",
        key: "x",
        integers: vec![("Phase", 0, 2)],
        fields: vec![
            ("phase", "ix://test/bounded-always/Phase".into()),
            ("p", prob_world::BOOLEAN.into()),
        ],
        operations: vec![
            prob_world::Operation {
                name: "a",
                parameters: vec![("outcome", prob_world::BOOLEAN.into())],
                modifies: vec!["phase", "p"],
                deletes: false,
            },
            prob_world::Operation {
                name: "b",
                parameters: vec![("outcome", prob_world::BOOLEAN.into())],
                modifies: vec!["phase", "p"],
                deletes: false,
            },
            prob_world::Operation {
                name: "recover",
                parameters: vec![],
                modifies: vec!["phase", "p"],
                deletes: false,
            },
        ],
        body: "pre A using v on M::T::a { self.phase = 0 }\n\
               post ADone using v on M::T::a { (outcome and self.phase = 1 and self.p = true) or (not outcome and self.phase = 2 and self.p = false) }\n\
               pre B using v on M::T::b { self.phase = 0 }\n\
               post BDone using v on M::T::b { (outcome and self.phase = 1 and self.p = true) or (not outcome and self.phase = 2 and self.p = false) }\n\
               pre Recover using v on M::T::recover { self.phase = 2 }\n\
               post Recovered using v on M::T::recover { self.phase = 1 and self.p = true }\n\
               random T::a(outcome) ~ { true: 1, false: 3 };\n\
               random T::b(outcome) ~ { true: 3, false: 1 };\n\
               terminal Done using v on M when { self.phase = 1 };\n\
               probabilistic Minimum using ev on M over (t: M::T) under every scheduler on origin { probability >= rational(1, 4) [ always[0, 1] holds(t.p) ] }\n\
               probabilistic Maximum using ev on M over (t: M::T) under every scheduler on origin { probability <= rational(3, 4) [ always[0, 1] holds(t.p) ] }"
            .to_owned(),
        initial: serde_json::json!({
            "phase": {"integer": "0"},
            "p": {"boolean": true},
        }),
    });

    let engines = Engines::fsl().expect("exact EN-5 is registered");
    let exact_value = |world: &World, name: &str| {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let item = exact_probabilistic_item(
            RequestIndex::new(0),
            world.request(name, ModelCheckLimits::default()),
            crate::route::value_limits(),
        );
        let mut records = {
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            let analysis_root = crate::route::TestRoot::new();
            analyze_items(
                &engines,
                vec![item],
                analysis_root.bounds().cancel(),
                &analysis_root.exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        };
        assert_eq!(records.len(), 1);
        let record = records.remove(0);
        let terminal = record.terminal().expect("exact analysis settles");
        let TerminalValue::Proved {
            basis: ProofBasis::ExactValue { value, .. },
            ..
        } = terminal.value()
        else {
            panic!(
                "{name} is proved with an exact formula value: {:?}",
                terminal.value()
            );
        };
        value.value().fixture_copy()
    };
    assert_eq!(exact_value(&eventual, "WithinTwo"), ratio(3, 4));
    assert_eq!(exact_value(&always, "Minimum"), ratio(1, 4));
    assert_eq!(exact_value(&always, "Maximum"), ratio(3, 4));

    let record = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &engines,
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                eventual.request("WithinTwo", ModelCheckLimits::default()),
                crate::route::value_limits(),
            )],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    let certificate = record
        .terminal()
        .expect("the bounded exact document settles")
        .exact_certificate_document()
        .expect("the checker accepts the formula-key document");
    let original: serde_json::Value =
        serde_json::from_slice(certificate).expect("canonical formula document");
    let limits = fsl_replay::ProbabilityDocumentLimits::for_exact(&ExactProbLimits::default());
    let claim = eventual.claim("WithinTwo");
    let identity = claim_identity(claim).expect("claim identity");
    let typed = fsl_replay::ExactProbabilityCertificate {
        values: fsl_replay::read_probability_certificate(certificate, limits, &Cancel::new())
            .expect("admit the original wire values")
            .values,
    };
    let with_rows = |bytes: &[u8], rows: &fsl_replay::ExactProbabilityCertificate| {
        eventual.checker().check_exact_claim_with_rows(
            eventual.package.checked().probabilistic_model().claims(),
            &identity,
            bytes,
            rows,
            limits,
            &Cancel::new(),
        )
    };
    assert!(matches!(
        with_rows(certificate, &typed),
        Ok(fsl_replay::ExactProbabilityCertificateCheck::Accepted(_))
    ));
    let mut altered = original.clone();
    assert!(!altered["objective"]["targets"]
        .as_array()
        .unwrap()
        .is_empty());
    altered["objective"]["targets"] = serde_json::json!([]);
    assert!(matches!(
        with_rows(&serde_json::to_vec(&altered).unwrap(), &typed),
        Err(fsl_replay::ProbabilityDocumentError::ObjectiveMismatch)
    ));
    let mut forged = original.clone();
    let row = forged["values"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| row["value"]["numerator"] == "3" && row["value"]["denominator"] == "4")
        .expect("the initial value is 3/4");
    row["value"] = serde_json::json!({"numerator":"1","denominator":"1"});
    let forged = serde_json::to_vec(&forged).unwrap();
    let matching_forgery = fsl_replay::ExactProbabilityCertificate {
        values: fsl_replay::read_probability_certificate(&forged, limits, &Cancel::new())
            .expect("the forged value is canonical")
            .values,
    };
    for rows in [&typed, &matching_forgery] {
        assert!(matches!(
            with_rows(&forged, rows),
            Ok(fsl_replay::ExactProbabilityCertificateCheck::Rejected(
                fsl_replay::ProbabilityCertificateRejection {
                    rule: fsl_replay::ProbabilityCertificateRule::InequalityFails,
                    ..
                }
            ))
        ));
    }
    let checked = |document: &serde_json::Value| {
        eventual.checker().check_document(
            eventual.package.checked().probabilistic_model().claims(),
            &identity,
            &serde_json::to_vec(document).expect("canonical document bytes"),
            limits,
            &Cancel::new(),
        )
    };
    let sort_value_rows = |document: &mut serde_json::Value| {
        document["values"]
            .as_array_mut()
            .unwrap()
            .sort_by(|left, right| {
                base64::engine::general_purpose::URL_SAFE_NO_PAD
                    .decode(left["state"].as_str().unwrap())
                    .unwrap()
                    .cmp(
                        &base64::engine::general_purpose::URL_SAFE_NO_PAD
                            .decode(right["state"].as_str().unwrap())
                            .unwrap(),
                    )
            });
    };
    let formula_row = original["values"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| {
            let key = serde_json::from_slice::<serde_json::Value>(
                &base64::engine::general_purpose::URL_SAFE_NO_PAD
                    .decode(row["state"].as_str().unwrap())
                    .unwrap(),
            )
            .unwrap();
            key[5][0] == "formula"
        })
        .expect("a canonical formula monitor key");
    let original_key = serde_json::from_slice::<serde_json::Value>(
        &base64::engine::general_purpose::URL_SAFE_NO_PAD
            .decode(formula_row["state"].as_str().unwrap())
            .unwrap(),
    )
    .unwrap();
    for name in ["invalid monitor index", "foreign formula context"] {
        let mut forged = original.clone();
        let row = forged["values"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|row| row["state"] == formula_row["state"])
            .unwrap();
        let mut key = original_key.clone();
        if name == "invalid monitor index" {
            key[5][1][2] = serde_json::json!(["state-index", "999999"]);
        } else {
            let context = key[5][1][1].as_array_mut().expect("four context parts");
            assert_eq!(context.len(), 4);
            context[0] = serde_json::json!("foreign-formula-context");
        }
        row["state"] = serde_json::json!(base64::engine::general_purpose::URL_SAFE_NO_PAD
            .encode(serde_json::to_vec(&key).expect("canonical forged key")));
        sort_value_rows(&mut forged);
        fsl_replay::ProductKeyMembershipProbe::reset();
        let result = checked(&forged);
        assert!(
            matches!(
                &result,
                Ok(fsl_replay::ExactProbabilityCertificateCheck::Rejected(
                    fsl_replay::ProbabilityCertificateRejection {
                        rule: fsl_replay::ProbabilityCertificateRule::Malformed,
                        at: fsl_replay::ProbabilityCertificateLocus::Member("values"),
                    }
                ))
            ),
            "{name} is not a member of the independently reconstructed formula product: {result:?}"
        );
        assert_eq!(
            fsl_replay::ProductKeyMembershipProbe::checks(),
            0,
            "{name} refuses before certificate membership"
        );
    }
    let mut wrong_alternative = original.clone();
    let row = wrong_alternative["values"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| row["state"] == formula_row["state"])
        .unwrap();
    let mut key = original_key;
    key[5] = serde_json::json!(["measure", null, "inactive"]);
    row["state"] = serde_json::json!(base64::engine::general_purpose::URL_SAFE_NO_PAD
        .encode(serde_json::to_vec(&key).expect("canonical wrong-alternative key")));
    sort_value_rows(&mut wrong_alternative);
    let result = checked(&wrong_alternative);
    assert!(
        matches!(
            &result,
            Ok(fsl_replay::ExactProbabilityCertificateCheck::Rejected(
                fsl_replay::ProbabilityCertificateRejection {
                    rule: fsl_replay::ProbabilityCertificateRule::Malformed,
                    at: fsl_replay::ProbabilityCertificateLocus::Member("values"),
                }
            ))
        ),
        "a measure control cannot stand in for the checked formula monitor: {result:?}"
    );
}

/// Observe the real relation and full-target construction boundaries, rather
/// than inferring admission from the final product's size.
#[cfg(feature = "test-support")]
#[trace("TC-631", "FR-203-AC-14")]
#[test]
fn untimed_exact_admits_edges_before_relation_and_target_construction() {
    use fsl_analyze::exact_probabilistic::{
        product_construction_counts, reset_product_construction_counts,
    };
    let world = World::new(&prob_world::health(
        "self.healthy = (pre(self.healthy) and not fault)",
        "true: 1, false: 1",
        false,
        HEALTH,
    ));
    for claim in ["Steadily", "Anyhow"] {
        for max_transitions in [0, 1] {
            reset_product_construction_counts();
            let mut limits = ModelCheckLimits::default();
            limits.limits.max_transitions = max_transitions;
            let result = build_product(
                world.request(claim, limits),
                &item_exec(&ExactProbLimits::default()),
                &Cancel::new(),
                crate::prob_world::native_operations::NativeProbabilityOperations,
            );
            assert!(
                matches!(
                    result,
                    Err(ProductRefusal::Stopped(ProductStop::Limit {
                        limit: ModelCheckLimit::ExactProbMaxTransitions,
                        ..
                    }))
                ),
                "{claim}: {result:?}"
            );
            let counts = product_construction_counts();
            assert_eq!(
                counts.relations,
                usize::from(max_transitions != 0),
                "{claim}"
            );
            assert_eq!(counts.edges, max_transitions, "{claim}");
            assert_eq!(
                counts.targets,
                1 + max_transitions,
                "{claim}: the unpaid target is never materialized"
            );
        }
    }
    // The first two edges are pending-draw states. The third resolves one
    // actual post-state; the fourth must stop before retaining its target.
    let world = loose_health();
    reset_product_construction_counts();
    let mut limits = ModelCheckLimits::default();
    limits.limits.max_transitions = 3;
    let result = build_product(
        world.request("Anyhow", limits),
        &item_exec(&ExactProbLimits::default()),
        &Cancel::new(),
        crate::prob_world::native_operations::NativeProbabilityOperations,
    );
    assert!(
        matches!(
            result,
            Err(ProductRefusal::Stopped(ProductStop::Limit {
                limit: ModelCheckLimit::ExactProbMaxTransitions,
                ..
            }))
        ),
        "{result:?}"
    );
    let counts = product_construction_counts();
    assert_eq!(counts.edges, 3);
    assert_eq!(counts.targets, 4);
    assert_eq!(
        counts.relations, 1,
        "resolution reuses the admitted relation"
    );
}

#[cfg(feature = "test-support")]
#[trace("TC-631", "FR-203-AC-14")]
#[test]
fn untimed_exact_counts_distinct_pending_keys_and_reuses_full_state_capacity() {
    use fsl_analyze::exact_probabilistic::{
        product_construction_counts, reset_product_construction_counts,
    };
    let extra = "probabilistic Reuse using inf on M over (n: M::Node) under every scheduler on origin { probability >= 0.5 [ eventually holds(n.healthy) ] }";
    let mut model = prob_world::health("self.healthy = false", "true: 1, false: 1", false, extra);
    model.operations.push(prob_world::Operation {
        name: "other",
        parameters: vec![("fault", prob_world::BOOLEAN.to_owned())],
        modifies: vec!["healthy"],
        deletes: false,
    });
    model.body.push_str("\npost Other using v on M::Node::other { self.healthy = false }\nrandom Node::other(fault) ~ { true: 1, false: 1 };\n");
    model.body = model.body.replace(
        "workload Steady on M { weight Node::tick = 1; }",
        "workload Steady on M { weight Node::tick = 1; weight Node::other = 1; }",
    );
    let world = World::new(&model);
    let mut limits = ModelCheckLimits::default();
    limits.limits.max_states = 2;
    reset_product_construction_counts();
    let result = build_product(
        world.request("Reuse", limits),
        &item_exec(&ExactProbLimits::default()),
        &Cancel::new(),
        crate::prob_world::native_operations::NativeProbabilityOperations,
    );
    let Ok(ProbBuild::Built(product)) = result else {
        panic!("two actions share the same pending key, then reuse it at full capacity: {result:?}")
    };
    assert_eq!(product.states.len(), 2);
    assert_eq!(product.edges.len(), 4);
    assert_eq!(product_construction_counts().edges, 4);

    // Distinct intermediate draw keys must each reserve a new slot even
    // though none of the planned targets has been interned yet. A denied key
    // gets no target representation and no edge: the targets constructed are
    // the initial one and one per kept edge.
    let world = loose_health();
    reset_product_construction_counts();
    let (product, lower) = partial(build_product(
        world.request("Anyhow", limits),
        &item_exec(&ExactProbLimits::default()),
        &Cancel::new(),
        crate::prob_world::native_operations::NativeProbabilityOperations,
    ));
    assert_eq!(product.states.len(), 2);
    assert_completion(&product, &lower);
    let counts = product_construction_counts();
    assert_eq!(
        counts.targets, 2,
        "initial plus the first admitted pending key"
    );
    assert_eq!(
        counts.edges, 1,
        "the next distinct key is denied before its edge is retained"
    );
    assert_eq!(product.edges.len(), 1);

    reset_product_construction_counts();
    limits.limits.max_states = 1;
    let (product, lower) = partial(build_product(
        world.request("Anyhow", limits),
        &item_exec(&ExactProbLimits::default()),
        &Cancel::new(),
        crate::prob_world::native_operations::NativeProbabilityOperations,
    ));
    assert_eq!((product.states.len(), product.edges.len()), (1, 0));
    assert_completion(&product, &lower);
    let counts = product_construction_counts();
    assert_eq!(
        (counts.targets, counts.edges),
        (1, 0),
        "a genuinely new key cannot materialize a target at full capacity"
    );
}

const TOSS: &str = "probabilistic Tossed using ev on M over (c: M::Coin) under every scheduler \
     on origin { probability >= 0.5 [ always[0,3] holds(c.v = 0) ] }\n\
     probabilistic Plain using ev on M under every scheduler on origin \
     { probability >= 0.5 [ always[0,2] holds(true) ] }";

/// Checks FR-196 "Behavior", SCH-2: an undefined path over every scheduler names
/// the post-state the scheduler took at a draw with several post-states, so
/// it replays to one state.
#[trace("TC-641", "FR-196-AC-12")]
#[test]
fn an_mdp_undefined_path_names_the_post_state_taken_at_each_draw() {
    let world = World::new(&prob_world::tossed_coin(TOSS));
    let ProbBuild::Undefined(path) = build_product(
        world.request("Tossed", ModelCheckLimits::default()),
        &item_exec(&ExactProbLimits::default()),
        &Cancel::new(),
        crate::prob_world::native_operations::NativeProbabilityOperations,
    )
    .expect("the build ends with a refutation") else {
        panic!("an undefined path");
    };
    let [step] = &path.steps[..] else {
        panic!("one step: {:?}", path.steps);
    };
    assert_eq!(path.position, 1);
    assert_eq!(step.probability.as_ref(), &ratio(1, 2));
    let resolved = step.resolved.as_ref().expect("the post-state taken");
    // The coin is gone: a complete product key for the selected post-state,
    // and not the initial one.
    let plain = built(&world, "Plain");
    let initial = &plain.states[start(&plain).index()].model;
    assert_ne!(&resolved.model, initial);
    assert!(plain.states.iter().any(|key| key.model == resolved.model));
    assert_eq!(step.target, *resolved);
}

/// FR-200 fair minimum over `{s, u}`: strong fairness to `z_go` leaves the
/// fair non-target end component `{u}`, which `drift` reaches from `s` with
/// probability 1. By hand the infimum is `1 - 1 = 0`, below `2/5`.
#[trace("TC-635", "FR-200-AC-2")]
#[test]
fn fair_minimum_over_a_component_with_an_exit_back_into_its_scc_is_refuted() {
    use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
    use fsl_replay::TerminalValue;

    const CLAIM: &str = "probabilistic FairGo using inf on M over (w: M::W) \
         under every scheduler fair strong W::z_go on origin \
         { probability >= rational(2,5) [ eventually holds(w.g) ] }";
    let world = World::new(&prob_world::fair_mec_refinement(CLAIM));
    let record = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &Engines::fsl().expect("FSL engines"),
            vec![exact_probabilistic_item(
                fsl_foundation::RequestIndex::new(0),
                world.request("FairGo", ModelCheckLimits::default()),
                crate::route::value_limits(),
            )],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Refuted)
        ),
        "{record:#?}"
    );
}

/// EN-5 extrema over an end component that holds the solve's target, on
/// `fair_mec_refinement` entered from a new state `i` whose `begin` reaches
/// `s` or a terminal dead state, `1/2` each. By hand: from `s`, `drift` takes
/// `u` with probability 1 and retrying `z_go` through `return` takes `g` with
/// probability 1, while `a_wait` forever takes neither. So at `i` the maxima
/// of eventual `g` and of `not g until u` are `1/2`, the minimum of `always
/// not u` is `1 - 1/2`, and the minimum of eventual `g` is 0. The maximum of
/// eventual `u` is `1/2` and its minimum 0.
#[trace("TC-633", "TC-635", "FR-200-AC-2", "FR-1041-AC-7")]
#[test]
fn extrema_over_a_component_holding_the_target_are_decided_and_certified() {
    use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
    use fsl_foundation::RequestIndex;
    use fsl_replay::{ProofBasis, TerminalValue};

    // (name, fairness, bound, formula, whether the bound holds at `1/2`)
    let cases: [(&str, &str, &str, &str, bool); 13] = [
        (
            "UntilAbove",
            "",
            "<= rational(2,5)",
            "holds(not w.g) until holds(w.u)",
            false,
        ),
        (
            "UntilHalf",
            "",
            "<= rational(1,2)",
            "holds(not w.g) until holds(w.u)",
            true,
        ),
        (
            "AlwaysBelow",
            "",
            ">= rational(3,5)",
            "always holds(not w.u)",
            false,
        ),
        (
            "AlwaysHalf",
            "",
            ">= rational(1,2)",
            "always holds(not w.u)",
            true,
        ),
        (
            "MaxAbove",
            "",
            "<= rational(2,5)",
            "eventually holds(w.g)",
            false,
        ),
        (
            "MaxHalf",
            "",
            "<= rational(1,2)",
            "eventually holds(w.g)",
            true,
        ),
        (
            "MinBelow",
            "",
            ">= rational(2,5)",
            "eventually holds(w.g)",
            false,
        ),
        (
            "FairMaxAbove",
            "fair strong W::z_go",
            "<= rational(2,5)",
            "eventually holds(w.g)",
            false,
        ),
        (
            "FairMaxHalf",
            "fair strong W::z_go",
            "<= rational(1,2)",
            "eventually holds(w.g)",
            true,
        ),
        (
            "FairMinBelow",
            "fair strong W::z_go",
            ">= rational(2,5)",
            "eventually holds(w.g)",
            false,
        ),
        // The same questions about `u`, where `return` leads back from the
        // target into the component.
        (
            "FairTargetAbove",
            "fair strong W::return",
            "<= rational(2,5)",
            "eventually holds(w.u)",
            false,
        ),
        (
            "FairTargetHalf",
            "fair strong W::return",
            "<= rational(1,2)",
            "eventually holds(w.u)",
            true,
        ),
        (
            "FairTargetMinBelow",
            "fair strong W::return",
            ">= rational(2,5)",
            "eventually holds(w.u)",
            false,
        ),
    ];
    let claims = cases
        .map(|(name, fairness, bound, formula, _)| {
            format!(
                "probabilistic {name} using inf on M over (w: M::W) under every scheduler \
                 {fairness} on origin {{ probability {bound} [ {formula} ] }}"
            )
        })
        .join("\n");
    let mut model = prob_world::fair_mec_refinement(&claims);
    model
        .fields
        .push(("i", model.fields.first().expect("a field").1.clone()));
    model.operations.push(prob_world::Operation {
        name: "begin",
        parameters: vec![("success", model.fields.first().expect("a field").1.clone())],
        modifies: vec!["i", "s"],
        deletes: false,
    });
    model.body = model
        .body
        .replace(
            "when { self.g };",
            "when { self.g or not (self.i or self.s or self.u) };",
        )
        .replace(
            "weight W::return = 1; }",
            "weight W::return = 1; weight W::begin = 1; }",
        );
    model.body.push_str(
        "\npre BeginAtI using v on M::W::begin { self.i }\n\
         post Begun using v on M::W::begin { self.i = false and self.s = success }\n\
         random W::begin(success) ~ { true: 1, false: 1 };\n",
    );
    model.initial = serde_json::json!({
        "s": {"boolean": false}, "u": {"boolean": false},
        "g": {"boolean": false}, "i": {"boolean": true}
    });
    let world = World::new(&model);
    let engines = Engines::fsl().expect("FSL engines");
    let mut wrong = Vec::new();
    for (index, (name, .., holds)) in cases.into_iter().enumerate() {
        let record = {
            let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
                fsl_analyze::analyze::DeadlineSupply::Unbounded,
            );
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            let analysis_root = crate::route::TestRoot::new();
            analyze_items(
                &engines,
                vec![exact_probabilistic_item(
                    RequestIndex::new(index),
                    world.request(name, ModelCheckLimits::default()),
                    crate::route::value_limits(),
                )],
                analysis_root.bounds().cancel(),
                &analysis_root.exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        }
        .remove(0);
        let settled = record.terminal().map(|terminal| terminal.value());
        let matches = match settled {
            Some(TerminalValue::Refuted) => !holds,
            Some(TerminalValue::Proved {
                basis: ProofBasis::ExactValue { value, .. },
                ..
            }) => holds && value.value() == &ratio(1, 2),
            _ => false,
        };
        if !matches {
            wrong.push(format!("{name}: {settled:?}"));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// FR-1041 "Check": a fair maximum takes FR-201's maximum conditions
/// unchanged. `{u}` is a fair end component under `strong z_go` (FR-1041-AC-5)
/// from which `return` and a retried `z_go` reach `g` with probability 1, so
/// by hand the maximum of eventual `g` is 1 at every state. That vector passes
/// every condition but `<= 2/5`; a document that values `u` at 0 breaks the
/// maximum equation there.
#[trace("TC-3150", "FR-1041-AC-7")]
#[test]
fn fair_maximum_checker_accepts_a_positive_value_on_a_fair_end_component() {
    use fsl_eval::simulation::model::ModelSystem;
    use fsl_replay::{
        CertificateRole, ExactProbabilityCertificateCheck, ProbabilityCertificateLocus,
        ProbabilityCertificateRule, SubsystemBoundKind,
    };

    const CLAIM: &str = "probabilistic FairGo using inf on M over (w: M::W) \
         under every scheduler fair strong W::z_go on origin \
         { probability <= rational(2,5) [ eventually holds(w.g) ] }";
    let world = World::new(&prob_world::fair_mec_refinement(CLAIM));
    let product = built(&world, "FairGo");
    let s = start(&product);
    let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec())
        .expect("the model is admitted");
    let subject = world.checker();
    let claims = world.package.checked().probabilistic_model().claims();
    let item = claim_identity(world.claim("FairGo")).expect("canonical claim identity");
    let binding = crate::prob_world::fixture_claim_binding(&system, world.claim("FairGo"))
        .map(|binding| binding.reference);
    let limits = fsl_replay::ProbabilityDocumentLimits::for_exact(&ExactProbLimits::default());
    let key = |state: ProbStateId| {
        fsl_replay::model_product_key(
            binding.as_ref(),
            &product.states[state.index()].model,
            None,
            fsl_replay::ProbabilityDocumentIoLimits {
                bytes: limits.bytes,
                storage_bytes: limits.storage_bytes,
            },
            &Cancel::new(),
        )
        .expect("canonical product key")
    };
    let mut values = product
        .ids()
        .map(|state| fsl_replay::ExactProbabilityValue {
            state: key(state),
            value: ratio(1, 1),
        })
        .collect::<Vec<_>>();
    assert_eq!(values.len(), 3);
    values.sort_by(|left, right| left.state.cmp(&right.state));
    let proof =
        fsl_analyze::analyze::probability_proof_document(
            &system,
            world.claim("FairGo"),
            &item,
            &fsl_replay::ExactProbabilityCertificate { values },
            limits,
            &crate::prob_world::item_exec(
                &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
            ),
        )
        .expect("the vector satisfies the local equations and ranks");
    assert!(proof.is_fair_mdp());
    let exact = fsl_replay::write_probability_proof_document(&proof, limits, &Cancel::new())
        .expect("canonical exact document");
    let upper = fsl_replay::write_value_bounds_proof_document(
        &proof,
        SubsystemBoundKind::Upper,
        fsl_analyze::analyze::proof_members(&proof, SubsystemBoundKind::Upper).unwrap(),
        limits,
        &Cancel::new(),
        None,
    )
    .expect("canonical upper document");
    let checked = [
        subject.check_document(claims, &item, &exact, limits, &Cancel::new()),
        subject.check_document_as(
            claims,
            &item,
            &upper,
            CertificateRole::Claim,
            limits,
            &Cancel::new(),
        ),
    ];
    for (route, checked) in ["exact", "upper"].into_iter().zip(checked) {
        assert!(
            matches!(
                &checked,
                Ok(ExactProbabilityCertificateCheck::Rejected(rejection))
                    if rejection.rule == ProbabilityCertificateRule::ThresholdMissed
                        && rejection.at == ProbabilityCertificateLocus::ProductState(key(s))
            ),
            "{route}: {checked:?}"
        );
    }

    let target = product
        .ids()
        .find(|id| product.labels[id.index()][0])
        .expect("one target state");
    let u = product
        .ids()
        .find(|id| *id != s && *id != target)
        .expect("one other state");
    let mut forged: serde_json::Value =
        serde_json::from_slice(&exact).expect("canonical exact JSON");
    // The rows follow the key order of `values` above.
    let mut keys = [key(s), key(u), key(target)];
    keys.sort();
    let row = keys
        .iter()
        .position(|candidate| *candidate == key(u))
        .expect("u has a row");
    forged["values"][row]["value"]["numerator"] = serde_json::json!("0");
    let checked = subject.check_document(
        claims,
        &item,
        &serde_json::to_vec(&forged).expect("forged document"),
        limits,
        &Cancel::new(),
    );
    assert!(
        matches!(
            &checked,
            Ok(ExactProbabilityCertificateCheck::Rejected(rejection))
                if rejection.rule == ProbabilityCertificateRule::InequalityFails
        ),
        "{checked:?}"
    );
}

/// FR-1041-AC-7: a fair maximum needs a tight action at every positive
/// state, also at one its partial `policy` does not list. `i` begins into `s`,
/// whose actions are the self-loop `a_wait` and `fail` into the terminal dead
/// state, and `g` is never reached, so by hand the fair maximum is 0
/// everywhere. The forged vector `1/3, 1/3, 0` solves both maximum equations,
/// ranks `2, 1, 0` and the policy `{i: begin}` is tight; only `fail`, with
/// sum `0 < 1/3`, descends from `s`. Under `strong begin`, `{s}` is a fair
/// end component; under `strong fail` it is not.
#[trace("TC-3150", "FR-1041-AC-7")]
#[test]
fn fair_maximum_checker_rejects_progress_through_an_action_that_is_not_tight() {
    use fsl_eval::simulation::model::ModelSystem;
    use fsl_eval::simulation::TransitionSystem as _;
    use fsl_replay::{
        ExactProbabilityCertificateCheck, ProbabilityCertificateLocus, ProbabilityCertificateRule,
    };

    for fair in ["begin", "fail"] {
        let claim = format!(
            "probabilistic Forged using inf on M over (w: M::W) \
             under every scheduler fair strong W::{fair} on origin \
             {{ probability <= rational(1,2) [ eventually holds(w.g) ] }}"
        );
        let mut model = prob_world::fair_mec_refinement(&claim);
        let boolean = model.fields.first().expect("a field").1.clone();
        model.package = "test/untight-maximum";
        model.fields = vec![
            ("i", boolean.clone()),
            ("s", boolean.clone()),
            ("g", boolean),
        ];
        model.operations = [
            ("begin", vec!["i", "s"]),
            ("a_wait", vec!["s"]),
            ("fail", vec!["s"]),
        ]
        .map(|(name, modifies)| prob_world::Operation {
            name,
            parameters: vec![],
            modifies,
            deletes: false,
        })
        .into();
        model.body = format!(
            "pre BeginAtI using v on M::W::begin {{ self.i }}\n\
             post Begun using v on M::W::begin {{ self.i = false and self.s = true }}\n\
             pre WaitAtS using v on M::W::a_wait {{ self.s }}\n\
             post Waited using v on M::W::a_wait {{ self.s = true }}\n\
             pre FailAtS using v on M::W::fail {{ self.s }}\n\
             post Failed using v on M::W::fail {{ self.s = false }}\n\
             terminal Done using v on M when {{ not (self.i or self.s) }};\n\
             workload Equal on M {{ weight W::begin = 1; weight W::a_wait = 1; \
             weight W::fail = 1; }}\n{claim}"
        );
        model.initial = serde_json::json!({
            "i": {"boolean": true}, "s": {"boolean": false}, "g": {"boolean": false}
        });
        let world = World::new(&model);
        let product = built(&world, "Forged");
        assert_eq!(product.states.len(), 3);
        let i = start(&product);
        let successor = |from: ProbStateId| {
            product
                .edges
                .iter()
                .find(|edge| edge.from == from && edge.to != from)
                .expect("an edge leaving the state")
                .to
        };
        let s = successor(i);
        let dead = successor(s);

        let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec())
            .expect("the model is admitted");
        let subject = world.checker();
        let claims = world.package.checked().probabilistic_model().claims();
        let item = claim_identity(world.claim("Forged")).expect("canonical claim identity");
        let binding = crate::prob_world::fixture_claim_binding(&system, world.claim("Forged"))
            .map(|binding| binding.reference);
        let limits = fsl_replay::ProbabilityDocumentLimits::for_exact(&ExactProbLimits::default());
        let key = |state: ProbStateId| {
            fsl_replay::model_product_key(
                binding.as_ref(),
                &product.states[state.index()].model,
                None,
                fsl_replay::ProbabilityDocumentIoLimits {
                    bytes: limits.bytes,
                    storage_bytes: limits.storage_bytes,
                },
                &Cancel::new(),
            )
            .expect("canonical product key")
        };
        // The honest document: every value 0.
        let mut values = product
            .ids()
            .map(|state| fsl_replay::ExactProbabilityValue {
                state: key(state),
                value: ratio(0, 1),
            })
            .collect::<Vec<_>>();
        values.sort_by(|left, right| left.state.cmp(&right.state));
        let proof = fsl_analyze::analyze::probability_proof_document(
            &system,
            world.claim("Forged"),
            &item,
            &fsl_replay::ExactProbabilityCertificate { values },
            limits,
            &crate::prob_world::item_exec(
                &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
            ),
        )
        .expect("the zero vector satisfies the equations");
        let honest = fsl_replay::write_probability_proof_document(&proof, limits, &Cancel::new())
            .expect("canonical exact document");
        let check =
            |bytes: &[u8]| subject.check_document(claims, &item, bytes, limits, &Cancel::new());
        let accepted = check(&honest);
        assert!(
            matches!(accepted, Ok(ExactProbabilityCertificateCheck::Accepted(_))),
            "{fair}: {accepted:?}"
        );

        let initial = system
            .try_initial(&mut TestRoot::new().exec())
            .expect("the fixture native initial domain constructs")
            .into_iter()
            .next()
            .expect("one initial state");
        let begin = system
            .actions(&initial, &mut TestRoot::new().exec())
            .expect("initial actions expand")
            .expect("initial actions are decided")
            .into_iter()
            .next()
            .expect("only begin is enabled");
        let begin = fsl_replay::Schedule::of(&system, &begin.identity).expect("canonical schedule");
        let begin: serde_json::Value =
            serde_json::from_slice(begin.as_bytes()).expect("canonical JSON");
        // The rows follow canonical key order.
        let mut keys = [key(i), key(s), key(dead)];
        keys.sort();
        let row = |state: ProbStateId| {
            keys.iter()
                .position(|candidate| *candidate == key(state))
                .expect("every state has a row")
        };
        let mut forged: serde_json::Value =
            serde_json::from_slice(&honest).expect("canonical exact JSON");
        for (state, numerator, denominator, rank) in
            [(i, "1", "3", 2), (s, "1", "3", 1), (dead, "0", "1", 0)]
        {
            forged["values"][row(state)]["value"] =
                serde_json::json!({"numerator": numerator, "denominator": denominator});
            forged["ranking"][row(state)]["rank"] = serde_json::json!(rank);
        }
        let state = forged["values"][row(i)]["state"].clone();
        forged["policy"] = serde_json::json!([{"state": state, "choice": begin}]);
        let checked = check(&serde_json::to_vec(&forged).expect("forged document"));
        assert!(
            matches!(
                &checked,
                Ok(ExactProbabilityCertificateCheck::Rejected(rejection))
                    if rejection.rule == ProbabilityCertificateRule::RankBroken
                        && rejection.at == ProbabilityCertificateLocus::ProductState(key(s))
            ),
            "{fair}: {checked:?}"
        );
    }
}

#[trace("TC-633", "FR-201-AC-15")]
#[test]
fn until_minimum_retains_absorbing_failure_in_qualitative_analysis() {
    use fsl_analyze::exact_probabilistic::{decide_until, ExtRational};
    let world = World::new(&prob_world::link(
        "probabilistic FirstSend using inf on M over (m: M::Msg) under every scheduler on origin \
         { probability >= 0.5 [ holds(m.attempts = 0) until holds(m.delivered) ] }",
    ));
    let product = built(&world, "FirstSend");
    let from = product
        .labels
        .iter()
        .map(|labels| labels[0])
        .collect::<Vec<_>>();
    let target = product
        .labels
        .iter()
        .map(|labels| labels[1])
        .collect::<Vec<_>>();
    for (objective, numerator, denominator) in [
        (UnboundedObjective::Min, 4, 5),
        (UnboundedObjective::Max, 9, 10),
    ] {
        let result = decide_until(
            &product,
            &from,
            &target,
            objective,
            &ExactProbLimits::default(),
            &item_exec(&ExactProbLimits::default()),
        )
        .unwrap();
        assert_eq!(
            result.values[start(&product).index()],
            ExtRational::Finite(boxed(ratio(numerator, denominator)))
        );
        for (index, labels) in product.labels.iter().enumerate() {
            if !labels[0] && !labels[1] {
                assert_eq!(
                    result.values[index],
                    ExtRational::Finite(boxed(ratio(0, 1)))
                );
            }
        }
    }
}

#[trace("TC-633", "FR-201-AC-15")]
#[test]
fn until_avoidance_cannot_cross_an_already_reached_target() {
    use fsl_analyze::exact_probabilistic::{decide_until, ExtRational};
    let world = World::new(&prob_world::link(
        "probabilistic ForGraph using inf on M over (m: M::Msg) under every scheduler on origin \
         { probability >= 0.5 [ eventually holds(m.delivered) ] }",
    ));
    let seed = built(&world, "ForGraph");
    let ids = seed.ids().take(3).collect::<Vec<_>>();
    let states = seed.states.into_iter().take(3).collect();
    let edge = |from: usize, to: usize| ProbEdge {
        from: ids[from],
        to: ids[to],
        choice: ProductAction::TerminalStutter,
        action: None,
        draw: None,
        probability: boxed(ratio(1, 1)),
        elapsed: boxed(ratio(0, 1)),
        rewards: boxed(Vec::new()),
    };
    let product = ProbProduct {
        states,
        kind: ProductKind::Mdp,
        edges: vec![edge(0, 1), edge(1, 2), edge(2, 2)],
        initial: Vec::new(),
        decided: Vec::new(),
        labels: Vec::new(),
        fairness_operations: Vec::new(),
        fairness: Vec::new(),
    };
    let result = decide_until(
        &product,
        &[true, true, true],
        &[false, true, false],
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &item_exec(&ExactProbLimits::default()),
    )
    .unwrap();
    assert_eq!(
        result.values,
        vec![
            ExtRational::Finite(boxed(ratio(1, 1))),
            ExtRational::Finite(boxed(ratio(1, 1))),
            ExtRational::Finite(boxed(ratio(0, 1)))
        ]
    );
}

/// FR-200 "Reach" with an infimum, FR-1041 "Check": both routes take fair end
/// components on non-target states only. `go` takes `s` to the target `g` and
/// `back` returns, so by hand `U` is empty and `v(s) = v(g) = 1`. A component
/// through the target would put `s` in `U` and reject that vector.
#[trace("TC-3150", "TC-635")]
#[test]
fn a_cycle_through_a_target_leaves_the_fair_minimum_at_one() {
    use fsl_eval::simulation::model::ModelSystem;
    use fsl_replay::ExactProbabilityCertificateCheck;

    const CLAIM: &str = "probabilistic Returns using inf on M over (w: M::W) \
         under every scheduler fair weak W::go on origin \
         { probability >= rational(2,5) [ eventually holds(w.g) ] }";
    let world = World::new(&prob_world::fair_returning_target(CLAIM));
    let product = built(&world, "Returns");
    assert_eq!(product.states.len(), 2);
    let target = product
        .labels
        .iter()
        .map(|labels| labels[0])
        .collect::<Vec<_>>();
    let values = decide_fair_reachability(
        &product,
        None,
        &target,
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &item_exec(&ExactProbLimits::default()),
    )
    .expect("the product has a fair minimum")
    .values;
    assert_eq!(
        values,
        [(); 2].map(|()| ExtRational::Finite(boxed(ratio(1, 1))))
    );

    let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec())
        .expect("the model is admitted");
    let subject = world.checker();
    let claims = world.package.checked().probabilistic_model().claims();
    let item = claim_identity(world.claim("Returns")).expect("canonical claim identity");
    let binding = crate::prob_world::fixture_claim_binding(&system, world.claim("Returns"))
        .map(|binding| binding.reference);
    let limits = fsl_replay::ProbabilityDocumentLimits::for_exact(&ExactProbLimits::default());
    let mut rows = product
        .ids()
        .map(|state| fsl_replay::ExactProbabilityValue {
            state: fsl_replay::model_product_key(
                binding.as_ref(),
                &product.states[state.index()].model,
                None,
                fsl_replay::ProbabilityDocumentIoLimits {
                    bytes: limits.bytes,
                    storage_bytes: limits.storage_bytes,
                },
                &Cancel::new(),
            )
            .expect("canonical product key"),
            value: ratio(1, 1),
        })
        .collect::<Vec<_>>();
    rows.sort_by(|left, right| left.state.cmp(&right.state));
    let proof =
        fsl_analyze::analyze::probability_proof_document(
            &system,
            world.claim("Returns"),
            &item,
            &fsl_replay::ExactProbabilityCertificate { values: rows },
            limits,
            &crate::prob_world::item_exec(
                &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
            ),
        )
        .expect("the vector satisfies the local equations and ranks");
    assert!(proof.is_fair_mdp());
    let exact = fsl_replay::write_probability_proof_document(&proof, limits, &Cancel::new())
        .expect("canonical exact document");
    let checked = subject.check_document(claims, &item, &exact, limits, &Cancel::new());
    assert!(
        matches!(checked, Ok(ExactProbabilityCertificateCheck::Accepted(_))),
        "the vector of ones holds: {checked:?}"
    );
}

/// FR-200 refinement, FR-1041 "Check": `s` and `u` form one SCC. Strong
/// fairness to `z_go`, enabled at `s` alone and leaving the SCC for `g`,
/// removes `s`; `{u}` remains a fair non-target end component.
///
/// By hand: `U = {u}`, so `v(g) = 1`, `v(u) = 0` and
/// `v(s) = min(v(s), 1/2 v(g) + 1/2 v(u), v(u)) = 0`. The all-ones vector
/// satisfies every Bellman equation and inequality and meets the threshold, so
/// only the refined component rejects it, as `InequalityFails` at `u`.
///
/// Without `drift`, `s` is not in `U` and `z_go` is its only way to leave, so
/// `v(s) = 1/2 v(g) + 1/2 v(u) = 1/2` with `v(u) = 0`: that vector is accepted.
#[trace("TC-3150", "TC-635")]
#[test]
fn fair_checker_rejects_positive_values_on_a_component_refined_out_of_its_scc() {
    use fsl_eval::simulation::model::ModelSystem;
    use fsl_replay::{
        CertificateRole, ExactProbabilityCertificateCheck, ProbabilityCertificateLocus,
        ProbabilityCertificateRule, SubsystemBoundKind,
    };

    const CLAIM: &str = "probabilistic FairGo using inf on M over (w: M::W) \
         under every scheduler fair strong W::z_go on origin \
         { probability >= rational(2,5) [ eventually holds(w.g) ] }";
    for drift in [true, false] {
        let mut model = prob_world::fair_mec_refinement(CLAIM);
        if !drift {
            model
                .operations
                .retain(|operation| operation.name != "drift");
            model.body = model
                .body
                .replace("pre DriftAtS using v on M::W::drift { self.s }\n", "")
                .replace(
                    "post Drifted using v on M::W::drift { self.s = false and self.u = true }\n",
                    "",
                )
                .replace(" weight W::drift = 1;", "");
        }
        let world = World::new(&model);
        let product = built(&world, "FairGo");
        assert_eq!(product.states.len(), 3);
        let target = product
            .labels
            .iter()
            .map(|labels| labels[0])
            .collect::<Vec<_>>();
        let s = start(&product);
        let [g] = product
            .ids()
            .filter(|id| target[id.index()])
            .collect::<Vec<_>>()[..]
        else {
            panic!("one target state: {target:?}");
        };
        let [u] = product
            .ids()
            .filter(|id| *id != s && *id != g)
            .collect::<Vec<_>>()[..]
        else {
            panic!("one other state");
        };

        let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec())
            .expect("the model is admitted");
        let subject = world.checker();
        let claims = world.package.checked().probabilistic_model().claims();
        let item = claim_identity(world.claim("FairGo")).expect("canonical claim identity");
        let binding = crate::prob_world::fixture_claim_binding(&system, world.claim("FairGo"))
            .map(|binding| binding.reference);
        let limits = fsl_replay::ProbabilityDocumentLimits::for_exact(&ExactProbLimits::default());
        let key = |state: ProbStateId| {
            fsl_replay::model_product_key(
                binding.as_ref(),
                &product.states[state.index()].model,
                None,
                fsl_replay::ProbabilityDocumentIoLimits {
                    bytes: limits.bytes,
                    storage_bytes: limits.storage_bytes,
                },
                &Cancel::new(),
            )
            .expect("canonical product key")
        };
        // The exact document and the `lower` value-bounds document of one vector.
        let check = |at_s: (i64, i64), at_u: (i64, i64), at_g: (i64, i64)| {
            let mut values = [(s, at_s), (u, at_u), (g, at_g)]
                .into_iter()
                .map(|(state, value)| fsl_replay::ExactProbabilityValue {
                    state: key(state),
                    value: ratio(value.0, value.1),
                })
                .collect::<Vec<_>>();
            values.sort_by(|left, right| left.state.cmp(&right.state));
            let proof = fsl_analyze::analyze::probability_proof_document(
                &system,
                world.claim("FairGo"),
                &item,
                &fsl_replay::ExactProbabilityCertificate { values },
                limits,
                &crate::prob_world::item_exec(
                    &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
                ),
            )
            .expect("the vector satisfies the local equations and ranks");
            assert!(proof.is_fair_mdp());
            let exact =
                fsl_replay::write_probability_proof_document(&proof, limits, &Cancel::new())
                    .expect("canonical exact document");
            let lower = fsl_replay::write_value_bounds_proof_document(
                &proof,
                SubsystemBoundKind::Lower,
                fsl_analyze::analyze::proof_members(&proof, SubsystemBoundKind::Lower).unwrap(),
                limits,
                &Cancel::new(),
                None,
            )
            .expect("canonical lower document");
            [
                subject.check_document(claims, &item, &exact, limits, &Cancel::new()),
                subject.check_document_as(
                    claims,
                    &item,
                    &lower,
                    CertificateRole::Claim,
                    limits,
                    &Cancel::new(),
                ),
            ]
        };
        let (zero, half, one) = ((0, 1), (1, 2), (1, 1));
        if drift {
            for (route, checked) in ["exact", "lower"].into_iter().zip(check(one, one, one)) {
                assert!(
                    matches!(
                        &checked,
                        Ok(ExactProbabilityCertificateCheck::Rejected(rejection))
                            if rejection.rule == ProbabilityCertificateRule::InequalityFails
                                && rejection.at == ProbabilityCertificateLocus::ProductState(key(u))
                    ),
                    "{route}: a positive value on the refined component: {checked:?}"
                );
            }
            // The hand-derived vector passes every condition but the threshold.
            for (route, checked) in ["exact", "lower"].into_iter().zip(check(zero, zero, one)) {
                assert!(
                    matches!(
                        &checked,
                        Ok(ExactProbabilityCertificateCheck::Rejected(rejection))
                            if rejection.rule == ProbabilityCertificateRule::ThresholdMissed
                                && rejection.at == ProbabilityCertificateLocus::ProductState(key(s))
                    ),
                    "{route}: {checked:?}"
                );
            }
        } else {
            // Without `drift` only `u` is in `U`; a checker that counts the whole
            // SCC `{s, u}` as fair would reject the positive value at `s`.
            for (route, checked) in ["exact", "lower"].into_iter().zip(check(half, zero, one)) {
                assert!(
                    matches!(&checked, Ok(ExactProbabilityCertificateCheck::Accepted(_))),
                    "{route}: the removed state keeps its value: {checked:?}"
                );
            }
        }
    }
}

/// FR-1041-AC-6 over FR-1041-AC-1's `W`, whose `{s}` the strong constraint on
/// `go` refines away. `never` requires `g` and `f` together, which no run
/// reaches, so its constraint is retained and the value stays `1/2`. A cancel
/// or an integer-size bound below the run settle
/// `incomplete`; the producer's focused unit test pins the stop to its
/// end-component walk, while the checker has the corresponding independent
/// cancellation regressions.
#[trace("TC-3150", "FR-1041-AC-6")]
#[test]
fn fair_eventual_stops_settle_incomplete_and_an_unused_constraint_changes_nothing() {
    use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, AnalyzeRecord, Engines};
    use fsl_foundation::RequestIndex;
    use fsl_replay::{IncompleteCause, TerminalValue};

    const CLAIMS: &str = "probabilistic Used using inf on M over (w: M::W) \
         under every scheduler fair strong W::go on origin \
         { probability >= rational(1,2) [ eventually holds(w.g) ] }\n\
         probabilistic Unused using inf on M over (w: M::W) \
         under every scheduler fair strong W::go fair strong W::never on origin \
         { probability >= rational(1,2) [ eventually holds(w.g) ] }";
    let mut model = prob_world::fair_bounds_w(CLAIMS);
    model.operations.push(prob_world::Operation {
        name: "never",
        parameters: vec![],
        modifies: vec!["s"],
        deletes: false,
    });
    model.body = model.body.replace(
        "weight W::go = 1; }",
        "weight W::go = 1; weight W::never = 1; }",
    );
    model.body.push_str(
        "\npre NeverBoth using v on M::W::never { self.g and self.f }\n\
         post Nevered using v on M::W::never { self.s = false }\n",
    );
    let world = World::new(&model);
    let engines = Engines::fsl().expect("FSL engines");
    let run = |claim: &str, edit: &dyn Fn(&mut ModelCheckLimits), cancel: &Cancel| {
        let mut limits = ModelCheckLimits::default();
        edit(&mut limits);
        let request = world.request(claim, limits);
        {
            let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
                fsl_analyze::analyze::DeadlineSupply::Unbounded,
            );
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            analyze_items(
                &engines,
                vec![exact_probabilistic_item(
                    RequestIndex::new(0),
                    request,
                    crate::route::value_limits(),
                )],
                cancel,
                &crate::route::TestRoot::with_cancel(cancel).exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        }
        .remove(0)
    };
    let unlimited = |_: &mut ModelCheckLimits| {};

    // The unused constraint is in the objective and changes no value.
    let document = |claim: &str| -> serde_json::Value {
        let record = run(claim, &unlimited, &Cancel::new());
        let terminal = record.terminal().expect("a terminal record");
        assert!(
            matches!(terminal.value(), TerminalValue::Proved { .. }),
            "{claim}: {record:#?}"
        );
        serde_json::from_slice(
            terminal
                .exact_certificate_document()
                .expect("the exact document"),
        )
        .expect("a JSON document")
    };
    let (used, unused) = (document("Used"), document("Unused"));
    let records = |document: &serde_json::Value| {
        document["objective"]["fairness"]
            .as_array()
            .expect("fairness records")
            .len()
    };
    assert_eq!((records(&used), records(&unused)), (1, 2));
    let numbers = |document: &serde_json::Value| {
        let mut numbers = document["values"]
            .as_array()
            .expect("values")
            .iter()
            .map(|row| row["value"].to_string())
            .collect::<Vec<_>>();
        numbers.sort();
        numbers
    };
    let mut by_hand = [(0, 1), (1, 2), (1, 1)]
        .map(|(numerator, denominator)| {
            serde_json::json!({
                "numerator": numerator.to_string(),
                "denominator": denominator.to_string()
            })
            .to_string()
        })
        .to_vec();
    by_hand.sort();
    assert_eq!(numbers(&used), by_hand);
    assert_eq!(numbers(&unused), by_hand);

    fn stopped<'a>(record: &'a AnalyzeRecord, what: &str) -> &'a IncompleteCause {
        let terminal = record.terminal().expect("a terminal record");
        assert!(terminal.exact_certificate_document().is_none(), "{what}");
        match terminal.value() {
            TerminalValue::Incomplete(cause) => cause,
            other => panic!("{what}: {other:?}"),
        }
    }

    // Pre-cancellation.
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    assert!(matches!(
        stopped(&run("Unused", &unlimited, &cancel), "pre-cancelled"),
        IncompleteCause::Stopped { stop }
            if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
    ));

    // The state and edge limits are named with their value.
    let one_state = |limits: &mut ModelCheckLimits| {
        limits.limits = limits.limits.with_max_states(1);
    };
    assert!(matches!(
        stopped(&run("Unused", &one_state, &Cancel::new()), "states"),
        IncompleteCause::Stopped { stop }
            if stop.setting == Some(ModelCheckLimit::ExactProbMaxStates.setting())
                && stop.bound == Some(1)
    ));
    let one_edge = |limits: &mut ModelCheckLimits| limits.limits.max_transitions = 1;
    assert!(matches!(
        stopped(&run("Unused", &one_edge, &Cancel::new()), "edges"),
        IncompleteCause::Stopped { stop }
            if stop.setting == Some(ModelCheckLimit::ExactProbMaxTransitions.setting())
                && stop.bound == Some(1)
    ));

    // Arithmetic.
    let request = world.request("Unused", ModelCheckLimits::default());
    let no_integer_bits = filament_exact::ValueLimits {
        integer_bits: 0,
        ..crate::route::value_limits()
    };
    let record = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &engines,
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                request,
                no_integer_bits,
            )],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    assert!(
        matches!(
            stopped(&record, "integer bits"),
            IncompleteCause::Stopped { stop }
                if stop.cause == fsl_foundation::stop_record::StopCause::ValueLimit
                    && stop.bound == Some(0)
        ),
        "{record:#?}"
    );

    let fixture = FixtureContext::new().with_deadline();
    assert!(matches!(
        stopped(
            &run("Unused", &unlimited, fixture.bounds().cancel()),
            "deadline"
        ),
        IncompleteCause::Stopped { stop }
            if stop.cause == fsl_foundation::stop_record::StopCause::Deadline
    ));
}

/// One value in its FR-181 typed canonical JSON. `Debug` of a kernel value
/// names only its kind.
fn value_line(out: &mut String, value: &Value) {
    let json = value_json(value).expect("every product fixture value has a canonical form");
    out.push_str(&json.to_string());
    out.push(';');
}

/// A scheduled identity with its non-random arguments.
fn identity_line(out: &mut String, identity: &ScheduledIdentity) {
    out.push_str(&serde_json::to_string(&identity.operation).expect("an operation name encodes"));
    out.push_str(
        &reference_canonical_text(&identity.receiver).expect("the fixture receiver encodes"),
    );
    out.push('(');
    for argument in &identity.arguments {
        value_line(out, argument);
    }
    out.push(')');
}

/// The arguments of the identities a choice names.
fn choice_lines(out: &mut String, choice: &ProductAction) {
    match choice {
        ProductAction::Identity(identity) | ProductAction::WorkloadResolve { identity, .. } => {
            identity_line(out, identity);
        }
        ProductAction::PostState(key) => key_lines(out, key),
        ProductAction::FreeDelays(rows) => {
            for row in rows.iter() {
                for (identity, _) in &row.given {
                    identity_line(out, identity);
                }
                for (identity, _) in &row.free {
                    identity_line(out, identity);
                }
            }
        }
        ProductAction::Reset
        | ProductAction::TerminalStutter
        | ProductAction::UnitDelay
        | ProductAction::EnterIdleDelay
        | ProductAction::EnterIdleTail
        | ProductAction::IdleDelay
        | ProductAction::IdleObserve => {}
    }
}

fn rational_line(out: &mut String, rational: &Rational) {
    out.push_str(&rational.numerator().fixture_to_string());
    out.push('/');
    out.push_str(&rational.denominator().fixture_to_string());
    out.push(';');
}

/// The exact amounts and retained draw in a key.
fn key_lines(out: &mut String, key: &ProbKey) {
    match key.accumulator.as_ref() {
        Some(Accumulator::Steps { amount, .. } | Accumulator::Reward { amount, .. }) => {
            if let Amount::Exact(amount) = amount {
                rational_line(out, amount);
            }
        }
        Some(Accumulator::WeightedFraction {
            true_sum,
            total_sum,
        }) => {
            rational_line(out, true_sum);
            rational_line(out, total_sum);
        }
        None | Some(Accumulator::CountFraction { .. }) => {}
    }
    if let Some(pending) = &key.pending {
        identity_line(out, &pending.identity);
        for value in pending.random.iter() {
            value_line(out, value);
        }
    }
}

/// The edge's semantic payload in edge order, including numeric values that
/// can have a compact `Debug` representation.
fn edge_lines(out: &mut String, edge: &ProbEdge) {
    choice_lines(out, &edge.choice);
    if let Some(action) = &edge.action {
        identity_line(out, action);
    }
    out.push('[');
    for value in edge.draw.iter().flat_map(|draw| draw.iter()) {
        value_line(out, value);
    }
    out.push(']');
    rational_line(out, &edge.probability);
    rational_line(out, &edge.elapsed);
    for (name, value) in edge.rewards.iter() {
        out.push_str(&format!("{name:?}="));
        value_line(out, value);
    }
    out.push('\n');
}

fn product_lines(out: &mut String, product: &ProbProduct) {
    for key in &product.states {
        key_lines(out, key);
    }
    for edge in &product.edges {
        edge_lines(out, edge);
    }
    for operation in &product.fairness_operations {
        let encoded =
            canonical_json(&operation.operation).expect("the fixture fairness operation encodes");
        out.push_str(&encoded.to_string());
    }
    for fairness in &product.fairness {
        let encoded = canonical_json(fairness).expect("the fixture fairness constraint encodes");
        out.push_str(&encoded.to_string());
    }
}

/// The values of a build that its `Debug` text leaves out.
fn value_lines(build: &ProbBuild) -> String {
    let mut out = String::new();
    match build {
        ProbBuild::Built(product) | ProbBuild::ActivationFrontier { product, .. } => {
            product_lines(&mut out, product);
        }
        ProbBuild::Partial {
            product,
            lower_product,
        } => {
            product_lines(&mut out, product);
            product_lines(&mut out, lower_product);
        }
        ProbBuild::Undefined(path) => {
            key_lines(&mut out, &path.initial_key);
            for step in &path.steps {
                if let Some(key) = &step.choice_source {
                    key_lines(&mut out, key);
                }
                if let Some(choice) = &step.choice {
                    choice_lines(&mut out, choice);
                }
                if let Some(action) = &step.action {
                    identity_line(&mut out, action);
                }
                out.push('[');
                for value in step.draw.iter().flat_map(|draw| draw.iter()) {
                    value_line(&mut out, value);
                }
                out.push_str("]\n");
                rational_line(&mut out, &step.probability);
                rational_line(&mut out, &step.elapsed);
                key_lines(&mut out, &step.target);
                if let Some(key) = &step.resolved {
                    key_lines(&mut out, key);
                }
            }
            key_lines(&mut out, &path.key);
            rational_line(&mut out, &path.probability);
        }
    }
    out
}

/// FNV-1a over each fixture's ordered product shape and canonical semantic
/// payloads. Compact Debug text still records shape, while the canonical
/// payloads distinguish values within the same kind (FR-196).
fn digest(build: &ProbBuild) -> (u64, usize) {
    let text = format!("{build:?}{}", value_lines(build));
    let hash = text.bytes().fold(0xcbf2_9ce4_8422_2325_u64, |hash, byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3)
    });
    (hash, text.len())
}

fn digest_of(world: &World, claim: &str, limits: ModelCheckLimits) -> (u64, usize) {
    let build = build_product(
        world.request(claim, limits),
        &item_exec(&ExactProbLimits::default()),
        &Cancel::new(),
        crate::prob_world::native_operations::NativeProbabilityOperations,
    )
    .unwrap_or_else(|refusal| panic!("{claim}: {refusal:?}"));
    digest(&build)
}

/// A layered DTMC with decided states: states, edges, initial
/// list and decided list are unchanged.
#[trace("TC-631")]
#[test]
fn the_dtmc_product_keeps_its_states_edges_and_decided_list() {
    let world = World::new(&prob_world::no_fault(NO_FAULT));
    let mut build = ProbBuild::Built(built(&world, "NoFault"));
    let recorded = digest(&build);
    assert_eq!(recorded, (5_909_213_423_596_464_245, 7_334_302));

    let ProbBuild::Built(product) = &mut build else {
        unreachable!("the fixture produced a complete product");
    };
    let draw = &mut product.edges.first_mut().expect("the first tick edge").draw;
    let [Value::Boolean(fault)] = draw.as_ref().expect("the drawn tick outcome").as_slice() else {
        panic!("tick has one Boolean draw");
    };
    *draw = Some(boxed(vec![Value::Boolean(!*fault)]));
    assert_ne!(
        digest(&build),
        recorded,
        "a Boolean draw changes its payload"
    );
}

/// MDP products over every scheduler, with the pending draws of a fair
/// request and the same model under a workload.
#[trace("TC-631")]
#[test]
fn the_mdp_and_workload_products_keep_their_draws_and_probabilities() {
    let world = World::new(&prob_world::link(DELIVER));
    let digests = ["Deliver", "DeliverMax", "DeliverFair", "DeliverEven"]
        .map(|claim| digest_of(&world, claim, ModelCheckLimits::default()));
    assert_eq!(
        digests,
        [
            (685_034_272_718_067_463, 35_025),
            (685_034_272_718_067_463, 35_025),
            (1_525_469_765_244_377_539, 35_680),
            (4_154_367_736_020_227_668, 35_030),
        ]
    );
}

/// An accumulator product.
#[trace("TC-631")]
#[test]
fn the_accumulator_product_keeps_its_keys() {
    let world = World::new(&prob_world::service(P95));
    assert_eq!(
        digest_of(&world, "P95", ModelCheckLimits::default()),
        (15_915_317_360_511_775_293, 94_619)
    );
}

/// A partial product and its completion keep the explored prefix, the
/// omitted edges and their place in the edge order (FR-196 "The partial
/// product").
#[trace("TC-631")]
#[test]
fn the_partial_product_keeps_its_prefix_and_omitted_edges() {
    let world = World::new(&prob_world::no_fault(NO_FAULT));
    let defaults = ModelCheckLimits::default();
    let limits = |max_states| ModelCheckLimits {
        limits: ExplorationLimits {
            max_states,
            ..defaults.limits
        },
        ..defaults
    };
    let digests = [5, 17, 40].map(|max| digest_of(&world, "NoFault", limits(max)));
    assert_eq!(
        digests,
        [
            (10_660_820_267_145_512_698, 70_307),
            (6_818_605_288_795_992_483, 245_998),
            (10_696_230_610_285_063_368, 582_810),
        ]
    );
}

/// The path to an undefined state.
#[trace("TC-641")]
#[test]
fn the_undefined_path_keeps_its_steps_and_keys() {
    let world = World::new(&prob_world::coin(COIN));
    let plain = digest_of(&world, "Dropped", ModelCheckLimits::default());
    assert_eq!(plain, (8_758_144_937_856_110_033, 11_751));
    assert_undefined_storage(&world, "Dropped");
}

#[trace("FR-196-AC-21", "FR-203-AC-33")]
#[test]
fn the_undefined_path_keeps_swept_steps_under_the_same_owner() {
    let claim = "probabilistic P using ev on M over (c: M::Cell) under Even on origin \
        { probability >= 0.99 [ eventually[0,2] holds(c.v = 0) ] }";
    let mut model = prob_world::undetermined(claim);
    model.body = format!(
        "function undefined_remainder using vc(x: Integer): Integer pure {{ 6 mod x }}\n\
         pre CanInc using vc on M::Cell::inc {{ undefined_remainder(1 - self.v) >= 0 }}\n\
         post Inc using vc on M::Cell::inc {{ self.v - pre(self.v) = 1 }}\n\
         workload Even on M {{ weight Cell::inc = 1; }}\n{claim}"
    );
    let world = World::new_with_mode(&model, filament_semantic_value::checking::CheckMode::Kernel);
    assert_undefined_storage(&world, "P");
    model.body = model.body.replace("holds(c.v = 0)", "holds(c.v = 2)");
    let ordinary =
        World::new_with_mode(&model, filament_semantic_value::checking::CheckMode::Kernel);
    assert_undefined_storage(&ordinary, "P");
}

fn assert_undefined_storage(world: &World, claim: &str) {
    use fsl_analyze::exact_probabilistic::build_product_with_key_budget;
    use fsl_engine_probabilistic::exact_probabilistic::ItemBounds;
    let plain = digest_of(world, claim, ModelCheckLimits::default());
    let accepts = |bound| {
        let cancel = Cancel::new();
        let mut request = world.request(claim, ModelCheckLimits::default());
        request.limits.document.storage_bytes = bound;
        let bounds = ItemBounds::new(&request.limits, &cancel);
        let item = bounds.exec();
        let live = item.storage().live();
        use fsl_engine_probabilistic::exact_probabilistic::{
            product_construction_counts, reset_product_construction_counts, UndefinedRead,
        };
        reset_product_construction_counts();
        let result = build_product_with_key_budget(
            request,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &item,
            &cancel,
            crate::prob_world::native_operations::NativeProbabilityOperations,
        );
        let success = match result {
            Ok(path @ ProbBuild::Undefined(_)) => {
                assert_eq!(digest(&path), plain);
                if claim == "P" {
                    let ProbBuild::Undefined(ref evidence) = path else {
                        unreachable!()
                    };
                    let UndefinedRead::Contract(contract) = &evidence.read else {
                        panic!("missing guard")
                    };
                    let guard = contract.guard_of.as_ref().expect("guard identity");
                    let minimum = std::mem::size_of_val(contract.as_ref())
                        + contract.clause.capacity()
                        + guard.retained_bytes();
                    let observed = product_construction_counts().retained_contract_bytes;
                    assert!(observed >= minimum as u64);
                    assert!(item.storage().live() >= live + observed);
                }
                assert!(item.storage().live() > live);
                Ok(item.storage().peak_live())
            }
            Err(error) => Err(builder_storage_stop(error, bound)),
            other => panic!("unexpected budgeted result: {other:?}"),
        };
        assert_eq!(item.storage().live(), live);
        success
    };
    let peak = accepts(crate::route::STORAGE_BYTES).expect("measured peak");
    assert_eq!(accepts(peak), Ok(peak));
    let denied = accepts(peak - 1).expect_err("one byte short");
    assert!(denied.needed.is_some());
}

fn builder_storage_stop(
    error: fsl_analyze::exact_probabilistic::BudgetedProductError,
    bound: u64,
) -> fsl_foundation::stop_record::StopRecord {
    use fsl_analyze::exact_probabilistic::BudgetedProductError;
    let record = match error {
        BudgetedProductError::Product(ProductRefusal::Stopped(ProductStop::Record(record))) => {
            *record
        }
        BudgetedProductError::Key(error) => {
            let fsl_eval::simulation::model::ModelKeyError::Stopped(stop) = *error else {
                panic!("expected a key storage stop")
            };
            stop
        }
        BudgetedProductError::Product(ProductRefusal::Expansion(error)) => {
            let fsl_eval::simulation::ExpansionFailure::Stopped(stop) = *error else {
                panic!("expected an expansion storage stop")
            };
            stop
        }
        other => panic!("expected storage denial, got {other:?}"),
    };
    assert_eq!(
        record.cause,
        fsl_foundation::stop_record::StopCause::StorageLimit
    );
    assert_eq!(record.bound, Some(bound));
    record
}

fn stationary_source() -> World {
    let mut source = prob_world::link(
        "probabilistic Survive using ev on M over (m: M::Msg) under Even on origin \
         { probability >= rational(9999,10000) [ always[0,10] holds(not m.delivered) ] }",
    );
    source.body = source
        .body
        .replace(
            "self.attempts - pre(self.attempts) = 1 and self.delivered = (not lost)",
            "self.attempts = pre(self.attempts) and self.delivered = (pre(self.delivered) or lost)",
        )
        .replace("false: 9 }", "false: 9999999 }")
        .replace("false: 4 }", "false: 9999999 }");
    World::new(&source)
}

#[test]
#[trace("FR-741-AC-17", "FR-187-AC-2")]
fn stationary_failed_letter_has_a_unit_stutter_and_rejects() {
    let world = stationary_source();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let system = ModelSystem::new(world.subject().simulation, &mut exec).expect("admitted model");
    let workload = world
        .package
        .checked()
        .probabilistic_model()
        .workload("Even")
        .expect("workload");
    let initial = system.try_initial(&mut exec).expect("initial");
    let draws = system
        .weighted_steps(&initial[0], workload, &mut exec)
        .unwrap()
        .unwrap();
    let fault = &draws
        .iter()
        .find(|s| matches!(s.random.as_slice(), [Value::Boolean(true)]))
        .expect("failed draw")
        .post;
    let next = system
        .weighted_steps(fault, workload, &mut exec)
        .unwrap()
        .unwrap();
    let [stutter] = next.as_slice() else {
        panic!("one terminal step")
    };
    assert!(stutter.identity.is_none() && stutter.random.is_empty());
    assert_eq!(stutter.probability, ratio(1, 1));
    assert!(stutter
        .rewards
        .iter()
        .all(|(_, value)| integer_of(value) == 0));
    let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
    let key = system.state_key(fault, identity, &exec).unwrap().0;
    assert_eq!(
        system.state_key(&stutter.post, identity, &exec).unwrap().0,
        key
    );
    let product = built(&world, "Survive");
    let failed = product
        .states
        .iter()
        .position(|state| state.model == key)
        .expect("failed state");
    assert!(product
        .decided
        .iter()
        .any(|(id, verdict)| id.index() == failed && *verdict == MonitorVerdict::Reject));
    assert!(product.edges.iter().all(|edge| edge.from.index() != failed));
}

#[test]
#[trace("FR-741-AC-18", "FR-203-AC-13", "FR-203-AC-41")]
fn stationary_ordered_solver_preserves_storage_visits_and_cancellation() {
    use filament_checked::model::probabilistic::ProbForm;
    use fsl_analyze::exact_probabilistic::{
        build_stationary_layer, build_stationary_recurrence,
        decide_bounded_event_observing_sparse_work, stationary_accounting, FhError, ItemBounds,
        StationaryBuild,
    };
    let world = stationary_source();
    let explicit = built(&world, "Survive");
    let cancel = Cancel::new();
    let bounds = ItemBounds::new(&ExactProbLimits::default(), &cancel);
    let builder = bounds.exec();
    let request = world.request("Survive", ModelCheckLimits::default());
    let ProbForm::Probability { bound, .. } = world.claim("Survive").claim().form() else {
        panic!("bounded formula")
    };
    let StationaryBuild::Ordered(ProbBuild::Built(ordered), _) = build_stationary_layer(
        request,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &builder,
        &cancel,
        crate::prob_world::native_operations::NativeProbabilityOperations,
    )
    .expect("ordered continuation") else {
        panic!("unqualified recurrence must retain the full product")
    };
    assert_eq!(ordered.states.len(), 12);
    assert_eq!(ordered.edges.len(), 40);
    let compact_owner = bounds.exec();
    let StationaryBuild::Layer {
        edges,
        fault: Some((fault, _)),
        retained_bytes,
        ..
    } = build_stationary_recurrence(
        world.request("Survive", ModelCheckLimits::default()),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &compact_owner,
        &cancel,
        crate::prob_world::native_operations::NativeProbabilityOperations,
    )
    .expect("compact source")
    else {
        panic!("one-layer source")
    };
    assert_eq!(edges.len(), 4);
    assert!(retained_bytes > 0);
    let observed_visits = |item: &ItemExec<'_>| {
        let denial = item
            .route()
            .visit("exact_prob.max_state_edge_visits", 0)
            .unwrap_err();
        let filament_exact::Needed::Exact(next) = denial.needed.unwrap().amount else {
            panic!("representable visit count")
        };
        next - 1
    };
    assert_eq!(observed_visits(&builder), 102);
    assert_eq!(observed_visits(&compact_owner), observed_visits(&builder));
    // Hold the actual products outside the solve owner so builder high water
    // cannot mask an arithmetic scratch denial. Both owners start identical.
    let run = |product: Option<&ProbProduct>, storage, visits, interrupted, bits| {
        let cancel = Cancel::new();
        let mut limits = ExactProbLimits::default();
        limits.document.storage_bytes = storage;
        limits.max_state_edge_visits = visits;
        limits.max_rational_bits = bits;
        let bounds = ItemBounds::new(&limits, &cancel);
        let item = bounds.exec();
        let start = item.storage().live();
        if interrupted {
            cancel.cancel(CancelCause::Requested);
        }
        let result = match product {
            Some(product) => {
                decide_bounded_event_observing_sparse_work(product, bound, &limits, &item, None)
            }
            None => stationary_accounting(&edges, Some(fault), 10, &item).map(|values| {
                FhResult::Exact {
                    values,
                    policy: Vec::new(),
                }
            }),
        };
        let held = item.storage().live() - start;
        let peak = item.storage().peak_live();
        let answer = match result {
            Ok(FhResult::Exact { values, .. }) => {
                assert_eq!(values.len(), 12);
                assert!(held > 0 && peak > held);
                Ok(values[0].as_ref().fixture_copy())
            }
            Err(FhError::Stopped(record)) => Err(record.0),
            other => panic!("unexpected solver outcome: {other:?}"),
        };
        assert_eq!(item.storage().live(), start);
        // A denied zero-cap visit observes the next count without taking it.
        let denied = item
            .route()
            .visit("exact_prob.max_state_edge_visits", 0)
            .unwrap_err();
        let filament_exact::Needed::Exact(next) = denied.needed.unwrap().amount else {
            panic!("representable count")
        };
        (answer, held, peak, next - 1)
    };
    let full = crate::route::STORAGE_BYTES;
    let generous = ExactProbLimits::default().max_rational_bits;
    let (answer, held, peak, visits) = run(Some(&explicit), full, u64::MAX, false, generous);
    let q = ratio(9_999_999, 10_000_000);
    assert_eq!(
        answer.as_ref().unwrap(),
        &q.pow(
            &filament_exact::Integer::from(10_u64),
            fixture_bounds(),
            fixture_storage()
        )
        .unwrap()
    );
    // The zero-time refinement visits its candidate once. Its first scan
    // drops both terminal states. Every surviving row reaches the rejected
    // terminal, so the second scan drops all ten. Each healthy row charges
    // its state, single choice and four edges on each scan. Topology visits
    // each state and edge twice. The pass visits each state once, plus a
    // mass check and a prefix visit for each edge, including zero terms.
    let refinement = 1 + 2 + 2 * 10 * (1 + 1 + 4);
    assert_eq!(visits, refinement + 3 * 12 + 4 * 40);
    let mut power_limits = ExactProbLimits::default();
    power_limits.max_state_edge_visits = 0;
    let root_bits = answer.as_ref().unwrap().denominator().magnitude_bits();
    assert_eq!(root_bits, 233);
    power_limits.max_rational_bits = root_bits;
    let power_bounds = ItemBounds::new(&power_limits, &cancel);
    let power_item = power_bounds.exec();
    let value =
        fsl_analyze::analyze::StationaryCounts::experimental_power(&q, 10, &power_item).unwrap();
    assert_eq!(value.as_ref(), answer.as_ref().unwrap());
    assert!(held > power_item.storage().live());
    assert!(power_item.visit().is_err());
    eprintln!(
        "ordered visits={visits}, held={held}, peak={peak}; single power held={}, peak={}",
        power_item.storage().live(),
        power_item.storage().peak_live()
    );
    drop(value);
    assert_eq!(power_item.storage().live(), 0);
    for (storage, limit, interrupted, bits) in [
        (peak, visits, false, generous),
        (peak - 1, visits, false, generous),
        (full, visits - 1, false, generous),
        (full, visits, true, generous),
        (full, visits, false, root_bits),
        (full, visits, false, root_bits + 1),
    ] {
        let expected = run(Some(&explicit), storage, limit, interrupted, bits);
        let actual = run(Some(&ordered), storage, limit, interrupted, bits);
        assert_eq!(actual, expected);
        let compact = run(None, storage, limit, interrupted, bits);
        assert_eq!(
            compact, expected,
            "accounting must preserve result, live bytes, peak and admitted visits"
        );
        assert_eq!(
            actual.0.is_ok(),
            storage >= peak && limit == visits && !interrupted && bits > root_bits
        );
        if bits == root_bits {
            let err = actual.0.unwrap_err();
            assert_eq!(err.bound, Some(root_bits));
            assert_eq!(
                err.needed.unwrap().amount,
                filament_exact::Needed::Exact(root_bits + 1)
            );
            assert!(actual.3 < visits, "the half-term denied before completion");
        }
    }
}

#[test]
#[trace("FR-741-AC-15", "FR-196-AC-9")]
fn stationary_storage_preserves_ordered_first_denial_for_wide_keys() {
    use fsl_analyze::exact_probabilistic::{
        build_product_with_key_budget, build_stationary_recurrence, product_construction_counts,
        reset_product_construction_counts, ItemBounds, StationaryBuild,
    };
    let mut model = prob_world::link(
        "probabilistic Survive using ev on M over (m: M::Msg) under Even on origin \
         { probability >= 0.5 [ always[0,100] holds(not m.delivered) ] }",
    );
    model.key = concat!(
        "immutable_object_identity_00000000000000000000000000000000000000000000000000000000000",
        "00000000000000000000000000000000000000000000000000000000000000000000000000000000000",
        "00000000000000000000000000000000000000000000000000000000000000000000000000000000000",
    );
    model.body = model
        .body
        .replace(
            "self.attempts - pre(self.attempts) = 1 and self.delivered = (not lost)",
            "self.attempts = pre(self.attempts) and self.delivered = (pre(self.delivered) or lost)",
        )
        .replace("false: 4 }", "false: 9999999 }")
        .replace("false: 9 }", "false: 9999999 }");
    let world = World::new(&model);
    let run = |bound, required| {
        let cancel = Cancel::new();
        let mut request = world.request("Survive", ModelCheckLimits::default());
        request.limits.document.storage_bytes = bound;
        let bounds = ItemBounds::new(&request.limits, &cancel);
        let item = bounds.exec();
        let initial = item.storage().live();
        let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
        let operations = crate::prob_world::native_operations::NativeProbabilityOperations;
        reset_product_construction_counts();
        let result = if required {
            build_stationary_recurrence(request, identity, &item, &cancel, operations).map(
                |built| match built {
                    StationaryBuild::Ordered(ProbBuild::Built(product), _) => product.states.len(),
                    StationaryBuild::Layer { .. } => 0,
                    _ => panic!("expected a closed source or ordered completion"),
                },
            )
        } else {
            build_product_with_key_budget(request, identity, &item, &cancel, operations).map(
                |built| match built {
                    ProbBuild::Built(product) => product.states.len(),
                    _ => panic!("expected explicit product"),
                },
            )
        }
        .map_err(|error| builder_storage_stop(error, bound));
        assert_eq!(item.storage().live(), initial);
        (
            result,
            item.storage().peak_live(),
            product_construction_counts(),
        )
    };
    let (full, peak, _) = run(crate::route::STORAGE_BYTES, false);
    assert_eq!(full, Ok(102));
    assert_eq!(run(crate::route::STORAGE_BYTES, true).0, Ok(0));
    fsl_analyze::exact_probabilistic::with_sweep_workspace(1 << 20, || {
        let (reference, fault_peak, _) = run(crate::route::STORAGE_BYTES, false);
        assert_eq!(reference, full);
        assert!(fault_peak > peak, "the sweep must own this peak");
        for cap in [fault_peak - 1, fault_peak] {
            let (expected, _, ordinary) = run(cap, false);
            let (actual, _, candidate) = run(cap, true);
            assert_eq!(actual, expected);
            assert_eq!(actual.is_ok(), cap == fault_peak);
            assert_eq!(candidate.stationary_ordered, 1);
            assert_eq!(
                (candidate.relations, candidate.edges),
                (ordinary.relations, ordinary.edges)
            );
        }
    });
    let (denial, _, ordinary) = run(peak - 1, false);
    let denied = denial.expect_err("ordinary first denial");
    for (cap, expected) in [(peak - 1, Err(denied)), (peak, full)] {
        let (actual, _, counts) = run(cap, true);
        assert_eq!(actual, expected);
        assert_eq!(
            (
                counts.stationary_layers,
                counts.stationary_ordered,
                counts.builds
            ),
            (1, 1, 0)
        );
        if cap < peak {
            assert_eq!(
                (counts.targets, counts.edges, counts.relations),
                (ordinary.targets, ordinary.edges, ordinary.relations)
            );
        }
    }
}

/// FR-196-AC-9: the builder returns a complete product when its live storage
/// fits and stops with a typed storage refusal when retaining it exceeds the
/// supplied bound, with no default or truncated key.
#[trace("TC-631", "FR-196-AC-9")]
#[test]
fn a_live_storage_bound_refuses_below_the_bytes_the_product_retains() {
    use fsl_analyze::exact_probabilistic::{build_product_with_key_budget, BudgetedProductError};
    use fsl_engine_probabilistic::exact_probabilistic::ItemBounds;
    use fsl_foundation::stop_record::StopCause;
    let world = World::new(&prob_world::no_fault(NO_FAULT));
    let cancel = Cancel::new();
    let budgeted = |bound: u64| {
        let mut request = world.request("NoFault", ModelCheckLimits::default());
        request.limits.document.storage_bytes = bound;
        let bounds = ItemBounds::new(&request.limits, &cancel);
        let item = bounds.exec();
        let result = build_product_with_key_budget(
            request,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &item,
            &cancel,
            crate::prob_world::native_operations::NativeProbabilityOperations,
        );
        (result, item.storage().live())
    };
    let generous = crate::route::STORAGE_BYTES;
    let (built, all) = budgeted(generous);
    let built = built.expect("the fixture storage admits the product");
    let plain = digest_of(&world, "NoFault", ModelCheckLimits::default());
    assert_eq!(digest(&built), plain, "a budget leaves the product alone");
    assert!(
        all > 0 && all <= generous,
        "the product retains admitted storage"
    );
    for bound in [0, all / 2, all - 1] {
        let (result, live) = budgeted(bound);
        match result {
            Err(BudgetedProductError::Product(ProductRefusal::Stopped(ProductStop::Record(
                record,
            )))) => {
                assert_eq!(record.cause, StopCause::StorageLimit);
                assert_eq!(record.bound, Some(bound));
            }
            Err(BudgetedProductError::Key(error)) => {
                let fsl_eval::simulation::model::ModelKeyError::Stopped(stop) = *error else {
                    panic!("{bound}: expected a storage stop")
                };
                assert_eq!(stop.cause, StopCause::StorageLimit);
                assert_eq!(stop.bound, Some(bound));
            }
            other => panic!("{bound}: expected a storage stop, got {other:?}"),
        }
        assert!(live <= bound, "{bound}: retained {live}");
    }
}

/// FR-203 (cancellation): a stopped handle prevents the product from being
/// built, and retains its first cause.
#[trace("TC-631")]
#[test]
fn a_cancelled_handle_stops_the_build_with_the_first_cause() {
    let world = World::new(&prob_world::no_fault(NO_FAULT));
    let build = |cancel: &Cancel| {
        let root = TestRoot::with_cancel(cancel);
        let item = ItemExec::new(
            root.exec(),
            ExactProbLimits::default().max_state_edge_visits,
        );
        build_product(
            world.request("NoFault", ModelCheckLimits::default()),
            &item,
            cancel,
            crate::prob_world::native_operations::NativeProbabilityOperations,
        )
    };
    assert!(build(&Cancel::new()).is_ok());
    let fixture = FixtureContext::new().with_deadline();
    let cancel = fixture.bounds().cancel();
    cancel.cancel(CancelCause::Requested);
    let result = build(cancel);
    assert!(
        matches!(
            result,
            Err(ProductRefusal::Stopped(ProductStop::Cancelled(
                CancelCause::Deadline
            )))
        ),
        "cancelled build: {result:?}"
    );
    assert_eq!(cancel.cause(), Some(CancelCause::Deadline));
}

/// Two independent retry loops into `phase = 1`: from `phase = 0` the
/// expected cost is 40, from `phase = 2` it is 10.
fn qsl4434_world(threshold: &str, order: &[i64]) -> World {
    let claim = [("Cost", threshold), ("High", ">= rational(15, 1)")]
        .map(|(name, bound)| format!("probabilistic {name} using inf on M over (x: M::Item) under Even on origin {{ expected accumulate cost until holds(x.phase = 1) {bound} }}"))
        .join("\n");
    let model = prob_world::Model {
        package: "test/qsl4434",
        object: "Item",
        population: "items",
        key: "x",
        integers: vec![("Phase", 0, 2)],
        fields: vec![("phase", "ix://test/qsl4434/Phase".to_owned())],
        operations: ["fast", "slow"]
            .into_iter()
            .map(|name| prob_world::Operation {
                name,
                parameters: vec![("done", prob_world::BOOLEAN.to_owned())],
                modifies: vec!["phase"],
                deletes: false,
            })
            .collect(),
        body: format!(
            "pre LiveFast using v on M::Item::fast {{ self.phase = 0 }}\n\
             post Fasted using v on M::Item::fast {{ (done and self.phase = 1) or (not done and self.phase = 0) }}\n\
             pre LiveSlow using v on M::Item::slow {{ self.phase = 2 }}\n\
             post Slowed using v on M::Item::slow {{ (done and self.phase = 1) or (not done and self.phase = 2) }}\n\
             random Item::fast(done) ~ {{ true: 1, false: 1 }};\n\
             random Item::slow(done) ~ {{ true: 1, false: 9 }};\n\
             terminal Done using v on M when {{ self.phase = 1 }};\n\
             reward cost on Item::fast = 20;\n\
             reward cost on Item::slow = 1;\n\
             workload Even on M {{ weight Item::fast = 1; weight Item::slow = 1; }}\n{claim}\n"
        ),
        initial: serde_json::json!({"phase": {"integer": "0"}}),
    };
    let initials = order
        .iter()
        .map(|phase| serde_json::json!({"phase": {"integer": phase.to_string()}}))
        .collect::<Vec<_>>();
    World::with_initials(&model, &initials)
}

/// The public request, under a rational budget of `bits`, small enough that
/// the exact solve gives way to interval iteration.
fn qsl4434_run(world: &World, bits: u64) -> fsl_analyze::analyze::AnalyzeRecord {
    let mut request = world.request("Cost", ModelCheckLimits::default());
    request.limits.max_rational_bits = bits;
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let analysis_root = crate::route::TestRoot::new();
    fsl_analyze::analyze::analyze_items(
        &fsl_analyze::analyze::Engines::fsl().expect("EN-5 registers"),
        vec![fsl_analyze::analyze::exact_probabilistic_item(
            fsl_foundation::RequestIndex::new(0),
            request,
            crate::route::value_limits(),
        )],
        analysis_root.bounds().cancel(),
        &analysis_root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the analysis output allowance admits this request")
    .remove(0)
}

/// Two initial states, in both orders, past the rational budget. FR-203-AC-24
/// aggregates every initial state (the minimum for `>=`) and keeps one entry
/// per initial state; FR-198 stops the interval only when every initial state
/// lies on one side. The claim's minimum here is 10.
#[trace("FR-203-AC-24", "FR-1042-AC-36")]
#[test]
fn qsl4434_expected_reward_bounds_cover_every_initial_state() {
    let mut wrong = Vec::new();
    for order in [[0, 2], [2, 0]] {
        // The two values lie on different sides of 15, so no order may prove it.
        let split = qsl4434_run(&qsl4434_world(">= rational(15, 1)", &order), 5);
        let split = split.terminal().expect("settles").value();
        if matches!(split, fsl_replay::TerminalValue::Proved { .. }) {
            wrong.push(format!("{order:?} >= 15: false claim proved: {split:?}"));
        }
        // Both values meet these bounds.
        for bound in [">= rational(1, 2)", ">= rational(5, 1)"] {
            let record = qsl4434_run(&qsl4434_world(bound, &order), 5);
            let value = record.terminal().expect("settles").value();
            let fsl_replay::TerminalValue::Proved {
                basis: fsl_replay::ProofBasis::ValueBounds { lower, entries, .. },
                ..
            } = value
            else {
                wrong.push(format!(
                    "{order:?} {bound}: true claim not proved: {value:?}"
                ));
                continue;
            };
            if fixture_less(&ratio(10, 1), lower.value()) || entries.len() != 2 {
                wrong.push(format!(
                    "{order:?} {bound}: lower {:?} (claim value 10), {} of 2 entries",
                    lower.value(),
                    entries.len()
                ));
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// The independent checker takes a `>=` expected-reward bound at the minimum
/// over every initial root (FR-201), so it must reject a lower document for
/// `>= 15` when one root's lower value is 1, whichever root comes first.
#[trace("FR-1042-AC-36")]
#[test]
fn qsl4434_checker_rejects_a_bound_one_initial_root_misses() {
    let mut wrong = Vec::new();
    for order in [[0, 2], [2, 0]] {
        let world = qsl4434_world(">= rational(1, 2)", &order);
        let record = qsl4434_run(&world, 5);
        let bytes = record
            .terminal()
            .expect("settles")
            .exact_certificate_document()
            .expect("lower document");
        let mut limits = world.request("Cost", ModelCheckLimits::default()).limits;
        limits.max_rational_bits = 5;
        let limits = fsl_replay::ProbabilityDocumentLimits::for_interval(&limits);
        let read =
            fsl_replay::read_value_bounds_probability_proof_document(bytes, limits, &Cancel::new())
                .expect("readable");
        // The accepted lower rows, restated as evidence for `High` (`>= 15`).
        let high = claim_identity(world.claim("High")).expect("identity");
        let mut document = read.document;
        document.document_mut().identity = high.clone();
        let ranking = String::from_utf8_lossy(bytes).contains("\"ranking\"");
        let restated = fsl_replay::write_value_bounds_proof_document(
            &document,
            read.side,
            fsl_replay::BoundMembers {
                ranking,
                policy: false,
            },
            limits,
            &Cancel::new(),
            None,
        )
        .expect("rewritable");
        let check = world
            .checker()
            .check_document_as(
                world.package.checked().probabilistic_model().claims(),
                &high,
                &restated,
                fsl_replay::CertificateRole::Claim,
                limits,
                &Cancel::new(),
            )
            .expect("the check completes");
        if let fsl_replay::ExactProbabilityCertificateCheck::Accepted(accepted) = check {
            wrong.push(format!(
                "{order:?}: >= 15 accepted at value {:?}",
                accepted.value()
            ));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}
