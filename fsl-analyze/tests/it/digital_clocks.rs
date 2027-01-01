// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-204 (TC-639, TC-642): EN-5's digital-clock product over ADR-028
//! §15.5's `Retx`, decided by the finite-horizon solver.

use filament_checked::model::probabilistic::Bound;
use filament_checked::model::probabilistic::BoundedMeasure;
use filament_checked::model::probabilistic::Event;
use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::Weighting;
use filament_exact::{Cancel, Rational};
use filament_semantic_value::checking::CheckMode;
use fsl_analyze::analyze::claim_identity;
use fsl_analyze::analyze::{
    analyze_items, exact_probabilistic_item, AnalysisSettlement, DispositionKind, Engines,
};
use fsl_analyze::exact_probabilistic::{
    build_product, decide_bounded_event, probe_deep_window_keys, witness_scheduler, ActionChoice,
    EntryChoice, ExactProbLimits, FhResult, MonitorVerdict, ProbBuild, ProbProduct, ProductAction,
    ProductKind, ProductRefusal, ProductRequest, SchedulerChoice, WitnessError, WitnessScope,
};
use fsl_analyze::exact_probabilistic::{
    product_construction_counts, reset_product_construction_counts, ProductStop,
};
use fsl_analyze::exact_probabilistic::{DeadlinePhase, MonitorState};
use fsl_engine_probabilistic::exact_probabilistic::ItemExec;
use fsl_eval::model_subject::ModelSubject;
use fsl_replay::{NotStochasticState, OutcomeItem, TerminalValue, UnavailabilityCause};
use fsl_replay_base::test_support::{fixture_bounds, fixture_origin, prelude::*};
use fsl_semantics::check::{CheckCause, ProbabilisticCause, TimeTypeMismatchReason};
use ix_trace_rs::trace;
use serde_json::json;

use crate::route::TestRoot;
use crate::timed_world::{self, World};

fn ratio(numerator: i64, denominator: i64) -> Rational {
    fixture_rational(numerator, denominator)
}

fn item_exec<'a>(limits: &ExactProbLimits) -> ItemExec<'a> {
    let ctx = fsl_replay_spine::route::route_ctx(fixture_bounds(), crate::route::storage());
    ItemExec::new(ctx, limits.max_state_edge_visits)
}

fn rational_order(left: &Rational, right: &Rational) -> std::cmp::Ordering {
    if fixture_less(left, right) {
        std::cmp::Ordering::Less
    } else if fixture_less(right, left) {
        std::cmp::Ordering::Greater
    } else {
        std::cmp::Ordering::Equal
    }
}

/// `Retx`: `late` is `delivered`, `send(lost)` needs `x >= guard` and resets
/// `x`, the invariant `x <= 2 ms` holds until delivery.
pub(crate) fn retx(guard: &str, reset: bool, declarations: &str, claims: &str) -> World {
    retx_with(
        &[("send", &["late", "x"])],
        guard,
        reset,
        declarations,
        claims,
    )
}

/// The text of [`retx`]'s unit: the claim and declaration lines follow it.
fn retx_body(guard: &str, reset: bool, declarations: &str, claims: &str) -> String {
    let reset = if reset { " and self.x = 0 ms" } else { "" };
    format!(
        "{}\
         pre Send using v on M::Call::send {{ not self.late{guard} }}\n\
         post Sent using v on M::Call::send {{ self.late = not lost{reset} }}\n\
         random M::Call::send(lost) ~ {{ true: 1, false: 9 }};\n\
         time invariant Deadline when {{ not self.late }} {{ self.x <= 2 ms }}\n\
         {declarations}{claims}",
        timed_world::DENSE,
    )
}

/// [`retx`] over the operations `operations`, `send` first.
fn retx_with(
    operations: &[(&str, &[&str])],
    guard: &str,
    reset: bool,
    declarations: &str,
    claims: &str,
) -> World {
    let document = retx_document(operations);
    let body = retx_body(guard, reset, declarations, claims);
    timed_world::world(&document, PROFILES, &body)
}

fn retx_with_source_identity(source_identity: &str, claim: &str) -> World {
    let document = retx_document(&[("send", &["late", "x"])]);
    let body = retx_body(GUARD, true, "", claim);
    timed_world::world_with_source_identity(&document, PROFILES, &body, source_identity)
}

fn retx_document(operations: &[(&str, &[&str])]) -> Vec<u8> {
    let mut document: serde_json::Value =
        serde_json::from_slice(&timed_world::document(&["x"], operations))
            .expect("the timed fixture is JSON");
    let operation = &mut document["types"][1]["operations"][0];
    operation["params"] = json!([{
        "identity": timed_world::ident("Call/send/lost"),
        "name": "lost",
        "typeRef": "ix://filament/native/Boolean",
        "presence": "required",
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"source": {"sourceIdentity": timed_world::ident("spec"),
            "path": "spec.fspec", "startLine": 1, "startColumn": 1}},
    }]);
    serde_json::to_vec(&document).expect("serializes")
}

const PROFILES: &str = "profile ev = \"filament.temporal.timed/v1\";\n\
     profile inf = \"filament.temporal.infinite-trace/v1\";\n";

const GUARD: &str = " and self.x >= 1 ms";

fn deadline_claim(name: &str, scheduler: &str, bound: &str, body: &str) -> String {
    format!(
        "probabilistic {name} using ev on M over (c: M::Call) {scheduler} on origin {{ \
         probability {bound} [ {body}[0 ms, 4 ms] holds(c.late) ] }}\n"
    )
}

fn build(world: &World, claim: &str) -> Result<ProbBuild, ProductRefusal> {
    build_with_limits(world, claim, ExactProbLimits::default())
}

fn build_with_limits(
    world: &World,
    claim: &str,
    limits: ExactProbLimits,
) -> Result<ProbBuild, ProductRefusal> {
    let claim = crate::claims::claim_ref(world.package.checker_record(), claim);
    let item = item_exec(&limits);
    build_product(
        ProductRequest {
            subject: ModelSubject {
                simulation: world.request(),
                proof_bounds: Vec::new(),
            },
            claim,
            limits,
        },
        &item,
        item.cancel(),
        crate::prob_world::native_operations::NativeProbabilityOperations,
    )
}

fn product_or_stop(result: Result<ProbBuild, ProductRefusal>, context: &str) -> ProbProduct {
    match result {
        Ok(ProbBuild::Built(product)) => product,
        Err(ProductRefusal::Expansion(expansion)) => std::panic::panic_any(*expansion),
        Err(ProductRefusal::NotMarkov(cause)) => panic!(
            "{context}: NotMarkov at {:?} draw {:?} random {:?} yielded {} post states",
            cause.transition, cause.drawn_transition, cause.random, cause.post_states,
        ),
        Err(error) => std::panic::panic_any(error),
        Ok(other) => panic!("{context}: expected a product, got {other:?}"),
    }
}

fn assert_construction_limit(result: Result<ProbBuild, ProductRefusal>, setting: &str, bound: u64) {
    let (limit, value) = match result {
        Err(ProductRefusal::Stopped(ProductStop::Limit { limit, value })) => (limit, value),
        Err(ProductRefusal::Stopped(stop)) => std::panic::panic_any(stop),
        Err(ProductRefusal::Expansion(expansion)) => std::panic::panic_any(*expansion),
        Err(error) => std::panic::panic_any(error),
        Ok(other) => panic!("expected {setting}={bound}, got {other:?}"),
    };
    assert_eq!(limit.setting(), setting);
    assert_eq!(value, bound);
}

#[trace("FR-203-AC-14")]
#[test]
fn digital_zero_edges_denies_before_successor_construction() {
    let every = every(GUARD, true);
    let race = one_workload("delay M::Call::send ~ discrete { 1 ms: 1 };\n");
    for (world, claim) in [(&every, "Deadline"), (&race, "Under")] {
        let mut limits = ExactProbLimits::default();
        limits.model.limits.max_transitions = 0;
        reset_product_construction_counts();
        assert_construction_limit(
            build_with_limits(world, claim, limits),
            "exact_prob.max_transitions",
            0,
        );
        let observed = product_construction_counts();
        assert_eq!(observed.relations, 0, "{claim}: no successor relation");
        assert_eq!(observed.targets, 1, "{claim}: only the admitted root");
        assert_eq!(observed.edges, 0, "{claim}: no planned edge");
    }
}

#[trace("FR-203-AC-14")]
#[test]
fn digital_one_edge_denies_before_the_next_target_is_materialized() {
    let every = every("", true);
    let race = one_workload("delay M::Call::send ~ discrete { 1 ms: 1 };\n");
    for (world, claim) in [(&every, "Deadline"), (&race, "Under")] {
        let mut limits = ExactProbLimits::default();
        limits.model.limits.max_transitions = 1;
        reset_product_construction_counts();
        assert_construction_limit(
            build_with_limits(world, claim, limits),
            "exact_prob.max_transitions",
            1,
        );
        let observed = product_construction_counts();
        assert!(
            observed.relations > 0,
            "{claim}: real successors were discovered"
        );
        assert_eq!(observed.targets, 2, "{claim}: root and one admitted target");
        assert_eq!(observed.edges, 1, "{claim}: exactly one planned edge");
    }
}

/// No unit delay is possible; the only moves are the two discrete identities.
fn frozen_discrete(posts: &str, predicate: &str) -> World {
    let document = timed_world::document(
        &["x"],
        &[("send", &["late", "phase"]), ("tick", &["late", "phase"])],
    );
    timed_world::world(
        &document,
        PROFILES,
        &format!(
            "{}{posts}\n\
             time invariant Frozen when {{ true }} {{ self.x <= 0 ms }}\n\
             probabilistic Reach using ev on M over (c: M::Call) \
             under every scheduler on origin {{ probability >= 0.5 \
             [ eventually[0 ms, 0 ms] holds({predicate}) ] }}\n",
            timed_world::DENSE,
        ),
    )
}

#[trace("FR-203-AC-14")]
#[test]
fn digital_full_state_capacity_reuses_existing_keys_before_denying_new_keys() {
    let existing = frozen_discrete(
        "post Send using v on M::Call::send { self.late = pre(self.late) and self.phase = pre(self.phase) }\n\
         post Tick using v on M::Call::tick { self.late = pre(self.late) and self.phase = pre(self.phase) }",
        "c.late",
    );
    let new = frozen_discrete(
        "post Send using v on M::Call::send { self.late = true and self.phase = 0 }\n\
         post Tick using v on M::Call::tick { self.late = true and self.phase = 0 }",
        "c.late",
    );
    let mut limits = ExactProbLimits::default();
    limits.model.limits.max_states = 1;
    limits.model.limits.max_transitions = 2;
    reset_product_construction_counts();
    let _built = product_or_stop(
        build_with_limits(&existing, "Reach", limits),
        "existing keys reuse the root key",
    );
    let observed = product_construction_counts();
    assert_eq!(observed.edges, 2, "both identities reuse the root key");
    reset_product_construction_counts();
    assert_construction_limit(
        build_with_limits(&new, "Reach", limits),
        "exact_prob.max_states",
        1,
    );
    let observed = product_construction_counts();
    assert!(observed.relations > 0);
    assert_eq!(
        observed.targets, 1,
        "the new target is denied before construction"
    );
    assert_eq!(observed.edges, 0);
}

#[trace("FR-203-AC-14")]
#[test]
fn digital_pending_duplicate_keys_share_one_state_slot() {
    let world = frozen_discrete(
        "post Send using v on M::Call::send { self.late = true and self.phase = 0 }\n\
         post Tick using v on M::Call::tick { self.late = true and self.phase = 0 }",
        "c.late",
    );
    let mut limits = ExactProbLimits::default();
    limits.model.limits.max_states = 2;
    limits.model.limits.max_transitions = 2;
    reset_product_construction_counts();
    let built = product_or_stop(
        build_with_limits(&world, "Reach", limits),
        "two pending edges share their new target slot",
    );
    assert_eq!(built.states.len(), 2);
    assert_eq!(built.edges.len(), 2);
    assert_eq!(built.edges[0].to, built.edges[1].to);
    assert_eq!(product_construction_counts().edges, 2);
}

#[trace("FR-203-AC-14")]
#[test]
fn digital_pending_distinct_keys_deny_before_the_second_new_target() {
    let world = frozen_discrete(
        "post Send using v on M::Call::send { self.late = false and self.phase = 1 }\n\
         post Tick using v on M::Call::tick { self.late = false and self.phase = 2 }",
        "c.late",
    );
    let mut limits = ExactProbLimits::default();
    limits.model.limits.max_states = 2;
    reset_product_construction_counts();
    assert_construction_limit(
        build_with_limits(&world, "Reach", limits),
        "exact_prob.max_states",
        2,
    );
    let observed = product_construction_counts();
    assert_eq!(
        observed.targets, 2,
        "root and the first distinct pending target"
    );
    assert_eq!(
        observed.edges, 1,
        "the second distinct key has no planned edge"
    );
}

#[trace("FR-203-AC-14", "FR-204-AC-3")]
#[test]
fn digital_race_merges_repeated_outcomes_at_full_edge_and_state_capacity() {
    let document = retx_document(&[("send", &["late", "x"])]);
    let body = retx_body(
        GUARD,
        true,
        "delay M::Call::send ~ discrete { 1 ms: 1 };\n\
         workload One on M { weight Call::send = 1; }\n",
        &deadline_claim("Under", "under One", ">= 0.5", "eventually"),
    )
    .replace("self.late = not lost", "self.late = true");
    let world = timed_world::world(&document, PROFILES, &body);
    let mut limits = ExactProbLimits::default();
    limits.model.limits.max_states = 2;
    limits.model.limits.max_transitions = 1;
    reset_product_construction_counts();
    let built = product_or_stop(
        build_with_limits(&world, "Under", limits),
        "both random draws reuse one admitted race edge",
    );
    assert_eq!(built.states.len(), 2);
    assert_eq!(built.edges.len(), 1);
    assert_eq!(built.edges[0].probability.as_ref(), &ratio(1, 1));
    assert!(
        built.edges[0].draw.is_none(),
        "the merged edge has no single draw"
    );
    assert_eq!(product_construction_counts().edges, 1);
}

#[trace("FR-203-AC-14")]
#[test]
fn digital_boundary_equal_capacity_completes() {
    let world = every(GUARD, true);
    let baseline = product(&world, "Deadline");
    let mut limits = ExactProbLimits::default();
    limits.model.limits.max_states = baseline.states.len();
    limits.model.limits.max_transitions = baseline.edges.len();
    let built = product_or_stop(
        build_with_limits(&world, "Deadline", limits),
        "the exact product fits its boundary",
    );
    assert_eq!(built.states.len(), baseline.states.len());
    assert_eq!(built.edges.len(), baseline.edges.len());
    assert_eq!(
        initial_value(&built, Bound::AtLeast(ratio(99, 100))),
        initial_value(&baseline, Bound::AtLeast(ratio(99, 100))),
    );
}

#[trace("FR-204-AC-62", "FR-203-AC-14")]
#[test]
fn a_clock_only_successor_needs_a_novel_position_in_digital_and_region_products() {
    for (guard, route) in [(GUARD, "digital"), (" and self.x > 1 ms", "region")] {
        let world = every(guard, true);
        let built = product(&world, "Deadline");
        let root = built.initial[0].2;
        let delay = built
            .outgoing(root)
            .iter()
            .find(|edge| matches!(edge.choice, ProductAction::UnitDelay))
            .expect("the clock can advance before send");
        assert_ne!(delay.to, root);
        assert!(!delay.elapsed.is_zero());
        let source: serde_json::Value =
            serde_json::from_slice(&built.states[root.index()].model).unwrap();
        let target: serde_json::Value =
            serde_json::from_slice(&built.states[delay.to.index()].model).unwrap();
        let source = &source[4][1];
        let target = &target[4][1];
        assert_eq!(source[0], route);
        assert_eq!(target[0], route);
        assert!(!source[1].is_null());
        assert_eq!(
            source[1], target[1],
            "the delay leaves the discrete row equal"
        );
        assert_ne!(source[4], target[4], "the clock remainder changes");

        let mut limits = ExactProbLimits::default();
        limits.model.limits.max_states = 1;
        reset_product_construction_counts();
        assert_construction_limit(
            build_with_limits(&world, "Deadline", limits),
            "exact_prob.max_states",
            1,
        );
        let observed = product_construction_counts();
        assert_eq!(
            observed.targets, 1,
            "only the root was constructed on {route}"
        );
        assert_eq!(observed.edges, 0, "no delay edge was retained on {route}");
    }
}

fn product(world: &World, claim: &str) -> ProbProduct {
    product_or_stop(build(world, claim), claim)
}

fn refusal(world: &World, claim: &str) -> ProductRefusal {
    build(world, claim).expect_err("the build is refused")
}

fn initial_value(product: &ProbProduct, bound: Bound) -> Rational {
    let limits = ExactProbLimits::default();
    let result = decide_bounded_event(product, &bound, &limits, &item_exec(&limits))
        .unwrap_or_else(|error| std::panic::panic_any(error));
    let FhResult::Exact { values, .. } = result else {
        panic!("exact values: {result:?}");
    };
    values[product.initial[0].2.index()].as_ref().fixture_copy()
}

fn every_claims() -> String {
    format!(
        "{}{}{}",
        deadline_claim("Deadline", "under every scheduler", ">= 0.99", "eventually"),
        deadline_claim("Max", "under every scheduler", "<= 0.999", "eventually"),
        deadline_claim("Always", "under every scheduler", ">= 0.99", "always"),
    )
}

fn every(guard: &str, reset: bool) -> World {
    retx(guard, reset, "", &every_claims())
}

/// FR-196-AC-21: a refused timed guard leaves the digital successor relation
/// undecided instead of treating the guard as disabled.
#[trace("FR-196-AC-21")]
#[test]
fn digital_refused_timed_guard_is_an_undecided_successor() {
    let document = retx_document(&[("send", &["late", "x"])]);
    let body = retx_body(
        " and narrow(self.phase + 3) >= 0",
        true,
        "function narrow using v(n: Integer): Int[0, 2] pure { n }\n",
        &every_claims(),
    );
    let world = timed_world::world_with_mode(&document, PROFILES, &body, CheckMode::Kernel);

    assert!(matches!(
        refusal(&world, "Deadline"),
        ProductRefusal::UndecidedSuccessor(_)
    ));
}

/// FR-204-AC-1 (TC-639 step 1): over every scheduler the minimum is `99/100`
/// and the maximum `9999/10000`. This is the values half of FR-204-AC-1; the
/// proved/refuted settlement and the refutation path with its replay are not
/// asserted here.
#[trace("TC-639", "FR-204-AC-1")]
#[test]
fn deadline_extrema_over_every_scheduler() {
    let world = every(GUARD, true);
    let built = product(&world, "Deadline");
    assert_eq!(built.kind, ProductKind::Mdp);
    assert_eq!(
        initial_value(&built, Bound::AtLeast(ratio(99, 100))),
        ratio(99, 100)
    );
    assert_eq!(
        initial_value(&built, Bound::AtMost(ratio(999, 1000))),
        ratio(9999, 10000)
    );
    // The scheduler's delays are named unit delays, not an operation.
    assert!(built
        .edges
        .iter()
        .any(|edge| matches!(edge.choice, ProductAction::UnitDelay) && edge.action.is_none()));
}

/// FR-204-AC-4 (TC-639 step 4): a `send` without guard or reset is a
/// zero-delay cycle, and an `always` event has no digital reading.
#[trace("TC-639", "FR-204-AC-4")]
#[test]
fn zero_delay_cycle_and_form_shape_settle_verdicts() {
    // Without a guard or a reset `send` loops at the initial state with zero
    // delay; time must diverge, so the cycle's end component is transient.
    let cyclic = every("", false);
    let built = product(&cyclic, "Deadline");
    assert_eq!(
        exact_initial(&built, Bound::AtLeast(ratio(99, 100))),
        Some(ratio(1, 1))
    );

    // An `always` window is the complement of an `eventually` window.
    let world = every(GUARD, true);
    let always = product(&world, "Always");
    assert_eq!(
        exact_initial(&always, Bound::AtLeast(ratio(99, 100))),
        Some(ratio(0, 1))
    );
}

/// Equal-named claims in separate packages each settle over their own product
/// and keep distinct `{node, occurrence}` identities.
fn assert_each_timed_form_settles_for_its_claim(first: &str, second: &str) {
    let worlds = [
        retx_with_source_identity("fr-239-first", first),
        retx_with_source_identity("fr-239-second", second),
    ];
    let mut occurrences = Vec::new();
    let engines = Engines::fsl().expect("the linked EN-5 engine is admitted");
    for world in &worlds {
        let claims = crate::claims::claim_refs(world.package.checker_record());
        assert_eq!(claims.len(), 1);
        let claim = claims[0];
        let exec = item_exec(&ExactProbLimits::default());
        let built = product_or_stop(
            build_product(
                ProductRequest {
                    subject: ModelSubject {
                        simulation: world.request(),
                        proof_bounds: Vec::new(),
                    },
                    claim,
                    limits: ExactProbLimits::default(),
                },
                &exec,
                exec.cancel(),
                crate::prob_world::native_operations::NativeProbabilityOperations,
            ),
            "the timed form builds a product",
        );
        let identity = claim
            .claim()
            .occurrence()
            .cloned()
            .expect("package identity");
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let item = exact_probabilistic_item(
            fsl_foundation::RequestIndex::new(occurrences.len()),
            ProductRequest {
                subject: ModelSubject {
                    simulation: world.request(),
                    proof_bounds: Vec::new(),
                },
                claim,
                limits: ExactProbLimits::default(),
            },
            timed_world::VALUE_LIMITS,
        )
        .at_claim(
            &world.package,
            fsl_route::request::ItemKind::Formula,
            &identity,
        );
        let record = {
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            let root = TestRoot::new();
            analyze_items(
                &engines,
                vec![item],
                root.bounds().cancel(),
                &root.exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        }
        .remove(0);
        assert!(
            matches!(
                record.terminal().expect("a terminal record").value(),
                TerminalValue::Proved { .. } | TerminalValue::Refuted
            ),
            "the selected timed claim settles exactly: {record:#?}"
        );
        assert_eq!(
            fsl_replay::claim_locus_wire(record.claim.as_ref().expect("result claim"))
                .expect("result locus"),
            fsl_replay::claim_locus_wire(&identity).expect("selected claim locus"),
            "the result locus is the selected claim's identity"
        );
        occurrences.push(identity);
    }
    assert_ne!(
        occurrences[0], occurrences[1],
        "each claim keeps its own identity"
    );
}

/// FR-498-AC-3 (TC-1288 step 3): two claims with the same name whose
/// `always` event is decided as a complement each settle over their own
/// product and keep their own identity.
#[trace("FR-498-AC-3", "TC-1288")]
#[test]
fn timed_form_shape_names_the_selected_claim_among_equal_names() {
    assert_each_timed_form_settles_for_its_claim(
        &deadline_claim("Same", "under every scheduler", ">= 0.99", "always"),
        &deadline_claim("Same", "under every scheduler", ">= 0.5", "always"),
    );
}

/// FR-498-AC-3 (TC-1288 step 3): the same for two same-named elapsed-time
/// claims.
#[trace("FR-498-AC-3", "TC-1288")]
#[test]
fn timed_form_shape_names_the_selected_elapsed_claim_among_equal_names() {
    let elapsed = |threshold: &str| {
        format!(
            "probabilistic Same using ev on M over (c: M::Call) under every scheduler on origin {{ \
             quantile 0.5 of (elapsed from holds(not c.late) until holds(c.late) within 4 ms) \
             <= {threshold} ms }}\n"
        )
    };
    assert_each_timed_form_settles_for_its_claim(&elapsed("1"), &elapsed("2"));
}

/// FR-204-AC-4: unbounded claims over a model with a zero-delay cycle are
/// decided with time divergence: each builds a product with no monitor.
#[trace("TC-639", "FR-204-AC-4")]
#[test]
fn unbounded_digital_cycles_settle_with_monitorless_state_identity() {
    let world = retx(
        "",
        false,
        "reward sends on M::Call::send = 1;\n",
        concat!(
            "probabilistic Reach using inf on M over (c: M::Call) under every scheduler on origin ",
            "{ probability >= 0.5 [ eventually holds(c.late) ] }\n",
            "probabilistic Cost using inf on M over (c: M::Call) under every scheduler on origin ",
            "{ expected accumulate sends until holds(c.late) <= 5 }\n",
        ),
    );
    for name in ["Reach", "Cost"] {
        let built = product(&world, name);
        assert!(!built.states.is_empty(), "{name}");
        assert!(
            built.states.iter().all(|state| state.monitor.is_none()),
            "{name}"
        );
    }
}

/// FR-204-AC-2 (TC-639 step 2): a strict guard is decided over clock regions.
#[trace("TC-639", "FR-204-AC-2")]
#[test]
fn a_strict_guard_is_decided_over_regions() {
    let world = every(" and self.x > 1 ms", true);
    let built = product(&world, "Deadline");
    assert_eq!(built.kind, ProductKind::Mdp);
    assert_eq!(
        exact_initial(&built, Bound::AtLeast(ratio(99, 100))),
        Some(ratio(99, 100))
    );
    assert_eq!(
        exact_initial(&built, Bound::AtMost(ratio(999, 1000))),
        Some(ratio(999, 1000))
    );
}

fn one_workload(declarations: &str) -> World {
    retx(
        GUARD,
        true,
        &format!("{declarations}workload One on M {{ weight Call::send = 1; }}\n"),
        &format!(
            "{}{}",
            deadline_claim("Under", "under One", ">= 0.99", "eventually"),
            deadline_claim("UnderMax", "under One", "<= 0.999", "eventually"),
        ),
    )
}

/// FR-204-AC-3 (TC-639 step 3): a `discrete` delay under a workload is a DTMC
/// of exact value `159129/160000`, and an `exponential` one under the workload
/// is unsupported for exact evidence. The same `discrete` declaration over
/// every scheduler is decided (`discrete_delay_applies_over_every_scheduler`).
#[trace("TC-639", "FR-204-AC-3")]
#[test]
fn discrete_delays_under_a_workload_are_a_chain() {
    let world = one_workload("delay M::Call::send ~ discrete { 1 ms: 1, 2 ms: 1 };\n");
    let built = product(&world, "Under");
    assert_eq!(built.kind, ProductKind::Dtmc);
    assert_eq!(
        initial_value(&built, Bound::AtLeast(ratio(99, 100))),
        ratio(159_129, 160_000)
    );

    let exponential = one_workload("delay M::Call::send ~ exponential(1);\n");
    assert!(matches!(
        refusal(&exponential, "Under"),
        ProductRefusal::DelayDistribution { .. }
    ));
}

/// A digital refusal reports its actual filtered model posts, rather than
/// the larger discrete successor set before the reset invariants are applied.
#[trace("TC-639", "FR-204-AC-3", "FR-187-AC-3")]
#[test]
fn not_markov_evidence_uses_the_actual_filtered_digital_posts() {
    use fsl_eval::simulation::TransitionSystem;

    let mut document: serde_json::Value =
        serde_json::from_slice(&retx_document(&[("send", &["late", "x", "phase"])]))
            .expect("the timed fixture is JSON");
    document["types"][1]["fields"]
        .as_array_mut()
        .expect("Call fields")
        .push(timed_world::wire_field("y", "ix://filament/native/Clock"));
    let document = serde_json::to_vec(&document).expect("serializes");
    // The unreset y advances to 1 ms while x resets to zero. Upper bounds
    // are the admitted invariant syntax, so y <= 0 removes phases 2 and 3.
    let body = retx_body(
        GUARD,
        true,
        "delay M::Call::send ~ discrete { 1 ms: 1 };\n\
         workload One on M { weight Call::send = 1; }\n\
         time invariant Filter when { self.phase >= 2 } { self.y <= 0 ms }\n",
        &deadline_claim("Under", "under One", ">= 0.99", "eventually"),
    );
    let world = timed_world::world(&document, PROFILES, &body);
    let ProductRefusal::NotMarkov(cause) = refusal(&world, "Under") else {
        panic!("two filtered model posts still break the Markov condition");
    };
    assert_eq!(cause.post_states, 2);
    let system = world.system();
    let [initial] = <[_; 1]>::try_from(
        system
            .try_initial(&mut crate::route::TestRoot::new().exec())
            .unwrap_or_else(|error| std::panic::panic_any(error)),
    )
    .expect("one initial model state");
    let actions = system
        .actions(&initial, &mut crate::route::TestRoot::new().exec())
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .expect("decided");
    let draw = actions
        .iter()
        .flat_map(|action| &action.draws)
        .find(|draw| draw.transition == cause.drawn_transition)
        .expect("the actual draw identified by the refusal");
    assert_eq!(
        draw.successors.len(),
        4,
        "phase is unconstrained by the postcondition"
    );
    let expected = draw
        .successors
        .iter()
        .filter(|(_, post)| {
            let phase = post
                .state()
                .populations
                .values()
                .flat_map(|population| population.values())
                .flat_map(|object| &object.fields)
                .find(|(key, _)| key.node.ends_with("/phase"))
                .map(|(_, value)| value.as_ref())
                .expect("a phase field");
            let filament_exact::Value::Integer(phase) = phase else {
                panic!("an integer phase: {phase:?}");
            };
            fixture_integer_less(phase, &fixture_integer_value(2))
        })
        .map(|(_, post)| {
            system
                .state_key(
                    post,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &TestRoot::new().exec(),
                )
                .unwrap_or_else(|error| std::panic::panic_any(error))
                .1
        })
        .collect::<Vec<_>>();
    assert_eq!(expected.len(), 2, "unreset y rules out phase 2 and 3");
    assert_eq!(cause.post_state_examples, expected);
    assert_ne!(cause.post_state_examples[0], cause.post_state_examples[1]);
}

/// FR-204-AC-3 (TC-639): delay admission is scoped to the selected subject
/// model, so its own distribution is refused while another model's is ignored.
#[trace("FR-204-AC-3", "TC-639")]
#[test]
fn delay_admission_is_scoped_to_the_selected_subject_model() {
    const OTHER_PACKAGE: &str = "test/other-timed";
    let subject_delay = retx(
        GUARD,
        true,
        "delay M::Call::send ~ exponential(1);\n",
        &deadline_claim(
            "SubjectDelay",
            "under every scheduler",
            ">= 0.99",
            "eventually",
        ),
    );
    let ProductRefusal::DelayDistribution { operation } = refusal(&subject_delay, "SubjectDelay")
    else {
        panic!("the subject model's delay distribution is unsupported");
    };
    assert!(operation.contains("send"), "{operation}");

    let primary = retx_document(&[("send", &["late", "x"])]);
    let other = String::from_utf8(timed_world::document(&["x"], &[("send", &["late", "x"])]))
        .expect("fixture is UTF-8")
        .replace(timed_world::PACKAGE, OTHER_PACKAGE)
        .into_bytes();
    let body = format!(
        "model Other = \"{OTHER_PACKAGE}\";\ntime Other dense unit ms;\n{}",
        retx_body(
            GUARD,
            true,
            "delay Other::Call::send ~ exponential(1);\n",
            &deadline_claim("Deadline", "under every scheduler", ">= 0.99", "eventually",),
        )
        .replace(
            "time invariant Deadline when { not self.late } { self.x <= 2 ms }\n",
            ""
        ),
    );
    let world = timed_world::world_built_with_packages(&primary, &[&other], PROFILES, &body);
    let built = product(&world, "Deadline");
    assert_eq!(built.kind, ProductKind::Mdp);
    assert!(!built.states.is_empty());
}

/// FR-204-AC-5 (TC-642): under a workload that gives no delay distribution the
/// delay stays the scheduler's: minimum `99/100`, maximum `9999/10000`.
#[trace("TC-642", "FR-204-AC-5")]
#[test]
fn free_delays_under_a_workload_are_decided_by_minimum_and_maximum() {
    let world = one_workload("");
    let built = product(&world, "Under");
    assert_eq!(built.kind, ProductKind::Mdp);
    assert_eq!(
        initial_value(&built, Bound::AtLeast(ratio(99, 100))),
        ratio(99, 100)
    );
    assert_eq!(
        initial_value(&built, Bound::AtMost(ratio(999, 1000))),
        ratio(9999, 10000)
    );
}

/// FR-243-AC-2 (TC-698): over a timed subject, a probabilistic claim that
/// names `exact` evidence routes to EN-5 (the digital-clock route) and one that
/// names `statistical` evidence to EN-4; neither is marked a timed item, which
/// would restrict it to EN-6. The route is a function of the capability kind
/// and the evidence kind alone.
#[trace("TC-698", "FR-243-AC-2")]
#[test]
fn exact_timed_claims_route_to_en5_and_statistical_ones_to_en4() {
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_route::request::{items_with_evidence, EvidenceSelection};
    use fsl_semantics::check::{RequirementMap, RequirementRecord};

    let world = retx(
        GUARD,
        true,
        "workload One on M { weight Call::send = 1; }\n",
        &format!(
            "{}probabilistic Sampled using ev on M over (c: M::Call) under One on origin \
             with alpha 0.1, beta 0.1, indifference 0.005 \
             {{ probability >= 0.99 [ eventually[0 ms, 4 ms] holds(c.late) ] }}\n",
            deadline_claim("Deadline", "under every scheduler", ">= 0.99", "eventually")
        ),
    );
    let claims = world.package.checker_record();
    let context = FixtureContext::new();
    let node = |fill: u8| crate::fixture_ids::node_key([fill]);
    let record = |name: &str, fill: u8| {
        let claim = crate::claims::claim_ref(claims, name);
        RequirementRecord::model_claim(
            fsl_semantics::check::probabilistic_claim_requirements(claim.claim(), node(fill)),
            node(99),
            context.bounds(),
            context.storage(),
        )
        .expect("fixture requirement record fits")
    };
    let exact = record("Deadline", 1);
    let sampled = record("Sampled", 2);
    assert!(!exact.requirements().timed() && !sampled.requirements().timed());
    let records = RequirementMap::from_records(
        [
            (
                OccurrenceKey::new(node(1), fixture_origin("claim", 0)),
                exact,
            ),
            (
                OccurrenceKey::new(node(2), fixture_origin("claim", 0)),
                sampled,
            ),
        ],
        context.bounds(),
        context.storage(),
    )
    .expect("fixture requirement map fits");
    let registry = crate::probabilistic_request_support::registry();
    let items = items_with_evidence(&records, &registry, None, EvidenceSelection::Record);
    let routed: Vec<_> = items
        .iter()
        .map(crate::probabilistic_request_support::candidate_ids)
        .collect();
    assert_eq!(routed, [vec!["en-5".to_owned()], vec!["en-4".to_owned()]]);
}

/// The second operation of the mixed races: it modifies `retried`, has no
/// guard, and is enabled until it has run.
const TICK: &str = "pre Tick using v on M::Call::tick { not self.retried }\n\
     post Ticked using v on M::Call::tick { self.retried = true }\n";

fn with_tick(declarations: &str, claims: &str) -> World {
    retx_with(
        &[("send", &["late", "x"]), ("tick", &["retried"])],
        GUARD,
        true,
        &format!(
            "{TICK}{declarations}workload Both on M {{ weight Call::send = 1; \
             weight Call::tick = 1; }}\n"
        ),
        claims,
    )
}

fn claim_over(name: &str, scheduler: &str, bound: &str, event: &str) -> String {
    format!(
        "probabilistic {name} using ev on M over (c: M::Call) {scheduler} on origin \
         {{ probability {bound} [ {event} ] }}\n"
    )
}

/// The digital clocks and the deadline clock a product key carries, scaled
/// back to model units: `(clock values, deadline clock)`.
fn digital_clocks_of(key: &fsl_analyze::exact_probabilistic::ProbKey) -> (Vec<u64>, Option<u64>) {
    let product: serde_json::Value = serde_json::from_slice(&key.model).expect("a product key");
    let digital = &product[4][1];
    assert_eq!(digital[0], "digital");
    let count = |value: &serde_json::Value| -> u64 {
        value
            .as_str()
            .and_then(|text| text.parse().ok())
            .expect("a decimal count")
    };
    let scale = count(&digital[3]);
    let clocks = digital[4]
        .as_array()
        .expect("clock rows")
        .iter()
        .map(|clock| count(&clock[1]) / scale)
        .collect();
    let deadline = digital[5].as_array().map(|row| count(&row[2]) / scale);
    (clocks, deadline)
}

/// FR-204-AC-3 and AC-5 (TC-639, TC-642): `tick`'s given 3 ms lies outside
/// its window while `send` waits, so `tick` does not race (ADR-026 SD-2) and
/// the racing delays are all free: the state offers `UnitDelay` and one
/// `WorkloadResolve{send, 0}`, which resolves to `send` only and is a
/// distribution of mass one on its own; no `FreeDelays` row has an empty
/// given vector. The minimum and maximum stay the free delay's `99/100` and
/// `9999/10000`, and a deadline of 0 where the capped deadline clock makes
/// every choice's targets coincide still solves.
#[trace("TC-639", "FR-204-AC-3")]
#[trace("TC-642", "FR-204-AC-5")]
#[test]
fn mixed_given_and_free_races_keep_each_choice_a_distribution() {
    let world = with_tick(
        "delay M::Call::tick ~ discrete { 3 ms: 1 };\n",
        &format!(
            "{}{}{}",
            claim_over(
                "Now",
                "under Both",
                ">= 0.5",
                "eventually[0 ms, 0 ms] holds(c.late)"
            ),
            deadline_claim("Under", "under Both", ">= 0.99", "eventually"),
            deadline_claim("UnderMax", "under Both", "<= 0.999", "eventually"),
        ),
    );
    for name in ["Now", "Under"] {
        let built = product(&world, name);
        let mut mass: std::collections::BTreeMap<(usize, String), Rational> =
            std::collections::BTreeMap::new();
        for edge in &built.edges {
            if let ProductAction::FreeDelays(rows) = &edge.choice {
                assert!(
                    rows.iter().all(|row| !row.given.is_empty()),
                    "{name}: a FreeDelays row names a racing given delay: {rows:?}"
                );
            }
            if let ProductAction::WorkloadResolve { identity, delay } = &edge.choice {
                let total = mass
                    .entry((edge.from.index(), format!("{:?}", edge.choice)))
                    .or_insert_with(|| ratio(0, 1));
                *total = fixture_add(total, edge.probability.as_ref());
                assert_eq!(*delay, 0, "{name}: the all-free resolution is now");
                assert!(
                    identity.operation.contains("Call/send"),
                    "{name}: {identity:?}"
                );
                assert_eq!(
                    edge.action.as_ref(),
                    Some(identity),
                    "{name}: `tick` does not race, so the workload resolves to `send`"
                );
            }
        }
        // Under `Now` the deadline passes at the first unit delay, before
        // `send` is enabled, so no resolution is reached.
        assert_eq!(
            mass.is_empty(),
            name == "Now",
            "{name}: the free delay is a choice"
        );
        for (choice, total) in &mass {
            assert_eq!(*total, ratio(1, 1), "{name}: {choice:?}");
        }
    }
    let now = product(&world, "Now");
    assert_eq!(
        initial_value(&now, Bound::AtLeast(ratio(1, 2))),
        ratio(0, 1)
    );
    let built = product(&world, "Under");
    assert_eq!(built.kind, ProductKind::Mdp);
    assert_eq!(
        initial_value(&built, Bound::AtLeast(ratio(99, 100))),
        ratio(99, 100)
    );
    assert_eq!(
        initial_value(
            &product(&world, "UnderMax"),
            Bound::AtMost(ratio(999, 1000))
        ),
        ratio(9999, 10000)
    );
}

/// FR-204-AC-3 (TC-639): identities that tie at one delay run in sequence on
/// one edge, and the edge carries the sum of their rewards. the requirement owns the
/// race; no acceptance criterion states this behaviour.
#[trace("TC-639")]
#[test]
fn tied_identities_sum_their_rewards_on_one_edge() {
    let world = with_tick(
        "delay M::Call::send ~ discrete { 1 ms: 1 };\n\
         delay M::Call::tick ~ discrete { 1 ms: 1 };\n\
         reward cost on M::Call::send = 1;\n\
         reward cost on M::Call::tick = 2;\n",
        &deadline_claim("Tie", "under Both", ">= 0.5", "eventually"),
    );
    let built = product(&world, "Tie");
    let start = built.initial[0].2;
    let race: Vec<_> = built
        .edges
        .iter()
        .filter(|edge| edge.from == start)
        .collect();
    assert!(!race.is_empty());
    for edge in race {
        let cost: Vec<_> = edge
            .rewards
            .iter()
            .filter(|(name, _)| name.as_str() == "cost")
            .map(|(_, value)| value)
            .collect();
        assert!(
            matches!(cost.as_slice(), [filament_exact::Value::Integer(sum)] if *sum == fixture_integer_value(3)),
            "{edge:?}"
        );
    }
}

/// "Admission" (TC-639): a `Reach` and an `ExpectedReward` claim over a
/// timed subject label the digital product. The send is forced by the
/// invariant and delivers with probability 9/10, so delivery is certain and
/// the expected number of sends is `10/9` under every scheduler.
#[trace("TC-639")]
#[test]
fn reach_and_expected_reward_label_the_digital_product() {
    use fsl_analyze::exact_probabilistic::{
        decide_expected_reward, decide_reachability, ExtRational, UnboundedObjective,
    };
    let world = retx(
        GUARD,
        true,
        "reward sends on M::Call::send = 1;\n",
        &format!(
            "{}{}",
            "probabilistic Reach using inf on M over (c: M::Call) under every scheduler on origin \
             { probability >= 0.5 [ eventually holds(c.late) ] }\n",
            "probabilistic Cost using inf on M over (c: M::Call) under every scheduler on origin \
             { expected accumulate sends until holds(c.late) <= 5 }\n",
        ),
    );
    for name in ["Reach", "Cost"] {
        let built = product(&world, name);
        let target: Vec<bool> = built.labels.iter().map(|labels| labels[0]).collect();
        assert!(target.iter().any(|reached| *reached), "{name}");
        let start = built.initial[0].2.index();
        for objective in [UnboundedObjective::Min, UnboundedObjective::Max] {
            let limits = ExactProbLimits::default();
            let result = if name == "Reach" {
                decide_reachability(&built, &target, objective, &limits, &item_exec(&limits))
            } else {
                decide_expected_reward(
                    &built,
                    &target,
                    "sends",
                    objective,
                    &limits,
                    &item_exec(&limits),
                )
            }
            .unwrap_or_else(|error| std::panic::panic_any(error));
            let expected = if name == "Reach" {
                ratio(1, 1)
            } else {
                ratio(10, 9)
            };
            let ExtRational::Finite(actual) = &result.values[start] else {
                panic!("{name}: expected a finite value");
            };
            assert_eq!(actual.as_ref(), &expected, "{name}");
        }
    }
}

/// "Admission" (TC-639): `holds(A) until[0 ms, D] holds(B)` is a deadline
/// event with the extrema of the `eventually` form.
#[trace("TC-639")]
#[test]
fn an_until_deadline_has_the_same_extrema() {
    let world = retx(
        GUARD,
        true,
        "",
        &format!(
            "{}{}",
            deadline_claim(
                "Until",
                "under every scheduler",
                ">= 0.99",
                "holds(not c.late) until"
            ),
            deadline_claim(
                "UntilMax",
                "under every scheduler",
                "<= 0.999",
                "holds(not c.late) until"
            ),
        ),
    );
    assert_eq!(
        initial_value(&product(&world, "Until"), Bound::AtLeast(ratio(99, 100))),
        ratio(99, 100)
    );
    assert_eq!(
        initial_value(
            &product(&world, "UntilMax"),
            Bound::AtMost(ratio(999, 1000))
        ),
        ratio(9999, 10000)
    );
}

/// "Admission" (TC-639): a state where no identity races and delay is
/// bounded is a time-lock and ends its run. The `send` is enabled at `x = 1`,
/// but its only delay, 5 ms, lies outside its window.
#[trace("TC-639")]
#[test]
fn a_bounded_state_where_nothing_races_is_a_time_lock() {
    let world = one_workload("delay M::Call::send ~ discrete { 5 ms: 1 };\n");
    let _ = product(&world, "Under");
}

/// FR-204-AC-1 (TC-639 step 1): the clocks span the AC's ranges, `x` from 0
/// to 2 and the deadline clock from 0 to 5 (one past `D = 4 ms`). This is the
/// clock-range clause of FR-204-AC-1 only.
#[trace("TC-639", "FR-204-AC-1")]
#[test]
fn clocks_span_the_declared_ranges() {
    let world = every(GUARD, true);
    let built = product(&world, "Deadline");
    let mut x = std::collections::BTreeSet::new();
    let mut deadline = std::collections::BTreeSet::new();
    for key in &built.states {
        let (clocks, elapsed) = digital_clocks_of(key);
        x.insert(clocks[0]);
        deadline.extend(elapsed);
    }
    assert_eq!(x.into_iter().collect::<Vec<_>>(), [0, 1, 2]);
    assert_eq!(deadline.into_iter().collect::<Vec<_>>(), [0, 1, 2, 3, 4, 5]);
}

/// (TC-642): at the quiescent idle-delayed key at `D`, `IdleObserve`
/// reads the predicates at `D` with elapsed time `D`, and `IdleDelay` crosses
/// `D` to elapsed `D + 1`, which rejects.
/// The predicate never holds, so the success-at-`D` half of FR-204-AC-5 is not
/// asserted: this checks the distinct actions, post-keys and phases only.
#[trace("TC-642")]
#[test]
fn idle_observe_reads_at_the_deadline_and_idle_delay_crosses_it() {
    let world = retx(
        GUARD,
        true,
        "",
        &claim_over(
            "Never",
            "under every scheduler",
            ">= 0.5",
            "eventually[0 ms, 4 ms] holds(c.retried)",
        ),
    );
    let built = product(&world, "Never");
    let at_deadline = built.edges.iter().find(|edge| {
        matches!(edge.choice, ProductAction::IdleObserve)
            && digital_clocks_of(&built.states[edge.from.index()]).1 == Some(4)
    });
    let observe = at_deadline.expect("an observation at D");
    let source = observe.from;
    let delay = built
        .edges
        .iter()
        .find(|edge| edge.from == source && matches!(edge.choice, ProductAction::IdleDelay))
        .expect("a delay across D from the same key");
    let observed = &built.states[observe.to.index()];
    let crossed = &built.states[delay.to.index()];
    assert_eq!(digital_clocks_of(observed).1, Some(4));
    assert_eq!(digital_clocks_of(crossed).1, Some(5));
    let phase = |key: &fsl_analyze::exact_probabilistic::ProbKey| match key.monitor {
        Some(MonitorState::Deadline { phase, .. }) => phase,
        other => panic!("a deadline monitor: {other:?}"),
    };
    assert_eq!(phase(observed), DeadlinePhase::Pending);
    assert_eq!(phase(crossed), DeadlinePhase::Reject);
}

/// FR-202 (TC-642): a randomized entry at a plain MDP state, where
/// the scheduler chooses between `UnitDelay` and `WorkloadResolve`, is bounded
/// by the transition limit: two alternatives pass a limit of 2 and refuse a
/// limit of 1.
#[trace("TC-642")]
#[test]
fn a_randomized_mdp_entry_is_bounded_by_the_transition_limit() {
    let world = one_workload("");
    let built = product(&world, "Under");
    let choosing = built
        .ids()
        .find(|state| {
            built
                .outgoing(*state)
                .iter()
                .any(|edge| matches!(edge.choice, ProductAction::WorkloadResolve { .. }))
        })
        .expect("a state offers WorkloadResolve beside UnitDelay");
    let mut policy: Vec<Option<SchedulerChoice>> =
        vec![Some(SchedulerChoice::Deterministic(ActionChoice(0))); built.states.len()];
    let fixture = item_exec(&ExactProbLimits::default());
    policy[choosing.index()] = Some(SchedulerChoice::Randomized(vec![
        (
            ActionChoice(0),
            fixture.copy(&ratio(1, 2)).expect("fixture probability"),
        ),
        (
            ActionChoice(1),
            fixture.copy(&ratio(1, 2)).expect("fixture probability"),
        ),
    ]));
    let mut accepting = vec![false; built.states.len()];
    for (state, verdict) in &built.decided {
        accepting[state.index()] = *verdict == MonitorVerdict::Accept;
    }
    let capped = |max: usize| {
        let mut limits = ExactProbLimits::default();
        limits.model.limits.max_transitions = max;
        limits
    };
    let entries = |max: usize| {
        let limits = capped(max);
        witness_scheduler(
            &built,
            &policy,
            WitnessScope::Workload,
            built.initial[0].2,
            &accepting,
            &limits,
            &item_exec(&limits),
        )
    };
    let admitted = entries(2).expect("two alternatives fit a limit of two");
    let randomized = admitted
        .iter()
        .find(|(state, _)| *state == choosing)
        .expect("the choosing state has an entry");
    let EntryChoice::Randomized(alternatives) = &randomized.1 else {
        panic!("a randomized entry: {randomized:?}");
    };
    assert_eq!(alternatives.len(), 2);
    assert!(matches!(
        entries(1),
        Err(WitnessError::TooManyAlternatives { state }) if state == choosing.index()
    ));
}

/// FR-740-AC-3 (TC-2062), FSpec FR-640-AC-2 (TC-1563): a `time dense` unit
/// with `discrete` delays emits one `probabilistic`/`delay_distribution`
/// node per delayed operation, of family `discrete`.
#[trace("TC-2062", "FR-740-AC-3")]
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-2")]
#[test]
fn discrete_delays_are_emitted_as_delay_distribution_nodes() {
    let world = with_tick(
        "delay M::Call::send ~ discrete { 1 ms: 90, 3 ms: 10 };\n",
        &deadline_claim("Late", "under Both", ">= 0.5", "eventually"),
    );
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture())
            .through_original_operation(),
    )
    .unwrap_or_else(|refusal| panic!("S4 emits the timed unit: {refusal:?}"));
    let wire: serde_json::Value =
        serde_json::from_slice(emission.package().bytes()).expect("JSON bytes");
    let delays: Vec<&serde_json::Value> = wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("nodes")
        .iter()
        .filter(|node| {
            node["node_tag"] == "probabilistic" && node["semantic_form"] == "delay_distribution"
        })
        .collect();
    let [delay] = delays[..] else {
        panic!("one delay_distribution node: {delays:?}");
    };
    assert!(delay["body"].to_string().contains("discrete"), "{delay}");
}

/// The `time dense` unit of [`with_tick`] with no random parameter, so a delay is
/// the only probabilistic declaration but the workload.
fn delay_only_world(delays: &str) -> World {
    let document = retx_document(&[("send", &["late", "x"]), ("tick", &["retried"])]);
    let body = format!(
        "{dense}{TICK}\
         pre Send using v on M::Call::send {{ not self.late{GUARD} }}\n\
         post Sent using v on M::Call::send {{ self.late = true and self.x = 0 ms }}\n\
         time invariant Deadline when {{ not self.late }} {{ self.x <= 2 ms }}\n\
         {delays}\n\
         workload Both on M {{ weight Call::send = 1; weight Call::tick = 1; }}\n",
        dense = timed_world::DENSE,
    );
    timed_world::world(&document, PROFILES, &body)
}

/// The `delay_distribution` nodes of the package `world` emits, as wire JSON.
fn emitted_delays(world: &World) -> Vec<serde_json::Value> {
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture())
            .through_original_operation(),
    )
    .unwrap_or_else(|refusal| panic!("S4 emits the timed unit: {refusal:?}"));
    let wire: serde_json::Value =
        serde_json::from_slice(emission.package().bytes()).expect("JSON bytes");
    wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("nodes")
        .iter()
        .filter(|node| {
            node["node_tag"] == "probabilistic" && node["semantic_form"] == "delay_distribution"
        })
        .cloned()
        .collect()
}

/// Each literal under `term`, in order, as its kind and its spelled value.
fn literals(term: &serde_json::Value, found: &mut Vec<(String, String)>) {
    if let Some(kind) = term.get("value_kind") {
        found.push((
            kind.as_str().expect("a kind").to_owned(),
            term["value"].as_str().expect("a spelled value").to_owned(),
        ));
    }
    for member in term
        .get("members")
        .and_then(serde_json::Value::as_array)
        .into_iter()
        .flatten()
    {
        literals(member, found);
    }
    if let Some(value) = term.get("value").filter(|value| value.is_object()) {
        literals(value, found);
    }
}

/// FR-740-AC-3 (TC-2062), FSpec FR-640-AC-2 (TC-1563): a `time dense` unit
/// with a delay of each family emits one `probabilistic`/`delay_distribution`
/// node of that family with the AC's values (`discrete { 1 ms: 90, 3 ms: 10 }`
/// has the delays 1 and 3 and the weights 90 and 10), with no random
/// parameter in the unit.
#[trace("TC-2062", "FR-740-AC-3")]
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-2")]
#[test]
fn each_delay_family_is_emitted_as_a_delay_distribution_node() {
    for (family, written, expected) in [
        ("uniform", "uniform", vec![]),
        (
            "uniform_interval",
            "uniform[1 ms, 4 ms]",
            vec![("quantity", "1"), ("quantity", "4")],
        ),
        (
            "exponential",
            "exponential(rational(1, 2))",
            vec![("rational", "1/2")],
        ),
        (
            "discrete",
            "discrete { 1 ms: 90, 3 ms: 10 }",
            vec![
                ("quantity", "1"),
                ("rational", "90"),
                ("quantity", "3"),
                ("rational", "10"),
            ],
        ),
    ] {
        let delays = emitted_delays(&delay_only_world(&format!(
            "delay M::Call::send ~ {written};"
        )));
        let [delay] = &delays[..] else {
            panic!("{family}: one delay_distribution node: {delays:?}");
        };
        assert!(
            delay["body"].to_string().contains(&format!("\"{family}\"")),
            "{delay}"
        );
        let mut found = Vec::new();
        literals(&delay["body"]["members"][3]["value"], &mut found);
        let found: Vec<(&str, &str)> = found
            .iter()
            .map(|(kind, value)| (kind.as_str(), value.as_str()))
            .collect();
        assert_eq!(found, expected, "{family}");
    }
}

/// FSpec FR-640-AC-3 (TC-1563): a unit with two delays emits the same
/// `delay_distribution` nodes, byte for byte and in the same order, whichever
/// order it declares them in.
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-3")]
#[test]
fn reordering_two_delays_changes_no_delay_node() {
    let send = "delay M::Call::send ~ discrete { 1 ms: 90, 3 ms: 10 };";
    let tick = "delay M::Call::tick ~ uniform[1 ms, 4 ms];";
    let forward = emitted_delays(&delay_only_world(&format!("{send}\n{tick}")));
    let reversed = emitted_delays(&delay_only_world(&format!("{tick}\n{send}")));
    assert_eq!(forward.len(), 2);
    assert_eq!(forward, reversed);
}

/// FSpec FR-420-AC-8 (TC-1561): under a workload that gives `tick` weight 0,
/// the unit checks, its digital product builds, and the probabilities
/// leaving every product state sum to 1: a tie with the weight-0 `tick`
/// orders it after `send` with no probability lost to the order draw.
#[trace("FSpec-TC-1561", "FSpec-FR-420-AC-8")]
#[test]
fn a_weight_zero_operation_takes_its_turn_last_in_a_tie() {
    let world = retx_with(
        &[("send", &["late", "x"]), ("tick", &["retried"])],
        GUARD,
        true,
        &format!(
            "{TICK}delay M::Call::send ~ discrete {{ 1 ms: 1 }};\n\
             delay M::Call::tick ~ discrete {{ 1 ms: 1 }};\n\
             workload Lean on M {{ weight Call::send = 1; weight Call::tick = 0; }}\n"
        ),
        &deadline_claim("Tie", "under Lean", ">= 0.5", "eventually"),
    );
    let built = product(&world, "Tie");
    let mut totals: std::collections::BTreeMap<usize, Rational> = Default::default();
    for edge in &built.edges {
        let total = totals
            .entry(edge.from.index())
            .or_insert_with(|| ratio(0, 1));
        *total = fixture_add(total, edge.probability.as_ref());
    }
    assert!(!totals.is_empty());
    for (state, total) in totals {
        assert_eq!(total, ratio(1, 1), "state {state}");
    }
}

/// The exact value the finite-horizon solver gives `product`'s initial state
/// for `bound`, or `None` when the solver gives no exact value.
fn exact_initial(product: &ProbProduct, bound: Bound) -> Option<Rational> {
    let limits = ExactProbLimits::default();
    match decide_bounded_event(product, &bound, &limits, &item_exec(&limits)) {
        Ok(FhResult::Exact { values, .. }) => {
            Some(values[product.initial[0].2.index()].as_ref().fixture_copy())
        }
        Err(error) => std::panic::panic_any(error),
        Ok(_) => None,
    }
}

/// FR-204-AC-13 (TC-2172): a strict guard is decided over the region MDP.
#[trace("TC-2172", "FR-204-AC-13")]
#[test]
fn strict_clock_constraint_is_decided_over_regions() {
    let world = every(" and self.x > 1 ms", true);
    let built = product(&world, "Deadline");
    assert_eq!(built.kind, ProductKind::Mdp);
    assert_eq!(
        exact_initial(&built, Bound::AtLeast(ratio(99, 100))),
        Some(ratio(99, 100))
    );
    assert_eq!(
        exact_initial(&built, Bound::AtMost(ratio(999, 1000))),
        Some(ratio(999, 1000))
    );
}

/// FR-204-AC-14 (TC-2173): an `always` window is the complement of an
/// `eventually` window; `c.late` is false initially, so the minimum is 0.
#[trace("TC-2173", "FR-204-AC-14")]
#[test]
fn always_window_is_decided_as_a_complement() {
    let world = every(GUARD, true);
    let built = product(&world, "Always");
    assert_eq!(
        exact_initial(&built, Bound::AtLeast(ratio(99, 100))),
        Some(ratio(0, 1))
    );
}

/// FR-204-AC-15 (TC-2174): a `discrete` delay applies over every scheduler.
#[trace("TC-2174", "FR-204-AC-15")]
#[trace("TC-639", "FR-204-AC-3")]
#[test]
fn discrete_delay_applies_over_every_scheduler() {
    let world = retx(
        GUARD,
        true,
        "delay M::Call::send ~ discrete { 1 ms: 1, 2 ms: 1 };\n",
        &every_claims(),
    );
    assert_eq!(product(&world, "Deadline").kind, ProductKind::Mdp);
}

/// FR-204-AC-16 (TC-2175): a zero-delay cycle is decided with time
/// divergence instead of refused.
#[trace("TC-2175", "FR-204-AC-16", "FR-203-AC-16")]
#[test]
fn zero_delay_cycle_is_decided_with_time_divergence() {
    let world = every("", false);
    let built = product(&world, "Deadline");
    for bound in [
        Bound::AtLeast(ratio(99, 100)),
        Bound::AtMost(ratio(999, 1000)),
    ] {
        assert_eq!(exact_initial(&built, bound), Some(ratio(1, 1)));
    }
}

/// FR-204-AC-16 (TC-2175): the guardless, resetless `Retx` with an instant
/// `spin` at `x >= 2 ms` has a zero-time end component at `x = 2 ms`, while
/// `send`'s zero-delay self-loop at `x = 0 ms` and `x = 1 ms` lies in no
/// component. Every scheduler that lets time pass delivers with probability 1:
/// `send` delivers with 9/10 and repeats with 1/10, and at `x = 2 ms` the
/// component's only exit is `send`, worth `(9/10) / (1 - 1/10) = 1`. So the
/// minimum and maximum are both 1.
#[trace("TC-2175", "FR-204-AC-16", "FR-203-AC-16")]
#[test]
fn zero_delay_loop_beside_an_end_component_is_decided() {
    let world = retx_with(
        &[("send", &["late", "x"]), ("spin", &["retried"])],
        "",
        false,
        "pre Spin using v on M::Call::spin { self.x >= 2 ms }\n\
         post Spun using v on M::Call::spin { self.retried = not pre(self.retried) }\n",
        &every_claims(),
    );
    let built = product(&world, "Deadline");
    for bound in [
        Bound::AtLeast(ratio(99, 100)),
        Bound::AtMost(ratio(999, 1000)),
    ] {
        assert_eq!(exact_initial(&built, bound), Some(ratio(1, 1)));
    }
}

/// FR-204-AC-17 (TC-2176): a time-locked state is terminal.
#[trace("TC-2176", "FR-204-AC-17")]
#[test]
fn time_locked_state_is_terminal() {
    let world = one_workload("delay M::Call::send ~ discrete { 5 ms: 1 };\n");
    let built = product(&world, "Under");
    let [_] = built.initial.as_slice() else {
        panic!("one initial state: {:?}", built.initial);
    };
    let time_locked = built.ids().find(|state| {
        matches!(
            built.states[state.index()].monitor,
            Some(MonitorState::Deadline {
                phase: DeadlinePhase::Pending,
                ..
            })
        ) && built.outgoing(*state).is_empty()
    });
    assert!(
        time_locked.is_some(),
        "a pending deadline state has no move"
    );
}

/// FR-203-AC-17: an exact workload result that depends on selecting a free
/// delay settles the existing `not-stochastic` cause with the digital product
/// key and typed transition identity.
#[trace("FR-203-AC-17")]
#[test]
fn free_delay_refusal_names_product_key_and_transition() {
    let world = retx_with(
        &[("send", &["late", "x"]), ("spin", &[])],
        "",
        true,
        "post Spin using v on M::Call::spin { self.late = pre(self.late) }\n\
         workload One on M { weight Call::send = 1; weight Call::spin = 1; }\n",
        &deadline_claim("Under", "under One", ">= 0.99", "eventually"),
    );
    let claim = crate::claims::claim_ref(world.package.checker_record(), "Under");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = exact_probabilistic_item(
        fsl_foundation::RequestIndex::new(0),
        ProductRequest {
            subject: ModelSubject {
                simulation: world.request(),
                proof_bounds: Vec::new(),
            },
            claim,
            limits: ExactProbLimits::default(),
        },
        timed_world::VALUE_LIMITS,
    );
    let engines = Engines::fsl().expect("the linked EN-5 engine is admitted");
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let root = TestRoot::new();
    let record = {
        analyze_items(
            &engines,
            vec![item],
            root.bounds().cancel(),
            &root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    let terminal = record.terminal().expect("unsupported is terminal");
    let TerminalValue::Unsupported(UnavailabilityCause::NotStochastic { state, identity }) =
        terminal.value()
    else {
        panic!(
            "the free-delay refusal has its typed cause: {:?}",
            terminal.value()
        );
    };
    use fsl_eval::simulation::TransitionSystem;
    let system = world.system();
    let [initial] = <[_; 1]>::try_from(
        system
            .try_initial(&mut crate::route::TestRoot::new().exec())
            .unwrap_or_else(|error| std::panic::panic_any(error)),
    )
    .expect("one initial state");
    let actions = system
        .actions(&initial, &mut crate::route::TestRoot::new().exec())
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .expect("decided");
    assert!(actions
        .iter()
        .flat_map(|action| &action.draws)
        .any(|draw| &draw.transition == identity));
    let NotStochasticState::Product(state) = state else {
        panic!("EN-5 reports its digital product key");
    };
    let product_key: serde_json::Value =
        serde_json::from_slice(state.as_bytes()).expect("the cause carries canonical key bytes");
    assert_eq!(product_key[0], "filament.probability-product-key/v1");
    assert!(record.exact_probabilistic.is_none());
    assert!(record.probabilistic_counterexample.is_none());
    let outcome = OutcomeItem::wire_from_terminal_using(
        terminal,
        &mut output_admission,
        &fsl_foundation::identity_text::WireLimits::new(
            root.bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        ),
    )
    .expect("the unsupported outcome serializes");
    assert_eq!(outcome["result"], "unsupported");
    assert_eq!(outcome["cause"]["kind"], "not-stochastic");
    assert!(outcome["cause"]["identity"].is_object());
    let state_text = outcome["cause"]["state"]["key"]
        .as_str()
        .expect("the wire state locus contains its key");
    let decoded = fsl_replay::shared_wire::state_key_from_text(state_text)
        .expect("the wire key has canonical base64url spelling");
    assert_eq!(decoded.as_bytes(), state.as_bytes());
}

/// FR-203-AC-3 / FR-204-AC-3 (TC-639): an exponential delay requested as
/// exact evidence settles unsupported with its typed delay cause and no value.
#[trace("TC-639", "FR-203-AC-3", "FR-204-AC-3")]
#[test]
fn exponential_delay_exact_item_is_unsupported_without_a_measured_value() {
    let world = one_workload("delay M::Call::send ~ exponential(1);\n");
    let claim = crate::claims::claim_ref(world.package.checker_record(), "Under");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = exact_probabilistic_item(
        fsl_foundation::RequestIndex::new(0),
        ProductRequest {
            subject: ModelSubject {
                simulation: world.request(),
                proof_bounds: Vec::new(),
            },
            claim,
            limits: ExactProbLimits::default(),
        },
        timed_world::VALUE_LIMITS,
    );
    let engines = Engines::fsl().expect("the linked EN-5 engine is admitted");
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let root = TestRoot::new();
    let record = {
        analyze_items(
            &engines,
            vec![item],
            root.bounds().cancel(),
            &root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    let terminal = record.terminal().expect("unsupported is terminal");
    assert!(matches!(
        terminal.value(),
        TerminalValue::Unsupported(UnavailabilityCause::DelayDistribution { operation })
            if operation.contains("send")
    ));
    assert!(record.exact_probabilistic.is_none());
    assert!(record.probabilistic_counterexample.is_none());
    let outcome = OutcomeItem::wire_from_terminal_using(
        terminal,
        &mut output_admission,
        &fsl_foundation::identity_text::WireLimits::new(
            root.bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        ),
    )
    .expect("the unsupported outcome serializes");
    assert_eq!(outcome["result"], "unsupported");
    assert!(outcome.get("measured").is_none(), "{outcome}");
    assert!(outcome.get("value").is_none(), "{outcome}");
}

/// FR-186-AC-12 (TC-2169): over the timed `Retx` subject `expected elapsed`,
/// an `elapsed` measure and a time window each check.
#[trace("TC-2169", "FR-186-AC-12")]
#[test]
fn time_forms_over_a_timed_model_check() {
    let claims = "probabilistic MeanLate using ev on M over (c: M::Call) under every scheduler on origin \
         { expected elapsed until holds(c.late) <= 3 ms }\n\
         probabilistic ElapsedLate using ev on M over (c: M::Call) under every scheduler on origin \
         { probability >= 0.5 [ elapsed from holds(not c.late) until holds(c.late) within 5 ms >= 1 ms ] }\n\
         probabilistic StepsLate using ev on M over (c: M::Call) under every scheduler on origin \
         { probability >= 0.5 [ steps from holds(not c.late) until holds(c.late) within 5 ms >= 1 ] }\n";
    let world = retx(GUARD, true, "", claims);
    for name in ["MeanLate", "ElapsedLate", "StepsLate"] {
        assert!(
            crate::claims::claim_refs(world.package.checker_record())
                .iter()
                .any(|claim| claim.name() == name),
            "{name} checks"
        );
    }
}

/// FR-186-AC-15/16 (TC-2169): delay weights and elapsed quantiles normalize
/// over the timed `Retx` subject, including an equivalent seconds threshold.
#[trace("TC-2169", "FR-186-AC-15", "FR-186-AC-16")]
#[test]
fn delay_weighting_and_elapsed_quantiles_check_over_retx() {
    let claims = "probabilistic DelayLongRun using ev on M over (c: M::Call) under every scheduler on origin \
         { long_run_fraction holds(c.late) weighted by delay <= 0.5 }\n\
         probabilistic DelayFraction using ev on M over (c: M::Call) under every scheduler on origin \
         { probability >= 0.5 [ fraction holds(c.late) over [0, 5 ms] weighted by delay <= rational(1, 2) ] }\n\
         probabilistic UnweightedLongRun using ev on M over (c: M::Call) under every scheduler on origin \
         { long_run_fraction holds(c.late) <= 0.5 }\n\
         probabilistic ElapsedMillis using ev on M over (c: M::Call) under every scheduler on origin \
         { quantile 0.5 of (elapsed from holds(not c.late) until holds(c.late) within 5 ms) <= 3 ms }\n\
         probabilistic ElapsedSeconds using ev on M over (c: M::Call) under every scheduler on origin \
         { quantile 0.5 of (elapsed from holds(not c.late) until holds(c.late) within 5 ms) <= 0.003 s }\n";
    let world = retx(GUARD, true, "", claims);
    let model = world.package.checker_record();
    let long_run = crate::claims::claim_ref(model, "DelayLongRun");
    assert!(matches!(
        &long_run.form(),
        ProbForm::LongRunFraction {
            weight: Some(Weighting::Delay),
            ..
        }
    ));
    let unweighted = crate::claims::claim_ref(model, "UnweightedLongRun");
    assert_ne!(
        long_run.facts().normal_form(),
        unweighted.facts().normal_form()
    );

    let fraction = crate::claims::claim_ref(model, "DelayFraction");
    assert!(matches!(
        &fraction.form(),
        ProbForm::Probability {
            event: Event::Compare {
                measure: BoundedMeasure::Fraction(measure),
                ..
            },
            ..
        } if measure.weight() == Some(&Weighting::Delay)
    ));

    for name in ["ElapsedMillis", "ElapsedSeconds"] {
        let claim = crate::claims::claim_ref(model, name);
        assert!(
            matches!(
                &claim.form(),
                ProbForm::Quantile {
                    q,
                    measure: BoundedMeasure::Elapsed { within, .. },
                    threshold: Bound::AtMost(threshold),
                } if q == &ratio(1, 2)
                    && within == &ratio(5, 1)
                    && threshold == &ratio(3, 1)
            ),
            "{name}: {:?}",
            claim.form()
        );
    }
}

/// Retx has no `delay`, so it is a free-delay subject decided by the
/// reset-position delay-weighted long-run route (FR-204-AC-41, FR-204-AC-44).
/// Every run ends delivered with `late` constant true in the idle tail, so both
/// delay-weighted readings are 1 (FSpec FR-407-AC-31) and `<= 0.5` is refuted
/// by EN-5 with a replayed counterexample of mass 1 and initial ratio 1.
#[trace("TC-2169", "FR-186-AC-15", "FR-204-AC-44", "FSpec-FR-407-AC-31")]
#[test]
fn delay_weighted_long_run_over_retx_is_refuted_by_en5() {
    let claims = "probabilistic DelayLongRun using ev on M over (c: M::Call) under every scheduler on origin \
         { long_run_fraction holds(c.late) weighted by delay <= 0.5 }\n";
    let world = retx(GUARD, true, "", claims);
    let model = world.package.checker_record();
    assert!(matches!(
        &crate::claims::claim_ref(model, "DelayLongRun").form(),
        ProbForm::LongRunFraction {
            weight: Some(Weighting::Delay),
            ..
        }
    ));
    let claim = crate::claims::claim_ref(model, "DelayLongRun");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = exact_probabilistic_item(
        fsl_foundation::RequestIndex::new(0),
        ProductRequest {
            subject: ModelSubject {
                simulation: world.request(),
                proof_bounds: Vec::new(),
            },
            claim,
            limits: ExactProbLimits::default(),
        },
        timed_world::VALUE_LIMITS,
    );
    let record = {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let root = TestRoot::new();
        analyze_items(
            &Engines::fsl().expect("the linked EN-5 engine is admitted"),
            vec![item],
            root.bounds().cancel(),
            &root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    let terminal = record
        .terminal()
        .unwrap_or_else(|| panic!("DelayLongRun (FR-186-AC-15 / FR-407-AC-7): {record:?}"));
    assert!(
        matches!(terminal.value(), TerminalValue::Refuted),
        "{record:?}"
    );
    assert_eq!(
        terminal.backend().map(|backend| backend.as_str()),
        Some("en-5")
    );
    assert_eq!(
        crate::timed_product_certificate::refuted_ratio_value(&record),
        ratio(1, 1)
    );
}

/// A timed long-run fraction weighted by a reward under every scheduler, whose
/// walk reaches no undefined read, is a claim form EN-5 does not yet decide:
/// `unsupported_construct/not-yet-implemented`, never a timed form shape cause.
#[trace("FR-203-AC-22")]
#[test]
fn a_timed_reward_weighted_every_scheduler_long_run_is_not_yet_decided() {
    let claims = "probabilistic CostLongRun using ev on M over (c: M::Call) under every scheduler on origin \
         { long_run_fraction holds(c.late) weighted by cost <= 0.5 }\n";
    let world = retx(GUARD, true, "reward cost on M::Call::send = 1;\n", claims);
    assert!(matches!(
        &crate::claims::claim_ref(world.package.checker_record(), "CostLongRun").form(),
        ProbForm::LongRunFraction {
            weight: Some(Weighting::Reward(_)),
            ..
        }
    ));
    assert_en5_not_yet(&world, &[("CostLongRun", "FR-203-AC-22")]);
}

/// Each named claim settles EN-5's `unsupported_construct/not-yet-implemented`
/// disposition with no terminal, value or witness.
fn assert_en5_not_yet(world: &World, rows: &[(&str, &str)]) {
    let model = world.package.checker_record();
    let engines = Engines::fsl().expect("the linked EN-5 engine is admitted");
    for &(name, ownership) in rows {
        let claim = crate::claims::claim_ref(model, name);
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let item = exact_probabilistic_item(
            fsl_foundation::RequestIndex::new(0),
            ProductRequest {
                subject: ModelSubject {
                    simulation: world.request(),
                    proof_bounds: Vec::new(),
                },
                claim,
                limits: ExactProbLimits::default(),
            },
            timed_world::VALUE_LIMITS,
        );
        let record = {
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            let root = TestRoot::new();
            analyze_items(
                &engines,
                vec![item],
                root.bounds().cancel(),
                &root.exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        }
        .remove(0);
        let fsl_analyze::analyze::AnalysisSettlement::Disposed(disposed) = &record.settlement
        else {
            panic!("{name} ({ownership}): expected an EN-5 disposition, got {record:?}");
        };
        assert!(
            disposed.kind == DispositionKind::Unsupported,
            "{name} ({ownership}): {:?}",
            disposed.kind
        );
        assert_eq!(
            disposed.backend.as_ref().map(|backend| backend.as_str()),
            Some("en-5"),
            "{name} ({ownership})"
        );
        assert_eq!(
            disposed
                .diagnostic
                .as_ref()
                .map(|diagnostic| diagnostic.code.to_string())
                .as_deref(),
            Some("unsupported_construct/not-yet-implemented"),
            "{name}"
        );
        assert!(record.terminal().is_none(), "{name}");
        assert!(record.exact_probabilistic.is_none(), "{name}");
        assert!(record.probabilistic_counterexample.is_none(), "{name}");
    }
}

/// FR-186-AC-15 (TC-2168): on an untimed Service, `delay` reports the absent
/// binding while the declared `duration` reward remains resolvable.
#[trace("TC-2168", "FR-186-AC-15")]
#[test]
fn untimed_delay_names_missing_binding_and_duration_stays_a_reward() {
    let untimed_delay = crate::prob_world::service(
        "probabilistic Delay using inf on M over (s: M::Server) under Steady on origin \
         { long_run_fraction holds(s.phase = 1) weighted by delay >= 0.5 }\n",
    );
    let Err(refusals) = crate::prob_world::World::try_new(&untimed_delay) else {
        panic!("delay weighting requires a model-time binding");
    };
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert!(matches!(
        refusals[0].cause.as_ref(),
        CheckCause::Probabilistic(cause)
            if matches!(
                cause.as_ref(),
                ProbabilisticCause::TimeTypeMismatch {
                    reason: TimeTypeMismatchReason::MissingTimeBinding,
                    ..
                }
            )
    ));
    let rendered = fsl_replay::spine::CompileRefusal::Check {
        refusals: fsl_replay::spine::CheckRefusals::at_first(refusals, None)
            .expect("a check refusal names a cause"),
    }
    .to_string();
    assert!(
        rendered.contains("subject's model declares no time binding"),
        "{rendered}"
    );

    let duration = crate::prob_world::service(
        "probabilistic Duration using inf on M over (s: M::Server) under Steady on origin \
         { long_run_fraction holds(s.phase = 1) weighted by duration >= 0.5 }\n",
    );
    let duration_world = crate::prob_world::World::new(&duration);
    assert!(matches!(
        &duration_world.claim("Duration").form(),
        ProbForm::LongRunFraction {
            weight: Some(Weighting::Reward(name)),
            ..
        } if name.as_str() == "duration"
    ));
}

/// The `TimedFormShape` refusal of `claim` with its identity and member path.
fn timed_form_shape(
    world: &World,
    claim: &str,
) -> (
    Option<filament_semantic_value::provenance::OccurrenceKey>,
    Option<fsl_semantics::check::ClaimMemberPath>,
) {
    match refusal(world, claim) {
        ProductRefusal::TimedFormShape { claim, member, .. } => (claim, member),
        other => panic!("{claim:?}: expected a timed form shape refusal, got {other:?}"),
    }
}

/// FR-498-AC-3 (TC-1288 step 3): a `TimedFormShape` cause of a claim with an
/// identity carries the member path of the part it refuses: `[form]` and no
/// formulas for a form with no timed reading. An elapsed measure under a
/// quantile has one (FR-877), so it is no longer refused.
#[trace("FR-498-AC-3", "TC-1288")]
#[test]
fn a_timed_form_shape_cause_carries_the_claim_member_path() {
    let claims = "probabilistic LongRun using ev on M over (c: M::Call) under every scheduler \
                  on origin { long_run_fraction holds(c.late) <= 0.5 }\n";
    let world = retx(GUARD, true, "", claims);
    let identity = |name: &str| {
        crate::claims::claim_refs(world.package.checker_record())
            .into_iter()
            .find(|claim| claim.name() == name)
            .and_then(|claim| claim.claim().occurrence().cloned())
            .expect("the claim has a package identity")
    };

    let (claim, member) = timed_form_shape(&world, "LongRun");
    assert_eq!(claim, Some(identity("LongRun")));
    let member = member.expect("a member path");
    assert_eq!(member.body, ["form"]);
    assert!(member.formulas.is_empty());
}

/// A bounded-window formula FR-196's window monitor does not read, a past
/// operator under a future one, retains a typed refusal at the selected
/// claim and the formula-member path of the node it refuses. Every nested
/// future window (same kind, non-punctual, three levels, a temporal `until`
/// operand) is a window form and builds.
#[trace("FR-498-AC-3")]
#[test]
fn unsupported_nested_timed_shapes_carry_the_nested_formula_member_path() {
    let cases = [
        (
            "OnceInner",
            "eventually[0 ms, 4 ms] once[0 ms, 1 ms] holds(c.late)",
            2,
        ),
        (
            "HistoricallyInner",
            "always[0 ms, 4 ms] eventually[1 ms, 2 ms] historically[0 ms, 1 ms] holds(c.late)",
            3,
        ),
    ];
    let claims = cases
        .iter()
        .map(|(name, formula, _)| {
            format!(
                "probabilistic {name} using ev on M over (c: M::Call) under every scheduler \
                 on origin {{ probability >= 0.5 [ {formula} ] }}\n"
            )
        })
        .collect::<String>();
    let world = retx(GUARD, true, "", &claims);

    for (name, _, expected_formula_nodes) in cases {
        let selected_claim = crate::claims::claim_refs(world.package.checker_record())
            .into_iter()
            .find(|claim| claim.name() == name)
            .unwrap_or_else(|| panic!("{name} is a checked claim"));
        let (claim, member) = timed_form_shape(&world, name);
        assert_eq!(
            claim,
            selected_claim.claim().occurrence().cloned(),
            "{name} refusal retains the selected claim identity"
        );
        let member = member.unwrap_or_else(|| panic!("{name} has a formula member path"));
        assert_eq!(member.body, ["form", "event", "formula"], "{name}");

        let ProbForm::Probability {
            event: Event::Formula { formula, .. },
            ..
        } = &selected_claim.form()
        else {
            panic!("{name} is a bounded formula claim");
        };
        let checked_formula = formula.formula();
        let nodes = checked_formula.nodes();
        let mut chain = vec![checked_formula.root().index()];
        while chain.len() < expected_formula_nodes {
            let current = *chain.last().expect("the formula path starts at its root");
            let next = match nodes.get(current) {
                Some(filament_checked::model::temporal::FormulaNode::Unary { operand, .. }) => {
                    operand.index()
                }
                Some(filament_checked::model::temporal::FormulaNode::Binary { left, .. }) => {
                    left.index()
                }
                other => panic!("{name} has a temporal node along its expected path: {other:?}"),
            };
            chain.push(next);
        }
        let expected_member = fsl_semantics::check::formula_member_path(
            selected_claim.claim(),
            selected_claim.facts(),
            &chain,
        )
        .unwrap_or_else(|| panic!("{name} has keyed nodes along the expected formula path"));
        assert_eq!(
            member.formulas, expected_member.formulas,
            "{name} reports the exact outer-to-rejected formula node keys"
        );
    }
}

/// FR-498-AC-8 (TC-1288 step 3) and FR-204-AC-21: a punctual `eventually`
/// inside a bounded `always` window settles an exact verdict for the selected
/// claim, whose wire locus is exactly `{node, occurrence}`. Its FSpec FR-416
/// pointwise minimum is `0` (FR-204 "Worked example: pointwise values", item
/// 5: the scheduler attempts at 1 ms, then stutters at 3 ms after a delivery
/// or attempts at 3 ms after a loss, so no position with `delivered` is at
/// 2 ms). `>= 0.99` and `>= 0.9` are both refuted on it. The `9/10` this test
/// asserted before is the minimum when the state is read at every instant.
#[trace("TC-1288", "FR-498-AC-8", "FR-204-AC-21")]
#[test]
fn a_bounded_nested_punctual_claim_settles_an_exact_verdict() {
    let claim = |name: &str, bound: &str| {
        format!(
            "probabilistic {name} using ev on M over (c: M::Call) under every scheduler \
             on origin {{ probability {bound} \
             [ always[0 ms, 4 ms] eventually[2 ms, 2 ms] holds(c.late) ] }}\n"
        )
    };
    let claims = format!(
        "{}{}",
        claim("Nested", ">= 0.99"),
        claim("NestedMinimum", ">= 0.9")
    );
    let world = retx(GUARD, true, "", &claims);

    assert_eq!(
        exact_initial(
            &product(&world, "NestedMinimum"),
            Bound::AtLeast(ratio(9, 10))
        ),
        Some(ratio(0, 1))
    );
    let minimum = settle_trio(&world, "NestedMinimum", None);
    assert!(
        matches!(
            minimum.terminal().expect("a terminal record").value(),
            TerminalValue::Refuted
        ),
        "{minimum:#?}"
    );
    let selected = crate::claims::claim_ref(world.package.checker_record(), "Nested");
    let identity = selected
        .claim()
        .occurrence()
        .expect("the claim has a package identity");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = exact_probabilistic_item(
        fsl_foundation::RequestIndex::new(0),
        ProductRequest {
            subject: ModelSubject {
                simulation: world.request(),
                proof_bounds: Vec::new(),
            },
            claim: selected,
            limits: ExactProbLimits::default(),
        },
        timed_world::VALUE_LIMITS,
    )
    .at_claim(
        &world.package,
        fsl_route::request::ItemKind::Formula,
        identity,
    );
    let engines = Engines::fsl().expect("the linked EN-5 engine is admitted");
    let refuted = {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let root = TestRoot::new();
        analyze_items(
            &engines,
            vec![item],
            root.bounds().cancel(),
            &root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    assert!(
        matches!(
            refuted.terminal().expect("a terminal record").value(),
            TerminalValue::Refuted
        ),
        "{refuted:#?}"
    );

    // The replayed refutation and the record's locus both name the selected
    // claim.
    let witness = refuted
        .probabilistic_counterexample
        .as_ref()
        .expect("a replayed witness");
    assert_eq!(
        witness.evidence().item,
        claim_identity(selected).expect("an obligation identity")
    );
    let reported = refuted.claim.as_ref().expect("the record names its claim");
    let locus = fsl_replay::claim_locus_wire(reported).expect("a wire locus");
    assert_eq!(
        locus,
        fsl_replay::claim_locus_wire(identity).expect("a wire locus")
    );
    let mut members: Vec<&str> = locus
        .as_object()
        .expect("a locus object")
        .keys()
        .map(String::as_str)
        .collect();
    members.sort_unstable();
    assert_eq!(members, ["node", "occurrence"]);
    assert_eq!(
        locus["occurrence"],
        json!({"role": "claim", "ordinal": identity.origin().ordinal()})
    );
}

/// FR-498-AC-8: the minimum of `always[0 ms, 4 ms] eventually[2 ms, 2 ms]
/// holds(c.late)` over `Retx` is 0, so `>= 0.9` is false. A certificate whose
/// rows are the checker's own except the initial key, stating `9/10` (the
/// minimum when the state is read at every instant), is rejected
/// `InequalityFails` at the initial key.
#[trace("TC-1288", "FR-498-AC-8")]
#[test]
fn the_every_instant_minimum_of_nine_tenths_is_rejected_at_the_initial_key() {
    let claim = "probabilistic Nested using ev on M over (c: M::Call) under every scheduler \
                 on origin { probability >= 0.9 \
                 [ always[0 ms, 4 ms] eventually[2 ms, 2 ms] holds(c.late) ] }\n";
    let world = retx(GUARD, true, "", claim);
    let forged = std::cell::RefCell::new(Vec::new());
    let tamper = |certificate: &mut fsl_replay::ExactProbabilityCertificate| {
        for entry in &mut certificate.values {
            if timed_world::is_window_origin(entry.state.as_bytes()) {
                assert_eq!(entry.value, ratio(0, 1), "the true minimum is 0");
                entry.value = ratio(9, 10);
                forged.borrow_mut().push(entry.state.clone());
            }
        }
    };
    let record = settle_trio(&world, "Nested", Some(&tamper));
    let forged = forged.borrow();
    let [initial] = forged.as_slice() else {
        panic!("one initial row: {forged:?}");
    };
    let terminal = record.terminal().expect("the claim settles");
    let fsl_replay::TerminalValue::Inconclusive(
        fsl_replay::InconclusiveCause::CertificateRejected { rule, at },
    ) = terminal.value()
    else {
        panic!("the certificate is rejected: {:?}", terminal.value());
    };
    assert_eq!(*rule, fsl_replay::CertificateRule::InequalityFails);
    let fsl_replay::CertificateLocus::ProbabilityProductState(actual) = at.as_locus() else {
        panic!("the rejection names a probability product state");
    };
    assert_eq!(actual, initial);
}

/// `Trio` of FR-204's worked example over the timed fixture's `Call`: its
/// `phase` 0 is `Idle` and 1 `Done`, and the flags `a`, `b` and `c` are the
/// fixture's `inflight`, `late` and `retried`. `A`, `B` and `C` are each
/// guarded by `Idle` under the invariant `x <= 3 ms` while `Idle`, set `Done`
/// and their own flag, and race with the given delays
/// `discrete { 1 ms: 1, 2 ms: 1 }`, `{ 2 ms: 1, 3 ms: 1 }` and
/// `{ 2 ms: 1, 3 ms: 3 }` under the workload `Skew` (weights 1, 2, 3).
fn trio(claims: &str) -> World {
    let operation = |name: &str, flag: &str| {
        format!(
            "pre G{name} using v on M::Call::{name} {{ self.phase = 0 }}\n\
             post P{name} using v on M::Call::{name} {{ self.phase = 1 and self.{flag} = true }}\n"
        )
    };
    let document = timed_world::document(
        &["x"],
        &[
            ("A", &["phase", "inflight"]),
            ("B", &["phase", "late"]),
            ("C", &["phase", "retried"]),
        ],
    );
    timed_world::world(
        &document,
        PROFILES,
        &format!(
            "{}{}{}{}\
             time invariant Wait when {{ self.phase = 0 }} {{ self.x <= 3 ms }}\n\
             delay M::Call::A ~ discrete {{ 1 ms: 1, 2 ms: 1 }};\n\
             delay M::Call::B ~ discrete {{ 2 ms: 1, 3 ms: 1 }};\n\
             delay M::Call::C ~ discrete {{ 2 ms: 1, 3 ms: 3 }};\n\
             workload Skew on M {{ weight Call::A = 1; weight Call::B = 2; weight Call::C = 3; }}\n\
             {claims}",
            timed_world::DENSE,
            operation("A", "inflight"),
            operation("B", "late"),
            operation("C", "retried"),
        ),
    )
}

/// A probability claim `name` under `Skew` over `eventually[0 ms, within ms]
/// holds(c.flag)`.
fn trio_claim(name: &str, bound: &str, within: u32, flag: &str) -> String {
    format!(
        "probabilistic {name} using ev on M over (c: M::Call) under Skew on origin \
         {{ probability {bound} [ eventually[0 ms, {within} ms] holds(c.{flag}) ] }}\n"
    )
}

/// The four claims of FR-204-AC-18, over `b`, `c`, `a` by 3 ms and `a` by 1 ms.
fn trio_claims() -> String {
    format!(
        "{}{}{}{}",
        trio_claim("PB", ">= 0.13", 3, "late"),
        trio_claim("PC", ">= 0.07", 3, "retried"),
        trio_claim("PA3", "<= 0.8", 3, "inflight"),
        trio_claim("PA1", ">= 0.5", 1, "inflight"),
    )
}

fn settle_trio(
    world: &World,
    claim: &str,
    tamper: Option<&dyn Fn(&mut fsl_replay::ExactProbabilityCertificate)>,
) -> fsl_analyze::analyze::AnalyzeRecord {
    let request = fsl_analyze::exact_probabilistic::ProductRequest {
        subject: ModelSubject {
            simulation: world.request(),
            proof_bounds: Vec::new(),
        },
        claim: crate::claims::claim_ref(world.package.checker_record(), claim),
        limits: ExactProbLimits::default(),
    };
    let engines = fsl_analyze::analyze::Engines::fsl().expect("the linked engines are admitted");
    let index = fsl_foundation::RequestIndex::new(0);
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = match tamper {
        Some(tamper) => fsl_analyze::analyze::exact_probabilistic_item_tampered(
            index,
            request,
            tamper,
            timed_world::VALUE_LIMITS,
        ),
        None => fsl_analyze::analyze::exact_probabilistic_item(
            index,
            request,
            timed_world::VALUE_LIMITS,
        ),
    };
    {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let root = TestRoot::new();
        fsl_analyze::analyze::analyze_items(
            &engines,
            vec![item],
            root.bounds().cancel(),
            &root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0)
}

fn exact_value(record: &fsl_analyze::analyze::AnalyzeRecord) -> Rational {
    match record.terminal().expect("a terminal record").value() {
        fsl_replay::TerminalValue::Proved {
            basis: fsl_replay::ProofBasis::ExactValue { value, .. },
            ..
        } => value.value().fixture_copy(),
        other => panic!("expected an exact proof, got {other:?}"),
    }
}

/// FR-204-AC-18 (TC-3204): three identities with `discrete` delays race under
/// the unequal weights of `Skew`; a tie is ordered by the weights, not evenly
/// and not by canonical order. The initial state has four race edges, each
/// `Identity(A)`, the four claims settle at the exact values the weighted
/// tie orders give, and a certificate with the evenly-tied or the
/// canonical-order value for `b` is rejected `InequalityFails` at the initial
/// state.
#[trace("TC-3204", "FR-204-AC-18")]
#[test]
fn given_delays_race_under_unequal_weights() {
    let world = trio(&trio_claims());
    let built = product(&world, "PB");
    let start = built.initial[0].2;
    let mut edges: Vec<(u64, Rational)> = Vec::new();
    for edge in built.edges.iter().filter(|edge| edge.from == start) {
        let ProductAction::Identity(identity) = &edge.choice else {
            panic!("a race edge is Identity(A) only: {:?}", edge.choice);
        };
        let name = world
            .system()
            .operations()
            .into_iter()
            .find(|(_, _, text)| *text == identity.operation.as_str())
            .map(|(_, name, _)| name.to_owned())
            .expect("a model operation");
        assert_eq!(name, "A");
        let (clocks, _) = digital_clocks_of(&built.states[edge.to.index()]);
        edges.push((clocks[0], edge.probability.as_ref().fixture_copy()));
    }
    edges.sort_by(|left, right| {
        left.0
            .cmp(&right.0)
            .then_with(|| rational_order(&left.1, &right.1))
    });
    assert_eq!(
        edges,
        vec![
            (1, ratio(1, 2)),
            (2, ratio(5, 64)),
            (2, ratio(7, 48)),
            (2, ratio(53, 192)),
        ]
    );

    for (claim, value) in [
        ("PB", ratio(7, 48)),
        ("PC", ratio(5, 64)),
        ("PA3", ratio(149, 192)),
        ("PA1", ratio(1, 2)),
    ] {
        let record = settle_trio(&world, claim, None);
        assert_eq!(exact_value(&record), value, "{claim}");
    }

    assert_forged_initial_values_rejected(
        &world,
        "PB",
        ratio(7, 48),
        &[ratio(11, 96), ratio(0, 1)],
    );
}

/// The `Exact` certificate of `claim`, whose initial state's value is
/// `exact`, with that value replaced by each of `forged`: the checker rejects
/// each `InequalityFails` at that initial state.
fn assert_forged_initial_values_rejected(
    world: &World,
    claim: &str,
    exact: Rational,
    forged: &[Rational],
) {
    let own = settle_trio(world, claim, None);
    let document: serde_json::Value = serde_json::from_slice(
        own.terminal()
            .and_then(|terminal| terminal.exact_certificate_document())
            .expect("the proof retains its certificate"),
    )
    .expect("a JSON document");
    let text = |value: &Rational| {
        json!({"numerator": value.numerator().fixture_to_string(),
               "denominator": value.denominator().fixture_to_string()})
    };
    let initial_rows: Vec<usize> = document["values"]
        .as_array()
        .expect("rows")
        .iter()
        .enumerate()
        .filter_map(|(index, row)| (row["value"] == text(&exact)).then_some(index))
        .collect();
    assert!(!initial_rows.is_empty(), "the exact value has initial rows");
    let identity = claim_identity(crate::claims::claim_ref(
        world.package.checker_record(),
        claim,
    ))
    .expect("an identity");
    for initial_row in initial_rows {
        for value in forged {
            let mut altered = document.clone();
            altered["values"][initial_row]["value"] = text(value);
            let checked = world.checker().check_document(
                world.package.checked().probabilistic_model().claims(),
                &identity,
                &serde_json::to_vec(&altered).expect("serializes"),
                fsl_replay::ProbabilityDocumentLimits {
                    states: 4096,
                    edges: 65_536,
                    ..crate::long_run_support::limits()
                },
                &Cancel::new(),
            );
            let Ok(fsl_replay::ExactProbabilityCertificateCheck::Rejected(rejection)) = checked
            else {
                panic!("{value:?}: expected a rejection, got {checked:?}");
            };
            assert_eq!(
                rejection.rule,
                fsl_replay::ProbabilityCertificateRule::InequalityFails,
                "{value:?}"
            );
            let key = {
                use base64::Engine as _;
                base64::engine::general_purpose::URL_SAFE_NO_PAD
                    .decode(
                        altered["values"][initial_row]["state"]
                            .as_str()
                            .expect("a state key"),
                    )
                    .expect("base64")
            };
            assert_eq!(
                rejection.at,
                fsl_replay::ProbabilityCertificateLocus::ProductState(
                    fsl_replay::ProbabilityProductKey::from_canonical_bytes(key)
                ),
                "{value:?}"
            );
        }
    }
}

/// `Chain` of FR-204's worked example over the timed fixture's `Call`: `n` is
/// `phase`, `last` a further `Phase` field (0 `None`, 1 `X`, 2 `Y`, 3 `Z`)
/// and the flags `x`, `y`, `z` are `inflight`, `late` and `retried`. `X`, `Y`
/// and `Z` each guard on their own flag, set it, increment `n` and set `last`,
/// all with `delay discrete { 2 ms: 1 }`, under `Order` (weights 1, 2, 3).
fn chain(claims: &str) -> World {
    let operation = |name: &str, flag: &str, last: u8| {
        format!(
            "pre G{name} using v on M::Call::{name} {{ not self.{flag} and self.phase < 3 }}\n\
             post P{name} using v on M::Call::{name} {{ self.{flag} = true \
             and self.phase = pre(self.phase) + 1 and self.last = {last} }}\n"
        )
    };
    let mut document: serde_json::Value = serde_json::from_slice(&timed_world::document(
        &["x"],
        &[
            ("X", &["phase", "inflight", "last"]),
            ("Y", &["phase", "late", "last"]),
            ("Z", &["phase", "retried", "last"]),
        ],
    ))
    .expect("the timed fixture is JSON");
    document["types"][1]["fields"]
        .as_array_mut()
        .expect("Call fields")
        .push(timed_world::wire_field(
            "last",
            &timed_world::ident("Phase"),
        ));
    timed_world::world_holding(
        &serde_json::to_vec(&document).expect("serializes"),
        PROFILES,
        &format!(
            "{}{}{}{}\
             time invariant Wait when {{ self.phase < 3 }} {{ self.x <= 3 ms }}\n\
             delay M::Call::X ~ discrete {{ 2 ms: 1 }};\n\
             delay M::Call::Y ~ discrete {{ 2 ms: 1 }};\n\
             delay M::Call::Z ~ discrete {{ 2 ms: 1 }};\n\
             workload Order on M {{ weight Call::X = 1; weight Call::Y = 2; weight Call::Z = 3; }}\n\
             {claims}",
            timed_world::DENSE,
            operation("X", "inflight", 1),
            operation("Y", "late", 2),
            operation("Z", "retried", 3),
        ),
        &json!({"last": {"integer": "0"}}),
    )
}

/// A claim `name` under `Order` that all three fired and `last` is `last`.
fn chain_claim(name: &str, bound: &str, last: u8) -> String {
    format!(
        "probabilistic {name} using ev on M over (c: M::Call) under Order on origin \
         {{ probability {bound} [ eventually[0 ms, 3 ms] holds(c.phase = 3 and c.last = {last}) ] }}\n"
    )
}

/// FR-204-AC-20 (TC-3206): three operations that tie at 2 ms and each fire
/// when still enabled at their turn are ordered without replacement by the
/// weights (`XYZ` 1/15, `XZY` 1/10, `YXZ` 1/12, `YZX` 1/4, `ZXY` 1/6, `ZYX`
/// 1/3), so the third pick is `X` with 7/12, `Y` with 4/15 and `Z` with
/// 3/20; the certificates of the first-pick-weighted (1/2), even (1/3) and
/// canonical-order (1) readings are rejected.
#[trace("TC-3206", "FR-204-AC-20")]
#[test]
fn tied_operations_are_ordered_without_replacement() {
    let world = chain(&format!(
        "{}{}{}",
        chain_claim("LastX", ">= 0.58", 1),
        chain_claim("LastZ", "<= 0.2", 3),
        chain_claim("LastY", "<= 0.3", 2),
    ));
    for (claim, value) in [
        ("LastX", ratio(7, 12)),
        ("LastZ", ratio(3, 20)),
        ("LastY", ratio(4, 15)),
    ] {
        let record = settle_trio(&world, claim, None);
        assert_eq!(exact_value(&record), value, "{claim}");
    }
    assert_forged_initial_values_rejected(
        &world,
        "LastZ",
        ratio(3, 20),
        &[ratio(1, 2), ratio(1, 3), ratio(1, 1)],
    );
}

/// Existing single-object form of FR-204's worked example, using a Boolean
/// operation argument to create two tied fire identities on one receiver.
fn pair(claims: &str) -> World {
    let mut document: serde_json::Value = serde_json::from_slice(&timed_world::document(
        &["x"],
        &[
            ("fire", &["phase", "late", "retried"]),
            ("G", &["phase", "inflight"]),
        ],
    ))
    .expect("the timed fixture is JSON");
    document["types"][1]["operations"][0]["params"] = json!([{
        "identity": timed_world::ident("Call/fire/which"),
        "name": "which",
        "typeRef": "ix://filament/native/Boolean",
        "presence": "required",
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"source": {"sourceIdentity": timed_world::ident("spec"),
            "path": "spec.fspec", "startLine": 1, "startColumn": 1}},
    }]);
    timed_world::world(
        &serde_json::to_vec(&document).expect("serializes"),
        PROFILES,
        &format!(
            "{}\
             pre Gfire using v on M::Call::fire {{ self.phase = 0 }}\n\
             post Pfire using v on M::Call::fire \
             {{ self.phase = 1 and self.late = which and self.retried = not which }}\n\
             pre GG using v on M::Call::G {{ self.phase = 0 }}\n\
             post PG using v on M::Call::G {{ self.phase = 1 and self.inflight = true }}\n\
             time invariant Wait when {{ self.phase = 0 }} {{ self.x <= 3 ms }}\n\
             delay M::Call::fire ~ discrete {{ 2 ms: 1 }};\n\
             delay M::Call::G ~ discrete {{ 2 ms: 1, 3 ms: 1 }};\n\
             workload Share on M {{ weight Call::fire = 4; weight Call::G = 1; }}\n\
             {claims}",
            timed_world::DENSE,
        ),
    )
}

fn pair_claim(name: &str, bound: &str) -> String {
    format!(
        "probabilistic {name} using ev on M over (c: M::Call) under Share on origin \
         {{ probability {bound} [ eventually[0 ms, 3 ms] holds(c.late) ] }}\n"
    )
}

/// FR-204-AC-19's literal population shape: two `Node` objects, each with a
/// `fire` identity, and `G` enabled only for `n1`.
fn pair_population(claims: &str) -> World {
    let mut document: serde_json::Value = serde_json::from_slice(&timed_world::scoped_document(
        &["x"],
        &[("fire", &["phase", "hit"]), ("G", &["phase", "inflight"])],
    ))
    .expect("the timed fixture is JSON");
    document["types"][1]["fields"]
        .as_array_mut()
        .expect("Node fields")
        .push(timed_world::wire_field(
            "hit",
            "ix://filament/native/Boolean",
        ));
    let document = String::from_utf8(serde_json::to_vec(&document).expect("serializes"))
        .expect("the timed fixture is UTF-8")
        .replace("Call", "Node")
        .into_bytes();
    timed_world::world_built(
        &document,
        PROFILES,
        &format!(
            "{}\
             pre Gfire using v on M::Node::fire {{ self.phase = 0 }}\n\
             post Pfire using v on M::Node::fire {{ self.phase = 1 and self.hit = true }}\n\
             pre GG using v on M::Node::G {{ self.phase = 0 and self.inflight }}\n\
             post PG using v on M::Node::G {{ self.phase = 1 and self.inflight = false }}\n\
             time invariant Wait when {{ self.phase = 0 }} {{ self.x <= 3 ms }}\n\
             delay M::Node::fire ~ discrete {{ 2 ms: 1 }};\n\
             delay M::Node::G ~ discrete {{ 2 ms: 1, 3 ms: 1 }};\n\
             workload Share on M {{ weight Node::fire = 4; weight Node::G = 1; }}\n\
             {claims}",
            timed_world::DENSE,
        ),
        &["n1", "n2"],
        &["n1"],
        &json!({"hit": {"boolean": false}}),
    )
}

/// FR-204-AC-19 reads the named population without binding one of its members.
fn pair_population_claim(name: &str, bound: &str) -> String {
    format!(
        "probabilistic {name} using ev on M under Share on origin {{ probability {bound} [ \
         eventually[0 ms, 3 ms] holds(exists(o in allInstances<M::Node>(M::calls) : o.hit)) ] }}\n"
    )
}

fn pair_bound_claim(name: &str, bound: &str) -> String {
    format!(
        "probabilistic {name} using ev on M over (c: M::Node) under Share on origin {{ \
         probability {bound} [ eventually[0 ms, 3 ms] holds(c.hit) ] }}\n"
    )
}

/// FR-204-AC-19's population predicate is available to a probabilistic claim.
#[trace("TC-3205", "FR-204-AC-19")]
#[test]
fn no_over_population_predicate_is_admitted() {
    let claim = pair_population_claim("AnyFire", ">= 0.9");
    let world = pair_population(&claim);
    let record = settle_trio(&world, "AnyFire", None);
    assert_eq!(exact_value(&record), ratio(1, 1));
}

/// FR-204-AC-19 binds one of the two live objects without collapsing its
/// product root into the other object's root.
#[trace("TC-3205", "FR-204-AC-19")]
#[test]
fn over_claim_builds_one_root_per_population_instance() {
    let claim = pair_bound_claim("OneNode", ">= 0.45");
    let world = pair_population(&claim);
    let product = product_or_stop(build(&world, "OneNode"), "one root per population instance");
    assert_eq!(product.initial.len(), 2);
    assert_ne!(product.initial[0].2, product.initial[1].2);
}

/// FR-204-AC-19 (TC-3205): the single-object Boolean-parameter fixture has
/// three race edges and the exact shared-weight probability.
#[test]
fn operation_weight_is_shared_among_tied_identities() {
    let world = pair(&format!(
        "{}{}",
        pair_claim("AtLeast", ">= 0.45"),
        pair_claim("AtMost", "<= 0.45")
    ));
    let system = world.system();
    let enabled = system
        .actions(
            &system
                .initial_states(&crate::route::TestRoot::new().exec())
                .unwrap_or_else(|error| std::panic::panic_any(error))[0],
            &mut TestRoot::new().exec(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .expect("the single-object Pair initial state is decided");
    assert_eq!(enabled.len(), 3);
    let built = product(&world, "AtLeast");
    let start = built.initial[0].2;
    let mut edges: Vec<(u64, Rational)> = Vec::new();
    for edge in built.edges.iter().filter(|edge| edge.from == start) {
        let ProductAction::Identity(identity) = &edge.choice else {
            panic!("a race edge is Identity(G) only: {:?}", edge.choice);
        };
        let name = world
            .system()
            .operations()
            .into_iter()
            .find(|(_, _, text)| *text == identity.operation.as_str())
            .map(|(_, name, _)| name.to_owned())
            .expect("a model operation");
        assert_eq!(name, "G");
        let (clocks, _) = digital_clocks_of(&built.states[edge.to.index()]);
        edges.push((clocks[0], edge.probability.as_ref().fixture_copy()));
    }
    edges.sort_by(|left, right| {
        left.0
            .cmp(&right.0)
            .then_with(|| rational_order(&left.1, &right.1))
    });
    assert_eq!(
        edges,
        vec![(2, ratio(1, 10)), (2, ratio(9, 20)), (2, ratio(9, 20))]
    );

    for claim in ["AtLeast", "AtMost"] {
        let record = settle_trio(&world, claim, None);
        assert_eq!(exact_value(&record), ratio(9, 20), "{claim}");
    }
    assert_forged_initial_values_rejected(
        &world,
        "AtLeast",
        ratio(9, 20),
        &[ratio(17, 36), ratio(5, 12)],
    );
}

/// The literal two-object form checks per-object operation identities, edge
/// masses, both exact bounds and checker rejection for every bound root.
#[trace("TC-3205", "FR-204-AC-19")]
#[test]
#[ignore = "QSL-3756: waits on #4490"]
fn pair_population_weight_is_shared_across_all_binding_roots() {
    let world = pair_population(&format!(
        "{}{}",
        pair_bound_claim("AtLeast", ">= 0.45"),
        pair_bound_claim("AtMost", "<= 0.45")
    ));
    let system = world.system();
    let enabled = system
        .actions(
            &system
                .initial_states(&crate::route::TestRoot::new().exec())
                .unwrap_or_else(|error| std::panic::panic_any(error))[0],
            &mut TestRoot::new().exec(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .expect("the Pair initial state is decided");
    let mut enabled_identities: Vec<(String, String)> = enabled
        .iter()
        .map(|action| {
            let operation: serde_json::Value =
                serde_json::from_str(&action.identity.operation).expect("an operation identity");
            (
                operation["node"]
                    .as_str()
                    .expect("an operation node")
                    .to_owned(),
                action.identity.receiver.object().as_str().to_owned(),
            )
        })
        .collect();
    enabled_identities.sort();
    assert_eq!(
        enabled_identities,
        vec![
            ("ix://test/timed/Node/G".to_owned(), "n1".to_owned()),
            ("ix://test/timed/Node/fire".to_owned(), "n1".to_owned()),
            ("ix://test/timed/Node/fire".to_owned(), "n2".to_owned()),
        ],
        "the literal Pair model has F1, F2, and G enabled"
    );

    let built = product(&world, "AtLeast");
    assert_eq!(built.initial.len(), 2, "one product root per Node binding");
    for (_, _, start) in &built.initial {
        let mut edges: Vec<(String, String, u64, Rational)> = Vec::new();
        for edge in built.edges.iter().filter(|edge| edge.from == *start) {
            let ProductAction::Identity(identity) = &edge.choice else {
                panic!("a race edge is an operation identity: {:?}", edge.choice);
            };
            let operation: serde_json::Value =
                serde_json::from_str(&identity.operation).expect("an operation identity");
            let operation = operation["node"].as_str().expect("an operation node");
            let (clocks, _) = digital_clocks_of(&built.states[edge.to.index()]);
            edges.push((
                operation.to_owned(),
                identity.receiver.object().as_str().to_owned(),
                clocks[0],
                edge.probability.as_ref().fixture_copy(),
            ));
        }
        edges.sort_by(|left, right| {
            (&left.0, &left.1, left.2)
                .cmp(&(&right.0, &right.1, right.2))
                .then_with(|| rational_order(&left.3, &right.3))
        });
        assert_eq!(
            edges,
            vec![
                (
                    "ix://test/timed/Node/G".to_owned(),
                    "n1".to_owned(),
                    2,
                    ratio(1, 10),
                ),
                (
                    "ix://test/timed/Node/fire".to_owned(),
                    "n1".to_owned(),
                    2,
                    ratio(9, 20),
                ),
                (
                    "ix://test/timed/Node/fire".to_owned(),
                    "n2".to_owned(),
                    2,
                    ratio(9, 20),
                ),
            ]
        );
    }
    for claim in ["AtLeast", "AtMost"] {
        assert_eq!(
            exact_value(&settle_trio(&world, claim, None)),
            ratio(9, 20),
            "{claim}"
        );
    }
    assert_forged_initial_values_rejected(
        &world,
        "AtLeast",
        ratio(9, 20),
        &[ratio(17, 36), ratio(5, 12)],
    );
}

/// FR-125 "Instancing": an instance is identified by its key alone, so the
/// identity of a cycle state does not depend on which population listed the
/// bound key first.
#[trace("TC-520", "FR-125-AC-9")]
#[test]
fn a_cycle_state_identity_names_the_bound_instance_by_key_alone() {
    let item = item_exec(&ExactProbLimits::default());
    let identity = |population: &str, key: &str| {
        fsl_analyze::exact_probabilistic::ProbKey {
            binding: Some(fsl_eval::model_subject::ModelInstance {
                population: filament_checked::key::DeclarationKey {
                    package: "test/link".to_owned(),
                    node: population.to_owned(),
                },
                key: key.to_owned(),
            }),
            activation_binding: None,
            model: b"state".to_vec(),
            monitor: None,
            accumulator: None,
            pending: None,
            certificate_state: None,
        }
        .digital_cycle_identity(&item)
        .expect("fixture cycle identity fits")
    };
    assert_eq!(identity("first", "m"), identity("second", "m"));
    assert_ne!(identity("first", "m"), identity("first", "n"));
}

/// A one-clock subject with no time invariant, so every state is quiescent:
/// `send` needs `x > 1 ms` (a strict guard, so the region route) and sets
/// `late`.
fn quiescent_strict_world(claims: &str) -> World {
    let document = timed_world::document(&["x"], &[("send", &["late", "x"])]);
    let body = format!(
        "{}\
         pre Send using v on M::Call::send {{ not self.late and self.x > 1 ms }}\n\
         post Sent using v on M::Call::send {{ self.late = true and self.x = 0 ms }}\n\
         {claims}",
        timed_world::DENSE,
    );
    timed_world::world(&document, PROFILES, &body)
}

fn tail_claims() -> String {
    format!(
        "{}{}",
        deadline_claim(
            "Eventually",
            "under every scheduler",
            "<= 0.5",
            "eventually"
        ),
        claim_over(
            "Always",
            "under every scheduler",
            ">= 0.5",
            "always[0 ms, 4 ms] holds(not c.late)"
        ),
    )
}

fn tail_entries(built: &ProbProduct) -> Vec<&fsl_analyze::exact_probabilistic::ProbEdge> {
    built
        .edges
        .iter()
        .filter(|edge| matches!(edge.choice, ProductAction::EnterIdleTail))
        .collect()
}

/// FR-196 item 1 (FR-196-AC-22): a quiescent state of a plain deadline claim
/// on the region route takes one `EnterIdleTail` move, probability 1 and
/// elapsed 0, to a decided `idle-entry` state with no successor, and builds
/// no `idle-ready` or `idle-delayed` state.
#[trace("TC-631", "FR-196-AC-22")]
#[test]
fn a_quiescent_region_state_enters_the_idle_tail_in_one_move() {
    let world = quiescent_strict_world(&tail_claims());
    let built = product(&world, "Eventually");
    let entries = tail_entries(&built);
    assert!(!entries.is_empty(), "a quiescent state offers the tail");
    for edge in entries {
        assert_eq!(edge.probability.as_ref(), &ratio(1, 1));
        assert_eq!(edge.elapsed.as_ref(), &ratio(0, 1));
        assert!(built.outgoing(edge.to).is_empty(), "entry has no successor");
        assert!(built.decided.iter().any(|(state, _)| *state == edge.to));
        let key: serde_json::Value =
            serde_json::from_slice(&built.states[edge.to.index()].model).expect("a key");
        assert_eq!(key[4][1][0], "region");
        assert_eq!(key[4][1][6], "idle-entry");
        let source: serde_json::Value =
            serde_json::from_slice(&built.states[edge.from.index()].model).expect("a key");
        assert_eq!(source[4][1][6], "running");
        // Every other member is the source's, byte for byte.
        for member in [1, 2, 3, 4, 5] {
            assert_eq!(key[4][1][member], source[4][1][member]);
        }
    }
    assert!(built.edges.iter().all(|edge| !matches!(
        edge.choice,
        ProductAction::EnterIdleDelay | ProductAction::IdleDelay | ProductAction::IdleObserve
    )));
    // The tail is offered beside the other moves of the state.
    let first = tail_entries(&built)[0].from;
    assert!(built
        .outgoing(first)
        .iter()
        .any(|edge| matches!(edge.choice, ProductAction::UnitDelay)));
}

/// FR-196-AC-22: at a pending `eventually` state `B` fails at `q` (else the
/// monitor accepted), so the tail rejects; at a pending `always` state `B`
/// holds at `q`, so the tail accepts, on either side of the bound.
#[trace("TC-631", "FR-196-AC-22")]
#[test]
fn the_idle_entry_verdict_follows_the_tail_table() {
    let world = quiescent_strict_world(&tail_claims());
    for (claim, verdict) in [
        ("Eventually", MonitorVerdict::Reject),
        ("Always", MonitorVerdict::Accept),
    ] {
        let built = product(&world, claim);
        let entries = tail_entries(&built);
        assert!(!entries.is_empty(), "{claim}");
        for edge in entries {
            let found = built
                .decided
                .iter()
                .find(|(state, _)| *state == edge.to)
                .map(|(_, verdict)| *verdict);
            assert_eq!(found, Some(verdict), "{claim}");
        }
    }
}

/// FR-196-AC-22 through the real key, for every monitor kind and both sides
/// the claim's bound picks (`<=` maximises, `>=` minimises): the decided
/// verdict of each tail entry follows the table. At a reachable pending state
/// `B` is what the monitor just read, so a pending `eventually` or `until`
/// rejects on either side and a pending `always` accepts on either side; a
/// flipped `maximise` is caught where the table's two columns differ, in the
/// 24 hand rows over the pure functions.
#[trace("TC-631", "FR-196-AC-22")]
#[test]
fn every_tail_shape_decides_as_the_table_through_the_real_key() {
    let claims: [(&str, &str, &str, MonitorVerdict); 6] = [
        (
            "EventuallyMax",
            "<= 0.5",
            "eventually[0 ms, 4 ms] holds(c.late)",
            MonitorVerdict::Reject,
        ),
        (
            "EventuallyMin",
            ">= 0.5",
            "eventually[0 ms, 4 ms] holds(c.late)",
            MonitorVerdict::Reject,
        ),
        (
            "AlwaysMax",
            "<= 0.5",
            "always[0 ms, 4 ms] holds(not c.late)",
            MonitorVerdict::Accept,
        ),
        (
            "AlwaysMin",
            ">= 0.5",
            "always[0 ms, 4 ms] holds(not c.late)",
            MonitorVerdict::Accept,
        ),
        (
            "UntilMax",
            "<= 0.5",
            "holds(not c.late) until[0 ms, 4 ms] holds(c.late)",
            MonitorVerdict::Reject,
        ),
        (
            "UntilMin",
            ">= 0.5",
            "holds(not c.late) until[0 ms, 4 ms] holds(c.late)",
            MonitorVerdict::Reject,
        ),
    ];
    let text = claims
        .iter()
        .map(|(name, bound, event, _)| claim_over(name, "under every scheduler", bound, event))
        .collect::<String>();
    let world = quiescent_strict_world(&text);
    for (name, _, _, verdict) in claims {
        let built = product(&world, name);
        let entries = tail_entries(&built);
        assert!(!entries.is_empty(), "{name} offers the tail");
        for edge in entries {
            let found = built
                .decided
                .iter()
                .find(|(state, _)| *state == edge.to)
                .map(|(_, verdict)| *verdict);
            assert_eq!(found, Some(verdict), "{name}");
        }
    }
}

// --- QSL-3324: nested and gapped windows, FSpec FR-416 pointwise values ------
//
// Hand values re-derived for B1 from FR-204 R1-R3 and FSpec FR-416 "Pointwise
// meaning" over `Retx` (`late` is `delivered`; attempts at time stamps
// `t1 < t2 < …`, `t1` and every gap in `[1, 2]` ms, at most one attempt per
// time stamp; after the delivery at `T` the state is quiescent and the
// positions are stutters at time stamps the scheduler chooses). They agree
// with FR-204 "Worked example: pointwise values" items 4 to 7.

/// A claim over `Retx` under every scheduler.
fn every_window(name: &str, bound: &str, formula: &str) -> String {
    format!(
        "probabilistic {name} using ev on M over (c: M::Call) under every scheduler \
         on origin {{ probability {bound} [ {formula} ] }}\n"
    )
}

/// The verdict of a settled record: `proved v`, `refuted`, or the debug form.
fn verdict(record: &fsl_analyze::analyze::AnalyzeRecord) -> String {
    match record.terminal().map(|terminal| terminal.value()) {
        Some(TerminalValue::Proved {
            basis: fsl_replay::ProofBasis::ExactValue { value, .. },
            ..
        }) => format!(
            "proved {}/{}",
            value.value().numerator().fixture_to_string(),
            value.value().denominator().fixture_to_string()
        ),
        Some(TerminalValue::Refuted) => "refuted".to_owned(),
        Some(other) => format!("{other:?}"),
        None => "no terminal".to_owned(),
    }
}

/// FR-204-AC-21's nested `Retx` forms (items 4 and 5):
/// - `eventually[0, 4] always[1, 1] late` is false only when every position
///   `i` at most 4 ms has a position with `late` false 1 ms later: lost
///   attempts at exactly 1, 2, 3, 4 and 5 ms. Minimum `1 - (1/10)^5 =
///   99999/100000`; maximum `1` (first attempt at 2 ms: no position at 1 ms,
///   so the inner `always` holds vacuously at position 0).
/// - `always[0, 4] eventually[2, 2] late` needs a position with `late` at
///   exactly 2 ms. Minimum `0` (attempt at 1, then a stutter or the next
///   attempt at 3); maximum `99/100` (attempts at 1 and 2, then stutters at
///   every whole millisecond up to 6).
#[trace("TC-639", "FR-204-AC-21")]
#[test]
fn nested_retx_windows_take_their_pointwise_extrema() {
    let eventually_always = "eventually[0 ms, 4 ms] always[1 ms, 1 ms] holds(c.late)";
    let always_eventually = "always[0 ms, 4 ms] eventually[2 ms, 2 ms] holds(c.late)";
    let claims = [
        every_window("EaLow", ">= 0.99", eventually_always),
        every_window("EaHigh", "<= 0.99", eventually_always),
        every_window("AeLow", ">= 0.99", always_eventually),
        every_window("AeHigh", "<= 0.99", always_eventually),
    ]
    .concat();
    let world = retx(GUARD, true, "", &claims);
    // A window product values its tail-entry states for the claim's own
    // optimization (FR-196 item 2), so each extremum reads its own claim.
    for (low, high, min, max) in [
        ("EaLow", "EaHigh", ratio(99_999, 100_000), ratio(1, 1)),
        ("AeLow", "AeHigh", ratio(0, 1), ratio(99, 100)),
    ] {
        assert_eq!(
            exact_initial(&product(&world, low), Bound::AtLeast(ratio(1, 2))),
            Some(min),
            "{low} minimum"
        );
        assert_eq!(
            exact_initial(&product(&world, high), Bound::AtMost(ratio(1, 2))),
            Some(max),
            "{high} maximum"
        );
    }
    let observed = ["EaLow", "AeLow", "AeHigh"]
        .map(|claim| (claim, verdict(&settle_trio(&world, claim, None))));
    assert_eq!(
        observed,
        [
            ("EaLow", "proved 99999/100000".to_owned()),
            ("AeLow", "refuted".to_owned()),
            ("AeHigh", "proved 99/100".to_owned()),
        ]
    );
}

/// `Gap` of FR-204's worked example (item 7): `a` at a time `s` in `[0, 1]`
/// ms of the scheduler's choice resets `x`, `b` runs at exactly `s + 2` ms,
/// and phase 2 is quiescent.
fn gap(claims: &str) -> World {
    let document = timed_world::document(&["x"], &[("a", &["phase", "x"]), ("b", &["phase"])]);
    let body = format!(
        "{}\
         pre CanA using v on M::Call::a {{ self.phase = 0 }}\n\
         post DidA using v on M::Call::a {{ self.phase = 1 and self.x = 0 ms }}\n\
         pre CanB using v on M::Call::b {{ self.phase = 1 and self.x >= 2 ms }}\n\
         post DidB using v on M::Call::b {{ self.phase = 2 }}\n\
         time invariant WaitA when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
         time invariant WaitB when {{ self.phase = 1 }} {{ self.x <= 2 ms }}\n\
         {claims}",
        timed_world::DENSE,
    );
    timed_world::world(&document, PROFILES, &body)
}

/// FR-204-AC-26 (items 6 and 7), over the region MDP with closed constraints:
/// - `Retx`, `always[0, 4] always[2, 2] holds(false)` holds exactly when no
///   two positions are 2 ms apart with the first at most 4 ms. Minimum `0`
///   (first attempt at 2 ms); maximum `1` (dense: gaps of 1.1 ms, stutters
///   from 10 ms after the delivery). The digital MDP's `9/10` would prove
///   `<= 0.95`; it is refuted on the maximum `1`.
/// - `Gap`, `always[1, 2] holds(false)` holds exactly when no position is in
///   `[1, 2]` ms. Minimum `0` (`s = 0` puts `b` at 2 ms); maximum `1` (`s`
///   strictly inside `(0, 1)`). `<= 0.5` and `>= 0.5` are both refuted.
#[trace("TC-639", "FR-204-AC-26")]
#[test]
fn gapped_windows_take_their_dense_extrema_over_regions() {
    let offsets = "always[0 ms, 4 ms] always[2 ms, 2 ms] holds(false)";
    let retx_world = retx(
        GUARD,
        true,
        "",
        &(every_window("Offsets", "<= 0.95", offsets)
            + &every_window("OffsetsMin", ">= 0.5", offsets)),
    );
    let window = "always[1 ms, 2 ms] holds(false)";
    let gap_world = gap(
        &(every_window("GapMax", "<= 0.5", window) + &every_window("GapMin", ">= 0.5", window))
    );
    // Each product values its tail entries for its claim's own optimization
    // (FR-196 item 2): the minimum from a `>=` claim, the maximum from `<=`.
    for (world, low, high) in [
        (&retx_world, "OffsetsMin", "Offsets"),
        (&gap_world, "GapMin", "GapMax"),
    ] {
        assert_eq!(
            exact_initial(&product(world, low), Bound::AtLeast(ratio(1, 2))),
            Some(ratio(0, 1)),
            "{low} minimum"
        );
        assert_eq!(
            exact_initial(&product(world, high), Bound::AtMost(ratio(1, 2))),
            Some(ratio(1, 1)),
            "{high} maximum"
        );
    }
    for (world, claim) in [
        (&retx_world, "Offsets"),
        (&gap_world, "GapMax"),
        (&gap_world, "GapMin"),
    ] {
        assert_eq!(
            verdict(&settle_trio(world, claim, None)),
            "refuted",
            "{claim}"
        );
    }
}

/// The clock count of a window monitor includes its obligation clocks (FR-922
/// "The clock count is the model's clocks plus the obligation clocks the claim
/// adds"). Over `Retx`, `always[0, 4] eventually[2, 2] late` holds two
/// obligations at position 0 (`always` occurrence 0 and `eventually`
/// occurrence 1, both started there), so with `exact_prob.max_clocks` at the
/// model clock plus one the build stops `LimitReached` naming that setting;
/// with the default bound it builds and gives item 5's extrema.
#[trace("TC-639", "FR-204-AC-21")]
#[test]
fn a_window_monitor_counts_its_obligation_clocks() {
    let world = retx(
        GUARD,
        true,
        "",
        &(every_window(
            "Counted",
            ">= 0.99",
            "always[0 ms, 4 ms] eventually[2 ms, 2 ms] holds(c.late)",
        ) + &every_window(
            "CountedMax",
            "<= 0.99",
            "always[0 ms, 4 ms] eventually[2 ms, 2 ms] holds(c.late)",
        )),
    );
    let limits = ExactProbLimits {
        max_clocks: 2,
        ..ExactProbLimits::default()
    };
    assert_construction_limit(
        build_with_limits(&world, "Counted", limits),
        "exact_prob.max_clocks",
        2,
    );
    assert_eq!(
        exact_initial(&product(&world, "Counted"), Bound::AtLeast(ratio(1, 2))),
        Some(ratio(0, 1))
    );
    assert_eq!(
        exact_initial(&product(&world, "CountedMax"), Bound::AtMost(ratio(1, 2))),
        Some(ratio(99, 100))
    );
}

/// FR-196-AC-19, the key half (hand vector from the criterion, not product
/// output): over `Retx`, `always[0, 4] eventually[2, 2] late` on the region
/// route. After a first attempt at 1 ms that delivers, the state `q` owes
/// the `always` started at 0 (elapsed 1 ms), the `eventually` started at 0
/// (elapsed 1 ms) and the `eventually` started at the delivery (elapsed 0),
/// so its residual is `["and",["always","0","1","0"],["eventually","1","0","0"],
/// ["eventually","1","1","0"]]`. The product holds `q` running and its
/// tail-entry twin with the same residual, and no `idle-ready` or
/// `idle-delayed` state. Both optimizations' products hold them.
#[trace("FR-196-AC-19")]
#[test]
fn a_window_product_keys_the_residual_and_enters_its_tail_in_one_move() {
    let formula = "always[0 ms, 4 ms] eventually[2 ms, 2 ms] holds(c.late)";
    let claims =
        every_window("Low", ">= 0.99", formula) + &every_window("High", "<= 0.99", formula);
    let world = retx(GUARD, true, "", &claims);
    let residual = r#"["window",["and",["always","0","1","0"],["eventually","1","0","0"],["eventually","1","1","0"]]]"#;
    for claim in ["Low", "High"] {
        let built = product(&world, claim);
        let keys: Vec<String> = built
            .states
            .iter()
            .map(|state| {
                let key = state
                    .certificate_state
                    .as_ref()
                    .expect("a timed state has a certificate key");
                String::from_utf8(key.as_bytes().to_vec()).expect("a JSON key")
            })
            .collect();
        let with = |tail: &str| {
            keys.iter()
                .filter(|key| key.contains(residual) && key.contains(&format!("\"{tail}\"")))
                .count()
        };
        assert!(with("running") >= 1, "{claim}: no running q");
        assert!(with("idle-entry") >= 1, "{claim}: no tail-entry twin of q");
        assert!(
            keys.iter()
                .all(|key| !key.contains("\"idle-ready\"") && !key.contains("\"idle-delayed\"")),
            "{claim}: a window product has no idle-ready or idle-delayed state"
        );
        assert!(
            keys.iter().all(|key| !key.contains("\"deadline\"")),
            "{claim}: no deadline monitor or deadline clock"
        );
    }
}

/// QSL-3996: the builder's own `check_window_key` and `certificate_key` take a
/// window state whose residual is 100,000 levels deep on a 512 KiB stack. A
/// residual in normal form keys: the key holds the `["window", residual]`
/// member written from bytes and the read-back accepts it. A residual out of
/// order is refused at the read-back, and the refusal returns without the
/// member having been built or dropped as a `Value`.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn a_deep_window_residual_is_keyed_by_the_builder_on_a_small_stack() {
    const DEPTH: usize = 100_000;
    let formula = "always[0 ms, 4 ms] eventually[2 ms, 2 ms] holds(c.late)";
    let world = retx(GUARD, true, "", &every_window("Deep", ">= 0.99", formula));
    let probe = |sorted: bool| {
        let claim = crate::claims::claim_ref(world.package.checker_record(), "Deep");
        std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(512 * 1024)
                .spawn_scoped(scope, || {
                    let item = item_exec(&ExactProbLimits::default());
                    probe_deep_window_keys(
                        ProductRequest {
                            subject: ModelSubject {
                                simulation: world.request(),
                                proof_bounds: Vec::new(),
                            },
                            claim,
                            limits: ExactProbLimits::default(),
                        },
                        DEPTH,
                        sorted,
                        &item,
                        item.cancel(),
                        crate::prob_world::native_operations::NativeProbabilityOperations,
                    )
                    .unwrap_or_else(|error| std::panic::panic_any(error))
                })
                .expect("the thread starts")
                .join()
                .expect("no overflow or panic on a 512 KiB stack")
        })
    };

    let keyed = probe(true);
    keyed
        .window_check
        .expect("a normal-form residual reads back");
    let key = keyed.key.expect("a normal-form residual keys");
    assert!(
        key.windows(keyed.member.len())
            .any(|part| part == keyed.member.as_slice()),
        "the key holds the window member"
    );

    let refused = probe(false);
    for result in [refused.window_check.map(|()| Vec::new()), refused.key] {
        let refusal = result.expect_err("a residual out of order is refused");
        assert!(
            format!("{refusal:?}").contains("a-window-key-reads-back-in-normal-form"),
            "{refusal:?}"
        );
    }
}
