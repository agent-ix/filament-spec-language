// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native state comparisons run separately from concrete replay admission.

use std::collections::{BTreeSet, VecDeque};

use filament_exact::IntegerDecimalBudget;
use filament_exact::{
    Charge, ChargePoint, Integer, LimitKind, Meter, Reservation, ReservationDenied,
};
use fsl_eval::simulation::model::{
    ModelKeyBudget, ModelKeyEncoder, ModelKeyPurpose, ModelSimState, ModelSystem, TimedSystem,
};
use ix_trace_rs::trace;

use crate::timed_world::World;

struct Owner(Meter);

impl Reservation for Owner {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.0
            .charge(Charge::new(ChargePoint::GraphResultRetain).results(bytes as u64))
            .map_err(|_| ReservationDenied)
    }
}

impl IntegerDecimalBudget for Owner {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.0
            .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units)))
            .map_err(|_| ReservationDenied)
    }
}

impl ModelKeyBudget for Owner {
    fn integer(&mut self, value: &Integer) -> Result<(), ReservationDenied> {
        self.0
            .charge(
                Charge::new(ChargePoint::GraphResultRetain)
                    .size(LimitKind::IntegerBits, value.magnitude_bits()),
            )
            .map_err(|_| ReservationDenied)
    }
}

fn compare(
    system: &ModelSystem<'_>,
    prepared: &mut ModelKeyEncoder<'_, '_>,
    state: &ModelSimState,
    owner: &mut Owner,
    cancel: &filament_exact::Cancel,
    label: &str,
    position: usize,
) -> Vec<u8> {
    let native = system
        .state_key_bytes_with_budget(state, system.identity_limits(), owner, cancel)
        .expect("original native codec admits this actual state");
    let encoded = prepared
        .encode(state, ModelKeyPurpose::Temporary(owner), cancel)
        .expect("prepared native codec admits this actual state");
    assert_eq!(encoded, native, "{label}: actual state {position}");
    native
}

/// The guarded discrete relation contains the source states of every timed
/// path. Compare each native edge post before deduplication, including COW
/// writes whose resulting bytes equal an already visited state's bytes.
fn source_paths(label: &str, world: &World) -> usize {
    source_paths_for_model(label, world, "M")
}

fn source_paths_for_model(label: &str, world: &World, model: &str) -> usize {
    let system = world.system();
    let timed = TimedSystem::new(&system, model).expect("the fixture timed model");
    let cancel = filament_exact::Cancel::new();
    // This is the fixture's original native policy, on a separate comparison
    // meter. It neither observes nor changes the required 1M replay meter.
    let mut owner = Owner(Meter::new(world.request().limits.meter).with_cancel(cancel.clone()));
    let mut prepared = system
        .state_key_encoder(system.identity_limits(), &mut owner, &cancel)
        .unwrap();
    let mut seen = BTreeSet::new();
    let mut pending = VecDeque::new();
    let mut compared = 0;
    for initial in timed.initial().expect("the original native initial domain") {
        let state = initial.discrete();
        let key = compare(
            &system,
            &mut prepared,
            state,
            &mut owner,
            &cancel,
            label,
            compared,
        );
        compared += 1;
        if seen.insert(key) {
            pending.push_back(state.clone());
        }
    }
    assert!(compared > 0, "{label}: no empty coverage credit");
    while let Some(state) = pending.pop_front() {
        for edge in timed
            .guarded_steps(&state)
            .expect("native guarded source relation")
        {
            let state = edge.post();
            let key = compare(
                &system,
                &mut prepared,
                state,
                &mut owner,
                &cancel,
                label,
                compared,
            );
            compared += 1;
            if seen.insert(key) {
                assert!(seen.len() <= 256, "{label}: finite fixture source domain");
                pending.push_back(state.clone());
            }
        }
    }
    eprintln!(
        "prepared-native-path {label}: actual states={compared}, distinct={}",
        seen.len()
    );
    compared
}

#[trace("FR-120-AC-42")]
#[test]
fn prepared_native_bytes_match_every_actual_regression_and_control_path_state() {
    use fsl_analyze::zone_check::{
        check_task_product, TaskProductSearchLimits, TaskProductSearchOutcome,
    };
    use fsl_eval::simulation::model::TaskProductSystem;

    let document = crate::task_automaton_lowering::task_document(&["t1", "t2", "t3"]);
    let world = crate::timed_world::world_with_source_identity(
        &document,
        crate::zone_search::TIMED,
        &format!(
            "{}{}",
            crate::timed_world::DENSE,
            crate::task_automaton_lowering::task_set_b(4)
        ),
        "analyze-unit",
    );
    let system = world.system();
    let product = TaskProductSystem::new(TimedSystem::new(&system, "M").unwrap(), "BFp").unwrap();
    let TaskProductSearchOutcome::Refuted(refutation) =
        check_task_product(&product, TaskProductSearchLimits { max_work: 100_000 }).unwrap()
    else {
        panic!("the original B product has its native missed-deadline lasso")
    };
    assert_eq!(refutation.trace.steps.len(), 150);
    let states = product
        .replay_trace_states(&refutation.trace)
        .expect("actual native B states");
    assert_eq!(states.len(), 151);
    // A source-derived floor, not a measurement of a completed replay:
    // emit(Compare) charges one entry unit, compare_bytes charges one per
    // paired byte and one final length unit; run charges the final key-length
    // check. post_key has 1 source-hex fragment, at least 2 per clock, 3 fixed
    // separators/mode/miss fragments, 4 per arrival, and 17 per live job.
    // B declares no mode switches, hence has no pending change fragments.
    let mut post_bytes = 0_usize;
    let mut minimum_fragments = 0_usize;
    let mut min_key = usize::MAX;
    let mut max_key = 0;
    for state in states.iter().skip(1) {
        let bytes = product.state_key(state).unwrap().len();
        post_bytes += bytes;
        min_key = min_key.min(bytes);
        max_key = max_key.max(bytes);
        minimum_fragments += 1
            + 2 * state.source().clocks().values().len()
            + 3
            + 4 * state.arrivals().len()
            + 17 * state.jobs().len();
    }
    let minimum_post_comparison_work =
        post_bytes + 2 * minimum_fragments + refutation.trace.steps.len();
    let entry = refutation
        .trace
        .lasso_entry
        .expect("B has its native lasso");
    let loop_entry_bytes = product.lasso_state_key(&states[entry]).unwrap().len();
    let loop_end_bytes = product
        .lasso_state_key(states.last().unwrap())
        .unwrap()
        .len();
    // loop_key materializes two independent strings (at least their byte
    // lengths); run separately charges both full lengths for closure equality.
    let minimum_loop_write_and_comparison_work = 2 * (loop_entry_bytes + loop_end_bytes);
    eprintln!("B mathematical floor: post_state_bytes={post_bytes}, min_key={min_key}, max_key={max_key}, minimum_fragments={minimum_fragments}, paired_byte_tariff=1, fragment_entry_and_length_tariff=2, final_key_check_tariff=1/step, minimum_post_comparison_work={minimum_post_comparison_work}; loop_entry_bytes={loop_entry_bytes}, loop_end_bytes={loop_end_bytes}, minimum_loop_write_and_comparison_work={minimum_loop_write_and_comparison_work}; input admission/other work separate; NOT observed full replay cost");
    let cancel = filament_exact::Cancel::new();
    let mut owner = Owner(Meter::new(world.request().limits.meter).with_cancel(cancel.clone()));
    let mut prepared = system
        .state_key_encoder(system.identity_limits(), &mut owner, &cancel)
        .unwrap();
    for (position, state) in states.iter().enumerate() {
        compare(
            &system,
            &mut prepared,
            state.source().discrete(),
            &mut owner,
            &cancel,
            "B 150-step path",
            position,
        );
    }
    assert!(
        states
            .iter()
            .any(|state| state.jobs().iter().any(|job| job.generation > 0)),
        "the compared actual path includes completed-slot reuse"
    );
    eprintln!(
        "prepared-native-path B: actual states={}, steps={}",
        states.len(),
        refutation.trace.steps.len()
    );

    let once = crate::timed_world::world_with_source_identity(
        &crate::timed_world::document(&[], &[("go", &["phase"])]),
        crate::zone_search::TIMED,
        &crate::task_automaton_lowering::once_body(),
        "analyze-unit",
    );
    let once_system = once.system();
    let once_product =
        TaskProductSystem::new(TimedSystem::new(&once_system, "M").unwrap(), "OnceFp").unwrap();
    let TaskProductSearchOutcome::Refuted(once_refutation) =
        check_task_product(&once_product, TaskProductSearchLimits { max_work: 100_000 }).unwrap()
    else {
        panic!("the one-shot control has its native missed-deadline path")
    };
    let once_states = once_product
        .replay_trace_states(&once_refutation.trace)
        .unwrap();
    let mut once_owner = Owner(Meter::new(once.request().limits.meter).with_cancel(cancel.clone()));
    let mut once_prepared = once_system
        .state_key_encoder(once_system.identity_limits(), &mut once_owner, &cancel)
        .unwrap();
    assert!(once_states.len() > 1);
    for (position, state) in once_states.iter().enumerate() {
        compare(
            &once_system,
            &mut once_prepared,
            state.source().discrete(),
            &mut once_owner,
            &cancel,
            "one-shot terminal-stutter control",
            position,
        );
    }
    eprintln!(
        "prepared-native-path one-shot: actual states={}",
        once_states.len()
    );

    let rpc = crate::zone_search::rpc(4);
    source_paths("zone safety/deadlock and time-lock controls: Rpc(4)", &rpc);
    source_paths("locked-node divergence", &crate::zone_search::lock());
    source_paths(
        "whole-zone divergence coverage",
        &crate::zone_live_certificate::lock_with_back(),
    );
    source_paths(
        "periodic task certificate and quotient divergence",
        &crate::task_product_certificate::solo(),
    );
    source_paths(
        "genuine no-release closure",
        &crate::task_product_certificate::no_release(),
    );
    source_paths(
        "unreachable declared release",
        &crate::task_product_producer::unreachable_release(),
    );
    source_paths("unreset drift", &crate::zone_certificate::drifting());
    for resets in [false, true] {
        source_paths(
            "Zeno invariant ownership",
            &crate::zone_certificate::lock_with_w(resets),
        );
        source_paths(
            "bounded ping and named divergence",
            &crate::zone_certificate::admission::bounded_ping(resets),
        );
    }
    source_paths(
        "strict reset guard",
        &crate::zone_certificate::strict_reset_world(),
    );
    source_paths(
        "never-reset guard",
        &crate::zone_certificate::never_reset_world(),
    );
    source_paths(
        "several short whole laps",
        &crate::zone_certificate::admission::short_laps(),
    );
    source_paths(
        "state-graph honest admission controls",
        &crate::zone_certificate::admission::graph_world(),
    );
    source_paths("liveness Rpc", &crate::zone_liveness::response(4, ""));
    for fairness in [
        "fair weak M::Call::serve;",
        "fair weak M::Call::serve; fair weak M::Call::idle;",
    ] {
        source_paths(
            "liveness and non-Zeno fair premises",
            &crate::zone_liveness::serve(">= 1 ms", fairness),
        );
    }
    for binding in [None, Some("M"), Some("N")] {
        source_paths(
            "reachable local/foreign mode-switch comparison",
            &crate::task_product_certificate::admission::mode_product(binding),
        );
    }
    for switch in [false, true] {
        source_paths(
            "sole same-identity aliased release",
            &crate::task_product_certificate::admission::sole_alias(switch),
        );
        for binding in ["M", "N"] {
            source_paths(
                "complete same-identity alias product",
                &crate::task_product_certificate::admission::alias_product(binding, switch),
            );
        }
    }
    source_paths(
        "unrelated-model declarations outside selected taskset",
        &crate::task_product_certificate::admission::unrelated_declarations(),
    );
    source_paths(
        "producer rejects release reached after enabling source change",
        &crate::task_product_producer::release_after_enable(),
    );
    source_paths(
        "producer rejects reachable release",
        &crate::task_product_certificate::releasable(),
    );
    source_paths_for_model(
        "case6 genuine producer-selected-N source",
        &crate::task_product_certificate::admission::wrong_model_producer_world(),
        "N",
    );

    // These branches of the designated controls never enter state-key
    // projection. Their named admission tests assert the original refusal;
    // they contribute no state comparisons here. The honest state-graph
    // branches use graph_world above, and the same-identity alias branches
    // use their original native source factories above.
    eprintln!("prepared-native-path pre-key/no-state: a_foreign_model_alias_cannot_hide_every_task_release (selected foreign release binding); case6 checker-selected foreign release binding refuses pre-key, while genuine producer N states are compared above; state_graph_admission_keeps_conflicting_identity_and_its_priority (RequiresBound / NoInitialState / ConflictingIdentity); possible_with_no_admitted_initial_point_is_not_certified (RequiresBound / NoInitialState branches); state_graph_scope_admission_precedes_the_written_reference_check (NoInstance / unresolved written reference branches)");
}
