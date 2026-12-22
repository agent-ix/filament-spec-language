// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original planner buffer admission and prefix tests.

use super::*;
use crate::exact_probabilistic::private_scenarios::Scenario;
use crate::exact_probabilistic::route::ProbabilityOperations;
type Admission<'a, O> = <O as ProbabilityOperations>::Admission<'a>;
use crate::exact_probabilistic::elapsed_region::scenario_support::{
    limited, stop_cause, storage_bound, storage_needed,
};
use crate::exact_probabilistic::item::fixture;
use filament_exact::{Cancel, CancelCause};
use fsl_foundation::stop_record::StopCause;
use ix_trace_rs::trace;

type NativeKey<A> =
    fn(&Position, &mut A) -> Result<ProbabilityProductKey, ProbabilityDocumentError>;

#[allow(
    clippy::type_complexity,
    reason = "Move genuine native source payloads and the original accounting owners into the buffer controls."
)]
fn original_planner_payloads<'model, S: Scenario<'model>>(
    scenario: &mut S,
) -> (Vec<ProbabilityProductKey>, Position, u64) {
    let (request, claim, reference) = scenario.fixture(0);
    let reference = reference.expect("the original source binding is supplied");
    let item = fixture::shared(Cancel::new());
    let cancel = item.cancel();
    let system = crate::exact_probabilistic::admit_in_scope(request, item, cancel).unwrap();
    let ProbForm::LongRunFraction { predicate, .. } = &claim.form() else {
        panic!("native delay fraction")
    };
    let timed = TimedSystem::for_subject(&system, claim.subject(), &item.ctx()).unwrap();
    let instance = system
        .claim_bindings(claim.over().unwrap().1, item.bounds(), item.storage())
        .unwrap()
        .into_instances()
        .pop()
        .unwrap();
    let exact_limits = scenario.exact_limits();
    let limits = ProbabilityDocumentLimits::for_exact(&exact_limits);
    let mut admission = scenario.operations().admission(item);
    let grid =
        super::super::grid::derive(&timed, &item.ctx(), claim, &exact_limits, &mut admission)
            .unwrap();
    let keys = key::NativeKeys::new(
        &timed,
        (&grid.caps, grid.scale),
        Some(&reference),
        None,
        IdentityLimits::default(),
        &mut admission,
    )
    .unwrap();
    let initial = timed
        .initial_with_budget(IdentityLimits::default(), &item.ctx())
        .unwrap()
        .remove(0);
    let mut live = Vec::new();
    for (at, place) in timed.places().iter().enumerate() {
        if admitted_live(&timed, place, initial.discrete(), &mut admission).unwrap() {
            live.push(at);
        }
    }
    let live_caps = live.iter().map(|at| grid.caps[*at]).collect::<Vec<_>>();
    let places = vec![
            fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Integer(0);
            live.len()
        ];
    let region = crate::exact_probabilistic::region::Region::of(&live_caps, &places).unwrap();
    let source = Source {
        product: ProbProduct {
            states: Vec::new(),
            kind: ProductKind::Mdp,
            edges: Vec::new(),
            initial: Vec::new(),
            decided: Vec::new(),
            labels: Vec::new(),
            fairness_operations: Vec::new(),
            fairness: Vec::new(),
        },
        positions: Vec::new(),
        enabled: Vec::new(),
        observations: SourceSet::new(true),
        dead: Vec::new(),
        residual_choice: false,
        physical_locks: Vec::new(),
        continuation: None,
    };
    let mut builder = Builder {
        system: &system,
        timed: &timed,
        predicate,
        claim,
        activation: None,
        binding: Some(&reference),
        instance: Some(instance),
        caps: &grid.caps,
        scale: grid.scale,
        limits,
        cancel,
        admission,
        key: |position: &Position, budget: &mut Admission<'_, S::Operations>| {
            keys.key(&timed, position, budget, cancel)
        },
        one: item.one().unwrap(),
        zero: item.zero().unwrap(),
        no_rewards: item.boxed(Vec::new()).unwrap(),
        source,
        known: SourceMap::new(true),
        pending: VecDeque::new(),
        windows: Vec::new(),
    };
    let (phase, held) = builder.observe(&initial, None).unwrap();
    let (model, _) = initial.into_parts();
    let position = Position {
        model: Rc::new(model),
        geometry: Geometry {
            corner: vec![0; live.len()],
            live,
            region,
        },
        phase,
        control: GeneralLongRunControl::Ready { held },
        tail: DigitalTail::Running,
        selected: None,
        pending: None,
    };
    let root = builder.intern(position).unwrap();
    let instance = Builder::<Admission<'_, S::Operations>, NativeKey<Admission<'_, S::Operations>>>::copy_owned_instance(
        builder.instance.as_ref().unwrap(),
        &mut builder.admission,
    )
    .unwrap();
    builder
        .source
        .product
        .initial
        .push((0, Some(instance), ProbStateId(root)));
    let windows = builder.current_windows(root).unwrap();
    assert_eq!(
        windows.len(),
        3,
        "two original A identities and one B identity"
    );
    assert!(Rc::ptr_eq(
        &windows,
        &builder.current_windows(root).unwrap()
    ));
    let first = builder.ready_reference(root).unwrap();
    assert_eq!(
        first,
        *builder.source.product.states[root]
            .certificate_state
            .as_ref()
            .unwrap()
    );
    assert_ne!(
        first.as_bytes().as_ptr(),
        builder.source.product.states[root]
            .certificate_state
            .as_ref()
            .unwrap()
            .as_bytes()
            .as_ptr()
    );
    builder.expand_pending().unwrap();
    assert!(
        Rc::ptr_eq(&windows, &builder.current_windows(root).unwrap()),
        "the original Ready cache is reused after all physical posts"
    );
    let mut due_controls = 0;
    for at in 0..builder.source.positions.len() {
        if matches!(
            builder.source.positions[at].control,
            GeneralLongRunControl::Fire { .. } | GeneralLongRunControl::Tied { .. }
        ) {
            let (fire, due) = builder.due(at).unwrap();
            assert!(!due.is_empty());
            assert!(Builder::<Admission<'_, S::Operations>, NativeKey<Admission<'_, S::Operations>>>::known_id(
                &builder.known,
                &mut builder.admission,
                fire.as_bytes()
            )
            .unwrap()
            .is_some());
            due_controls += 1;
            if due_controls == 2 {
                break;
            }
        }
    }
    assert!(due_controls > 0);
    let position = builder.source.positions.pop().unwrap();
    let keys = std::mem::take(&mut builder.source.product.states)
        .into_iter()
        .map(|state| state.certificate_state.unwrap())
        .collect::<Vec<_>>();
    assert!(keys.len() > 2);
    // The builder's view holds its leases until it drops.
    let spent = item.storage().live();
    drop(builder);
    (keys, position, spent)
}

#[trace("FR-196-AC-29", "FR-196-AC-31", "FR-204-AC-45")]
fn general_planner_buffers_keep_native_ready_cache_due_and_payloads<'model, S: Scenario<'model>>(
    scenario: &mut S,
) {
    let (keys, position, spent) = original_planner_payloads(scenario);
    assert!(spent > 0);
    assert!(keys.windows(2).any(|pair| pair[0] != pair[1]));
    assert!(!position.geometry.live.is_empty());
}

#[trace("FR-204-AC-45")]
fn general_planner_scalar_copy_keeps_exact_prefix_short_work_and_deadline<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let (_, position, _) = original_planner_payloads(scenario);
    let original = &position.geometry.corner;
    assert!(!original.is_empty());
    let bytes = u64::try_from(original.len() * std::mem::size_of::<u64>()).unwrap();
    // Exactly the copy's bytes are granted.
    let item = limited(bytes, Cancel::new());
    let mut admission = scenario.operations().admission(item);
    let copied =
        Builder::<Admission<'_, S::Operations>, NativeKey<Admission<'_, S::Operations>>>::copied_scalars(&mut admission, original)
            .unwrap();
    assert_eq!(copied, *original);
    assert_ne!(copied.as_ptr(), original.as_ptr());
    assert_eq!(item.storage().live(), bytes);
    drop(admission);
    // One byte short.
    let item = limited(bytes - 1, Cancel::new());
    let mut admission = scenario.operations().admission(item);
    assert!(
        matches!(Builder::<Admission<'_, S::Operations>, NativeKey<Admission<'_, S::Operations>>>::copied_scalars(&mut admission, original),
        Err(Error::Document(ref error)) if storage_needed(error) == Some(bytes))
    );
    assert_eq!(item.storage().live(), 0);
    drop(admission);
    // No storage left, and the deadline precedes the reservation.
    let item = limited(0, Cancel::new());
    item.cancel().cancel(CancelCause::Deadline);
    item.cancel().cancel(CancelCause::Requested);
    let mut admission = scenario.operations().admission(item);
    assert!(matches!(
        Builder::<Admission<'_, S::Operations>, NativeKey<Admission<'_, S::Operations>>>::copied_scalars(&mut admission, original),
        Err(Error::Document(ref error)) if stop_cause(error) == Some(StopCause::Deadline)
    ));
    assert_eq!(item.storage().live(), 0);
    drop(admission);
}

#[trace("FR-204-AC-45")]
fn general_distinct_byte_storage_copies_native_duplicates_then_stops_growth<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let (keys, _, _) = original_planner_payloads(scenario);
    let item = fixture::shared(Cancel::new());
    let mut distinct = SourceSet::new(true);
    let mut admission = scenario.operations().admission(item);
    assert!(
        Builder::<Admission<'_, S::Operations>, NativeKey<Admission<'_, S::Operations>>>::retain_distinct_key(
            &mut admission,
            &mut distinct,
            &keys[0]
        )
        .unwrap()
    );
    assert_ne!(
        distinct.keys().next().unwrap().as_ptr(),
        keys[0].as_bytes().as_ptr()
    );
    drop(admission);
    let mut admission = scenario.operations().admission(item);
    assert!(
        !Builder::<Admission<'_, S::Operations>, NativeKey<Admission<'_, S::Operations>>>::retain_distinct_key(
            &mut admission,
            &mut distinct,
            &keys[0]
        )
        .unwrap()
    );
    assert_eq!(
        item.storage().live(),
        u64::try_from(keys[0].as_bytes().len()).unwrap()
    );
    drop(admission);
    let mut next = 1;
    loop {
        let SourceMap::Admitted(records) = &distinct else {
            panic!("native admitted set")
        };
        if records.len() == records.capacity() {
            break;
        }
        let mut admission = scenario.operations().admission(item);
        assert!(
            Builder::<Admission<'_, S::Operations>, NativeKey<Admission<'_, S::Operations>>>::retain_distinct_key(
                &mut admission,
                &mut distinct,
                &keys[next]
            )
            .unwrap()
        );
        next += 1;
    }
    let SourceMap::Admitted(records) = &distinct else {
        unreachable!()
    };
    let old = records.len();
    let requested =
        u64::try_from(records.capacity() * 2 * std::mem::size_of::<(Vec<u8>, ())>()).unwrap();
    let key = &keys[next];
    let key_bytes = u64::try_from(key.as_bytes().len()).unwrap();
    // The input copy fits and the record growth does not.
    let limited = limited(key_bytes, Cancel::new());
    let mut admission = scenario.operations().admission(limited);
    assert!(
        matches!(Builder::<Admission<'_, S::Operations>, NativeKey<Admission<'_, S::Operations>>>::retain_distinct_key(&mut admission, &mut distinct, key),
        Err(Error::Document(ref error))
            if storage_bound(error) == Some(key_bytes)
                && storage_needed(error) == Some(key_bytes + requested))
    );
    assert_eq!(
        limited.storage().live(),
        key_bytes,
        "the input copy stays spent after record-growth refusal"
    );
    drop(admission);
    assert_eq!(distinct.len(), old);
}

#[trace("FR-204-AC-45")]
fn general_planner_queue_admits_descriptor_and_moves_complete_native_position<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let (_, position, _) = original_planner_payloads(scenario);
    let model = Rc::as_ptr(&position.model);
    let corner = position.geometry.corner.as_ptr();
    let bytes = u64::try_from(std::mem::size_of::<(Position, Vec<Schedule>)>()).unwrap();
    let mut queue: VecDeque<(Position, Vec<Schedule>)> = VecDeque::new();
    // One byte short of the descriptor.
    let short = limited(bytes - 1, Cancel::new());
    let mut admission = scenario.operations().admission(short);
    assert!(
        matches!(Builder::<Admission<'_, S::Operations>, NativeKey<Admission<'_, S::Operations>>>::reserve_queue_capacity(&mut admission, &mut queue, 1),
        Err(Error::Document(ref error)) if storage_needed(error) == Some(bytes))
    );
    assert!(queue.is_empty());
    assert_eq!(short.storage().live(), 0);
    drop(admission);
    // Exactly the descriptor.
    let exact = limited(bytes, Cancel::new());
    let mut admission = scenario.operations().admission(exact);
    Builder::<Admission<'_, S::Operations>, NativeKey<Admission<'_, S::Operations>>>::reserve_queue_capacity(
        &mut admission,
        &mut queue,
        1,
    )
    .unwrap();
    queue.push_back((position, Vec::new()));
    let (position, _) = queue.pop_front().unwrap();
    assert_eq!(Rc::as_ptr(&position.model), model);
    assert_eq!(position.geometry.corner.as_ptr(), corner);
    assert_eq!(exact.storage().live(), bytes);
    drop(admission);
    // No storage granted: the descriptor capacity already held is reused.
    let none = limited(0, Cancel::new());
    let mut admission = scenario.operations().admission(none);
    Builder::<Admission<'_, S::Operations>, NativeKey<Admission<'_, S::Operations>>>::reserve_queue_capacity(
        &mut admission,
        &mut queue,
        1,
    )
    .unwrap();
    queue.push_back((position, Vec::new()));
    assert_eq!(Rc::as_ptr(&queue.front().unwrap().0.model), model);
    assert_eq!(
        none.storage().live(),
        0,
        "existing descriptor capacity is reused without rebilling moved payloads"
    );
    drop(admission);
}

pub(super) fn run_scenario<'model, S: Scenario<'model>>(name: &str, scenario: &mut S) -> bool {
    match name {
        "general_planner_buffers_keep_native_ready_cache_due_and_payloads" => {
            general_planner_buffers_keep_native_ready_cache_due_and_payloads(scenario)
        }
        "general_planner_scalar_copy_keeps_exact_prefix_short_work_and_deadline" => {
            general_planner_scalar_copy_keeps_exact_prefix_short_work_and_deadline(scenario)
        }
        "general_distinct_byte_storage_copies_native_duplicates_then_stops_growth" => {
            general_distinct_byte_storage_copies_native_duplicates_then_stops_growth(scenario)
        }
        "general_planner_queue_admits_descriptor_and_moves_complete_native_position" => {
            general_planner_queue_admits_descriptor_and_moves_complete_native_position(scenario)
        }
        _ => return false,
    }
    true
}
