// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original planner buffer admission and prefix tests.

use super::*;
use filament_exact::{CancelCause, Charge, ChargePoint, LimitKind, WorkScope};
use ix_trace_rs::trace;

type NativeKey = fn(
    &Position,
    &mut ProbabilityKeyAdmission<'_>,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError>;

#[allow(
    clippy::type_complexity,
    reason = "Move genuine native source payloads and the original accounting owners into the buffer controls."
)]
fn original_planner_payloads() -> (
    Vec<ProbabilityProductKey>,
    Position,
    u64,
    WorkScope,
    Cancel,
    u64,
) {
    let world = crate::timed_world::general_original_share_world(
        false,
        ">= rational(1,4)",
        "<= rational(3,4)",
    );
    let cancel = Cancel::new();
    let work = WorkScope::new(crate::timed_world::METER);
    let system =
        ModelSystem::new_probability_worker(world.request(), work.clone(), &cancel).unwrap();
    let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Lower");
    let ProbForm::LongRunFraction { predicate, .. } = &claim.form() else {
        panic!("native delay fraction")
    };
    let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
    let instance = system
        .claim_bindings(&claim.over().unwrap().1)
        .unwrap()
        .into_instances()
        .pop()
        .unwrap();
    let reference = world.reference("c");
    let exact_limits = crate::exact_probabilistic::ExactProbLimits::default();
    let limits = ProbabilityDocumentLimits::for_exact(&exact_limits, system.meter_limits());
    let mut meter = work.meter();
    let mut storage = 23;
    let mut admission =
        ProbabilityKeyAdmission::new(&mut meter, &mut storage, limits.storage_bytes, &cancel);
    let grid =
        super::super::grid::derive(&timed, claim, &exact_limits, &cancel, &mut admission).unwrap();
    let keys = key::NativeKeys::new(
        &timed,
        (&grid.caps, grid.scale),
        Some(&reference),
        None,
        IdentityLimits::default(),
        &mut admission,
        &cancel,
    )
    .unwrap();
    let initial = timed
        .initial_with_budget(IdentityLimits::default(), &mut admission, &cancel)
        .unwrap()
        .remove(0);
    let mut live = Vec::new();
    for (at, place) in timed.places().iter().enumerate() {
        if admitted_live(&timed, place, initial.discrete(), &mut admission).unwrap() {
            live.push(at);
        }
    }
    let live_caps = live.iter().map(|at| grid.caps[*at]).collect::<Vec<_>>();
    let places = vec![fsl_replay::ClockPlace::Integer(0); live.len()];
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
        cancel: &cancel,
        admission,
        key: |position: &Position, budget: &mut ProbabilityKeyAdmission<'_>| {
            keys.key(&timed, position, budget, &cancel)
        },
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
    let instance = Builder::<ProbabilityKeyAdmission<'_>, NativeKey>::copy_owned_instance(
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
            assert!(Builder::<ProbabilityKeyAdmission<'_>, NativeKey>::known_id(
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
    drop(builder);
    (keys, position, storage, work, cancel, limits.storage_bytes)
}

#[trace("FR-196-AC-29", "FR-196-AC-31", "FR-204-AC-45")]
#[test]
fn general_planner_buffers_keep_native_ready_cache_due_and_payloads() {
    let (keys, position, storage, _, _, _) = original_planner_payloads();
    assert!(storage > 23);
    assert!(keys.windows(2).any(|pair| pair[0] != pair[1]));
    assert!(!position.geometry.live.is_empty());
}

#[trace("FR-204-AC-45")]
#[test]
fn general_planner_scalar_copy_keeps_exact_prefix_short_work_and_deadline() {
    let (_, position, mut storage, work, cancel, _) = original_planner_payloads();
    let original = &position.geometry.corner;
    assert!(!original.is_empty());
    let bytes = u64::try_from(original.len() * std::mem::size_of::<u64>()).unwrap();
    let mut meter = work.meter();
    let paid = storage;
    let mut admission =
        ProbabilityKeyAdmission::new(&mut meter, &mut storage, paid + bytes, &cancel);
    let copied =
        Builder::<ProbabilityKeyAdmission<'_>, NativeKey>::copied_scalars(&mut admission, original)
            .unwrap();
    assert_eq!(copied, *original);
    assert_ne!(copied.as_ptr(), original.as_ptr());
    drop(admission);
    assert_eq!(storage, paid + bytes);
    let paid = storage;
    let mut admission =
        ProbabilityKeyAdmission::new(&mut meter, &mut storage, paid + bytes - 1, &cancel);
    assert!(
        matches!(Builder::<ProbabilityKeyAdmission<'_>, NativeKey>::copied_scalars(&mut admission, original),
        Err(Error::Document(ProbabilityDocumentError::Limit { limit: ProbabilityDocumentLimit::StorageBytes, actual, .. })) if actual == paid + bytes)
    );
    drop(admission);
    assert_eq!(storage, paid);
    let remaining = crate::timed_world::METER.work_units - work.consumed_work();
    work.meter()
        .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(remaining)))
        .unwrap();
    let mut admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, paid, &cancel);
    assert!(
        matches!(Builder::<ProbabilityKeyAdmission<'_>, NativeKey>::copied_scalars(&mut admission, original),
        Err(Error::Document(ProbabilityDocumentError::Accounting(record))) if record.limit_kind == LimitKind::WorkUnits)
    );
    drop(admission);
    cancel.cancel(CancelCause::Deadline);
    cancel.cancel(CancelCause::Requested);
    let mut admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, paid, &cancel);
    assert!(matches!(
        Builder::<ProbabilityKeyAdmission<'_>, NativeKey>::copied_scalars(&mut admission, original),
        Err(Error::Document(ProbabilityDocumentError::Cancelled(
            CancelCause::Deadline
        )))
    ));
    drop(admission);
    assert_eq!(storage, paid);
}

#[trace("FR-204-AC-45")]
#[test]
fn general_distinct_byte_storage_copies_native_duplicates_then_stops_growth() {
    let (keys, _, mut storage, work, cancel, original_bound) = original_planner_payloads();
    let mut meter = work.meter();
    let mut distinct = SourceSet::new(true);
    let mut admission =
        ProbabilityKeyAdmission::new(&mut meter, &mut storage, original_bound, &cancel);
    assert!(
        Builder::<ProbabilityKeyAdmission<'_>, NativeKey>::retain_distinct_key(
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
    let paid = storage;
    let mut admission =
        ProbabilityKeyAdmission::new(&mut meter, &mut storage, original_bound, &cancel);
    assert!(
        !Builder::<ProbabilityKeyAdmission<'_>, NativeKey>::retain_distinct_key(
            &mut admission,
            &mut distinct,
            &keys[0]
        )
        .unwrap()
    );
    drop(admission);
    assert_eq!(
        storage,
        paid + u64::try_from(keys[0].as_bytes().len()).unwrap()
    );
    let mut next = 1;
    loop {
        let SourceMap::Admitted(records) = &distinct else {
            panic!("native admitted set")
        };
        if records.len() == records.capacity() {
            break;
        }
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, original_bound, &cancel);
        assert!(
            Builder::<ProbabilityKeyAdmission<'_>, NativeKey>::retain_distinct_key(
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
    let paid = storage;
    let mut admission =
        ProbabilityKeyAdmission::new(&mut meter, &mut storage, paid + key_bytes, &cancel);
    assert!(
        matches!(Builder::<ProbabilityKeyAdmission<'_>, NativeKey>::retain_distinct_key(&mut admission, &mut distinct, key),
        Err(Error::Document(ProbabilityDocumentError::Limit { limit: ProbabilityDocumentLimit::StorageBytes, actual, .. })) if actual == paid + key_bytes + requested)
    );
    drop(admission);
    assert_eq!(
        storage,
        paid + key_bytes,
        "the input copy stays spent after record-growth refusal"
    );
    assert_eq!(distinct.len(), old);
}

#[trace("FR-204-AC-45")]
#[test]
fn general_planner_queue_admits_descriptor_and_moves_complete_native_position() {
    let (_, position, mut storage, work, cancel, _) = original_planner_payloads();
    let model = Rc::as_ptr(&position.model);
    let corner = position.geometry.corner.as_ptr();
    let bytes = u64::try_from(std::mem::size_of::<(Position, Vec<Schedule>)>()).unwrap();
    let paid = storage;
    let mut meter = work.meter();
    let mut queue: VecDeque<(Position, Vec<Schedule>)> = VecDeque::new();
    let mut admission =
        ProbabilityKeyAdmission::new(&mut meter, &mut storage, paid + bytes - 1, &cancel);
    assert!(
        matches!(Builder::<ProbabilityKeyAdmission<'_>, NativeKey>::reserve_queue_capacity(&mut admission, &mut queue, 1),
        Err(Error::Document(ProbabilityDocumentError::Limit { limit: ProbabilityDocumentLimit::StorageBytes, actual, .. })) if actual == paid + bytes)
    );
    assert!(queue.is_empty());
    drop(admission);
    assert_eq!(storage, paid);
    let mut admission =
        ProbabilityKeyAdmission::new(&mut meter, &mut storage, paid + bytes, &cancel);
    Builder::<ProbabilityKeyAdmission<'_>, NativeKey>::reserve_queue_capacity(
        &mut admission,
        &mut queue,
        1,
    )
    .unwrap();
    queue.push_back((position, Vec::new()));
    let (position, _) = queue.pop_front().unwrap();
    assert_eq!(Rc::as_ptr(&position.model), model);
    assert_eq!(position.geometry.corner.as_ptr(), corner);
    drop(admission);
    assert_eq!(storage, paid + bytes);
    let paid = storage;
    let mut admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, paid, &cancel);
    Builder::<ProbabilityKeyAdmission<'_>, NativeKey>::reserve_queue_capacity(
        &mut admission,
        &mut queue,
        1,
    )
    .unwrap();
    queue.push_back((position, Vec::new()));
    assert_eq!(Rc::as_ptr(&queue.front().unwrap().0.model), model);
    drop(admission);
    assert_eq!(
        storage, paid,
        "existing descriptor capacity is reused without rebilling moved payloads"
    );
}
