// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private producer assertions supplied with genuine upper-owned native operations.

use super::*;
use crate::exact_probabilistic::item::{fixture, ItemBounds, ItemExec, Rewards};
use crate::exact_probabilistic::private_scenarios::Scenario;
use crate::exact_probabilistic::route::ProbabilityOperations;
use filament_exact::{Needed, StorageLease};
use fsl_foundation::stop_record::{StopCause, StopUnit};
use ix_trace_rs::trace;

type Admission<'a, O> = <O as ProbabilityOperations>::Admission<'a>;
type CapacityKey<A> =
    fn(&Position, &mut A) -> Result<ProbabilityProductKey, ProbabilityDocumentError>;

thread_local! {
    /// The item the shared constants below are built under.
    static CONSTANTS: &'static ItemExec<'static> = fixture::shared(Cancel::new());
}

/// Exact zero, held by the shared test item.
pub(super) fn zero() -> Q {
    CONSTANTS.with(|item| item.zero().expect("zero fits the test item"))
}

/// Exact one, held by the shared test item.
pub(super) fn one() -> Q {
    CONSTANTS.with(|item| item.one().expect("one fits the test item"))
}

/// The exact `numerator / denominator`, held by the shared test item.
pub(super) fn fraction(numerator: i64, denominator: i64) -> Q {
    CONSTANTS.with(|item| {
        item.small(numerator, denominator)
            .expect("the fraction fits the test item")
    })
}

/// The retained constants every builder of an item carries.
pub(super) fn constants(item: &ItemExec<'_>) -> (Q, Q, Rewards) {
    (
        item.one().expect("one fits the item"),
        item.zero().expect("zero fits the item"),
        item.boxed(Vec::new()).expect("an empty reward row fits the item"),
    )
}

/// An item whose storage owner is bounded at `bound` bytes and already holds
/// `prefix` bytes. A view opened over it leases from that owner, so the
/// prefix plays the part the old cumulative counter played: a denial is at
/// `bound`, and the live bytes measure what the view spent.
pub(super) struct Funded {
    pub(super) item: &'static ItemExec<'static>,
    _prefix: StorageLease,
}

impl Funded {
    /// Bytes currently leased from the item's storage owner.
    pub(super) fn live(&self) -> u64 {
        self.item.storage().live()
    }
}

/// A [`Funded`] item over `limits` with its own storage `bound`, the `cancel`
/// handle and no visit bound.
pub(super) fn funded(
    limits: &crate::exact_probabilistic::ExactProbLimits,
    cancel: Cancel,
    bound: u64,
    prefix: u64,
) -> Funded {
    let mut limits = *limits;
    limits.document.storage_bytes = bound;
    limits.max_state_edge_visits = u64::MAX;
    limits.max_rational_bits = limits.max_rational_bits.max(1 << 20);
    let bounds: &'static ItemBounds = Box::leak(Box::new(ItemBounds::new(&limits, &cancel)));
    let item: &'static ItemExec<'static> = Box::leak(Box::new(bounds.exec()));
    let lease = item
        .storage()
        .reserve(prefix)
        .expect("the prefix fits its own bound");
    Funded {
        item,
        _prefix: lease,
    }
}

/// Whether `error` is the storage-owner stop at `bound` that needed `actual`
/// bytes in all.
pub(super) fn storage_stop(error: &Error, bound: u64, actual: u64) -> bool {
    matches!(error, Error::Document(ProbabilityDocumentError::Stopped(record))
        if record.cause == StopCause::StorageLimit
            && record.bound == Some(bound)
            && record.needed.is_some_and(|needed| {
                needed.unit == StopUnit::Bytes && needed.amount == Needed::Exact(actual)
            }))
}

/// Whether `error` is the storage-owner stop at `bound`, whatever it needed.
pub(super) fn storage_stop_at(error: &Error, bound: u64) -> bool {
    matches!(error, Error::Document(ProbabilityDocumentError::Stopped(record))
        if record.cause == StopCause::StorageLimit && record.bound == Some(bound))
}

/// Whether `error` is the stop of a tripped cancel handle with `cause`.
pub(super) fn interrupted(error: &Error, cause: StopCause) -> bool {
    matches!(error, Error::Document(ProbabilityDocumentError::Stopped(record))
        if record.cause == cause)
}

fn exercise_known_intern<'model, S: Scenario<'model>>(
    scenario: &mut S,
    state_cap: usize,
    cancel_first: bool,
) -> (u64, Vec<u8>, ModelInstance, Funded) {
    use filament_exact::CancelCause;
    let (request, claim, reference) = scenario.fixture(0);
    let reference = reference.expect("the original source binding is supplied");
    let mut limits = ProbabilityDocumentLimits::for_exact(&scenario.exact_limits());
    limits.states = state_cap;
    let funded = funded(
        &scenario.exact_limits(),
        Cancel::new(),
        limits.storage_bytes,
        23,
    );
    let item = funded.item;
    let cancel = item.cancel();
    let system = ModelSystem::new_probability_worker(request, &mut item.ctx_mut()).unwrap();
    let ProbForm::LongRunFraction { predicate, .. } = &claim.form() else {
        panic!("the original delay fraction");
    };
    let timed = TimedSystem::for_subject(&system, claim.subject(), &item.ctx()).unwrap();
    let instance = system
        .claim_bindings(claim.over().unwrap().1, item.bounds(), item.storage())
        .unwrap()
        .into_instances()
        .pop()
        .unwrap();
    let mut admission = scenario.operations().admission(item);
    let grid = super::super::grid::derive(&timed, claim, &scenario.exact_limits(), &mut admission)
        .unwrap();
    let keys = key::NativeKeys::new(
        &timed,
        (&grid.caps, grid.scale),
        Some(&reference),
        Some(&reference),
        IdentityLimits::default(),
        &mut admission,
    )
    .unwrap();
    let initial = timed
        .initial(&item.ctx())
        .expect("the fixture initial domain constructs")
        .remove(0);
    let places = vec![
                fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Integer(0);
                timed.places().len()
            ];
    let region =
        super::super::super::super::super::region::Region::of(&grid.caps, &places).unwrap();
    let (model, _) = initial.into_parts();
    let position = Position {
        model: Rc::new(model),
        geometry: Geometry {
            live: (0..timed.places().len()).collect(),
            region,
            corner: vec![0; timed.places().len()],
        },
        phase: Some(ActivationPhase::Waiting),
        control: GeneralLongRunControl::Ready { held: false },
        tail: DigitalTail::Running,
        selected: None,
        pending: None,
    };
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
    // PORT-JUDGEMENT: a view's leases are released when it drops, so the
    // builder below opens its own view over the same item; "nothing more was
    // spent" is measured from the live bytes when that view opened.
    drop(admission);
    if cancel_first {
        cancel.cancel(CancelCause::Deadline);
    }
    let admission = scenario.operations().admission(item);
    let opened = funded.live();
    let (one, zero, no_rewards) = constants(item);
    let mut builder = Builder {
        system: &system,
        timed: &timed,
        predicate,
        claim,
        activation: Some(&reference),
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
        one,
        zero,
        no_rewards,
        source,
        known: SourceMap::new(true),
        pending: VecDeque::new(),
        windows: Vec::new(),
    };
    let duplicate = Position {
        model: Rc::clone(&position.model),
        geometry: position.geometry.clone(),
        phase: position.phase,
        control: position.control.clone(),
        tail: position.tail,
        selected: None,
        pending: None,
    };
    let result = builder.intern(position);
    if cancel_first {
        assert!(matches!(
            result,
            Err(ref error) if interrupted(error, StopCause::Deadline)
        ));
        assert!(builder.known.is_empty());
    } else if state_cap == 0 {
        assert!(matches!(
            result,
            Err(Error::Document(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::States,
                bound: 0,
                actual: 1,
            }))
        ));
        assert!(builder.known.is_empty());
        assert!(builder.source.product.states.is_empty());
    } else {
        assert_eq!(result.unwrap(), 0);
        assert_eq!(builder.intern(duplicate).unwrap(), 0);
        assert_eq!(builder.source.product.states.len(), 1);
        assert_eq!(builder.source.positions.len(), 1);
        assert_eq!(builder.pending.iter().copied().collect::<Vec<_>>(), vec![0]);
        let copied_key = builder.key_at(0).unwrap();
        let state = &builder.source.product.states[0];
        let key = state.certificate_state.as_ref().unwrap();
        assert_eq!(copied_key, *key);
        assert_ne!(copied_key.as_bytes().as_ptr(), key.as_bytes().as_ptr());
        assert_eq!(state.model, key.as_bytes());
        assert_eq!(builder.known.keys().next().unwrap(), key.as_bytes());
    }
    let bytes = builder
        .source
        .product
        .states
        .pop()
        .map(|state| state.model)
        .unwrap_or_default();
    let instance = builder.instance.take().unwrap();
    let spent = funded.live();
    drop(builder);
    if cancel_first {
        assert_eq!(spent, opened);
    }
    (spent, bytes, instance, funded)
}

#[trace("FR-196-AC-28", "FR-204-AC-45")]
fn general_known_map_retains_native_bytes_and_duplicate_state<'model, S: Scenario<'model>>(
    scenario: &mut S,
) {
    assert!(exercise_known_intern(scenario, 16, false).0 > 23);
    exercise_known_intern(scenario, 0, false);
    exercise_known_intern(scenario, 16, true);
}

#[trace("FR-196-AC-13", "FR-204-AC-45")]
fn general_owned_instance_copy_keeps_exact_fields_spent_prefix_and_first_stops<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    use filament_exact::CancelCause;
    let (_, _, instance, _) = exercise_known_intern(scenario, 16, false);
    let fields = [
        &instance.population.package,
        &instance.population.node,
        &instance.key,
    ];
    assert!(fields.iter().all(|text| !text.is_empty()));
    let bytes = fields
        .iter()
        .map(|text| u64::try_from(text.len()).unwrap())
        .sum::<u64>();
    let limits = scenario.exact_limits();
    // PORT-JUDGEMENT: the old prefix was one counter shared by every view. A
    // view now leases from its own item's storage owner, so each step opens a
    // fresh item whose bound is the old step's allowance (`bytes`, `bytes - 1`)
    // and whose live bytes, read while the view is open, are what the old
    // counter advanced by.
    let copied = {
        let exact = funded(&limits, Cancel::new(), bytes, 0);
        let mut admission = scenario.operations().admission(exact.item);
        let copied = Builder::<Admission<'_, S::Operations>, CapacityKey<Admission<'_, S::Operations>>>::copy_owned_instance(
                &instance,
                &mut admission,
            )
            .unwrap();
        assert_eq!(exact.live(), bytes);
        copied
    };
    assert_eq!(copied, instance);
    for (original, copied) in fields.iter().zip([
        &copied.population.package,
        &copied.population.node,
        &copied.key,
    ]) {
        assert_ne!(original.as_ptr(), copied.as_ptr());
    }
    {
        let short = funded(&limits, Cancel::new(), bytes - 1, 0);
        let mut admission = scenario.operations().admission(short.item);
        let error = Builder::<Admission<'_, S::Operations>, CapacityKey<Admission<'_, S::Operations>>>::copy_owned_instance(
                &instance,
                &mut admission,
            )
            .unwrap_err();
        assert!(
            storage_stop(&error, bytes - 1, bytes),
            "the last field's copy is the one denied: {error:?}"
        );
        assert_eq!(
            short.live(),
            u64::try_from(instance.population.package.len() + instance.population.node.len(),)
                .unwrap(),
            "earlier native strings stay spent when the last field is denied"
        );
    }
    {
        let tripped = funded(&limits, Cancel::new(), bytes, 0);
        let mut admission = scenario.operations().admission(tripped.item);
        tripped.item.cancel().cancel(CancelCause::Deadline);
        tripped.item.cancel().cancel(CancelCause::Requested);
        assert!(matches!(
            Builder::<
                Admission<'_, S::Operations>,
                CapacityKey<Admission<'_, S::Operations>>,
            >::copy_owned_instance(&instance, &mut admission),
            Err(ref error) if interrupted(error, StopCause::Deadline)
        ));
        assert_eq!(tripped.live(), 0);
    }
    assert_eq!(copied, instance);
}

#[trace("FR-196-AC-30", "FR-204-AC-45")]
fn general_owned_post_key_moves_the_native_key_and_admits_box_after_field_copies<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let (_, bytes, instance, _) = exercise_known_intern(scenario, 16, false);
    let limits = scenario.exact_limits();
    let key_bytes = u64::try_from(bytes.len()).unwrap();
    let fields = u64::try_from(
        instance.population.package.len() + instance.population.node.len() + instance.key.len(),
    )
    .unwrap()
        + key_bytes;
    let layout = u64::try_from(std::mem::size_of::<ProbKey>()).unwrap();
    let key = ProbabilityProductKey::from_canonical_bytes(bytes);
    let input_pointer = key.as_bytes().as_ptr();
    // PORT-JUDGEMENT: each step opens a fresh item bounded at the old step's
    // allowance; its live bytes while the view is open are what the old
    // counter advanced by (see the instance-copy scenario).
    let copied = {
        let exact = funded(&limits, Cancel::new(), fields + layout, 0);
        let mut admission = scenario.operations().admission(exact.item);
        let copied = Builder::<Admission<'_, S::Operations>, CapacityKey<Admission<'_, S::Operations>>>::copy_post_key(
                Some(&instance),
                key,
                &mut admission,
            )
            .unwrap();
        assert_eq!(exact.live(), fields + layout);
        copied
    };
    let certificate = copied.certificate_state.as_ref().unwrap();
    assert_eq!(
        certificate.as_bytes().as_ptr(),
        input_pointer,
        "the already-owned key moves"
    );
    assert_eq!(copied.model, certificate.as_bytes());
    assert_ne!(copied.model.as_ptr(), certificate.as_bytes().as_ptr());
    assert_eq!(copied.binding.as_ref(), Some(&instance));
    assert!(
        copied.monitor.is_none()
            && copied.accumulator.is_none()
            && copied.pending.is_none()
            && copied.activation_binding.is_none()
    );

    let next = {
        let exact = funded(&limits, Cancel::new(), key_bytes, 0);
        let mut admission = scenario.operations().admission(exact.item);
        ProbabilityProductKey::from_canonical_bytes(
                Builder::<Admission<'_, S::Operations>, CapacityKey<Admission<'_, S::Operations>>>::copy_key_bytes(
                    &mut admission,
                    certificate.as_bytes(),
                )
                .unwrap(),
            )
    };
    let error = {
        let short = funded(&limits, Cancel::new(), fields, 0);
        let mut admission = scenario.operations().admission(short.item);
        let error = Builder::<Admission<'_, S::Operations>, CapacityKey<Admission<'_, S::Operations>>>::copy_post_key(
                Some(&instance),
                next,
                &mut admission,
            )
            .unwrap_err();
        assert_eq!(
            short.live(),
            fields,
            "binding and model copies precede the Box layout refusal"
        );
        error
    };
    assert!(storage_stop(&error, fields, fields + layout));
    assert_eq!(copied.binding.as_ref(), Some(&instance));
    assert_eq!(copied.model, certificate.as_bytes());
}
#[trace("FR-204-AC-45")]
fn general_known_key_copy_preserves_input_octets_and_original_first_stops<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    use filament_exact::CancelCause;
    let (_, bytes, _, _) = exercise_known_intern(scenario, 16, false);
    assert!(!bytes.is_empty());
    let limits = scenario.exact_limits();
    let spent = 23 + u64::try_from(bytes.len()).unwrap();
    {
        let exact = funded(&limits, Cancel::new(), 1 << 24, 23);
        let mut admission = scenario.operations().admission(exact.item);
        assert_eq!(
                Builder::<Admission<'_, S::Operations>, CapacityKey<Admission<'_, S::Operations>>>::copy_key_bytes(
                    &mut admission,
                    &bytes
                )
                .unwrap(),
                bytes
            );
        assert_eq!(exact.live(), spent);
    }
    for case in [0, 1, 3] {
        let bound = if case == 0 {
            spent
        } else if case == 1 {
            spent - 1
        } else {
            23
        };
        let exact = funded(&limits, Cancel::new(), bound, 23);
        if case == 3 {
            exact.item.cancel().cancel(CancelCause::Deadline);
            exact.item.cancel().cancel(CancelCause::Requested);
        }
        let mut admission = scenario.operations().admission(exact.item);
        let result = Builder::<
            Admission<'_, S::Operations>,
            CapacityKey<Admission<'_, S::Operations>>,
        >::copy_key_bytes(&mut admission, &bytes);
        match (case, result) {
            (0, Ok(copied)) => assert_eq!(copied, bytes),
            (1, Err(error)) => assert!(storage_stop(&error, bound, spent)),
            (3, Err(error)) => assert!(interrupted(&error, StopCause::Deadline)),
            (_, result) => panic!("the original copy denial survives: {result:?}"),
        }
        // PORT-JUDGEMENT: the bytes a view spent were read after the view
        // dropped; its leases are released then, so they are read while it
        // is open.
        assert_eq!(exact.live(), if case == 0 { spent } else { 23 });
        drop(admission);
        assert_eq!(exact.live(), 23);
    }
}


#[trace("FR-204-AC-45")]
fn general_known_map_admits_record_growth_before_insertion_and_retains_stops<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    use filament_exact::CancelCause;
    let limits = scenario.exact_limits();
    for case in [0, 1, 3] {
        let exact = funded(
            &limits,
            Cancel::new(),
            if case == 0 { 1 << 20 } else { 23 },
            23,
        );
        if case == 3 {
            exact.item.cancel().cancel(CancelCause::Deadline);
        }
        let mut admission = scenario.operations().admission(exact.item);
        let mut known = SourceMap::new(true);
        let result =
                known.insert_by_with(
                    7_usize,
                    11_usize,
                    &mut admission,
                    Builder::<
                        Admission<'_, S::Operations>,
                        CapacityKey<Admission<'_, S::Operations>>,
                    >::collection_work,
                    Builder::<
                        Admission<'_, S::Operations>,
                        CapacityKey<Admission<'_, S::Operations>>,
                    >::reserve_capacity,
                    |admission, left, right| {
                        Builder::<
                            Admission<'_, S::Operations>,
                            CapacityKey<Admission<'_, S::Operations>>,
                        >::collection_work(admission, Some(1))?;
                        Ok(left.cmp(right))
                    },
                );
        let record = u64::try_from(std::mem::size_of::<(usize, usize)>()).unwrap();
        match (case, result) {
            (0, Ok(None)) => assert_eq!(known.get(&7), Some(&11)),
            (1, Err(error)) => assert!(storage_stop(&error, 23, 23 + record)),
            (3, Err(error)) => assert!(interrupted(&error, StopCause::Deadline)),
            (_, result) => panic!("the original record-owner denial survives: {result:?}"),
        }
        if case != 0 {
            assert!(known.is_empty());
            let SourceMap::Admitted(records) = &known else {
                panic!("General retains the original admitted map variant");
            };
            assert_eq!(records.capacity(), 0);
        }
        // PORT-JUDGEMENT: the spent bytes are read while the view is open;
        // its leases are released when it drops.
        assert_eq!(exact.live(), if case == 0 { 23 + record } else { 23 });
        drop(admission);
        assert_eq!(exact.live(), 23);
    }
}

fn exercise_window_law_use<'model, S: Scenario<'model>>(scenario: &mut S, case: u8) {
    use filament_exact::CancelCause;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::sync::{Arc, OnceLock};
    let (request, claim, reference) = scenario.fixture(usize::from(case));
    let reference = reference.expect("the original source binding is supplied");
    let armed = Arc::new(AtomicBool::new(false));
    let polls = Arc::new(AtomicUsize::new(0));
    let token = Arc::new(OnceLock::<Cancel>::new());
    let cancel = Cancel::observing({
        let armed = armed.clone();
        let polls = polls.clone();
        let token = token.clone();
        move || {
            if armed.load(Ordering::SeqCst) && polls.fetch_add(1, Ordering::SeqCst) == 8 {
                token.get().unwrap().cancel(CancelCause::Deadline);
            }
        }
    });
    token.set(cancel.clone()).unwrap();
    let limits = ProbabilityDocumentLimits::for_exact(&scenario.exact_limits());
    let setup = funded(&scenario.exact_limits(), cancel, limits.storage_bytes, 23);
    let item = setup.item;
    let cancel = item.cancel();
    let system = ModelSystem::new_probability_worker(request, &mut item.ctx_mut()).unwrap();
    let ProbForm::LongRunFraction { predicate, .. } = &claim.form() else {
        panic!("the original delay fraction");
    };
    let timed = TimedSystem::for_subject(&system, claim.subject(), &item.ctx()).unwrap();
    let instance = system
        .claim_bindings(claim.over().unwrap().1, item.bounds(), item.storage())
        .unwrap()
        .into_instances()
        .pop()
        .unwrap();
    let mut admission = scenario.operations().admission(item);
    let grid = super::super::grid::derive(&timed, claim, &scenario.exact_limits(), &mut admission)
        .unwrap();
    let keys = key::NativeKeys::new(
        &timed,
        (&grid.caps, grid.scale),
        Some(&reference),
        Some(&reference),
        IdentityLimits::default(),
        &mut admission,
    )
    .unwrap();
    let initial = timed
        .initial(&item.ctx())
        .expect("the fixture initial domain constructs")
        .remove(0);
    assert!(initial.clocks().values().iter().all(Rational::is_zero));
    let places = vec![
                fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Integer(0);
                timed.places().len()
            ];
    let region =
        super::super::super::super::super::region::Region::of(&grid.caps, &places).unwrap();
    let (model, _) = initial.into_parts();
    let position = Position {
        model: Rc::new(model),
        geometry: Geometry {
            live: (0..timed.places().len()).collect(),
            region,
            corner: vec![0; timed.places().len()],
        },
        phase: Some(ActivationPhase::Waiting),
        control: GeneralLongRunControl::Ready { held: false },
        tail: DigitalTail::Running,
        selected: None,
        pending: None,
    };
    let root = keys
        .key(&timed, &position, &mut admission, cancel)
        .unwrap();
    let source = Source {
        product: ProbProduct {
            states: vec![ProbKey {
                binding: Some(instance.clone()),
                model: root.as_bytes().to_vec(),
                monitor: None,
                accumulator: None,
                pending: None,
                certificate_state: Some(root.clone()),
                activation_binding: None,
            }],
            kind: ProductKind::Mdp,
            edges: Vec::new(),
            initial: vec![(0, Some(instance.clone()), ProbStateId(0))],
            decided: Vec::new(),
            labels: vec![vec![false]],
            fairness_operations: Vec::new(),
            fairness: Vec::new(),
        },
        positions: vec![position],
        enabled: vec![Vec::new()],
        observations: SourceSet::new(true),
        dead: Vec::new(),
        residual_choice: false,
        physical_locks: Vec::new(),
        continuation: None,
    };
    let model = Rc::clone(&source.positions[0].model);
    let mut positive = Geometry {
        live: source.positions[0].geometry.live.clone(),
        region: source.positions[0].geometry.region.successor(),
        corner: Vec::new(),
    };
    positive.corner = positive.region.corners().into_iter().next().unwrap();
    let prefix = setup.live();
    assert!(
        prefix > 23,
        "real original key and grid setup consumed storage"
    );
    drop(admission);
    // PORT-JUDGEMENT: a view's leases are released when it drops. The setup's
    // spend is read while its view is open, and the case-2 view is opened over
    // an item already holding `prefix` bytes and bounded at them, so its first
    // growth is the denial the old per-view bound at `prefix` produced.
    let tight = funded(
        &scenario.exact_limits(),
        Cancel::new(),
        prefix,
        prefix,
    );
    let view = if case == 2 { tight.item } else { item };
    if case == 4 {
        cancel.cancel(CancelCause::Deadline);
    }
    if case == 5 {
        armed.store(true, Ordering::SeqCst);
    }
    let admission = scenario.operations().admission(view);
    let opened = if case == 2 { tight.live() } else { setup.live() };
    let (one, zero, no_rewards) = constants(item);
    let mut builder = Builder {
        system: &system,
        timed: &timed,
        predicate,
        claim,
        activation: Some(&reference),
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
        one,
        zero,
        no_rewards,
        source,
        known: SourceMap::Admitted(vec![(root.as_bytes().to_vec(), 0)]),
        pending: VecDeque::new(),
        windows: vec![None],
    };
    if case >= 2 {
        for error in [
            builder
                .window_laws_in(&model, &positive, Some(ActivationPhase::Waiting))
                .err()
                .expect("the original law admission must fail"),
            builder
                .laws_in(&model, &positive, Some(ActivationPhase::Waiting))
                .err()
                .expect("the original law admission must fail"),
        ] {
            match (case, error) {
                (2, error) => assert!(storage_stop_at(&error, prefix), "{error:?}"),
                (4 | 5, error) => assert!(interrupted(&error, StopCause::Deadline), "{error:?}"),
                (_, error) => panic!("the original law-owner refusal survives: {error:?}"),
            }
        }
        assert!(builder.source.product.edges.is_empty());
        assert!(builder.windows[0].is_none());
        let live = if case == 2 { tight.live() } else { setup.live() };
        drop(builder);
        assert!(live >= opened);
        if case == 2 || case == 4 {
            assert_eq!(live, opened);
        }
        if case == 5 {
            assert!(polls.load(Ordering::SeqCst) > 8);
        }
        return;
    }
    let inventory = builder
        .window_laws_in(&model, &positive, Some(ActivationPhase::Waiting))
        .unwrap();
    let [law] = inventory.as_slice() else {
        panic!("one original branch identity");
    };
    assert_eq!(
        law.draws.len(),
        2,
        "no positive draw is discarded during discovery"
    );
    assert!(law.draws.iter().all(|draw| draw.probability == fraction(1, 2)));
    let blocked = law.draws.iter().find(|draw| draw.posts.is_empty()).unwrap();
    assert!(matches!(blocked.random.as_slice(), [Value::Boolean(false)]));
    assert!(law
        .draws
        .iter()
        .any(|draw| !draw.posts.is_empty()
            && matches!(draw.random.as_slice(), [Value::Boolean(true)])));
    let strict = builder
        .laws_in(&model, &positive, Some(ActivationPhase::Waiting))
        .err()
        .expect("the actual partial current law is not Markov");
    assert!(matches!(strict, Error::Product(error)
            if matches!(error.as_ref(), ProductRefusal::NotMarkov(cause)
                if cause.post_states == 0 && matches!(cause.random.as_slice(), [Value::Boolean(false)]))));
    let windows = builder.current_windows(0).unwrap();
    assert_eq!(windows.len(), 1);
    assert!(windows[0]
        .regions
        .iter()
        .any(|region| region == &positive.region));
    let actual_zero = builder.laws(0).unwrap();
    assert_eq!(actual_zero.len(), 1);
    assert_eq!(actual_zero[0].draws.len(), 2);
    assert!(actual_zero[0]
        .draws
        .iter()
        .all(|draw| draw.posts.len() == 1));
    let drawn = builder.draw_given(0);
    if case == 0 {
        assert!(drawn.unwrap(), "Given0 is conditioned only after discovery");
        assert_eq!(builder.source.product.edges.len(), 1);
        assert_eq!(builder.source.product.edges[0].probability, one());
        let at = builder.source.product.edges[0].to.index();
        assert!(matches!(&builder.source.positions[at].control,
                GeneralLongRunControl::Given { given, .. } if given.len() == 1 && given[0].1 == 0));
    } else {
        assert!(matches!(drawn,
                Err(Error::Product(error))
                if matches!(error.as_ref(), ProductRefusal::NotMarkov(cause)
                    if cause.post_states == 0 && matches!(cause.random.as_slice(), [Value::Boolean(false)]))));
        assert!(
            builder.source.product.edges.is_empty(),
            "no fabricated law from the invalid draw"
        );
    }
}

#[trace("FR-196-AC-29", "FR-196-AC-31", "FR-204-AC-43")]
fn general_window_inventory_retains_partial_future_law_before_valid_given_zero<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    exercise_window_law_use(scenario, 0);
}

#[trace("FR-187-AC-3", "FR-196-AC-31")]
fn general_selected_given_positive_delay_keeps_zero_post_not_markov<'model, S: Scenario<'model>>(
    scenario: &mut S,
) {
    exercise_window_law_use(scenario, 1);
}

#[trace("FR-204-AC-45")]
fn general_window_and_current_laws_preserve_original_prefix_and_cancel_failures<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    for case in [2, 4, 5] {
        exercise_window_law_use(scenario, case);
    }
}

#[trace("FR-196-AC-25", "FR-204-AC-45")]
fn general_transition_copies_keep_two_positions_and_original_prefix_causes<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    use filament_exact::CancelCause;
    for case in [0, 1, 3] {
        let (request, claim, reference) = scenario.fixture(case);
        let reference = reference.expect("the original source binding is supplied");
        let setup = fixture::shared(Cancel::new());
        let system = ModelSystem::new_probability_worker(request, &mut setup.ctx_mut()).unwrap();
        let timed = TimedSystem::new(&system, "M", &setup.ctx()).unwrap();
        let initial = timed
            .initial(&setup.ctx())
            .expect("the fixture initial domain constructs")
            .remove(0);
        let step = timed
            .guarded_steps(initial.discrete(), &mut setup.ctx_mut())
            .unwrap()
            .remove(0);
        let selected = ModelTransition::new(
            step.transition().operation().to_owned(),
            step.transition().receiver().map(str::to_owned),
            vec![
                format!("\"{}\"", "opaque".repeat(2048)),
                "[true,null]".to_owned(),
            ],
            filament_canonical::Limits::new(1 << 20),
        )
        .unwrap();
        let identity = fsl_eval::simulation::model::ScheduledIdentity {
            operation: selected.operation().to_owned(),
            receiver: reference,
            arguments: Vec::new(),
        };
        let laws: Vec<Law> = vec![Law {
            schedule: Schedule::of(&system, &identity).unwrap(),
            identity,
            selected: selected.clone(),
            draws: Vec::new(),
        }];
        let ProbForm::LongRunFraction { predicate, .. } = &claim.form() else {
            panic!("the original long-run predicate");
        };
        let positions = (0..2)
            .map(|_| Position {
                model: Rc::new(initial.discrete().clone()),
                geometry: Geometry {
                    live: Vec::new(),
                    region: super::super::super::super::super::region::Region::of(&[], &[])
                        .unwrap(),
                    corner: Vec::new(),
                },
                phase: None,
                control: GeneralLongRunControl::Ready { held: false },
                tail: DigitalTail::Running,
                selected: Some(selected.clone()),
                pending: None,
            })
            .collect();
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
            positions,
            enabled: vec![Vec::new(), Vec::new()],
            observations: SourceSet::new(true),
            dead: Vec::new(),
            residual_choice: true,
            physical_locks: Vec::new(),
            continuation: None,
        };
        let limits = ProbabilityDocumentLimits {
            bytes: 1 << 24,
            storage_bytes: if case == 1 { 23 } else { 1 << 20 },
            states: 4096,
            edges: 65_536,
            scalar_bits: 4096,
            state_edge_visits: u64::MAX,
        };
        // PORT-JUDGEMENT: the system above is built under a generous item; the
        // view under test runs over its own item bounded at the old
        // per-view allowance with the old prefix of 23 bytes already held.
        let exact = funded(&scenario.exact_limits(), Cancel::new(), limits.storage_bytes, 23);
        let cancel = exact.item.cancel();
        if case == 3 {
            cancel.cancel(CancelCause::Deadline);
        }
        let admission = scenario.operations().admission(exact.item);
        let (one, zero, no_rewards) = constants(exact.item);
        let mut builder =
            Builder::<Admission<'_, S::Operations>, CapacityKey<Admission<'_, S::Operations>>> {
                system: &system,
                timed: &timed,
                predicate,
                claim,
                activation: None,
                binding: None,
                instance: None,
                caps: &[3],
                scale: 1,
                limits,
                cancel,
                admission,
                key: |_, _| Err(ProbabilityDocumentError::MalformedMember("unused-test-key")),
                one,
                zero,
                no_rewards,
                source,
                known: SourceMap::new(true),
                pending: VecDeque::new(),
                windows: Vec::new(),
            };
        if case == 0 {
            for at in 0..2 {
                builder.enabled(at, &laws).unwrap();
                assert_eq!(builder.source.enabled[at], vec![selected.clone()]);
                assert_eq!(builder.selected(at).unwrap(), selected);
            }
        } else {
            for error in [
                builder.enabled(0, &laws).unwrap_err(),
                builder.selected(1).unwrap_err(),
            ] {
                match (case, error) {
                    (1, error) => assert!(storage_stop_at(&error, 23), "{error:?}"),
                    (3, error) => assert!(interrupted(&error, StopCause::Deadline), "{error:?}"),
                    (_, error) => panic!("the original transition refusal survives: {error:?}"),
                }
            }
            assert!(builder
                .source
                .enabled
                .iter()
                .all(|values| values.is_empty() && values.capacity() == 0));
        }
        for position in &builder.source.positions {
            assert_eq!(position.selected.as_ref(), Some(&selected));
        }
        assert_eq!(laws[0].selected, selected);
        if case == 0 {
            assert!(exact.live() > 23);
        } else {
            assert_eq!(exact.live(), 23);
        }
        drop(builder);
    }
}

#[trace("FR-204-AC-45")]
fn general_builder_capacity_owner_preserves_vector_and_queue_order_and_first_error<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let exact = funded(&scenario.exact_limits(), Cancel::new(), 1 << 20, 23);
    let mut admission = scenario.operations().admission(exact.item);
    let mut rows = Vec::new();
    let mut pending = VecDeque::new();
    let mut labels = Vec::new();
    for value in 0..17_u64 {
        Builder::<Admission<'_, S::Operations>, CapacityKey<Admission<'_, S::Operations>>>::reserve_capacity(
                &mut admission,
                &mut rows,
                1,
            )
            .unwrap();
        Builder::<Admission<'_, S::Operations>, CapacityKey<Admission<'_, S::Operations>>>::reserve_queue_capacity(
                &mut admission,
                &mut pending,
                1,
            )
            .unwrap();
        Builder::<Admission<'_, S::Operations>, CapacityKey<Admission<'_, S::Operations>>>::reserve_capacity(
                &mut admission,
                &mut labels,
                1,
            )
            .unwrap();
        rows.push(value);
        pending.push_back(value);
        labels.push(value % 2 == 0);
    }
    assert_eq!(rows, (0..17_u64).collect::<Vec<_>>());
    assert_eq!(pending.iter().copied().collect::<Vec<_>>(), rows);
    assert_eq!(labels.iter().filter(|held| **held).count(), 9);
    // PORT-JUDGEMENT: the spent bytes are read while the view is open; its
    // leases are released when it drops.
    assert!(exact.live() > 23);
    drop(admission);
    assert_eq!(exact.live(), 23);

    let mut untouched = VecDeque::<usize>::new();
    let mut requests = 0;
    let error = reserve_source_queue_capacity_with(
        &mut untouched,
        1,
        &mut Some((
            &mut |_| {
                requests += 1;
                Err(71_u8)
            },
            &mut |_| 83_u8,
        )),
    );
    assert_eq!(error, Err(71), "the first original callback error survives");
    assert_eq!(requests, 1);
    assert_eq!((untouched.len(), untouched.capacity()), (0, 0));
    reserve_source_queue_capacity_with::<_, std::convert::Infallible>(&mut untouched, 1, &mut None)
        .unwrap();
    assert_eq!(
        untouched.capacity(),
        0,
        "legacy None keeps caller-owned growth"
    );
    untouched.push_back(5);
    assert_eq!(untouched.pop_front(), Some(5));
}

#[trace("FR-204-AC-45")]
fn general_builder_capacity_denies_spent_storage_work_and_cancellation_before_growth<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    use filament_exact::CancelCause;
    for case in [0, 2] {
        let bound = if case == 0 { 23 } else { 1 << 20 };
        let exact = funded(&scenario.exact_limits(), Cancel::new(), bound, 23);
        if case == 2 {
            exact.item.cancel().cancel(CancelCause::Deadline);
        }
        let mut admission = scenario.operations().admission(exact.item);
        let mut rows = Vec::<u64>::new();
        let mut pending = VecDeque::<usize>::new();
        for error in
                [
                    Builder::<
                        Admission<'_, S::Operations>,
                        CapacityKey<Admission<'_, S::Operations>>,
                    >::reserve_capacity(&mut admission, &mut rows, 1)
                    .unwrap_err(),
                    Builder::<
                        Admission<'_, S::Operations>,
                        CapacityKey<Admission<'_, S::Operations>>,
                    >::reserve_queue_capacity(&mut admission, &mut pending, 1)
                    .unwrap_err(),
                ]
            {
                match (case, error) {
                    (0, error) => assert!(storage_stop_at(&error, 23), "{error:?}"),
                    (2, error) => assert!(interrupted(&error, StopCause::Deadline), "{error:?}"),
                    (_, error) => panic!("the original capacity refusal survives: {error:?}"),
                }
            }
        assert_eq!((rows.len(), rows.capacity()), (0, 0));
        assert_eq!((pending.len(), pending.capacity()), (0, 0));
        assert_eq!(exact.live(), 23);
        drop(admission);
        assert_eq!(exact.live(), 23);
    }
}

#[trace("FR-204-AC-45")]
fn general_builder_capacity_growth_reserves_the_new_full_request_without_refund<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let limits = scenario.exact_limits();
    let mut rows = Vec::<u64>::new();
    let mut pending = VecDeque::<u64>::new();
    // PORT-JUDGEMENT: the first view's spend is read while it is open and
    // becomes the prefix an item holds for the second view, standing in for
    // the old counter that carried it from one view to the next.
    let before = {
        let first = funded(&limits, Cancel::new(), 1 << 20, 23);
        let mut admission = scenario.operations().admission(first.item);
        Builder::<Admission<'_, S::Operations>, CapacityKey<Admission<'_, S::Operations>>>::reserve_capacity(
                &mut admission,
                &mut rows,
                1,
            )
            .unwrap();
        Builder::<Admission<'_, S::Operations>, CapacityKey<Admission<'_, S::Operations>>>::reserve_queue_capacity(
                &mut admission,
                &mut pending,
                1,
            )
            .unwrap();
        first.live()
    };
    rows.resize(rows.capacity(), 7);
    pending.resize(pending.capacity(), 9);
    assert!(!rows.is_empty() && !pending.is_empty());
    let old_rows = rows.capacity();
    let old_pending = pending.capacity();
    // One further entry fits this allowance; a complete new requested
    // backing buffer does not. Earlier allocations remain consumed.
    let bound = before + u64::try_from(std::mem::size_of::<u64>()).unwrap();
    let second = funded(&limits, Cancel::new(), bound, before);
    let mut admission = scenario.operations().admission(second.item);
    for error in [
            Builder::<Admission<'_, S::Operations>, CapacityKey<Admission<'_, S::Operations>>>::reserve_capacity(
                &mut admission,
                &mut rows,
                1,
            )
            .unwrap_err(),
            Builder::<Admission<'_, S::Operations>, CapacityKey<Admission<'_, S::Operations>>>::reserve_queue_capacity(
                &mut admission,
                &mut pending,
                1,
            )
            .unwrap_err(),
        ] {
            assert!(storage_stop_at(&error, bound), "{error:?}");
        }
    assert_eq!(rows.capacity(), old_rows);
    assert_eq!(pending.capacity(), old_pending);
    assert!(rows.iter().all(|value| *value == 7));
    assert!(pending.iter().all(|value| *value == 9));
    assert_eq!(second.live(), before);
    drop(admission);
    assert_eq!(second.live(), before);
}

/// Both source states and metadata use their original native owners;
/// a clock-reading no-op and idle observation update the held letter.
#[trace("FR-196-AC-30", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
fn general_producer_source_observes_noop_clock_changes_and_qualified_idle<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let (request, claim, reference) = scenario.fixture(0);
    let reference = reference.expect("the original source binding is supplied");
    let item = fixture::shared(Cancel::new());
    let cancel = item.cancel();
    let system = ModelSystem::new(request, &mut item.ctx_mut()).expect("the system admits");
    let timed = TimedSystem::new(&system, "M", &item.ctx()).expect("original source admits");
    let instance = system
        .claim_bindings(
            claim.over().expect("the original over binding").1,
            item.bounds(),
            item.storage(),
        )
        .expect("the original population admits")
        .into_instances()
        .pop()
        .expect("one original bound object");
    let initial = timed
        .initial(&item.ctx())
        .expect("the fixture native initial domain constructs")
        .pop()
        .expect("one initial state");
    let original_raw = system
        .state_key(initial.discrete(), IdentityLimits::default(), &item.ctx())
        .unwrap()
        .0;
    let limits = ProbabilityDocumentLimits {
        bytes: 1 << 24,
        storage_bytes: 1 << 30,
        states: 4096,
        edges: 65_536,
        scalar_bits: 4096,
        state_edge_visits: u64::MAX,
    };
    let mut admission = scenario.operations().admission(item);
    let grid = super::super::grid::derive(&timed, claim, &scenario.exact_limits(), &mut admission)
        .expect("all original model and P constraints determine the grid");
    assert_eq!(grid.scale, 1);
    assert_eq!(grid.caps, vec![3]);
    let source = every_free_native(
        Subject {
            timed: &timed,
            claim,
            instance: Some(instance),
            binding: Some(&reference),
            activation: None,
            grid: &grid,
        },
        limits,
        cancel,
        admission,
    )
    .expect("the complete original source relation through native metadata owners");
    for position in &source.positions {
        assert_eq!(
            system
                .state_key(&position.model, IdentityLimits::default(), &item.ctx())
                .unwrap()
                .0,
            original_raw,
            "the original empty frame preserves every data field"
        );
    }
    assert!(!source.product.states.is_empty());
    assert!(source
        .product
        .edges
        .iter()
        .enumerate()
        .any(|(at, edge)| source.observations.contains(&at)
            && matches!(
                source.positions[edge.from.index()].control,
                GeneralLongRunControl::Operation { held: true, .. }
            )
            && matches!(
                source.positions[edge.to.index()].control,
                GeneralLongRunControl::Ready { held: false }
            )));
    assert!(source
        .product
        .edges
        .iter()
        .enumerate()
        .any(|(at, edge)| source.observations.contains(&at)
            && matches!(edge.choice, ProductAction::IdleObserve)
            && source.positions[edge.from.index()].control.held()
            && !source.positions[edge.to.index()].control.held()));
    for (at, edge) in source
        .product
        .edges
        .iter()
        .enumerate()
        .filter(|(_, edge)| item.gt(&edge.elapsed, &zero()).unwrap())
    {
        assert!(!source.observations.contains(&at));
        assert_eq!(
            source.positions[edge.from.index()].control.held(),
            source.positions[edge.to.index()].control.held(),
            "accounting waits never read P"
        );
    }
    for (at, position) in source.positions.iter().enumerate() {
        if matches!(position.control, GeneralLongRunControl::Free { .. })
            && position.tail == DigitalTail::Running
        {
            assert!(
                source
                    .product
                    .outgoing(ProbStateId(at))
                    .iter()
                    .any(|edge| matches!(edge.choice, ProductAction::EnterIdleTail)),
                "every quiescent partial wait retains its original idle continuation"
            );
        }
    }
    let accepting = source
        .accepting_components(item)
        .expect("complete physical-region observation covers");
    assert!(!accepting.is_empty());
    assert!(
        accepting.iter().all(|component| component
            .iter()
            .all(|state| !source.positions[*state].control.held())),
        "a true virtual wait has no recurrent actual observation returning to true"
    );
    let predicate = source
        .product
        .labels
        .iter()
        .map(|labels| labels[0])
        .collect::<Vec<_>>();
    let solution = crate::exact_probabilistic::unbounded::decide_general_delay_long_run_mdp(
        &source.product,
        &predicate,
        &accepting,
        crate::exact_probabilistic::unbounded::UnboundedObjective::Max,
        &scenario.exact_limits(),
        item,
    )
    .expect("original observation acceptance removes the nonobserving true gain");
    for (_, _, initial) in &source.product.initial {
        assert_eq!(
            solution.values[initial.index()],
            crate::exact_probabilistic::unbounded::ExtRational::Finite(zero())
        );
    }
}

fn planner_source_result<'model, S: Scenario<'model>>(
    scenario: &mut S,
    index: usize,
) -> Result<Source, Error> {
    let (request, claim, reference) = scenario.fixture(index);
    let reference = reference.expect("the original source binding is supplied");
    let item = fixture::shared(Cancel::new());
    let cancel = item.cancel();
    let system = ModelSystem::new(request, &mut item.ctx_mut()).expect("the system admits");
    let timed = TimedSystem::new(&system, "M", &item.ctx()).expect("native timed source");
    let instance = system
        .claim_bindings(claim.over().unwrap().1, item.bounds(), item.storage())
        .unwrap()
        .into_instances()
        .pop()
        .unwrap();
    let limits = ProbabilityDocumentLimits {
        bytes: 1 << 24,
        storage_bytes: 1 << 30,
        states: 4096,
        edges: 65_536,
        scalar_bits: 4096,
        state_edge_visits: u64::MAX,
    };
    let mut admission = scenario.operations().admission(item);
    let grid = super::super::grid::derive(&timed, claim, &scenario.exact_limits(), &mut admission)
        .expect("native source grid");
    every_free_native(
        Subject {
            timed: &timed,
            claim,
            instance: Some(instance),
            binding: Some(&reference),
            activation: None,
            grid: &grid,
        },
        limits,
        cancel,
        admission,
    )
}

/// Under every scheduler `again`'s window [0, 0] may close unfired, and
/// `up` fires later. The producer's own source stops: it never emits a
/// graph from which a zero-time lock could be read (FR-204-AC-44). With
/// `up` alone, waiting past every window is no dead corner.
#[trace("FR-204-AC-44", "FR-204-AC-45")]
fn a_dead_corner_behind_a_mandatory_free_proposal_stops_the_producer<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let refused = planner_source_result(scenario, 0);
    assert!(
        matches!(
            &refused,
            Err(Error::Kernel(error))
                if matches!(error.as_ref(), crate::exact_probabilistic::reset_long_run::BuildError::OutsideStage)
        ),
        "{:?}",
        refused.map(|source| source.product.states.len())
    );
    let kept = planner_source_result(scenario, 1);
    assert!(kept.is_ok(), "no racer is legal past the sole window");
}

#[trace("FR-196-AC-29", "FR-204-AC-45")]
fn native_given_fire_keeps_the_strict_free_winner_at_a_shared_corner<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let source = planner_source_result(scenario, 0).expect("whole original free source");
    let initial = source.product.initial[0].2;
    let ready = source.product.states[initial.index()]
        .certificate_state
        .as_ref()
        .unwrap();
    let mut original_winners = 0;
    for position in &source.positions {
        let GeneralLongRunControl::Fire {
            ready: original,
            given,
            tie,
            ..
        } = &position.control
        else {
            continue;
        };
        if original != ready || position.geometry.corner.last() != Some(&1) {
            continue;
        }
        original_winners += 1;
        assert_eq!(given.len(), 1);
        assert_eq!(given[0].1, 1);
        assert_eq!(tie.len(), 1);
        assert_ne!(
            tie[0], given[0].0,
            "closure must not turn the original strict free winner into an endpoint tie"
        );
        assert!(matches!(
            position.geometry.region.places().last(),
            Some(
                fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Open {
                    integer: 0,
                    ..
                }
            )
        ));
    }
    assert!(
        original_winners > 0,
        "the native shared endpoint is actually reached"
    );
}

#[trace("FR-196-AC-29")]
fn general_free_planner_cannot_drop_a_loser_whose_window_expired<'model, S: Scenario<'model>>(
    scenario: &mut S,
) {
    let source = planner_source_result(scenario, 0).expect("whole original free source");
    let initial = source.product.initial[0].2;
    let ready = source.product.states[initial.index()]
        .certificate_state
        .as_ref()
        .unwrap();
    let fires = source
        .positions
        .iter()
        .filter(|position| {
            matches!(&position.control,
            GeneralLongRunControl::Fire { ready: original, .. } if original == ready)
        })
        .collect::<Vec<_>>();
    assert!(
        !fires.is_empty(),
        "the earlier complete race remains available"
    );
    assert!(
            fires
                .iter()
                .all(|position| position.geometry.region.places()[0]
                    == fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Integer(1)),
            "late cannot win an original race whose mandatory early proposal is at 1"
        );
}

#[trace("FR-196-AC-25", "FR-196-AC-29")]
fn general_free_planner_keeps_forced_ties_and_each_original_order<'model, S: Scenario<'model>>(
    scenario: &mut S,
) {
    let source = planner_source_result(scenario, 0).expect("whole original free source");
    let initial = source.product.initial[0].2;
    let ready = source.product.states[initial.index()]
        .certificate_state
        .as_ref()
        .unwrap();
    let fires = source
        .positions
        .iter()
        .enumerate()
        .filter(|(_, position)| {
            matches!(&position.control,
            GeneralLongRunControl::Fire { ready: original, .. } if original == ready)
        })
        .collect::<Vec<_>>();
    assert!(!fires.is_empty(), "the forced original tie is feasible");
    for (at, position) in fires {
        let GeneralLongRunControl::Fire { tie, .. } = &position.control else {
            unreachable!()
        };
        assert_eq!(
            tie.len(),
            2,
            "neither singleton is a full proposal assignment"
        );
        let choices = source
            .product
            .outgoing(ProbStateId(at))
            .iter()
            .filter(|edge| matches!(edge.choice, ProductAction::Identity(_)))
            .count();
        assert_eq!(
            choices, 2,
            "Every retains both choices of first tied identity"
        );
    }
    let tied = source
        .positions
        .iter()
        .enumerate()
        .filter(|(_, position)| matches!(position.control, GeneralLongRunControl::Tied { .. }))
        .collect::<Vec<_>>();
    assert!(
        !tied.is_empty(),
        "the second still-enabled identity stays due after the first actual post"
    );
    for (at, position) in tied {
        let GeneralLongRunControl::Tied { remaining, .. } = &position.control else {
            unreachable!()
        };
        assert_eq!(remaining.len(), 1);
        assert_eq!(
            position.geometry.region.caps().len(),
            position.geometry.live.len() + 1,
            "the same COMMIT survives the first physical operation"
        );
        assert!(
            source
                .product
                .outgoing(ProbStateId(at))
                .iter()
                .all(|edge| edge.elapsed.is_zero()),
            "committed tied resolution admits no physical waiting or redraw"
        );
    }
}
pub(super) fn run_scenario<'model, S: Scenario<'model>>(name: &str, scenario: &mut S) -> bool {
    match name {
        "general_known_map_retains_native_bytes_and_duplicate_state" => {
            general_known_map_retains_native_bytes_and_duplicate_state(scenario)
        }
        "general_owned_instance_copy_keeps_exact_fields_spent_prefix_and_first_stops" => {
            general_owned_instance_copy_keeps_exact_fields_spent_prefix_and_first_stops(scenario)
        }
        "general_owned_post_key_moves_the_native_key_and_admits_box_after_field_copies" => {
            general_owned_post_key_moves_the_native_key_and_admits_box_after_field_copies(scenario)
        }
        "general_known_key_copy_preserves_input_octets_and_original_first_stops" => {
            general_known_key_copy_preserves_input_octets_and_original_first_stops(scenario)
        }
        "general_known_map_admits_record_growth_before_insertion_and_retains_stops" => {
            general_known_map_admits_record_growth_before_insertion_and_retains_stops(scenario)
        }
        "general_window_inventory_retains_partial_future_law_before_valid_given_zero" => {
            general_window_inventory_retains_partial_future_law_before_valid_given_zero(scenario)
        }
        "general_selected_given_positive_delay_keeps_zero_post_not_markov" => {
            general_selected_given_positive_delay_keeps_zero_post_not_markov(scenario)
        }
        "general_window_and_current_laws_preserve_original_prefix_and_cancel_failures" => {
            general_window_and_current_laws_preserve_original_prefix_and_cancel_failures(scenario)
        }
        "general_transition_copies_keep_two_positions_and_original_prefix_causes" => {
            general_transition_copies_keep_two_positions_and_original_prefix_causes(scenario)
        }
        "general_builder_capacity_owner_preserves_vector_and_queue_order_and_first_error" => {
            general_builder_capacity_owner_preserves_vector_and_queue_order_and_first_error(
                scenario,
            )
        }
        "general_builder_capacity_denies_spent_storage_work_and_cancellation_before_growth" => {
            general_builder_capacity_denies_spent_storage_work_and_cancellation_before_growth(
                scenario,
            )
        }
        "general_builder_capacity_growth_reserves_the_new_full_request_without_refund" => {
            general_builder_capacity_growth_reserves_the_new_full_request_without_refund(scenario)
        }
        "general_producer_source_observes_noop_clock_changes_and_qualified_idle" => {
            general_producer_source_observes_noop_clock_changes_and_qualified_idle(scenario)
        }
        "a_dead_corner_behind_a_mandatory_free_proposal_stops_the_producer" => {
            a_dead_corner_behind_a_mandatory_free_proposal_stops_the_producer(scenario)
        }
        "native_given_fire_keeps_the_strict_free_winner_at_a_shared_corner" => {
            native_given_fire_keeps_the_strict_free_winner_at_a_shared_corner(scenario)
        }
        "general_free_planner_cannot_drop_a_loser_whose_window_expired" => {
            general_free_planner_cannot_drop_a_loser_whose_window_expired(scenario)
        }
        "general_free_planner_keeps_forced_ties_and_each_original_order" => {
            general_free_planner_keeps_forced_ties_and_each_original_order(scenario)
        }
        _ => return false,
    }
    true
}
