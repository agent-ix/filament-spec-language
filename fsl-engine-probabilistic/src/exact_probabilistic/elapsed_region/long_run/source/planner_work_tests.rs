// SPDX-License-Identifier: AGPL-3.0-or-later
use super::super::*;
use super::*;
use crate::exact_probabilistic::private_scenarios::Scenario;
use crate::exact_probabilistic::route::ProbabilityOperations;
use filament_exact::{LimitKind, WorkScope};
use fsl_replay_base::probability_certificate::region_key::types::ClockPlace;
use ix_trace_rs::trace;

type Admission<'a, O> = <O as ProbabilityOperations>::Admission<'a>;
type NativeKey<O> = for<'a> fn(
    &Position,
    &mut Admission<'a, O>,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError>;

pub(super) fn run_scenario<'model, S: Scenario<'model>>(name: &str, scenario: &mut S) -> bool {
    if name != "native_infeasible_plan_uses_borrowed_inputs_and_keeps_real_copy_work_stops" {
        return false;
    }
    native_infeasible_plan_uses_borrowed_inputs_and_keeps_real_copy_work_stops(scenario);
    true
}

#[trace("FR-196-AC-29", "FR-204-AC-45")]
fn native_infeasible_plan_uses_borrowed_inputs_and_keeps_real_copy_work_stops<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let (request, claim, reference) = scenario.fixture(0);
    let reference = reference.expect("the original native fixture reference");
    let cancel = Cancel::new();
    let work = WorkScope::new(scenario.scalar_limits());
    let system = ModelSystem::new_probability_worker(request, work.clone(), &cancel).unwrap();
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
    let exact_limits = crate::exact_probabilistic::ExactProbLimits::default();
    let limits = ProbabilityDocumentLimits::for_exact(&exact_limits, system.meter_limits());
    let mut meter = work.meter();
    let mut storage = 23;
    let mut admission =
        scenario
            .operations()
            .admission(&mut meter, &mut storage, limits.storage_bytes, &cancel);
    let grid =
        super::super::super::grid::derive(&timed, claim, &exact_limits, &cancel, &mut admission)
            .unwrap();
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
    let region = Region::of(&live_caps, &vec![ClockPlace::Integer(0); live.len()]).unwrap();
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
        key: |position: &Position, budget: &mut Admission<'_, S::Operations>| {
            keys.key(&timed, position, budget, &cancel)
        },
        source,
        known: SourceMap::new(true),
        pending: VecDeque::new(),
        windows: Vec::new(),
    };
    let (phase, held) = builder.observe(&initial, None).unwrap();
    let (model, _) = initial.into_parts();
    let root = builder
        .intern(Position {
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
        })
        .unwrap();
    let instance =
        Builder::<Admission<'_, S::Operations>, NativeKey<S::Operations>>::copy_owned_instance(
            builder.instance.as_ref().unwrap(),
            &mut builder.admission,
        )
        .unwrap();
    builder
        .source
        .product
        .initial
        .push((0, Some(instance), ProbStateId(root)));
    builder
        .expand_pending()
        .expect("the original unpruned native source loop");
    let ready_key = builder.key_at(root).unwrap();
    let later_at = builder
        .source
        .positions
        .iter()
        .position(|position| {
            matches!(&position.control, GeneralLongRunControl::Free { ready, .. }
            if ready == &ready_key)
                && position.tail == DigitalTail::Running
                && position.geometry.region.places().first() == Some(&ClockPlace::Integer(2))
        })
        .expect("the native late virtual prefix exists before qualification removes it");
    let geometry = builder.cloned_geometry(later_at).unwrap();
    let early_at = builder
        .source
        .positions
        .iter()
        .position(|position| {
            matches!(&position.control, GeneralLongRunControl::Free { ready, .. }
                if ready == &ready_key)
                && position.tail == DigitalTail::Running
                && position.geometry.region.places().first() == Some(&ClockPlace::Integer(1))
        })
        .expect("the original earlier feasible prefix remains available");
    let early_geometry = builder.cloned_geometry(early_at).unwrap();
    let windows = builder.current_windows(root).unwrap();
    assert_eq!(windows.len(), 2);
    let views = windows.iter().collect::<Vec<_>>();
    let tied = windows
        .iter()
        .map(|window| {
            window
                .regions
                .iter()
                .any(|region| region.places().first() == Some(&ClockPlace::Integer(2)))
        })
        .collect::<Vec<_>>();
    assert_eq!(tied.iter().filter(|due| **due).count(), 1);
    let early_tied = tied.iter().map(|due| !due).collect::<Vec<_>>();
    let before_copy = work.consumed_work();
    let copied = Builder::<Admission<'_, S::Operations>, NativeKey<S::Operations>>::copy_schedule(
        &windows[0].schedule,
        &mut builder.admission,
        &cancel,
    )
    .unwrap();
    drop(copied);
    let copy_work = work.consumed_work() - before_copy;
    assert!(copy_work > 1);
    let available = scenario.scalar_limits().work_units - work.consumed_work();
    assert!(available > copy_work);
    builder.work(available - (copy_work - 1)).unwrap();
    let original_positions = builder.source.positions.len();
    assert!(builder
        .complete_assignment(root, &geometry, &views, &tied, &[])
        .expect("a semantic impossible plan does not copy discarded control payloads")
        .is_none());
    assert_eq!(builder.source.positions.len(), original_positions);
    assert!(
        matches!(
            builder.complete_assignment(root, &early_geometry, &views, &early_tied, &[]),
            Err(Error::Document(ProbabilityDocumentError::Accounting(error)))
                if error.limit_kind == LimitKind::WorkUnits
        ),
        "a feasible original plan's remaining resource stop is an error, never an empty candidate"
    );
    assert!(
        matches!(
            Builder::<Admission<'_, S::Operations>, NativeKey<S::Operations>>::copy_schedule(
                &windows[0].schedule, &mut builder.admission, &cancel,
            ),
            Err(Error::Document(ProbabilityDocumentError::Accounting(error)))
                if error.limit_kind == LimitKind::WorkUnits
        ),
        "a remaining real native copy still propagates its actual work stop"
    );
}
