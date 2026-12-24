// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::exact_probabilistic::elapsed_region::scenario_support::{
    limited, stop_cause, storage_bound,
};
use crate::exact_probabilistic::item::fixture;
use crate::exact_probabilistic::private_scenarios::Scenario;
use crate::exact_probabilistic::route::ProbabilityOperations;
use filament_exact::{Cancel, CancelCause};
use fsl_foundation::stop_record::StopCause;
use fsl_replay_base::probability_certificate::region_key::types::ClockPlace;
use ix_trace_rs::{implements, trace};

type Admission<'a, O> = <O as ProbabilityOperations>::Admission<'a>;

pub(super) fn run_scenario<'model, S: Scenario<'model>>(name: &str, scenario: &mut S) -> bool {
    match name {
        "free_retention_maps_real_expired_prefixes_and_moves_native_payloads" => {
            free_retention_maps_real_expired_prefixes_and_moves_native_payloads(scenario)
        }
        "free_retention_concrete_buffers_preserve_original_first_work_storage_and_deadline" => {
            free_retention_concrete_buffers_preserve_original_first_work_storage_and_deadline(
                scenario,
            )
        }
        "edge_index_waiting_and_numeric_queries_use_their_original_callers" => {
            edge_index_waiting_and_numeric_queries_use_their_original_callers(scenario)
        }
        _ => return false,
    }
    true
}

#[implements("FR-196-AC-28", "FR-196-AC-29", "FR-196-AC-30", "FR-204-AC-45")]
fn exercise<'model, S: Scenario<'model>>(case: u8, scenario: &mut S) {
    let waiting = case == 4;
    let (request, claim, reference) = scenario.fixture(usize::from(case));
    let reference = reference.expect("the original native fixture reference");
    let item = fixture::shared(Cancel::new());
    let cancel = item.cancel();
    let system = crate::exact_probabilistic::admit_in_scope(request, item, cancel).unwrap();
    let ProbForm::LongRunFraction { predicate, .. } = &claim.form() else {
        panic!("native delay fraction");
    };
    let timed = TimedSystem::for_subject(&system, claim.subject(), &item.ctx()).unwrap();
    let instance = system
        .claim_bindings(claim.over().unwrap().1, item.bounds(), item.storage())
        .unwrap()
        .into_instances()
        .pop()
        .unwrap();
    let limits = ProbabilityDocumentLimits::for_exact(&scenario.exact_limits());
    let mut admission = scenario.operations().admission(item);
    let grid =
        super::super::super::grid::derive(&timed, claim, &scenario.exact_limits(), &mut admission)
            .unwrap();
    assert_eq!(grid.scale, 1, "the native fixture uses whole milliseconds");
    assert_eq!(timed.places().len(), 1);
    let activation = waiting.then_some(&reference);
    let keys = key::NativeKeys::new(
        &timed,
        (&grid.caps, grid.scale),
        Some(&reference),
        activation,
        IdentityLimits::default(),
        &mut admission,
    )
    .unwrap();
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
        residual_choice: !waiting,
        physical_locks: Vec::new(),
        continuation: None,
    };
    let mut builder = Builder {
        system: &system,
        timed: &timed,
        predicate,
        claim,
        activation,
        binding: Some(&reference),
        instance: Some(instance.clone()),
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
    let mut initial = timed
        .initial_with_budget(IdentityLimits::default(), &item.ctx())
        .unwrap();
    assert_eq!(initial.len(), 1);
    let initial = initial.remove(0);
    assert!(initial.clocks().values().iter().all(Rational::is_zero));
    let (phase, held) = builder
        .observe(&initial, activation.map(|_| ActivationPhase::Waiting))
        .unwrap();
    let geometry = Geometry {
        live: (0..timed.places().len()).collect(),
        region: crate::exact_probabilistic::region::Region::of(
            &grid.caps,
            &vec![ClockPlace::Integer(0); grid.caps.len()],
        )
        .unwrap(),
        corner: vec![0; grid.caps.len()],
    };
    let (model, _) = initial.into_parts();
    let root = builder
        .intern(Position {
            model: Rc::new(model),
            geometry,
            phase,
            control: GeneralLongRunControl::Ready { held },
            tail: DigitalTail::Running,
            selected: None,
            pending: None,
        })
        .unwrap();
    builder
        .source
        .product
        .initial
        .push((0, Some(instance), ProbStateId(root)));
    // This is the ONE original production expansion loop, before qualification.
    builder.expand_pending().unwrap();
    assert!(builder.pending.is_empty());
    assert!(!builder.source.observations.is_empty());

    if matches!(case, 1..=3) {
        let states = builder
            .source
            .product
            .states
            .iter()
            .map(|state| state.model.clone())
            .collect::<Vec<_>>();
        let position_ptr = builder.source.positions.as_ptr();
        let edges_ptr = builder.source.product.edges.as_ptr();
        let edge_count = builder.source.product.edges.len();
        let observations = builder
            .source
            .observations
            .keys()
            .copied()
            .collect::<Vec<_>>();
        // Re-fund the SAME native source under another view of the item, changing
        // only this bounded phase's allowance/token state.
        let (source, known, pending, windows, key, instance, one, zero, no_rewards) = {
            // End the whole old owner before borrowing the item again.
            let builder = builder;
            let Builder {
                source,
                known,
                pending,
                windows,
                key,
                admission,
                instance,
                one,
                zero,
                no_rewards,
                ..
            } = builder;
            drop(admission);
            (
                source, known, pending, windows, key, instance, one, zero, no_rewards,
            )
        };
        if case == 3 {
            cancel.cancel(CancelCause::Deadline);
            cancel.cancel(CancelCause::Requested);
        }
        // Case 1 grants no storage at all, case 2 no visits.
        let funded = match case {
            1 => limited(0, Cancel::new()),
            2 => fixture::shared_with(Cancel::new(), 0, fixture::LIMITS.integer_bits),
            _ => item,
        };
        let held = funded.storage().live();
        let admission = scenario.operations().admission(funded);
        let mut builder = Builder {
            system: &system,
            timed: &timed,
            predicate,
            claim,
            activation,
            binding: Some(&reference),
            instance,
            caps: &grid.caps,
            scale: grid.scale,
            limits,
            cancel,
            admission,
            key,
            one,
            zero,
            no_rewards,
            source,
            known,
            pending,
            windows,
        };
        match (case, builder.qualify_free_prefixes()) {
            (1, Err(Error::Document(ref error))) => {
                assert_eq!(storage_bound(error), Some(0));
            }
            (2, Err(Error::Document(_))) => {}
            (3, Err(Error::Document(ref error)))
                if stop_cause(error) == Some(StopCause::Deadline) => {}
            (_, other) => std::panic::panic_any(other),
        }
        assert_eq!(builder.source.positions.as_ptr(), position_ptr);
        assert_eq!(builder.source.product.edges.as_ptr(), edges_ptr);
        assert_eq!(builder.source.product.edges.len(), edge_count);
        assert_eq!(
            builder
                .source
                .product
                .states
                .iter()
                .map(|state| state.model.clone())
                .collect::<Vec<_>>(),
            states
        );
        assert_eq!(
            builder
                .source
                .observations
                .keys()
                .copied()
                .collect::<Vec<_>>(),
            observations
        );
        // The view leases what it grows until it drops; the source stays alive.
        let Builder {
            admission,
            source: _retained,
            ..
        } = builder;
        drop(admission);
        assert_eq!(funded.storage().live(), held);
        return;
    }

    if case == 4 {
        builder.qualify_free_prefixes().unwrap();
        let observed = builder
            .source
            .observations
            .keys()
            .find_map(|index| {
                let edge = &builder.source.product.edges[*index];
                let target = &builder.source.positions[edge.to.index()];
                (target.phase == Some(ActivationPhase::Waiting)
                    && matches!(
                        target.control,
                        GeneralLongRunControl::Ready { .. } | GeneralLongRunControl::Tied { .. }
                    )
                    && !builder
                        .source
                        .product
                        .initial
                        .iter()
                        .any(|(_, _, root)| *root == edge.to))
                .then_some(edge.to)
            })
            .expect("a native actual post remains Waiting before later activation");
        assert!(builder
            .source
            .waiting_end_position(observed, &mut builder.admission)
            .unwrap());
        let virtual_state = builder
            .source
            .positions
            .iter()
            .position(|position| {
                position.phase == Some(ActivationPhase::Waiting)
                    && matches!(position.control, GeneralLongRunControl::Given { .. })
            })
            .expect("the native waiting source has unobserved Given bookkeeping");
        assert!(!builder
            .source
            .waiting_end_position(ProbStateId(virtual_state), &mut builder.admission)
            .unwrap());
        let limited = fixture::item_with(Cancel::new(), 0);
        assert!(matches!(
            builder.source.accepting_components(&limited),
            Err(crate::exact_probabilistic::FairProductError::Product(_))
        ));
        item.cancel().cancel(CancelCause::Deadline);
        item.cancel().cancel(CancelCause::Requested);
        assert!(matches!(
            builder.source.accepting_components(item),
            Err(crate::exact_probabilistic::FairProductError::Product(_))
        ));
        assert!(matches!(
            builder
                .source
                .waiting_end_position(observed, &mut builder.admission),
            Err(Error::Document(ref error)) if stop_cause(error) == Some(StopCause::Deadline)
        ));
        return;
    }

    let original_model = system
        .state_key(
            &builder.source.positions[root].model,
            IdentityLimits::default(),
            &item.ctx(),
        )
        .unwrap()
        .0;
    let removed: Vec<_> = builder
        .source
        .positions
        .iter()
        .map(|position| {
            let beyond = match position.geometry.region.places()[0] {
                ClockPlace::Integer(value) => value > 1,
                ClockPlace::Open { integer, .. } => integer >= 1,
                ClockPlace::Saturated => true,
            };
            system
                .state_key(&position.model, IdentityLimits::default(), &item.ctx())
                .unwrap()
                .0
                == original_model
                && position.tail == DigitalTail::Running
                && matches!(position.control, GeneralLongRunControl::Free { .. })
                && beyond
        })
        .collect();
    assert!(
        removed.iter().any(|removed| *removed),
        "the native graph expanded accounting past A's sole legal instant1"
    );
    assert!(
        !builder.source.product.decided.is_empty(),
        "the native post at phase1/x1 is a real clock lock"
    );
    assert!(
        !builder.source.dead.is_empty(),
        "expired native virtual prefixes have no completed race"
    );
    let old_keys = builder
        .source
        .product
        .states
        .iter()
        .map(|state| state.model.clone())
        .collect::<Vec<_>>();
    let payloads = builder
        .source
        .positions
        .iter()
        .enumerate()
        .filter(|(index, _)| !removed[*index])
        .map(|(index, position)| {
            (
                index,
                Rc::clone(&position.model),
                position.geometry.live.as_ptr(),
                position.geometry.corner.as_ptr(),
                builder.source.product.states[index].model.as_ptr(),
                builder.source.product.labels[index].as_ptr(),
                builder.source.enabled[index].as_ptr(),
            )
        })
        .collect::<Vec<_>>();
    assert!(builder
        .source
        .enabled
        .iter()
        .any(|enabled| !enabled.is_empty()));
    let edges = builder
        .source
        .product
        .edges
        .iter()
        .enumerate()
        .filter(|(_, edge)| !removed[edge.from.index()] && !removed[edge.to.index()])
        .map(|(index, edge)| (index, edge.clone()))
        .collect::<Vec<_>>();
    let initial = builder.source.product.initial.clone();
    let decided = builder.source.product.decided.clone();
    let observed = builder
        .source
        .observations
        .keys()
        .copied()
        .collect::<Vec<_>>();
    builder.qualify_free_prefixes().unwrap();
    let kept = old_keys
        .iter()
        .enumerate()
        .filter(|(index, _)| !removed[*index])
        .map(|(_, key)| key.clone())
        .collect::<Vec<_>>();
    assert_eq!(
        builder
            .source
            .product
            .states
            .iter()
            .map(|state| state.model.clone())
            .collect::<Vec<_>>(),
        kept
    );
    assert!(
        payloads
            .iter()
            .enumerate()
            .any(|(mapped, (old, ..))| mapped != *old),
        "fixture exercises nontrivial index mapping"
    );
    for (mapped, (_, model, live, corner, key, label, enabled)) in payloads.iter().enumerate() {
        let position = &builder.source.positions[mapped];
        assert!(Rc::ptr_eq(&position.model, model));
        assert_eq!(position.geometry.live.as_ptr(), *live);
        assert_eq!(position.geometry.corner.as_ptr(), *corner);
        assert_eq!(builder.source.product.states[mapped].model.as_ptr(), *key);
        assert_eq!(builder.source.product.labels[mapped].as_ptr(), *label);
        assert_eq!(builder.source.enabled[mapped].as_ptr(), *enabled);
    }
    let map = |old: ProbStateId| {
        ProbStateId(
            kept.iter()
                .position(|key| key == &old_keys[old.index()])
                .unwrap(),
        )
    };
    for ((_, _, actual), (_, _, old)) in builder.source.product.initial.iter().zip(&initial) {
        assert_eq!(*actual, map(*old));
    }
    assert_eq!(
        builder.source.product.decided,
        decided
            .iter()
            .filter(|(state, _)| !removed[state.index()])
            .map(|(state, verdict)| (map(*state), *verdict))
            .collect::<Vec<_>>()
    );
    assert!(
        builder.source.dead.is_empty(),
        "expired virtual dead ends do not become physical dead rows"
    );
    assert_eq!(builder.source.product.edges.len(), edges.len());
    for (actual, (_, old)) in builder.source.product.edges.iter().zip(&edges) {
        assert_eq!((actual.from, actual.to), (map(old.from), map(old.to)));
        assert!(crate::exact_probabilistic::unbounded::same_action(
            &actual.choice,
            &old.choice
        ));
        assert_eq!(actual.action, old.action);
        match (&actual.draw, &old.draw) {
            (Some(actual), Some(old)) => {
                assert!(fsl_eval::simulation::model::same_values(actual, old))
            }
            (None, None) => {}
            _ => panic!("draw metadata was changed during a MOVE"),
        }
        assert_eq!(actual.probability, old.probability);
        assert_eq!(actual.elapsed, old.elapsed);
        assert!(fsl_eval::simulation::model::same_rewards(
            &actual.rewards,
            &old.rewards
        ));
    }
    let expected = edges
        .iter()
        .enumerate()
        .filter(|(_, (old, _))| observed.contains(old))
        .map(|(index, _)| index)
        .collect::<Vec<_>>();
    assert_eq!(
        builder
            .source
            .observations
            .keys()
            .copied()
            .collect::<Vec<_>>(),
        expected
    );
    assert!(edges.iter().enumerate().any(|(new, (old, _))| new != *old));
}

#[trace(
    "FR-196-AC-28",
    "FR-196-AC-29",
    "FR-196-AC-30",
    "FR-204-AC-45",
    "FSpec-FR-725-AC-16"
)]
fn free_retention_maps_real_expired_prefixes_and_moves_native_payloads<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    exercise(0, scenario);
}

#[trace("FR-204-AC-45")]
fn free_retention_concrete_buffers_preserve_original_first_work_storage_and_deadline<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    for case in 1..=3 {
        exercise(case, scenario);
    }
}

#[trace(
    "FR-196-AC-15",
    "FR-196-AC-16",
    "FR-924-AC-10",
    "FR-204-AC-45",
    "FSpec-FR-725-AC-16"
)]
fn edge_index_waiting_and_numeric_queries_use_their_original_callers<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    exercise(4, scenario);
}
