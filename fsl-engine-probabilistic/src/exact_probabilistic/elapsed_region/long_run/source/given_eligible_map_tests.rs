// SPDX-License-Identifier: AGPL-3.0-or-later
use super::super::{key, Source};
use super::*;
use crate::exact_probabilistic::private_scenarios::Scenario;
use crate::exact_probabilistic::route::ProbabilityOperations;
use filament_checked::model::probabilistic::ProbForm;
use filament_exact::{Cancel, WorkScope};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{ModelSystem, TimedSystem};
use fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentLimits;
use ix_trace_rs::{implements, trace};

type Admission<'a, O> = <O as ProbabilityOperations>::Admission<'a>;

pub(super) fn run_scenario<'model, S: Scenario<'model>>(name: &str, scenario: &mut S) -> bool {
    match name {
        "native_given_scalar_map_orders_unsorted_support_and_conditions_original_mass" => {
            native_given_scalar_map_orders_unsorted_support_and_conditions_original_mass(scenario)
        }
        "all_ineligible_native_given_support_leaves_no_public_given_row" => {
            all_ineligible_native_given_support_leaves_no_public_given_row(scenario)
        }
        _ => return false,
    }
    true
}

#[implements("FR-196-AC-31", "FR-204-AC-45")]
fn exercise<'model, S: Scenario<'model>>(
    maximum: u64,
    all_ineligible: bool,
    index: usize,
    scenario: &mut S,
) {
    let (request, claim, reference) = scenario.fixture(index);
    let reference = reference.expect("the original native fixture reference");
    let cancel = Cancel::new();
    let work = WorkScope::new(scenario.scalar_limits());
    let system = ModelSystem::new_probability_worker(request, work.clone(), &cancel).unwrap();
    let timed = TimedSystem::new(&system, "M").unwrap();
    let ProbForm::LongRunFraction { predicate, .. } = &claim.form() else {
        panic!("native delay fraction")
    };
    let DelayDistribution::Discrete(rows) = system.input().probabilistic.delays()[0].distribution()
    else {
        panic!("native discrete support")
    };
    let order = rows
        .iter()
        .map(|(duration, _)| duration.clone())
        .collect::<Vec<_>>();
    let integer = |value| Rational::from_integer(Integer::from(value));
    assert_eq!(
        order,
        if all_ineligible {
            vec![integer(3_u64)]
        } else {
            vec![integer(3), integer(1), integer(2)]
        },
        "native admission retains written support order"
    );
    let instance = system
        .claim_bindings(&claim.over().unwrap().1)
        .unwrap()
        .into_instances()
        .pop()
        .unwrap();
    let limits = ProbabilityDocumentLimits::for_exact(
        &crate::exact_probabilistic::ExactProbLimits::default(),
        system.meter_limits(),
    );
    let mut meter = work.meter();
    let mut storage = 23;
    let mut admission =
        scenario
            .operations()
            .admission(&mut meter, &mut storage, limits.storage_bytes, &cancel);
    let grid = super::super::super::grid::derive(
        &timed,
        claim,
        &crate::exact_probabilistic::ExactProbLimits::default(),
        &cancel,
        &mut admission,
    )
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
    let source = Source {
        product: super::super::ProbProduct {
            states: Vec::new(),
            kind: super::super::ProductKind::Mdp,
            edges: Vec::new(),
            initial: Vec::new(),
            decided: Vec::new(),
            labels: Vec::new(),
            fairness_operations: Vec::new(),
            fairness: Vec::new(),
        },
        positions: Vec::new(),
        enabled: Vec::new(),
        observations: super::super::SourceSet::new(true),
        dead: Vec::new(),
        residual_choice: true,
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
        key: |position: &Position, admission: &mut Admission<'_, S::Operations>| {
            keys.key(&timed, position, admission, &cancel)
        },
        source,
        known: SourceMap::new(true),
        pending: std::collections::VecDeque::new(),
        windows: Vec::new(),
    };
    let mut initials = timed
        .initial_with_budget(IdentityLimits::default(), &mut builder.admission, &cancel)
        .unwrap();
    assert_eq!(initials.len(), 1);
    let initial = initials.remove(0);
    assert!(initial.clocks().values().iter().all(Rational::is_zero));
    let (phase, held) = builder.observe(&initial, None).unwrap();
    let geometry = Geometry {
        live: (0..timed.places().len()).collect(),
        region: Region::of(&grid.caps, &vec![ClockPlace::Integer(0); grid.caps.len()]).unwrap(),
        corner: vec![0; grid.caps.len()],
    };
    let (model, _) = initial.into_parts();
    let root = builder
        .intern(Position {
            model: std::rc::Rc::new(model),
            geometry,
            phase,
            control: GeneralLongRunControl::Ready { held },
            tail: DigitalTail::Running,
            selected: None,
            pending: None,
        })
        .unwrap();
    assert!(builder.source.product.edges.is_empty());
    assert_eq!(builder.source.positions.len(), 1);
    let windows = builder.current_windows(root).unwrap();
    assert_eq!(
        windows.len(),
        1,
        "the native operation has an original legal window"
    );
    assert!(!windows[0].regions.is_empty());
    let has_given = builder.draw_given(root).unwrap();
    assert_eq!(has_given, !all_ineligible);
    let outcomes = builder
        .source
        .product
        .edges
        .iter()
        .filter(|edge| edge.from.index() == root)
        .map(|edge| {
            let GeneralLongRunControl::Given { given, .. } =
                &builder.source.positions[edge.to.index()].control
            else {
                panic!("draw_given must retain its native public Given row")
            };
            assert_eq!(given.len(), 1);
            (given[0].1, edge.probability.clone())
        })
        .collect::<Vec<_>>();
    if all_ineligible {
        assert!(outcomes.is_empty());
        assert_eq!(
            builder.source.positions.len(),
            1,
            "no public Given target was fabricated"
        );
    } else if maximum == 2 {
        assert_eq!(
            outcomes,
            vec![
                (1, Rational::new(1_u64.into(), 3_u64.into()).unwrap()),
                (2, Rational::new(2_u64.into(), 3_u64.into()).unwrap()),
            ],
            "the excluded 3-ms weight is absent from the actual conditioned normalization"
        );
    } else {
        assert_eq!(
            outcomes,
            vec![
                (1, Rational::new(1_u64.into(), 6_u64.into()).unwrap()),
                (2, Rational::new(1_u64.into(), 3_u64.into()).unwrap()),
                (3, Rational::new(1_u64.into(), 2_u64.into()).unwrap()),
            ],
            "native owned consumption produces ascending ticks despite written 3,1,2 insertion"
        );
    }
}

#[trace("FR-196-AC-31", "FR-204-AC-45")]
fn native_given_scalar_map_orders_unsorted_support_and_conditions_original_mass<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    exercise(3, false, 0, scenario);
    exercise(2, false, 1, scenario);
}

#[trace("FR-196-AC-31", "FR-204-AC-45")]
fn all_ineligible_native_given_support_leaves_no_public_given_row<'model, S: Scenario<'model>>(
    scenario: &mut S,
) {
    exercise(2, true, 0, scenario);
}
