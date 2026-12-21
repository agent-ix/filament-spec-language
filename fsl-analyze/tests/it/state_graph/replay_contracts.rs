// SPDX-License-Identifier: AGPL-3.0-or-later
//! Returned state-graph evidence admitted and replayed through the public facade.

use super::*;
use crate::model_settle_support::handoff_package;
use crate::state_graph_settle::{transact, OwnedInstance};
use filament_semantic_value::checking::CheckingLimits;
use fsl_eval::simulation::model::{PackageModelInput, TerminalClass};
use fsl_replay::{GraphReplaySettlement, ModelTraceRefusal, ReplayRefusal, WitnessPath};
use fsl_replay_base::test_support::prelude::FixtureCheckedCopy;
use fsl_semantics::model::accounting::ModelNormalizationLimits;

pub(super) fn returned(
    starts: &[Vec<i64>],
    sampled: bool,
) -> (World, ModelInstance, Vec<GraphWitness>) {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world_over("", REACHES_TWO, &["a"], starts);
    let binding = ModelInstance {
        population: world.subject(&["a"]).simulation.universes[0]
            .population
            .clone(),
        key: "a".to_owned(),
    };
    let limits = if sampled {
        ModelCheckLimits::default()
    } else {
        no_samples()
    };
    let mut result = run(
        world.request(
            &["a"],
            vec![StateGraphItem::for_binding(
                world.claim("ReachesTwo"),
                binding.clone(),
            )],
            limits,
        ),
        &mut graph_output_owner,
    );
    let [instance] = result.items[0].as_slice() else {
        panic!("one bound item")
    };
    assert_eq!(instance.over.as_ref(), Some(&world.reference("a")));
    let paths = copy_witnesses(witnesses(&instance.outcome));
    (world, binding, paths)
}

fn copy_witnesses(paths: &[GraphWitness]) -> Vec<GraphWitness> {
    paths
        .iter()
        .map(|witness| GraphWitness {
            path: copy_path(&witness.path),
            source: witness.source.clone(),
        })
        .collect()
}

pub(super) fn evidence(paths: &[GraphWitness], over: &ModelInstance) -> GraphEvidence {
    GraphEvidence::Witness {
        paths: paths
            .iter()
            .map(|witness| {
                (
                    WitnessPath::Path(copy_path(&witness.path)),
                    witness.source.clone(),
                )
            })
            .collect(),
        over: vec![over.clone()],
    }
}

#[trace("FR-170-AC-1", "FR-170-AC-4")]
#[test]
fn sampled_and_explored_returned_paths_replay_their_evaluated_targets() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    for sampled in [false, true] {
        let (world, over, paths) = returned(&[vec![0], vec![1]], sampled);
        assert_eq!(paths.len(), 2);
        for (index, witness) in paths.iter().enumerate() {
            assert_eq!(
                usize::try_from(witness.path.initial).expect("a small index"),
                index
            );
            assert_eq!(
                positions(&world, &["a"], &witness.path)
                    .last()
                    .map(|state| world.value(state, "a", "versionNumber")),
                Some(2)
            );
            match (&witness.source, sampled) {
                (WitnessSource::Sampled(_), true) | (WitnessSource::Explored, false) => {}
                other => {
                    panic!("the selected discovery method must return its own source: {other:?}")
                }
            }
        }
        let first = world
            .replay_evidence(
                world.claim("ReachesTwo"),
                evidence(&paths, &over),
                &["a"],
                ReplayLimits::default(),
                &mut graph_output_owner,
            )
            .expect("returned evidence admits");
        assert!(matches!(
            &(first.settlement),
            GraphReplaySettlement::Reproduced
        ));
        assert_eq!(
            first.evaluated_predicates,
            [(
                filament_checked::model::state_graph::PredicateRole::Target,
                true
            ); 2]
        );
        let second = world
            .replay_evidence(
                world.claim("ReachesTwo"),
                evidence(&paths, &over),
                &["a"],
                ReplayLimits::default(),
                &mut graph_output_owner,
            )
            .expect("the same evidence admits");
        assert!(matches!(
            (&second.settlement, &first.settlement),
            (
                GraphReplaySettlement::Reproduced,
                GraphReplaySettlement::Reproduced
            )
        ));
        assert_eq!(second.evaluated_predicates, first.evaluated_predicates);
        assert_eq!(second.closure_nodes, first.closure_nodes);
        assert_eq!(second.first_target, first.first_target);
        assert_eq!(second.unique_path, first.unique_path);
    }
}

#[trace("FR-170-AC-3")]
#[test]
fn truncating_a_returned_path_preserves_admission_but_disagrees_on_its_target() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let (world, over, mut paths) = returned(&[vec![0]], false);
    assert_eq!(paths[0].path.steps.len(), 2);
    paths[0].path.steps.pop();
    let replay = world
        .replay_evidence(
            world.claim("ReachesTwo"),
            evidence(&paths, &over),
            &["a"],
            ReplayLimits::default(),
            &mut graph_output_owner,
        )
        .expect("the truncated path is still a real path");
    assert!(matches!(
        replay.settlement,
        GraphReplaySettlement::Inconclusive(fsl_replay::DisagreementCause::Verdicts { .. })
    ));
    assert_eq!(
        replay.evaluated_predicates,
        [(
            filament_checked::model::state_graph::PredicateRole::Target,
            false
        )]
    );
}

/// The reader refuses a witness list that is not one path per initial state
/// and a path from no initial state, naming the member, before any replay.
#[trace("FR-170-AC-4", "FSpec-FR-393-AC-3")]
#[test]
fn missing_initial_paths_and_out_of_range_initials_are_typed_refusals() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let (world, over, paths) = returned(&[vec![0], vec![1]], false);
    let mut refused = |paths: &[GraphWitness]| {
        let error = world
            .replay_evidence(
                world.claim("ReachesTwo"),
                evidence(paths, &over),
                &["a"],
                ReplayLimits::default(),
                &mut graph_output_owner,
            )
            .expect_err("malformed evidence must not settle");
        assert_eq!(error.code().as_str(), "invalid_runtime_input");
        assert_eq!(error.cause(), Some("invalid-value"));
        let ReplayRefusal::ModelGraphEvidence { pointer } = error else {
            panic!("expected a graph-evidence reader refusal")
        };
        pointer
    };
    assert_eq!(refused(&paths[..1]), "/paths");
    let mut bad = copy_witnesses(&paths);
    bad[0].path.initial = 2;
    assert_eq!(refused(&bad), "/paths/0/path/initial");
}

#[trace("FR-170-AC-4")]
#[test]
fn replacing_a_recorded_edge_target_by_a_different_real_state_is_refused() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let (world, over, mut paths) = returned(&[vec![0]], false);
    let second = paths[0].path.steps[1].post_state.clone();
    paths[0].path.steps[0].post_state = second.clone();
    let error = world
        .replay_evidence(
            world.claim("ReachesTwo"),
            evidence(&paths, &over),
            &["a"],
            ReplayLimits::default(),
            &mut graph_output_owner,
        )
        .expect_err("an enabled edge cannot reach its second successor in one step");
    assert_eq!(error.code().as_str(), "stale_dependency");
    assert_eq!(error.cause(), Some("content-mismatch"));
    let ReplayRefusal::ModelTrace(reason) = error else {
        panic!("expected typed trace refusal")
    };
    assert!(
        matches!(*reason, ModelTraceRefusal::PostState { step: 0, recorded, .. } if recorded == second)
    );
}

#[trace("FR-170-AC-3", "FR-170-AC-8")]
#[test]
fn a_returned_trap_settles_from_its_real_closure_and_a_shortened_stem_names_the_target() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = game_world(false, false, CAN_STILL_WIN);
    let mut result = run(
        world.request(&["g"], vec![world.item("CanStillWin")], no_samples()),
        &mut graph_output_owner,
    );
    assert_eq!(result.items[0].len(), 1, "one game instance");
    let mut instance = OwnedInstance::in_slot(&mut result.items[0], 0);
    let StateGraphOutcome::Trapped { stem } = &instance.outcome else {
        panic!("the lost branch traps")
    };
    assert_eq!(instance.over.as_ref(), Some(&world.reference("g")));
    let over = ModelInstance {
        population: world.subject(&["g"]).simulation.universes[0]
            .population
            .clone(),
        key: "g".to_owned(),
    };
    assert_eq!(names(&stem.steps), ["play", "lose"]);
    let evidence = GraphEvidence::Trap {
        stem: copy_path(stem),
        closure: fsl_replay::TrapClosure::StateGraph,
        over: vec![over.clone()],
    };
    let replay_data = world.replay_data(
        world.claim("CanStillWin"),
        &evidence,
        &["g"],
        ReplayLimits::default(),
        &mut graph_output_owner,
    );
    let replay = world
        .replay_evidence(
            world.claim("CanStillWin"),
            evidence,
            &["g"],
            ReplayLimits::default(),
            &mut graph_output_owner,
        )
        .expect("the genuine trap replays");
    let subject = world.subject(&["g"]);
    let checked = fsl_replay::checked_subject(
        &subject.simulation,
        subject
            .proof_bounds
            .iter()
            .map(FixtureCheckedCopy::fixture_copy)
            .collect(),
    )
    .expect("the original checked owner");
    let record = transact(&mut instance, |native| {
        fsl_replay::settle_state_graph(
            native,
            fsl_replay::GraphSettlementRequest {
                context: fsl_replay::StateGraphSettlementContext::new(
                    &fsl_replay::StateGraphMethod {
                        limits: no_samples(),
                        max_depth: None,
                        seed: DEFAULT_WITNESS_SEED,
                        state_constraint: false,
                    },
                    &checked,
                    world.claim("CanStillWin"),
                    &crate::fill::tcb_01_event_position_selection(&world.package),
                ),
                replay: replay_data,
            },
            &mut graph_output_owner,
            &mut crate::route::TestRoot::new().exec(),
        )
    })
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        replay.settlement,
        GraphReplaySettlement::Reproduced
    ));
    assert_eq!(replay.closure_nodes, Some(1));
    assert!(replay.first_target.is_none());
    assert!(matches!(
        record.value().native_value(),
        fsl_replay::TerminalValue::Refuted
    ));
    assert_eq!(record.basis(), fsl_replay::SettlementBasis::ClosedScope);

    let StateGraphOutcome::Trapped { stem } = &instance.outcome else {
        panic!("the original trap is restored after settlement")
    };
    let mut shortened = copy_path(stem);
    shortened.steps.pop();
    let replay = world
        .replay_evidence(
            world.claim("CanStillWin"),
            GraphEvidence::Trap {
                stem: shortened,
                closure: fsl_replay::TrapClosure::StateGraph,
                over: vec![over],
            },
            &["g"],
            ReplayLimits::default(),
            &mut graph_output_owner,
        )
        .expect("the shorter stem is a real path to Mid");
    assert!(matches!(
        replay.settlement,
        GraphReplaySettlement::Inconclusive(fsl_replay::DisagreementCause::Verdicts { .. })
    ));
    assert_eq!(replay.closure_nodes, Some(3));
    assert_eq!(
        replay.first_target,
        Some(state_key_where(&world, &["g"], |state| world
            .value(state, "g", "phase")
            == 3))
    );
}

const HALF: &str = "constraint Half using v on Config::ConfigVersion at current { \
     quotient(2 - self.versionNumber) >= 1 }\n";
const UNDEFINED_GUARD: &str = "pre Guard using v on Config::ConfigVersion::attemptUpdate { \
     quotient(2 - self.versionNumber) >= 1 }\n";
/// `Stop` leaves `versionNumber = 2` with no enabled transition, where the
/// terminal predicate divides by zero.
const UNDEFINED_TERMINAL: &str =
    "pre Stop using v on Config::ConfigVersion::attemptUpdate { self.versionNumber < 2 }\n\
     terminal Done using v on Config when { quotient(2 - self.versionNumber) >= 0 };\n";

/// An undefined guard, `terminal when` predicate and state constraint each
/// refute through a replay that reads the expression from the evidence's
/// locus; evidence naming another transition, stem or cause disagrees.
#[trace("TC-612", "FR-170-AC-7")]
#[test]
fn undefined_subject_evidence_replays_from_its_expression_locus() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    for (extra, keys, constraint) in [
        (HALF, &["a"][..], Some("Half")),
        (UNDEFINED_GUARD, AB, None),
        (UNDEFINED_TERMINAL, &["a"][..], None),
    ] {
        let world =
            config_replayable_kernel_world(extra, REACHES_TWO, keys, &[vec![0; keys.len()]]);
        let claim = world.claim("ReachesTwo");
        let over = ModelInstance {
            population: world.subject(keys).simulation.universes[0]
                .population
                .clone(),
            key: "a".to_owned(),
        };
        let replay =
            |stem: &ModelPath,
             undefined: &fsl_replay::GraphUndefined,
             output_owner: &mut fsl_foundation::budget::OutputAdmission| {
                world.replay_evidence(
                    claim,
                    GraphEvidence::Undefined {
                        stem: copy_path(stem),
                        undefined: undefined.clone(),
                        over: vec![over.clone()],
                    },
                    keys,
                    ReplayLimits::default(),
                    output_owner,
                )
            };
        let mut request = world.request(
            keys,
            vec![StateGraphItem::for_binding(claim, over.clone())],
            no_samples(),
        );
        request.reductions.constraint = constraint.map(str::to_owned);
        let settled = world
            .settle_requested_graph(request, &mut graph_output_owner, &Cancel::new())
            .expect("the subject is checked");
        let StateGraphOutcome::Undefined { stem, undefined } = &settled.run.items[0][0].outcome
        else {
            panic!("the native undefined evaluation is retained");
        };
        assert_eq!(stem.steps.len(), 2, "{extra}");
        assert_eq!(undefined.predicate, None);
        assert_eq!(undefined.transition.is_some(), extra == UNDEFINED_GUARD);
        let record = &settled.records[0][0];
        assert!(matches!(
            record.value().native_value(),
            fsl_replay::TerminalValue::Refuted
        ));
        assert_eq!(
            record.basis(),
            fsl_replay::SettlementBasis::DecisiveCounterexample
        );
        assert_eq!(record.undefined(), Some(undefined));

        let mut disagrees = |stem: &ModelPath, undefined: &fsl_replay::GraphUndefined| {
            let replayed =
                replay(stem, undefined, &mut graph_output_owner).expect("the evidence is admitted");
            assert!(
                matches!(
                    replayed.settlement,
                    GraphReplaySettlement::Inconclusive(
                        fsl_replay::DisagreementCause::Verdicts { .. }
                    )
                ),
                "{extra}: {:?}",
                replayed.settlement
            );
        };
        let mut shortened = copy_path(stem);
        shortened.steps.pop();
        disagrees(&shortened, &undefined);
        let mut other_cause = undefined.clone();
        other_cause.cause =
            fsl_eval::temporal::UndefinedCause::Kernel(filament_exact::Undefined::NoneValue);
        disagrees(&stem, &other_cause);
        if let Some(guarded) = &undefined.transition {
            let system = system(&world, keys);
            let other = system
                .successors(
                    &system
                        .try_initial(&mut crate::route::TestRoot::new().exec())
                        .expect("the fixture native initial domain constructs")[0],
                    &mut crate::route::TestRoot::new().exec(),
                )
                .expect("expands")
                .successors
                .into_iter()
                .map(|(transition, _)| transition)
                .find(|transition| transition != guarded)
                .expect("the other object's update");
            let mut renamed = undefined.clone();
            renamed.transition = Some(other);
            disagrees(&stem, &renamed);
        }
    }
}

/// Over a checked package read from its handoff bytes, an undefined guard,
/// `terminal when` predicate and state constraint are each reported at the
/// locus the package holds for that expression.
#[trace("TC-612", "FR-170-AC-7")]
#[test]
fn a_package_subject_reports_each_undefined_expression_at_its_locus() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let mut loci = Vec::new();
    for (extra, keys, constraint) in [
        (HALF, &["a"][..], Some("Half")),
        (UNDEFINED_GUARD, AB, None),
        (UNDEFINED_TERMINAL, &["a"][..], None),
    ] {
        let world =
            config_replayable_kernel_world(extra, REACHES_TWO, keys, &[vec![0; keys.len()]]);
        let handoff = handoff_package(&world.package, world.packages());
        let bare = handoff.bare();
        let mut budget = fsl_package::V2ReadLimits::fixture().native_join_budget();
        let input = PackageModelInput::of(
            &bare,
            world.packages(),
            ModelNormalizationLimits::default(),
            &mut budget,
        )
        .expect("the package route reads the unit");
        let occurrence = world
            .claim("ReachesTwo")
            .occurrence()
            .expect("a checked claim has an occurrence");
        let claim = input
            .state_graph_claim(
                occurrence,
                CheckingLimits::default().nodes(),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("the package rebuilds the claim");
        let subject = || {
            let mut subject = world.subject(keys);
            subject.simulation.input = input.input();
            subject
        };
        let mut request = world.request(keys, Vec::new(), no_samples());
        request.subject = subject();
        request.temporal_clock_selections = Vec::new();
        request.items = vec![StateGraphItem::for_binding(
            &claim,
            bound_to(&world, keys, "a"),
        )];
        request.reductions.constraint = constraint.map(str::to_owned);
        let mut result = run(request, &mut graph_output_owner);
        let StateGraphOutcome::Undefined { stem, undefined } = &result.items[0][0].outcome else {
            panic!("undefined: {:?}", result.items[0][0].outcome);
        };
        assert_eq!(stem.steps.len(), 2, "{extra}");
        let system = ModelSystem::new(
            subject().simulation,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the package admits");
        let expected = if let Some(name) = constraint {
            system.state_clause_locus(name)
        } else if extra == UNDEFINED_GUARD {
            system.state_clause_locus("Guard")
        } else {
            let dead_end = system
                .successors(
                    &system
                        .try_initial(&mut crate::route::TestRoot::new().exec())
                        .expect("the fixture native initial domain constructs")[0],
                    &mut crate::route::TestRoot::new().exec(),
                )
                .and_then(|first| {
                    system.successors(
                        &first.successors[0].1,
                        &mut crate::route::TestRoot::new().exec(),
                    )
                })
                .expect("expands")
                .successors
                .remove(0)
                .1;
            let TerminalClass::Undefined { model, .. } = system
                .terminal_class(&dead_end, false, &mut crate::route::TestRoot::new().exec())
                .expect("reads")
            else {
                panic!("`Done` is undefined there");
            };
            system.terminal_locus(&model)
        };
        assert!(expected.is_some(), "{extra}");
        assert_eq!(undefined.locus, expected, "{extra}");
        loci.push(expected);
    }
    assert!(loci[0] != loci[1] && loci[1] != loci[2] && loci[0] != loci[2]);
}

/// An undefined evaluation whose expression the evaluator did not locate
/// writes the claim as its `where.locus`; the reader reads that as no
/// location and does not refuse it.
#[trace("TC-612", "FR-170-AC-7", "FSpec-FR-393-AC-1")]
#[test]
fn an_undefined_evaluation_with_no_located_expression_is_read() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let claims = "possible Divides using v over (c: Config::ConfigVersion) \
         { quotient(2 - c.versionNumber) >= 1 }\n";
    let keys = &["a"][..];
    let world = config_replayable_kernel_world("", claims, keys, &[vec![0]]);
    let claim = world.claim("Divides");
    let over = ModelInstance {
        population: world.subject(keys).simulation.universes[0]
            .population
            .clone(),
        key: "a".to_owned(),
    };
    let request = world.request(
        keys,
        vec![StateGraphItem::for_binding(claim, over.clone())],
        no_samples(),
    );
    let settled = world
        .settle_requested_graph(request, &mut graph_output_owner, &Cancel::new())
        .expect("the subject is checked");
    let StateGraphOutcome::Undefined { stem, undefined } = &settled.run.items[0][0].outcome else {
        panic!("the native undefined evaluation is retained");
    };
    let mut undefined = undefined.clone();
    assert!(undefined.predicate.is_some());
    assert!(
        undefined.locus.is_some(),
        "the evaluator located the expression"
    );
    // The writer names the claim where no expression is located, and the
    // reader reads that as no location.
    undefined.locus = None;
    let replayed = world
        .replay_evidence(
            claim,
            GraphEvidence::Undefined {
                stem: copy_path(stem),
                undefined,
                over: vec![over],
            },
            keys,
            ReplayLimits::default(),
            &mut graph_output_owner,
        )
        .expect("a document with no located expression is read");
    assert!(matches!(
        replayed.settlement,
        GraphReplaySettlement::Reproduced | GraphReplaySettlement::Inconclusive(_)
    ));
}
