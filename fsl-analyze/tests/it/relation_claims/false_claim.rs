// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051-AC-16, route R-56 (model relation): a step tuple forged for a
//! true relation is not reproduced by replay.

use filament_exact::Cancel;
use filament_semantic_value::catalog::Category;
use fsl_analyze::model_check::{
    check_model_relation, ModelRelationCheckRequest, ModelRelationOutcome,
};
use fsl_replay::{
    replay_model_relation_tuple, DisagreementCause, ModelCheckLimits, ModelTraceObservation,
    ModelTraceValue, ReplayResultVerdict,
};
use ix_trace_rs::trace;

use crate::route::TestRoot;

use super::{initial_world, package_and_relation, replay_request, subjects, DETERMINISTIC};
use crate::hyper_world::Vault;

/// R-56: the Vault's `step` sets `l = i or l = 1 - i`; the native relation `Det`
/// (the body `true`) holds over every pair of its transitions.
///
/// Hand derivation: `Det` (two steps from one state with one transition agree
/// on their post-state) is false on this vault, since `step` with `i = 0`
/// leaves `l = 0` or `l = 1`; EN-1 returns the two such transitions as a
/// step tuple. That tuple is the honest refutation of `Det`. Offered as the
/// refutation of the same-named native `Det`, replay re-executes both traces,
/// recomputes the native body over the two transitions, which is `true`,
/// and does not reproduce a violation: the settlement is `Inconclusive` with
/// the disagreement `Verdicts`, the proved verdict a violation and the
/// replayed verdict a success (not the no-value disagreement), never
/// `Reproduced`. Analysis of the native `Det` holds.
#[trace("FR-1051-AC-16")]
#[test]
fn r56_a_step_tuple_forged_for_a_true_relation_is_not_reproduced() {
    let cancel = Cancel::new();
    let root = TestRoot::with_cancel(&cancel);
    let mut exec = root.exec();
    let nondeterministic = "post Step using v on V::Vault::step { self.l = i or self.l = 1 - i }\n";
    let (false_package, false_relation, false_document) =
        package_and_relation(Vault::Custom(nondeterministic), DETERMINISTIC);
    let (packages, snapshots, initial) = initial_world(&false_document);
    let ModelRelationOutcome::Refuted { counterexample, .. } = check_model_relation(
        ModelRelationCheckRequest {
            relation: &false_relation.0,
            package: &false_package,
            subjects: subjects(&false_package, &packages, &snapshots, &initial),
            limits: ModelCheckLimits::default(),
            max_depth: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
        },
        &mut exec,
    )
    .expect("the relation check is admitted") else {
        panic!("the false relation is refuted");
    };

    let foreign_subjects = subjects(&false_package, &packages, &snapshots, &initial);
    assert!(matches!(
        replay_model_relation_tuple(
            &replay_request(&false_package, foreign_subjects, root.bounds().cancel()),
            &counterexample,
            &mut exec,
        )
        .expect("the honest foreign refutation replays")
        .into_observation(),
        ModelTraceObservation::Reproduced {
            value: ModelTraceValue::Truth(false),
            ..
        }
    ));

    let true_text = "relation Det using v over (x: V::Vault::step, y: V::Vault::step) { true }";
    let (package, relation, document) =
        package_and_relation(Vault::Custom(nondeterministic), true_text);
    let (packages, snapshots, initial) = initial_world(&document);
    assert!(
        matches!(
            check_model_relation(
                ModelRelationCheckRequest {
                    relation: &relation.0,
                    package: &package,
                    subjects: subjects(&package, &packages, &snapshots, &initial),
                    limits: ModelCheckLimits::default(),
                    max_depth: None,
                    fingerprint: None,
                    spill_memory_ceiling_bytes: None,
                },
                &mut exec,
            )
            .expect("the relation check is admitted"),
            ModelRelationOutcome::Holds { .. }
        ),
        "the relation holds"
    );
    let subject_values = subjects(&package, &packages, &snapshots, &initial);
    let settlement = replay_model_relation_tuple(
        &replay_request(&package, subject_values, root.bounds().cancel()),
        &counterexample,
        &mut exec,
    )
    .expect("the step tuple replays")
    .into_observation();
    let ModelTraceObservation::Inconclusive(DisagreementCause::Verdicts { proved, replayed }) =
        settlement
    else {
        panic!("the forged tuple disagrees by verdicts: {settlement:?}");
    };
    assert_eq!(
        proved,
        ReplayResultVerdict::from_category(Category::Violation)
    );
    assert_eq!(
        replayed,
        ReplayResultVerdict::from_category(Category::Success)
    );
}
