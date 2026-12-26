// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051-AC-16, route R-62 (operation-contract counterexample): a
//! counterexample forged for a true contract claim is not reproduced.

use fsl_analyze::contract_check::ContractTarget;
use fsl_engine_kernel::contract_selection::select_contract;
use fsl_eval::simulation::model::ModelSystem;
use fsl_replay::contract_check::replay_contract_counterexample;
use fsl_replay_base::test_support::prelude::FixtureContext;
use ix_trace_rs::trace;

use super::{clause, replay_request, target_and_violation, version, world};

/// R-62: `attemptUpdate` moves `versionNumber` 0 to 1 to 2 to 0 over
/// `Int[0, 3]`, and `Small` (`versionNumber <= 2`) is preserved by it.
///
/// Hand derivation: from the pre-state 1, which satisfies `Low`
/// (`versionNumber <= 1`), `attemptUpdate` reaches 2, so `Low` is violated
/// and the arm returns that execution (pre 1, post 2). Retargeted to `Small`
/// by naming `Small` as the violated clause, the execution is genuine (the
/// operation does take 1 to 2) but the post-state 2 satisfies `Small`, so
/// replay, which passes every guard on the claim, the binding and the
/// execution count as it does for the honest `Low` record (a positive control
/// below), recomputes no violation and returns none: the counterexample is
/// not reproduced. Analysis of `Small` proves it, never refutes.
#[trace("FR-1051-AC-16")]
#[test]
fn r62_a_counterexample_forged_for_a_preserved_invariant_is_not_reproduced() {
    let world = world(
        "invariant Low using v on Config::ConfigVersion at current { self.versionNumber <= 1 }\n\
         invariant Small using v on Config::ConfigVersion at current { self.versionNumber <= 2 }\n",
        0,
    );
    let (low_claim, honest) = target_and_violation(&world, "Low");
    assert_eq!(version(&honest.executions[0].pre_state), 1);
    assert_eq!(
        version(
            honest.executions[0]
                .post_state
                .as_ref()
                .expect("a post-state")
        ),
        2
    );
    let subject = world.subject(&["a"]).simulation;
    let checked = fsl_replay::checked_subject(&subject, Vec::new()).expect("checked owner");
    let system =
        ModelSystem::new(subject, &mut crate::route::TestRoot::new().exec()).expect("admits");
    // Positive control: the same execution, recorded for the claim it does
    // violate, replays, so the guards on the claim, the binding and the
    // execution count all pass for it.
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let low = ContractTarget::new(low_claim, &world.package, &system, None, &exec)
        .expect("no fault")
        .expect("decided");
    assert!(matches!(
        replay_contract_counterexample(&replay_request(&checked, low.claim()), &honest, &mut exec),
        Ok(Some(_))
    ));
    let mut forged = honest;
    forged.violated = clause(&world, "Small");
    let fixture = FixtureContext::new();
    let selected = select_contract(
        &world.package,
        &clause(&world, "Small"),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the selection fits")
    .expect("selects");
    let target = ContractTarget::new(selected, &world.package, &system, None, &exec)
        .expect("no fault")
        .expect("decided");
    assert!(
        matches!(
            replay_contract_counterexample(
                &replay_request(&checked, target.claim()),
                &forged,
                &mut exec
            ),
            Ok(None)
        ),
        "the same execution recorded for Small reaches the invariant check and finds no violation"
    );
}

/// The producer's foreign operation really reaches 3 from an admitted state;
/// the checked claim's own operation only cycles through 0, 1 and 2.
#[trace("FR-1051-AC-16")]
#[trace("FSpec-FR-485-AC-18")]
#[test]
fn r62_replay_reads_its_checked_operation_instead_of_a_foreign_producer_system() {
    use crate::graph_world::{config_version, World};
    const SMALL: &str =
        "invariant Small using v on Config::ConfigVersion at current { self.versionNumber <= 2 }\n";
    let owner = world(SMALL, 0);
    let foreign = World::new(
        config_version(),
        &format!("post Advance using v on Config::ConfigVersion::attemptUpdate {{ self.versionNumber = 3 }}\n{SMALL}"),
        &[&[("a", &[("versionNumber", 0)])]],
    );
    let (_, mut counterexample) = target_and_violation(&foreign, "Small");
    assert_eq!(
        version(
            counterexample.executions[0]
                .post_state
                .as_ref()
                .expect("post-state")
        ),
        3
    );
    let foreign_subject = foreign.subject(&["a"]).simulation;
    let foreign_checked =
        fsl_replay::checked_subject(&foreign_subject, Vec::new()).expect("checked owner");
    assert!(
        matches!(
            replay_contract_counterexample(
                &replay_request(&foreign_checked, &counterexample.violated),
                &counterexample,
                &mut crate::route::TestRoot::new().exec(),
            ),
            Ok(Some(_))
        ),
        "the foreign execution has a real violating reading under its own contract"
    );
    let claim = clause(&owner, "Small");
    counterexample.violated = claim.clone();
    assert_eq!(
        counterexample.violated, claim,
        "native claim identity matches before replay"
    );
    let subject = owner.subject(&["a"]).simulation;
    let checked = fsl_replay::checked_subject(&subject, Vec::new()).expect("checked owner");
    assert!(
        matches!(
            replay_contract_counterexample(
                &replay_request(&checked, &claim),
                &counterexample,
                &mut crate::route::TestRoot::new().exec()
            ),
            Ok(None)
        ),
        "the checked operation cannot reproduce the foreign transition to 3"
    );
    super::assert_proved(&super::run(&owner, &claim, None));
}
