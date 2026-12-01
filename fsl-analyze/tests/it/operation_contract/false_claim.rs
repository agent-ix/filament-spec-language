// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051-AC-16, route R-62 (operation-contract counterexample): a
//! counterexample forged for a true contract claim is not reproduced.

use fsl_eval::simulation::model::ModelSystem;
use fsl_replay::contract_check::{select_contract, ContractTarget};
use ix_trace_rs::trace;

use super::{clause, target_and_violation, version, world};
use crate::counter::UNLIMITED;

/// R-62: `attemptUpdate` moves `versionNumber` 0 to 1 to 2 to 0 over
/// `Int[0, 3]`, and `Small` (`versionNumber <= 2`) is preserved by it.
///
/// Hand derivation: from the pre-state 1, which satisfies `Low`
/// (`versionNumber <= 1`), `attemptUpdate` reaches 2, so `Low` is violated
/// and the arm returns that execution (pre 1, post 2). Retargeted to `Small`
/// by naming `Small` as the violated clause, the execution is genuine (the
/// operation does take 1 to 2) but the post-state 2 satisfies `Small`, so
/// replay recomputes no violation and returns none: the counterexample is
/// not reproduced. Analysis of `Small` proves it, never refutes.
#[trace("FR-1051-AC-16")]
#[test]
fn r62_a_counterexample_forged_for_a_preserved_invariant_is_not_reproduced() {
    let world = world(
        "invariant Low using v on Config::ConfigVersion at current { self.versionNumber <= 1 }\n\
         invariant Small using v on Config::ConfigVersion at current { self.versionNumber <= 2 }\n",
        0,
    );
    let (_, honest) = target_and_violation(&world, "Low");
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
    let mut forged = honest;
    forged.violated = clause(&world, "Small");

    let selected = select_contract(&world.package, &clause(&world, "Small")).expect("selects");
    let system = ModelSystem::new(world.subject(&["a"], UNLIMITED).simulation).expect("admits");
    let target = ContractTarget::new(selected, &world.package, &system, None)
        .expect("no fault")
        .expect("decided");
    assert!(
        matches!(target.replay(&forged), Ok(None)),
        "the forged counterexample is not reproduced"
    );
}
