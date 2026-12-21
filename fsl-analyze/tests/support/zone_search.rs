// SPDX-License-Identifier: AGPL-3.0-or-later
//! The part of `zone_search` the in-crate `zone_orbits` tests read, over the
//! crate's own paths: EN-6's decision of a world's first clause.

use filament_exact::Cancel;
use fsl_eval::simulation::model::{ModelSystem, TimedSystem};
use fsl_replay_base::test_support::prelude::FixtureContext;
use fsl_route::deadlock::{ItemObligation, ObligationKind};
use fsl_route::reductions::Reductions;

use crate::timed_world::World;
use crate::zone_check::{
    check_timed_model, ZoneCheckItem, ZoneCheckLimits, ZoneCheckOutcome, ZoneCheckRequest,
};
use fsl_replay::TemporalCounterexample;

pub(crate) const INFINITE: &str = "profile inf = \"filament.temporal.infinite-trace/v1\";\n";

const SUBJECT: &str = "c";

/// An outcome over the one subject.
pub(crate) type Outcome = ZoneCheckOutcome<serde_json::Value>;

/// The first clause of `world`, decided by EN-6 under `limits` selecting
/// `reductions`.
pub(crate) fn claim_with(
    world: &World,
    limits: ZoneCheckLimits,
    cancel: &Cancel,
    reductions: &Reductions,
) -> Outcome {
    let fixture = FixtureContext::new().with_cancel(cancel.clone());
    let mut ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits {
            builder_bytes: 256 << 20,
            pending_bytes: 256 << 20,
        },
    );
    let system: ModelSystem<'_> = world.system();
    let timed = TimedSystem::new(&system, "M", &ctx).expect("a timed subject");
    let node = &world.package.checked().temporal_clauses()[0];
    let letters = system.clause_letters(node, &ctx).expect("letters");
    check_timed_model(
        ZoneCheckRequest {
            subject: &timed,
            item: ZoneCheckItem::Clause {
                clause: node.clause(),
                letters: &letters,
            },
            obligation: ItemObligation {
                subject: serde_json::Value::String(SUBJECT.to_owned()),
                kind: ObligationKind::Authored(fsl_replay::node_occurrence(node)),
                reductions: fsl_route::reductions::ObligationReductions::default(),
            },
            limits,
            reductions,
        },
        &mut ctx,
    )
    .expect("EN-6 takes the claim")
}

pub(crate) fn violated(outcome: Outcome) -> TemporalCounterexample {
    match outcome {
        ZoneCheckOutcome::Violated { counterexample, .. } => *counterexample,
        other => panic!("expected a violation, got {other:?}"),
    }
}
