// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-4211: the region product builds no idle-ready or idle-delayed state, and
//! no tail state at all for the idempotent monitors (FR-196 "Idle tails of the
//! idempotent region monitors", FR-204-AC-61).

use filament_exact::Cancel;
use fsl_analyze::exact_probabilistic::{build_product, ExactProbLimits, ProbBuild, ProductRequest};
use fsl_eval::model_subject::ModelSubject;
use ix_trace_rs::trace;

use super::{retx, settle, STRICT};
use crate::timed_world::World;

fn on_ev(name: &str, body: &str) -> String {
    format!(
        "probabilistic {name} using ev on M over (c: M::Call) under every scheduler \
         on origin {{ {body} }}\n"
    )
}

fn on_inf(name: &str, body: &str) -> String {
    format!(
        "probabilistic {name} using inf on M over (c: M::Call) under every scheduler \
         on origin {{ {body} }}\n"
    )
}

const ELAPSED_FROM_UNTIL: &str = "elapsed from holds(not c.late) until holds(c.late) within 4 ms";

/// Every claim form over the strict `Retx`: `step`'s guard `x > 1 ms` puts the
/// subject on the region route.
fn world() -> World {
    let claims = [
        on_ev(
            "Deadline",
            "probability >= 0.99 [ eventually[0 ms, 4 ms] holds(c.late) ]",
        ),
        on_ev(
            "Window",
            "probability >= 0.5 [ eventually[1 ms, 2 ms] holds(c.late) ]",
        ),
        on_inf("MeanTime", "expected elapsed until holds(c.late) <= 3 ms"),
        on_inf("Reach", "probability >= 0.5 [ eventually holds(c.late) ]"),
        on_ev(
            "QuantileAtMost",
            &format!("quantile 0.5 of ({ELAPSED_FROM_UNTIL}) <= 3 ms"),
        ),
        on_ev(
            "QuantileAtLeast",
            &format!("quantile 0.5 of ({ELAPSED_FROM_UNTIL}) >= 3 ms"),
        ),
        on_ev(
            "ElapsedEvent",
            &format!("probability >= 0.5 [ {ELAPSED_FROM_UNTIL} >= 1 ms ]"),
        ),
        on_ev(
            "StepsTimed",
            "probability >= 0.5 [ steps from holds(not c.late) until holds(c.late) \
             within 4 ms >= 1 ]",
        ),
    ]
    .concat();
    retx(STRICT, true, "", &claims)
}

/// The keys of the product the claim builds, as text, or `None` when the build
/// refuses or builds no product.
fn keys(world: &World, claim: &str) -> Option<Vec<String>> {
    let claim = crate::claims::claim_ref(world.package.checker_record(), claim);
    let limits = ExactProbLimits::default();
    let root = crate::route::TestRoot::new();
    let item = super::bounded_monitor_profile::fixture_item(&root, &limits);
    match build_product(
        ProductRequest {
            subject: ModelSubject {
                simulation: world.request(),
                proof_bounds: Vec::new(),
            },
            claim,
            limits,
        },
        &item,
        &Cancel::new(),
        crate::prob_world::native_operations::NativeProbabilityOperations,
    ) {
        Ok(ProbBuild::Built(product)) => Some(
            product
                .states
                .iter()
                .filter_map(|state| state.certificate_state.as_ref())
                .map(|key| String::from_utf8_lossy(key.as_bytes()).into_owned())
                .collect(),
        ),
        _ => None,
    }
}

fn has(keys: &[String], tail: &str) -> bool {
    keys.iter().any(|key| key.contains(&format!("\"{tail}\"")))
}

/// FR-204-AC-61: no region product of an admitted form builds an idle-ready or
/// idle-delayed state, and an elapsed event over a region route settles
/// `not_yet`.
#[trace("FR-204-AC-61")]
#[test]
fn a_region_product_builds_no_idle_ready_or_idle_delayed_state() {
    let world = world();
    for claim in [
        "Deadline",
        "Window",
        "MeanTime",
        "Reach",
        "QuantileAtMost",
        "QuantileAtLeast",
    ] {
        let keys = keys(&world, claim).unwrap_or_else(|| panic!("{claim}: a product"));
        assert!(!keys.is_empty(), "{claim}");
        assert!(!has(&keys, "idle-ready"), "{claim}: an idle-ready state");
        assert!(
            !has(&keys, "idle-delayed"),
            "{claim}: an idle-delayed state"
        );
    }
    for claim in ["ElapsedEvent", "StepsTimed"] {
        let record = settle(&world, claim);
        assert!(
            format!("{:?}", record.settlement).contains("not-yet-implemented"),
            "{claim}: {record:?}"
        );
    }
}

/// FR-196-AC-33: the region product of an expected elapsed time over a target
/// that reads no clock, of an elapsed quantile and of a labelled formula has no
/// tail state: no tail-entry key.
#[trace("FR-196-AC-33")]
#[test]
fn the_idempotent_monitors_build_no_tail_state() {
    let world = world();
    for claim in ["MeanTime", "Reach", "QuantileAtMost", "QuantileAtLeast"] {
        let keys = keys(&world, claim).unwrap_or_else(|| panic!("{claim}: a product"));
        assert!(!keys.is_empty(), "{claim}");
        assert!(!has(&keys, "idle-entry"), "{claim}: a tail-entry state");
    }
}
