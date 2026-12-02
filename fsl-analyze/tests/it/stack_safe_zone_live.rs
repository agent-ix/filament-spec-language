// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-356-AC-9 (TC-902): the zone check's liveness certificate numbers a deep
//! fairness refinement through its public entry on a 512 KiB stack.
//!
//! Public entry: the decision of a timed liveness claim
//! (`crate::zone_search::claim`, the zone check's `claim` over a checked
//! world), whose `Holds` certificate carries the FR-244 component part that
//! `live_certificate.rs` builds with `numbered` and `lacks_only`. The model is
//! a counter over phases `0..=N + 1`: `x{k}` moves `k` to `k + 1` for `k` in
//! `0..=N`, `down` moves one phase back, each `x{k}` under `fair strong`, and
//! `eventually holds(c.phase = N + 1)` holds. Phase `N + 1` is outside the
//! component, so `x{N}`'s taken edge leaves it, the fairness filter removes
//! phase `N`, and then, with `x{N-1}`'s taken edge gone, phase `N - 1`, and so
//! on: the witness tree of the certificate is `N + 1` levels deep.
//!
//! The depth is `LEVELS` = 200, not 100,000: a level costs a constraint, an
//! operation and a state of the model, and the in-module chain's cost is
//! about the cube of the level count. With the old recursive `numbered` and
//! `lacks_only` (the oracles of `live_certificate.rs`) in place, this test
//! aborts with a stack overflow at 175, 200 and 300 levels on 512 KiB in the
//! debug profile, and passes at 100, 125 and 150. It runs in 4 s at a peak of
//! 165 MB.

use filament_exact::Cancel;
use fsl_analyze::zone_check::ZoneCheckLimits;
use ix_trace_rs::trace;
use serde_json::json;

use crate::timed_world::{document, world, DENSE};
use crate::zone_search::{claim, proved, INFINITE};

fn small_stack<T: Send + 'static>(run: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(run)
        .expect("the thread starts")
        .join()
        .expect("no overflow or panic on a 512 KiB stack")
}

/// Levels of the deep fairness refinement.
const LEVELS: usize = 200;

fn run(levels: usize) -> (usize, usize) {
    let mut operations: Vec<String> = vec!["down".to_owned()];
    operations.extend((0..=levels).map(|k| format!("x{k}")));
    let listed: Vec<(&str, &[&str])> = operations
        .iter()
        .map(|name| (name.as_str(), &["phase"][..]))
        .collect();
    let mut document: serde_json::Value =
        serde_json::from_slice(&document(&["x"], &listed)).expect("the document is JSON");
    for constraint in document["types"][0]["constraints"]
        .as_array_mut()
        .expect("constraints")
    {
        if constraint["keyword"] == "max" {
            constraint["operands"]["value"] = json!((levels + 1).to_string());
        }
    }
    let document = serde_json::to_vec(&document).expect("serializes");
    let mut body = format!(
        "{DENSE}\
         pre CanDown using v on M::Call::down {{ self.phase >= 1 and self.phase <= {levels} }}\n\
         post Down using v on M::Call::down {{ pre(self.phase) - self.phase = 1 }}\n"
    );
    for k in 0..=levels {
        body.push_str(&format!(
            "pre CanX{k} using v on M::Call::x{k} {{ self.phase = {k} }}\n\
             post X{k} using v on M::Call::x{k} {{ self.phase = {} }}\n",
            k + 1
        ));
    }
    let fairness: String = (0..=levels)
        .map(|k| format!("fair strong M::Call::x{k}; "))
        .collect();
    body.push_str(&format!(
        "temporal Done using inf over (c: M::Call) clock \"model-steps\" on origin \
         {{ {fairness}eventually holds(c.phase = {}) }}\n",
        levels + 1
    ));
    let world = world(&document, INFINITE, &body);
    let outcome = claim(&world, ZoneCheckLimits::default(), &Cancel::new());
    let certificate = proved(outcome);
    let components = certificate.components.as_ref().expect("a component part");
    // The deepest chain of strong reasons, read from a heap stack.
    let mut deepest = 0;
    let mut pending = vec![(components, 1_usize)];
    while let Some((level, depth)) = pending.pop() {
        deepest = deepest.max(depth);
        for reason in &level.reasons {
            if let fsl_replay::ComponentReason::Strong { nested, .. } = reason {
                pending.push((nested, depth + 1));
            }
        }
    }
    (deepest, components.reasons.len())
}

/// FR-356-AC-9: the certificate of the claim is built and its component part
/// numbers a refinement `LEVELS + 1` deep, on a 512 KiB stack.
#[trace("FR-356-AC-9", "TC-902")]
#[test]
fn stack_safe_zone_live_deep() {
    let (depth, reasons) = small_stack(|| run(LEVELS));
    assert_eq!(depth, LEVELS + 1);
    assert_eq!(reasons, LEVELS + 2);
}
