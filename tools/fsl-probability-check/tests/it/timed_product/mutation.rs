// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 mutation registration for the digital timed-product route (R-17):
//! a deadline proof and a time-window measure proof.

use super::*;
use fsl_certificate_mutation::{check_document, Fixture, MutationCheckVerdict};

const WINDOW: &str = "probability >= 0.5 [steps from holds(not m.delivered) until \
     holds(m.delivered) within 4 ms <= 2]";

/// `Retx` over digital clocks (every delay given), with `form` under every
/// scheduler.
fn digital(form: &str) -> String {
    retx(
        ">= 1 ms",
        &format!(
            "{NO_TOGGLE}delay M::Msg::send_a ~ discrete {{ 1 ms: 1, 2 ms: 1 }};\n\
             delay M::Msg::send_b ~ discrete {{ 1 ms: 1 }};\n"
        ),
        form,
    )
}

/// Every single mutation of `form`'s accepted certificate is rejected by the
/// separate checker, which accepts the unaltered document first.
fn rejects_each_single_mutation(name: &str, form: &str) {
    let request = certified(&digital(form));
    let document = document(&request);
    assert_eq!(
        document["objective"]["profile"],
        "filament.probability-objective/timed-product/v1"
    );
    assert_eq!(document["objective"]["timed"]["route"], "digital");
    let result = check_document(
        Fixture {
            route: "R-17 timed-product/v1",
            name,
            document,
            allowed_to_survive: Vec::new(),
        },
        |bytes| {
            let changed: Value = serde_json::from_slice(bytes).expect("canonical certificate JSON");
            let mut offered = request.clone();
            offered["certificate"] = serde_json::to_string(&changed)
                .expect("certificate encoding")
                .into();
            if run(&offered).0 == 0 {
                MutationCheckVerdict::Accepted
            } else {
                MutationCheckVerdict::Rejected
            }
        },
    )
    .expect("all unlisted mutations reject");
    assert!(result > 0, "the fixture has generated single mutations");
}

/// Trace: FR-1051-AC-11, FR-1051-AC-13.
#[trace("FR-1051-AC-11", "FR-1051-AC-13")]
#[test]
pub(crate) fn timed_product_deadline_certificate_rejects_each_single_mutation() {
    rejects_each_single_mutation("digital-deadline", DEADLINE);
}

/// Trace: FR-1051-AC-11, FR-1051-AC-13.
#[trace("FR-1051-AC-11", "FR-1051-AC-13")]
#[test]
pub(crate) fn timed_product_window_certificate_rejects_each_single_mutation() {
    rejects_each_single_mutation("digital-time-window-steps", WINDOW);
}
