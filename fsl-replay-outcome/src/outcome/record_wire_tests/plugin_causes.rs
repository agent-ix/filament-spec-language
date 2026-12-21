// SPDX-License-Identifier: AGPL-3.0-or-later
//! A hybrid plugin cause written as an outcome item.

use fsl_foundation::BackendId;
use fsl_foundation::RequestIndex;
use fsl_replay_base::proof_result::solver_basis::SolverHorizon;
use fsl_replay_base::proof_result::*;
use fsl_replay_certificate_check::proof_result::plugin_read::*;
use fsl_replay_settle::TerminalRecord;
use ix_trace_rs::trace;
use serde_json::json;
use std::collections::BTreeSet;

fn plugin() -> BackendId {
    BackendId::new("plugin")
}

#[trace("TC-774", "FR-290-AC-18")]
#[test]
fn hybrid_plugin_cause_reads_insufficient_horizon() {
    let cause = json!({"type":"insufficient-horizon", "horizon":
        {"numerator":"1","denominator":"1"}, "jumps":1, "exhaustive":["time"]});
    use fsl_replay_base::test_support::{fixture_bounds, fixture_rational, fixture_storage};
    let horizon = SolverHorizon::new(fixture_rational(1, 1), fixture_bounds(), fixture_storage())
        .expect("nonnegative");
    let read = read_plugin_inconclusive_cause(&cause)
        .unwrap()
        .expect("valid plugin cause");
    let InconclusiveCause::InsufficientHorizon {
        horizon: actual_horizon,
        jumps,
        exhaustive,
    } = &read
    else {
        panic!("the insufficient-horizon cause must retain every member");
    };
    assert_eq!(actual_horizon, &horizon);
    assert_eq!(*jumps, 1);
    assert_eq!(
        exhaustive,
        &BTreeSet::from([fsl_replay_base::proof_result::bound_dimension::BoundDimension::Time])
    );
    let mut record = TerminalRecord::from_plugin_inconclusive(RequestIndex::new(0), plugin(), read)
        .expect("plugin cause is admitted");
    let item = serde_json::to_value(crate::outcome::OutcomeItem::from_terminal(&mut record))
        .expect("serializes");
    assert_eq!(item["cause"]["kind"], "insufficient-horizon");
    assert_eq!(item["cause"]["exhaustive"], json!(["time"]));
    assert_eq!(item["cause"]["jumps"], 1);
    assert_eq!(
        item["cause"]["horizon"],
        json!({"numerator": "1", "denominator": "1"})
    );
}
