// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2201: item causes share the `kind` member and use their assigned detail member.

use super::*;
use crate::clause_temporal_outcome_tests::item_json;
use crate::temporal_input_fixture::{finite, lasso, report, Unit};
use crate::{OutcomeItem, RequestIndex};
use ix_trace_rs::trace;

#[trace("FR-286-AC-4")]
#[test]
fn undefined_evaluation_uses_the_shared_item_cause_members() {
    let item =
        OutcomeItem::undefined_evaluation(RequestIndex::new(0), "position 1", "division-by-zero");
    let value = serde_json::to_value(item).expect("serializes");

    assert_eq!(value["cause"]["kind"], "undefined-evaluation");
    assert_eq!(value["cause"]["cause"], "division-by-zero");
    assert!(value["cause"].get("code").is_none());
}

#[trace("FR-286-AC-4")]
#[test]
fn item_cause_corpus_uses_kind_and_the_assigned_detail_member() {
    let undefined =
        OutcomeItem::undefined_evaluation(RequestIndex::new(0), "position 1", "division-by-zero");
    let undefined = serde_json::to_value(undefined).expect("serializes");
    let empty_loop = item_json(
        "Reaches",
        &report(lasso(Unit::Infinite, "Reaches", 3, &[0, 1, 2])),
    );
    let empty_finite = item_json("Reaches", &report(finite(Unit::Infinite, "Reaches", &[])));

    assert_eq!(undefined["cause"]["kind"], "undefined-evaluation");
    assert_eq!(undefined["cause"]["cause"], "division-by-zero");
    assert!(undefined["cause"].get("code").is_none());

    for cause in [&empty_loop["cause"], &empty_finite["cause"]] {
        assert!(cause.get("kind").is_some(), "{cause}");
        assert!(cause.get("code").is_some(), "{cause}");
        assert!(cause.get("cause").is_none(), "{cause}");
    }
}
