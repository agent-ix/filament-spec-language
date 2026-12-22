// SPDX-License-Identifier: AGPL-3.0-or-later
//! The funded copy and comparison of a replay result's separating records.

use crate::result_fixtures::{agrees, record, regions};
use filament_semantic_value::catalog::Category;
use fsl_foundation::budget::OutputAdmission;
use fsl_replay_base::bounds::DEFAULT_INPUT_BYTES;
use fsl_replay_base::identity::TracePosition;
use fsl_replay_base::result::*;
use ix_trace_rs::trace;

/// FR-072-AC-3 (TC-191): a decisive `Witness`-arm result's nested
/// FR-351 record round-trips its four fields exactly -- construct via
/// `settle`, "serialize" by reading the record's own typed fields back
/// out, "read" by re-`settle`ing a *second, independent* result from
/// those read-back fields (since #231 builds no separate
/// `native-run-result/2` wire serializer -- that is #186's,
/// FR-072-CON-1) -- and comparing two results reads only those typed
/// fields: two results with the same rendered text but different value
/// paths compare unequal. N2: this is a real construct/serialize/read
/// round trip between two distinct `WitnessArmResult` values, not a
/// same-object field read asserted against the fixture's own constants.
#[trace("TC-191", "FR-072-AC-3", "FR-072-AC-5")]
#[test]
fn tc_191_round_trips_the_fr351_record_and_compares_structurally() {
    let mut owner = OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
        projected_nodes: 1_000_000,
    });
    let bounds = fsl_replay_spine::route::test_bounds();
    let ctx = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let first = WitnessArmResult::settle(
        ReplayResultVerdict::from_category(Category::Success),
        ReplayResultVerdict::from_category(Category::Success),
        Category::Success,
        Some(EvaluatedValue::Boolean(true)),
        agrees(record(vec!["outer", "items", "member"])),
        regions(),
    );

    // "Serialize": read the record's own typed fields back out.
    let read_back_record =
        crate::execute::clone_witness_with_funding(first.record().unwrap(), &ctx, &mut owner)
            .unwrap();

    // "Read": re-`settle` an independent, second result from exactly
    // those read-back fields -- not from the fixture's own constants --
    // and confirm the record makes it across unchanged.
    let round_tripped = WitnessArmResult::settle(
        ReplayResultVerdict::from_category(Category::Success),
        ReplayResultVerdict::from_category(Category::Success),
        Category::Success,
        Some(EvaluatedValue::Boolean(true)),
        agrees(
            crate::execute::clone_witness_with_funding(&read_back_record, &ctx, &mut owner)
                .unwrap(),
        ),
        regions(),
    );
    assert!(crate::execute::separating_records_equal_with_funding(
        round_tripped
            .record()
            .expect("the decisive record survives"),
        &read_back_record,
        &ctx,
        &mut owner,
    )
    .unwrap());
    assert_eq!(round_tripped.record().unwrap().index, Some(2));
    assert!(
        fsl_foundation::runtime_value_path::runtime_value_path_equal(
            &round_tripped.record().unwrap().value_path,
            &record(vec!["outer", "items", "member"]).value_path,
            ctx.bounds(),
            ctx.builder(),
            &mut owner,
        )
        .expect("the round-tripped path compares under the fixture bounds")
    );
    assert_eq!(
        round_tripped.record().unwrap().trace_position,
        Some(TracePosition::new("frame-0".to_owned()))
    );

    let second = WitnessArmResult::settle(
        ReplayResultVerdict::from_category(Category::Success),
        ReplayResultVerdict::from_category(Category::Success),
        Category::Success,
        Some(EvaluatedValue::Boolean(true)),
        agrees(record(vec!["outer", "items", "other_member"])),
        regions(),
    );
    // The whole records differ because their native value paths differ;
    // both decisions use typed funded comparisons, never rendered text.
    assert!(!crate::execute::separating_records_equal_with_funding(
        first.record().unwrap(),
        second.record().unwrap(),
        &ctx,
        &mut owner,
    )
    .unwrap());
    assert!(
        !fsl_foundation::runtime_value_path::runtime_value_path_equal(
            &first.record().unwrap().value_path,
            &second.record().unwrap().value_path,
            ctx.bounds(),
            ctx.builder(),
            &mut owner,
        )
        .expect("the distinct paths compare under the fixture bounds")
    );

    // FR-072-AC-5: an oversized encoding refuses. B3: `read_bounded`
    // measures the result's own content, so the oversized case has to
    // actually carry oversized content -- a huge value-path segment.
    let huge_segment = "x".repeat(DEFAULT_INPUT_BYTES + 1);
    let oversized_result = WitnessArmResult::settle(
        ReplayResultVerdict::from_category(Category::Success),
        ReplayResultVerdict::from_category(Category::Success),
        Category::Success,
        Some(EvaluatedValue::Boolean(true)),
        agrees(record(vec![huge_segment.as_str()])),
        regions(),
    );
    let oversized = read_bounded(
        ReplayResult::Witness(oversized_result),
        fsl_replay_base::bounds::ReplayLimits::default(),
    );
    assert!(oversized.is_err());
}
