// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use ix_trace_rs::trace;

fn leaf() -> MeasureProbabilityDocument {
    assemble_measure_probability_document(
        ObligationIdentity::new(
            filament_exact::NodeKey::new(
                "deep",
                vec![filament_exact::PathSegment::Text("ratio".into())],
                0,
            )
            .unwrap(),
            None,
            0,
        ),
        MeasurePayoffKind::Event,
        Vec::new(),
        Vec::new(),
        MeasureObjective {
            kind: "steps",
            window: 1,
            reward: None,
            comparison: None,
            threshold: None,
            level: None,
            optimization: ProbabilityObjective::Minimum,
            fairness: Vec::new(),
            timed: None,
        },
        false,
    )
}

/// FR-356-AC-5: `validate_ranges` checks a 100,000-deep chain of
/// conditional ratios on a 512 KiB stack, and dropping the chain is
/// iterative too (FR-356-AC-8).
#[trace("FR-356-AC-5", "FR-356-AC-8")]
#[test]
fn validate_ranges_walks_a_deep_ratio_chain_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let mut document = leaf();
            for _ in 0..100_000 {
                let mut outer = leaf();
                outer.conditional = Some(Box::new(Conditional::Ratio(
                    Box::new(document),
                    Box::new(leaf()),
                )));
                document = outer;
            }
            let limits = crate::probability_certificate::document::tests::limits();
            let bounds = ProbabilityBounds::new(&limits, &Cancel::new());
            let meter = ProbabilityCheck::start(&bounds);
            let result = validate_ranges(&document, &Cancel::new(), &meter);
            assert_eq!((result).unwrap(), ());
        })
        .expect("the thread starts")
        .join()
        .expect("the walk does not overflow the stack");
}
