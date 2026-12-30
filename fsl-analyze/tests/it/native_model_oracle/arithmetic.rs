// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded products and positive constant divisors retain mathematical values.

use ix_trace_rs::trace;

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10")]
fn borrowed_product_and_division_rebase_nonzero_origins() {
    let mut source = fsl_bench::mc::ring(1, 5, false, "");
    source.integers[0].1 = 1;
    source.objects[0].1[0].1 = 4;
    source
        .profiles
        .push_str("profile d = \"filament.value.integer-division.truncating/v1\";\n");
    source.body = concat!(
        "pre Positive using v on M::Cell::step { self.v > 1 }\n",
        "pre Live using v on M::Cell::step { (self.v * 2 + 4) div 4 < self.v }\n",
        "post Move using v on M::Cell::step { self.v = pre(self.v) - 1 }\n",
        "invariant TypeSafety using v on M::Cell at current { self.v * self.v <= 16 }\n",
    )
    .into();
    // 4 -> 3 -> 2, where the quotient equals the current value.
    super::compare_borrowed_edges(source, 3);
}

#[test]
#[trace("FR-1070-AC-1", "FR-1070-AC-5")]
fn compiled_predicate_uses_product_origin_and_quotient_origin() {
    use super::{Field, Model, ModelCheckLimits, Operation, World};
    use fsl_replay::ModelCheckOutcome;
    for (range, start, end, test) in [
        ((-3, 2), -1, 2, "self.v * self.v <= 1"),
        ((2, 5), 2, 4, "self.v div 2 = 1"),
    ] {
        let model = Model {
            package: "test/native-arithmetic",
            alias: "M",
            object: "Cell",
            population: "Cells",
            symmetric: false,
            fields: vec![Field {
                name: "v",
                range: Some(range),
            }],
            operations: vec![Operation {
                name: "step",
                modifies: &["v"],
            }],
        };
        let world = World::with_profiles(
            model,
            "profile d = \"filament.value.integer-division.truncating/v1\";\n",
            &format!("post Move using v on M::Cell::step {{ self.v = {end} }}\ninvariant Safe using v on M::Cell at current {{ {test} }}\n"),
            &[&[("x", &[("v", start)])]],
        );
        let (outcome, probe) = super::invariant_for_keys(
            &world,
            1,
            ModelCheckLimits::default(),
            true,
            None,
            Some("native"),
            &["x"],
        );
        let ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
            panic!("computed invariant should fail after one step");
        };
        assert_eq!(counterexample.prefix.len(), 1);
        assert_eq!(
            probe
                .scalar_parents
                .load(std::sync::atomic::Ordering::Relaxed),
            1
        );
        super::assert_counterexample_replays(&world, &counterexample);
    }
}
