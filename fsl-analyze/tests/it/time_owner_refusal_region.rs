// SPDX-License-Identifier: AGPL-3.0-or-later
//! A timed predicate's population refusal points into its declaring unit.

use crate::{qualified_time_owner::pair, time_owner_per_unit::declarations, timed_world};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_foundation::diagnostic::Code;
use ix_trace_rs::trace;
use serde_json::json;

#[trace("FR-230-AC-75", "FR-230-AC-61")]
#[test]
fn secondary_invariant_and_urgent_keep_their_population_refusal_regions() {
    let mut missing = pair();
    let mut duplicate = missing.clone();
    let mut other = missing["populations"].as_array_mut().unwrap().remove(0);
    let more = timed_world::ident("More");
    other["identity"] = json!(more);
    other["displayName"] = json!("More");
    other["origin"]["generated"]["generatorIdentity"] = json!(more);
    other["origin"]["generated"]["inputIdentities"] = json!([more]);
    duplicate["populations"].as_array_mut().unwrap().push(other);

    // Both documents cover the offending byte range, with different text.
    let primary = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         dimension Time; unit ms : Time = rational(1,1);\n{}",
        " ".repeat(300)
    );
    for (model, code, cause) in [
        (missing, Code::MissingDeclaration, "missing-name"),
        (duplicate, Code::AmbiguousDeclaration, "ambiguous-name"),
    ] {
        let document = serde_json::to_vec(&model).unwrap();
        for declaration in [
            "time invariant Wait when { self.phase = 0 } { self.x <= 3 ms }",
            "urgent Now when { self.phase = 0 };",
        ] {
            let secondary = timed_world::unit_text(
                timed_world::PACKAGE,
                "",
                &format!("time M::Pair dense unit ms;\n{declaration}\n"),
            );
            let units = declarations([&primary, &secondary], &[&document]);
            let regions = units.regions();
            let errors = units
                .check(
                    CheckMode::Linked,
                    CheckingLimits::default(),
                    &fsl_eval::value::S6aRewardEvaluator,
                )
                .expect_err("self requires one population of Pair");
            let [error] = errors.as_slice() else {
                panic!("one population refusal expected: {errors:?}");
            };
            assert_eq!(error.cause.code(), code, "{error:?}");
            assert_eq!(error.cause.cause(), Some(cause), "{error:?}");
            let region = regions
                .refusal_region(error)
                .expect("public refusal region");
            assert_eq!(region.source().authority(), "test");
            assert_eq!(region.source().identity(), "secondary");
            let start = secondary.find(declaration).unwrap();
            let end = start + declaration.len();
            assert_ne!(&primary[start..end], declaration);
            assert_eq!(region.start(), u64::try_from(start).unwrap());
            assert_eq!(region.end(), u64::try_from(end).unwrap());
        }
    }
}
