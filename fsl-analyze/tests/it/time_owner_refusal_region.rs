// SPDX-License-Identifier: AGPL-3.0-or-later
//! Timed declaration refusals point into the declaring unit.

use crate::{qualified_time_owner::pair, time_owner_per_unit::declarations, timed_world};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_foundation::diagnostic::Code;
use ix_trace_rs::trace;
use serde_json::json;

fn assert_secondary_region(
    secondary: &str,
    documents: &[&[u8]],
    code: Code,
    cause: &str,
    locus: &str,
) {
    // Both documents cover the offending byte range, with different text.
    let primary = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         dimension Time; unit ms : Time = rational(1,1);\n{}",
        " ".repeat(secondary.len())
    );
    let units = declarations([&primary, secondary], documents);
    let regions = units.regions();
    let errors = units
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect_err("the timed declaration has no unique binding");
    let [error] = errors.as_slice() else {
        panic!("one timed declaration refusal expected: {errors:?}");
    };
    assert_eq!(error.cause.code(), code, "{error:?}");
    assert_eq!(error.cause.cause(), Some(cause), "{error:?}");
    let region = regions
        .refusal_region(error)
        .expect("public refusal region");
    assert_eq!(region.source().authority(), "test");
    assert_eq!(region.source().identity(), "secondary");
    let start = secondary.find(locus).unwrap();
    let end = start + locus.len();
    assert_ne!(&primary[start..end], locus);
    assert_eq!(region.start(), u64::try_from(start).unwrap());
    assert_eq!(region.end(), u64::try_from(end).unwrap());
}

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
            assert_secondary_region(&secondary, &[&document], code, cause, declaration);
        }
    }
}

#[trace("FR-230-AC-75", "FR-900-AC-8")]
#[test]
fn secondary_owner_ambiguity_distinguishes_matching_roots_from_a_conflicting_read() {
    let model = serde_json::to_vec(&pair()).unwrap();
    let other = timed_world::renamed_package(&model, "test/other");
    let bound = "time invariant Bound when { true } { self.x <= 3 ms }";
    let urgent = "urgent Now when { self.phase = 0 };";
    let mixed = "time invariant Both when { exists(n in M::Nodes : n.hit) and \
                 exists(m in A::Nodes : m.hit) } { self.x <= 3 ms }";
    for (declaration, locus) in [(bound, bound), (urgent, urgent), (mixed, "A::Nodes")] {
        let secondary = timed_world::unit_text(
            timed_world::PACKAGE,
            "",
            &format!(
                "model A = \"test/other\";\ntime M::Pair dense unit ms;\n\
                      time A::Pair dense unit ms;\n{declaration}\n"
            ),
        );
        assert_secondary_region(
            &secondary,
            &[&model, &other],
            Code::AmbiguousDeclaration,
            "ambiguous-name",
            locus,
        );
    }
}

#[trace("FR-230-AC-2")]
#[test]
fn secondary_predicate_without_a_time_source_names_its_declaration() {
    let document = timed_world::scoped_document(&[], &[]);
    for declaration in [
        "time invariant Wait when { true } { self.x <= 3 ms }",
        "urgent Now when { true };",
    ] {
        let secondary = timed_world::unit_text(timed_world::PACKAGE, "", declaration);
        assert_secondary_region(
            &secondary,
            &[&document],
            Code::MissingDeclaration,
            "missing-name",
            declaration,
        );
    }
}
