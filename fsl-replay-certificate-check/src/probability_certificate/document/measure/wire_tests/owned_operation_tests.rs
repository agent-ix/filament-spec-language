// SPDX-License-Identifier: AGPL-3.0-or-later

use core::fmt::{self, Write};

use super::*;

fn spine(depth: usize) -> MeasureProbabilityDocument {
    let mut document = exact(ProbabilityObjective::Minimum);
    for level in 0..depth {
        let mut side = exact(ProbabilityObjective::Workload);
        side.values.clear();
        side.ranking.clear();
        let (numerator, denominator) = if level % 2 == 0 {
            (document, side)
        } else {
            (side, document)
        };
        document = conditional(Conditional::Ratio(
            Box::new(numerator),
            Box::new(denominator),
        ));
    }
    document
}

#[test]
#[trace("FR-356-AC-14")]
fn conditional_document_operations_preserve_the_prior_derived_contract() {
    for (original, independently_built) in [
        (
            exact(ProbabilityObjective::Minimum),
            exact(ProbabilityObjective::Minimum),
        ),
        (
            conditional(Conditional::Vacuous),
            conditional(Conditional::Vacuous),
        ),
        (spine(1), spine(1)),
    ] {
        let text = write(&original);
        let copied = read(&text).expect("the bounded wire copy reads");
        assert_eq!(copied, independently_built);
        assert_eq!(write(&copied), text);
        assert_eq!(original, copied);
        for (actual, expected) in [
            (format!("{original:?}"), format!("{copied:?}")),
            (format!("{original:#?}"), format!("{copied:#?}")),
            (format!("{original:x?}"), format!("{copied:x?}")),
            (format!("{original:X?}"), format!("{copied:X?}")),
            (format!("{original:#x?}"), format!("{copied:#x?}")),
            (format!("{original:#X?}"), format!("{copied:#X?}")),
        ] {
            assert_eq!(actual, expected);
        }
        let mut changed = read(&text).expect("a second bounded wire copy reads");
        changed.objective.window += 1;
        assert_ne!(original, changed);
    }
}

/// The document wire admits `conditional` on the outer document only, so a
/// nested chain is compared as built and the writer refuses it.
#[test]
#[trace("FR-356-AC-14")]
fn a_nested_conditional_document_compares_and_formats_as_built_and_is_not_written() {
    let original = spine(5);
    let independently_built = spine(5);
    assert_eq!(original, independently_built);
    assert_eq!(format!("{original:?}"), format!("{independently_built:?}"));
    assert_eq!(
        format!("{original:#?}"),
        format!("{independently_built:#?}")
    );
    let mut changed = spine(5);
    changed.objective.window += 1;
    assert_ne!(original, changed);
    assert!(matches!(
        write_measure_probability_certificate(&original, limits(), &Cancel::new()),
        Err(ProbabilityDocumentError::MalformedMember("kind"))
    ));
}

struct Count(usize);

impl Write for Count {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.0 += text.matches("MeasureProbabilityDocument").count();
        Ok(())
    }
}

#[test]
#[trace("FR-356-AC-14")]
fn conditional_document_actual_owners_clone_compare_format_and_drop_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            const DEPTH: usize = 100_000;
            let original = spine(DEPTH);
            let mut copied = spine(DEPTH);
            assert_eq!(original, copied);
            let conditional = original.conditional.as_deref().expect("root ratio");
            let copied_conditional = copied.conditional.as_deref().expect("copied root ratio");
            assert_eq!(conditional, copied_conditional);
            let mut count = Count(0);
            write!(count, "{copied_conditional:?}").expect("counting sink");
            assert_eq!(count.0, 2 * DEPTH);
            let mut leaf = &mut copied;
            for level in (0..DEPTH).rev() {
                let Some(conditional) = leaf.conditional.as_deref_mut() else {
                    panic!("every spine child is retained");
                };
                let Conditional::Ratio(numerator, denominator) = conditional else {
                    panic!("every spine child is a ratio");
                };
                leaf = if level % 2 == 0 {
                    numerator
                } else {
                    denominator
                };
            }
            leaf.objective.window += 1;
            assert_ne!(original, copied);
            let mut count = Count(0);
            write!(count, "{original:?}").expect("counting sink");
            assert_eq!(count.0, 2 * DEPTH + 1);
        })
        .expect("small-stack thread starts")
        .join()
        .expect("all actual owner operations complete");
}
