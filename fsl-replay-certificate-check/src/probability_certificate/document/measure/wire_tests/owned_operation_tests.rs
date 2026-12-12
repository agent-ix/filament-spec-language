// SPDX-License-Identifier: AGPL-3.0-or-later

use core::fmt::{self, Write};

use super::*;

#[derive(Clone, Debug, Eq, PartialEq)]
struct PriorDocument {
    identity: ObligationIdentity,
    payoff: MeasurePayoffKind,
    values: Vec<ExactProbabilityValue>,
    ranking: Vec<(ProbabilityProductKey, u64)>,
    objective: MeasureObjective,
    conditional: Option<Box<PriorConditional>>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum PriorConditional {
    Ratio(Box<PriorDocument>, Box<PriorDocument>),
    Vacuous,
}

fn prior(document: &MeasureProbabilityDocument) -> PriorDocument {
    PriorDocument {
        identity: document.identity.clone(),
        payoff: document.payoff,
        values: document.values.clone(),
        ranking: document.ranking.clone(),
        objective: document.objective.clone(),
        conditional: document.conditional.as_deref().map(|conditional| {
            Box::new(match conditional {
                Conditional::Vacuous => PriorConditional::Vacuous,
                Conditional::Ratio(numerator, denominator) => PriorConditional::Ratio(
                    Box::new(prior(numerator)),
                    Box::new(prior(denominator)),
                ),
            })
        }),
    }
}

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
    for original in [
        exact(ProbabilityObjective::Minimum),
        conditional(Conditional::Vacuous),
        spine(5),
    ] {
        let copied = original.clone();
        let expected = prior(&original);
        assert_eq!(expected.clone(), prior(&copied));
        assert_eq!(original, copied);
        for (actual, expected) in [
            (format!("{original:?}"), format!("{expected:?}")),
            (format!("{original:#?}"), format!("{expected:#?}")),
            (format!("{original:x?}"), format!("{expected:x?}")),
            (format!("{original:X?}"), format!("{expected:X?}")),
            (format!("{original:#x?}"), format!("{expected:#x?}")),
            (format!("{original:#X?}"), format!("{expected:#X?}")),
        ] {
            assert_eq!(
                actual,
                expected.replace("PriorDocument", "MeasureProbabilityDocument")
            );
        }
        if let Some(conditional) = original.conditional.as_deref() {
            assert_eq!(conditional, &conditional.clone());
        }
        let mut changed = copied;
        changed.objective.window += 1;
        assert_ne!(original, changed);
        assert_ne!(expected, prior(&changed));
    }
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
            let mut copied = original.clone();
            assert_eq!(original, copied);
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
            let conditional = original.conditional.as_deref().expect("root ratio");
            let cloned_conditional = conditional.clone();
            assert_eq!(conditional, &cloned_conditional);
            let mut count = Count(0);
            write!(count, "{cloned_conditional:?}").expect("counting sink");
            assert_eq!(count.0, 2 * DEPTH);
        })
        .expect("small-stack thread starts")
        .join()
        .expect("all actual owner operations complete");
}
