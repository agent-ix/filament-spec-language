// SPDX-License-Identifier: AGPL-3.0-or-later
//! Debug output follows clock-part ownership from a heap stack.

use core::fmt;

use fsl_foundation::walk::{debug_tree, DebugField, DebugNode};
use ix_trace_rs::implements;

use super::{CheckedPredicate, ClaimClockPart};

enum Shown<'a> {
    Predicate(&'a CheckedPredicate),
    Part(&'a ClaimClockPart),
    Data(Option<&'a CheckedPredicate>),
    Clock(Option<&'a [ClaimClockPart]>),
}

#[implements("FR-356-AC-14")]
fn show(f: &mut fmt::Formatter<'_>, root: Shown<'_>) -> fmt::Result {
    debug_tree(f, root, |node| match node {
        Shown::Predicate(predicate) => DebugNode::record(
            "CheckedPredicate",
            [
                ("body", DebugField::Value(&predicate.body)),
                ("slots", DebugField::Value(&predicate.slots)),
                ("slot_names", DebugField::Value(&predicate.slot_names)),
                ("normal_form", DebugField::Value(&predicate.normal_form)),
                (
                    "clock",
                    DebugField::Node(Shown::Clock(predicate.clock.as_deref())),
                ),
            ],
        ),
        Shown::Part(part) => DebugNode::record(
            "ClaimClockPart",
            [
                ("data", DebugField::Node(Shown::Data(part.data.as_deref()))),
                ("clocks", DebugField::Value(&part.clocks)),
            ],
        ),
        Shown::Data(None) | Shown::Clock(None) => DebugNode::unit("None"),
        Shown::Data(Some(predicate)) => {
            DebugNode::tuple("Some", [DebugField::Node(Shown::Predicate(predicate))])
        }
        Shown::Clock(Some(parts)) => DebugNode::tuple(
            "Some",
            [DebugField::Nodes(parts.iter().map(Shown::Part).collect())],
        ),
    })
}

impl fmt::Debug for CheckedPredicate {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        show(f, Shown::Predicate(self))
    }
}

impl fmt::Debug for ClaimClockPart {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        show(f, Shown::Part(self))
    }
}

#[cfg(test)]
mod tests {
    use super::super::PredicateBody;
    use super::*;
    use core::fmt::Write;
    use ix_trace_rs::trace;

    #[derive(Debug)]
    #[allow(dead_code, reason = "independent old-derived formatting oracle")]
    struct PriorPredicate<'a> {
        body: &'a PredicateBody,
        slots: usize,
        slot_names: &'a Vec<String>,
        normal_form: &'a Option<Vec<u8>>,
        clock: Option<Vec<PriorPart<'a>>>,
    }

    #[derive(Debug)]
    #[allow(dead_code, reason = "independent old-derived formatting oracle")]
    struct PriorPart<'a> {
        data: Option<Box<PriorPredicate<'a>>>,
        clocks: &'a Vec<(
        filament_checked::model::timed::CheckedClockConstraint,
        crate::check::TimedSite,
    )>,
    }

    fn prior(predicate: &CheckedPredicate) -> PriorPredicate<'_> {
        PriorPredicate {
            body: &predicate.body,
            slots: predicate.slots,
            slot_names: &predicate.slot_names,
            normal_form: &predicate.normal_form,
            clock: predicate
                .clock
                .as_ref()
                .map(|parts| parts.iter().map(prior_part).collect()),
        }
    }

    fn prior_part(part: &ClaimClockPart) -> PriorPart<'_> {
        PriorPart {
            data: part.data.as_deref().map(|data| Box::new(prior(data))),
            clocks: &part.clocks,
        }
    }

    fn compare(actual: &impl fmt::Debug, expected: &impl fmt::Debug) {
        for (actual, expected) in [
            (format!("{actual:?}"), format!("{expected:?}")),
            (format!("{actual:#?}"), format!("{expected:#?}")),
            (format!("{actual:x?}"), format!("{expected:x?}")),
            (format!("{actual:X?}"), format!("{expected:X?}")),
            (format!("{actual:#x?}"), format!("{expected:#x?}")),
            (format!("{actual:#X?}"), format!("{expected:#X?}")),
        ] {
            assert_eq!(
                actual,
                expected
                    .replace("PriorPredicate {", "CheckedPredicate {")
                    .replace("PriorPart {", "ClaimClockPart {")
            );
        }
    }

    #[test]
    #[trace("FR-356-AC-14")]
    fn predicate_and_clock_part_debug_preserve_all_derived_modes() {
        let key = filament_exact::NodeKey::new(
            "predicate-format",
            vec![filament_exact::PathSegment::Text("claim".into())],
            0,
        )
        .expect("valid semantic predicate identity");
        let package = CheckedPredicate::of_package(
            filament_semantic_value::provenance::OccurrenceKey::new(
                key.clone(),
                filament_exact::Origin::new(filament_exact::Role::new("claim"), 0),
            ),
            key,
            17,
        );
        compare(&package, &prior(&package));
        let mut predicate = CheckedPredicate::clocked(17, vec![]);
        for depth in 0..6 {
            predicate =
                CheckedPredicate::clocked(depth, vec![(None, vec![]), (Some(predicate), vec![])]);
            predicate.slot_names = vec!["over".into(), "slot".into()];
            predicate.normal_form = Some(vec![0, 17, 255]);
            compare(&predicate, &prior(&predicate));
            for part in predicate.clock.as_deref().expect("clocked predicate") {
                compare(part, &prior_part(part));
            }
        }
    }

    struct Count {
        predicates: usize,
        parts: usize,
    }

    impl Write for Count {
        fn write_str(&mut self, text: &str) -> fmt::Result {
            self.predicates += text.matches("CheckedPredicate").count();
            self.parts += text.matches("ClaimClockPart").count();
            Ok(())
        }
    }

    #[test]
    #[trace("FR-356-AC-14")]
    fn actual_clocked_owners_format_and_drop_on_a_small_stack() {
        crate::small_stack::on_small_stack(|| {
            const DEPTH: usize = 100_000;
            let mut predicate = CheckedPredicate::clocked(0, vec![]);
            for level in 0..DEPTH {
                let parts = if level % 2 == 0 {
                    vec![(None, vec![]), (Some(predicate), vec![])]
                } else {
                    vec![(Some(predicate), vec![]), (None, vec![])]
                };
                predicate = CheckedPredicate::clocked(level, parts);
            }
            let mut count = Count {
                predicates: 0,
                parts: 0,
            };
            write!(count, "{predicate:?}").expect("counting sink");
            assert_eq!(count.predicates, DEPTH + 1);
            assert_eq!(count.parts, 2 * DEPTH);
            let Some(mut parts) = predicate.clock.take() else {
                panic!("clocked root");
            };
            for part in &parts {
                let mut count = Count {
                    predicates: 0,
                    parts: 0,
                };
                write!(count, "{part:?}").expect("counting sink");
                assert_eq!(count.predicates, usize::from(part.data.is_some()) * DEPTH);
            }
            parts.clear();
        });
    }
}
