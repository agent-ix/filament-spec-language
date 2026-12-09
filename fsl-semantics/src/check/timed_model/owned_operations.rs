// SPDX-License-Identifier: AGPL-3.0-or-later
//! Derived guard-part formatting follows quantifier ownership from a heap stack.

use core::fmt;

use fsl_foundation::walk::{debug_tree, DebugField, DebugNode};
use ix_trace_rs::implements;

use super::{ConvexPart, QuantifiedFamily};

enum Shown<'a> {
    Part(&'a ConvexPart),
    Family(&'a QuantifiedFamily),
}

#[implements("FR-356-AC-14")]
fn show(f: &mut fmt::Formatter<'_>, root: Shown<'_>) -> fmt::Result {
    debug_tree(f, root, |node| match node {
        Shown::Part(part) => DebugNode::record(
            "ConvexPart",
            [
                ("data", DebugField::Value(&part.data)),
                ("presences", DebugField::Value(&part.presences)),
                (
                    "element_presences",
                    DebugField::Value(&part.element_presences),
                ),
                ("elements", DebugField::Value(&part.elements)),
                ("binders", DebugField::Value(&part.binders)),
                (
                    "empty_collection_branch",
                    DebugField::Value(&part.empty_collection_branch),
                ),
                ("clocks", DebugField::Value(&part.clocks)),
                (
                    "families",
                    DebugField::Nodes(part.families.iter().map(Shown::Family).collect()),
                ),
            ],
        ),
        Shown::Family(family) => DebugNode::record(
            "QuantifiedFamily",
            [
                ("path", DebugField::Value(&family.path)),
                ("each", DebugField::Value(&family.each)),
                (
                    "parts",
                    DebugField::Nodes(family.parts.iter().map(Shown::Part).collect()),
                ),
            ],
        ),
    })
}

impl fmt::Debug for ConvexPart {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        show(f, Shown::Part(self))
    }
}

impl fmt::Debug for QuantifiedFamily {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        show(f, Shown::Family(self))
    }
}

#[cfg(test)]
mod tests {
    use super::super::{CheckedTimedPredicate, ClockConstraint, ElementBinding, SlotRef};
    use super::*;
    use core::fmt::Write;
    use filament_checked::model::task::ClockOp;
    use filament_checked::model::timed::ClockId;
    use filament_exact::{Integer, Rational};
    use fsl_foundation::Span;
    use ix_trace_rs::trace;

    #[derive(Debug)]
    #[allow(dead_code, reason = "independent prior-derived formatting oracle")]
    struct PriorPart<'a> {
        data: &'a Option<CheckedTimedPredicate>,
        presences: &'a Vec<(ClockId, bool)>,
        element_presences: &'a Vec<(ClockId, ElementBinding, bool)>,
        elements: &'a Vec<ElementBinding>,
        binders: &'a Vec<ElementBinding>,
        empty_collection_branch: bool,
        clocks: &'a Vec<ClockConstraint>,
        families: Vec<PriorFamily<'a>>,
    }

    #[derive(Debug)]
    #[allow(dead_code, reason = "independent prior-derived formatting oracle")]
    struct PriorFamily<'a> {
        path: &'a Vec<String>,
        each: bool,
        parts: Vec<PriorPart<'a>>,
    }

    fn prior_part(part: &ConvexPart) -> PriorPart<'_> {
        PriorPart {
            data: &part.data,
            presences: &part.presences,
            element_presences: &part.element_presences,
            elements: &part.elements,
            binders: &part.binders,
            empty_collection_branch: part.empty_collection_branch,
            clocks: &part.clocks,
            families: part.families.iter().map(prior_family).collect(),
        }
    }

    fn prior_family(family: &QuantifiedFamily) -> PriorFamily<'_> {
        PriorFamily {
            path: &family.path,
            each: family.each,
            parts: family.parts.iter().map(prior_part).collect(),
        }
    }

    fn part(families: Vec<QuantifiedFamily>) -> ConvexPart {
        ConvexPart::from_parts(
            None,
            vec![],
            vec![],
            vec![],
            vec![],
            false,
            vec![],
            families,
        )
        .expect("ordinary guard part")
    }

    fn generated(depth: usize, seed: usize) -> ConvexPart {
        let families = if depth == 0 {
            vec![]
        } else {
            (0..seed % 3 + 1)
                .map(|offset| QuantifiedFamily {
                    path: vec![format!("family-{seed}"), format!("child-{offset}")],
                    each: (seed + offset).is_multiple_of(2),
                    parts: if offset == 1 {
                        vec![]
                    } else {
                        vec![generated(depth - 1, seed + offset + 1)]
                    },
                })
                .collect()
        };
        let mut part = part(families);
        let binding = ElementBinding::new(
            format!("element-{seed}"),
            vec!["nested".into()],
            SlotRef::Family,
        );
        part.presences = vec![
            (ClockId::from_index(seed), true),
            (ClockId::from_index(seed + 17), false),
        ];
        part.element_presences = vec![(
            ClockId::from_index(seed + 255),
            binding.clone(),
            seed.is_multiple_of(2),
        )];
        part.elements = vec![binding.clone()];
        part.binders = vec![binding.clone()];
        part.empty_collection_branch = seed.is_multiple_of(2);
        if seed.is_multiple_of(2) {
            part.data = Some(CheckedTimedPredicate {
                parameters: vec![],
                body: None,
                package: None,
                package_reads_self: true,
                slots: seed + 17,
                slot_names: vec!["self".into(), format!("slot-{seed}")],
            });
        }
        part.clocks = vec![ClockConstraint::from_parts(
            ClockId::from_index(seed),
            vec![],
            vec![SlotRef::Held(17), SlotRef::Family],
            Some(binding),
            ClockOp::GreaterOrEqual,
            Rational::from_integer(Integer::from(seed + 17)),
            Span {
                start: seed,
                end: seed + 255,
            },
            Some(seed),
        )];
        part
    }

    fn text(value: &impl fmt::Debug, mode: usize) -> String {
        match mode {
            0 => format!("{value:?}"),
            1 => format!("{value:#?}"),
            2 => format!("{value:x?}"),
            3 => format!("{value:X?}"),
            4 => format!("{value:#x?}"),
            5 => format!("{value:#X?}"),
            _ => unreachable!("six derived modes"),
        }
    }

    fn compare(actual: &impl fmt::Debug, prior: &impl fmt::Debug) {
        for mode in 0..6 {
            let expected = text(prior, mode)
                .replace("PriorPart {", "ConvexPart {")
                .replace("PriorFamily {", "QuantifiedFamily {");
            assert_eq!(text(actual, mode), expected);
        }
    }

    #[test]
    #[trace("FR-356-AC-14")]
    fn guard_part_and_family_debug_preserve_six_derived_modes() {
        for seed in 0..8 {
            for depth in 0..4 {
                let value = generated(depth, seed);
                compare(&value, &prior_part(&value));
                for family in &value.families {
                    compare(family, &prior_family(family));
                }
            }
        }
    }

    struct Prefix {
        remaining: usize,
        text: String,
    }

    impl Write for Prefix {
        fn write_str(&mut self, text: &str) -> fmt::Result {
            let mut end = text.len().min(self.remaining);
            while !text.is_char_boundary(end) {
                end -= 1;
            }
            self.text.push_str(&text[..end]);
            self.remaining -= end;
            if end < text.len() {
                Err(fmt::Error)
            } else {
                Ok(())
            }
        }
    }

    fn compare_writer_errors(value: &impl fmt::Debug, prior: &impl fmt::Debug) {
        for mode in 0..6 {
            let expected = text(prior, mode)
                .replace("PriorPart {", "ConvexPart {")
                .replace("PriorFamily {", "QuantifiedFamily {");
            for limit in [0, 1, 17, expected.len() / 2, expected.len() - 1] {
                let mut sink = Prefix {
                    remaining: limit,
                    text: String::new(),
                };
                let result = match mode {
                    0 => write!(&mut sink, "{value:?}"),
                    1 => write!(&mut sink, "{value:#?}"),
                    2 => write!(&mut sink, "{value:x?}"),
                    3 => write!(&mut sink, "{value:X?}"),
                    4 => write!(&mut sink, "{value:#x?}"),
                    5 => write!(&mut sink, "{value:#X?}"),
                    _ => unreachable!("six derived modes"),
                };
                assert!(result.is_err());
                assert_eq!(sink.text, expected[..limit]);
            }
        }
    }

    #[test]
    #[trace("FR-356-AC-14")]
    fn guard_part_and_family_debug_propagate_writer_errors_after_the_prior_prefix() {
        let value = generated(2, 17);
        compare_writer_errors(&value, &prior_part(&value));
        for family in &value.families {
            compare_writer_errors(family, &prior_family(family));
        }
    }

    #[derive(Default)]
    struct Count {
        parts: usize,
        families: usize,
        leaf: usize,
    }

    impl Write for Count {
        fn write_str(&mut self, text: &str) -> fmt::Result {
            self.parts += text.matches("ConvexPart").count();
            self.families += text.matches("QuantifiedFamily").count();
            self.leaf += text.matches("sentinel-leaf").count();
            Ok(())
        }
    }

    fn deep_part(depth: usize) -> ConvexPart {
        let mut value = part(vec![QuantifiedFamily {
            path: vec!["sentinel-leaf".into()],
            each: false,
            parts: vec![],
        }]);
        for level in 0..depth {
            let mut parts = vec![value];
            if level.is_multiple_of(2) {
                parts.push(part(vec![]));
            }
            value = part(vec![QuantifiedFamily {
                path: vec!["nested".into()],
                each: level.is_multiple_of(2),
                parts,
            }]);
        }
        value
    }

    #[test]
    #[trace("FR-356-AC-14")]
    fn actual_guard_part_and_family_owners_format_and_drop_on_a_small_stack() {
        crate::small_stack::on_small_stack(|| {
            const DEPTH: usize = 100_000;
            let value = deep_part(DEPTH);
            let mut sink = Count::default();
            write!(&mut sink, "{value:?}").expect("counting formatter");
            assert_eq!(sink.parts, DEPTH + 1 + DEPTH / 2);
            assert_eq!(sink.families, DEPTH + 1);
            assert_eq!(sink.leaf, 1);
            drop(value);
            let family = QuantifiedFamily {
                path: vec!["root".into()],
                each: true,
                parts: vec![deep_part(DEPTH)],
            };
            let mut family_sink = Count::default();
            write!(&mut family_sink, "{family:?}").expect("counting formatter");
            assert_eq!(family_sink.parts, sink.parts);
            assert_eq!(family_sink.families, sink.families + 1);
            assert_eq!(family_sink.leaf, 1);
            drop(family);
        });
    }
}
