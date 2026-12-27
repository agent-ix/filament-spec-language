// SPDX-License-Identifier: AGPL-3.0-or-later
//! The ADR-005 coverage census, independent of installed-tool qualification.

use crate::rule::RuleKind;

/// The distinct shape rows in the published proof coverage matrix.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[repr(u8)]
pub enum ShapeFamily {
    /// S01.
    Boolean,
    /// S02.
    BoundedInteger,
    /// S03.
    MathematicalInteger,
    /// S04.
    Rational,
    /// S05.
    Decimal,
    /// S06.
    Float,
    /// S07.
    Quantity,
    /// S08.
    Text,
    /// S09.
    Bytes,
    /// S10.
    Json,
    /// S11.
    Uuid,
    /// S12.
    Timestamp,
    /// S13.
    ClockReference,
    /// S14.
    Enum,
    /// S15.
    Option,
    /// S16.
    Record,
    /// S17.
    Tuple,
    /// S18.
    Union,
    /// S19.
    Sequence,
    /// S20.
    Set,
    /// S21.
    Bag,
    /// S22.
    OrderedSet,
    /// S23.
    Map,
    /// S24.
    Reference,
    /// S25.
    Population,
    /// S26.
    Nesting,
}

impl ShapeFamily {
    /// All rows in ADR order, including the recursive shape traversal policy.
    pub const ALL: [Self; 26] = [
        Self::Boolean,
        Self::BoundedInteger,
        Self::MathematicalInteger,
        Self::Rational,
        Self::Decimal,
        Self::Float,
        Self::Quantity,
        Self::Text,
        Self::Bytes,
        Self::Json,
        Self::Uuid,
        Self::Timestamp,
        Self::ClockReference,
        Self::Enum,
        Self::Option,
        Self::Record,
        Self::Tuple,
        Self::Union,
        Self::Sequence,
        Self::Set,
        Self::Bag,
        Self::OrderedSet,
        Self::Map,
        Self::Reference,
        Self::Population,
        Self::Nesting,
    ];

    /// The one-based published shape number.
    pub const fn ordinal(self) -> u8 {
        self as u8 + 1
    }
}

/// A checked proof target in matrix order.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ProofTool {
    /// Finite executable checking or bounded search.
    Kani,
    /// Universal Rust verification.
    Verus,
    /// Checked model proof.
    Lean,
}

impl ProofTool {
    /// All tools in ADR order.
    pub const ALL: [Self; 3] = [Self::Kani, Self::Verus, Self::Lean];
}

/// One obligation to account for in the coverage manifest.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct CoverageKey {
    /// The semantic shape.
    pub shape: ShapeFamily,
    /// The original proof rule.
    pub rule: RuleKind,
    /// The selected target.
    pub tool: ProofTool,
}

/// The generated 26 × 17 × 3 inventory. A key does not confer qualification.
pub fn coverage_keys() -> impl Iterator<Item = CoverageKey> {
    ShapeFamily::ALL.into_iter().flat_map(|shape| {
        RuleKind::ALL.into_iter().flat_map(move |rule| {
            ProofTool::ALL
                .into_iter()
                .map(move |tool| CoverageKey { shape, rule, tool })
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::collections::BTreeSet;

    #[test]
    #[trace("FSpec-FR-840-AC-5")]
    fn coverage_contains_each_shape_rule_and_tool_exactly_once() {
        let keys: Vec<_> = coverage_keys().collect();
        assert_eq!(keys.len(), 442 * 3);
        assert_eq!(
            keys.iter().copied().collect::<BTreeSet<_>>().len(),
            keys.len()
        );
        for (position, key) in keys.into_iter().enumerate() {
            assert_eq!(usize::from(key.shape.ordinal()), position / 51 + 1);
            assert_eq!(usize::from(key.rule.ordinal()), position % 51 / 3 + 1);
            assert_eq!(key.tool, ProofTool::ALL[position % 3]);
        }
    }
}
