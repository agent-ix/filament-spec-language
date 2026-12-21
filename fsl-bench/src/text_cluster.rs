// SPDX-License-Identifier: AGPL-3.0-or-later
//! A Text-reachable recursive cluster, for the cost of FR-093's
//! text-leaf walk. Kept apart from [`crate::check`], whose generators are
//! MP-002's protected apparatus.
//!
//! `n` records `R0` .. `R{n-1}`, each holding a required
//! `label: Text[0, 8; nfc]` and an optional field of every other record,
//! and one function `eq(a: R0, b: R0): Boolean { a = b }`. The structural
//! equality's leaf list (FR-093 "Text leaves") holds one leaf per simple
//! path through the cluster, on the order of `(n - 1)!` leaves.
//!
//! [`deep_wide`] is the long-path shape: few enough leaves
//! for the node ceiling, but each under a long path of long field names.

use filament_exact::{NodeKey, PathSegment, Presence, TextProfile, TextType, ValueType};
use filament_semantic_value::declaration::{
    CompositeDeclaration, CompositeShape, FieldDeclaration, TypeEnvironment,
};
use fsl_forms::{BinaryOperator, BuiltinType, Expression, FunctionDeclaration, TypeForm};
use fsl_semantics::check::PackageDeclarations;

use crate::check::source;

const SPAN: fsl_foundation::Span = fsl_foundation::Span { start: 0, end: 0 };

/// The caller's handle for record `R{index}`: a structural key under the
/// bench package. `check` re-keys every declared record (FR-092).
fn handle(
    index: usize,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> NodeKey {
    NodeKey::construct(
        "fsl-bench".to_owned(),
        vec![PathSegment::Text(format!("R{index}"))],
        0,
        bounds,
        storage,
    )
    .expect("a bench record key is well formed")
}

fn record(
    index: usize,
    records: usize,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> CompositeDeclaration {
    let label = TextType::new(0, 8, TextProfile::Nfc).expect("a valid text type");
    let mut fields = vec![FieldDeclaration::new(
        "label",
        ValueType::Text(label),
        Presence::Required,
    )];
    fields.extend((0..records).filter(|other| *other != index).map(|other| {
        FieldDeclaration::new(
            format!("r{other}"),
            ValueType::Composite(handle(other, bounds, storage)),
            Presence::Optional,
        )
    }));
    CompositeDeclaration::new(
        handle(index, bounds, storage),
        format!("R{index}"),
        CompositeShape::Record(fields),
    )
}

/// `records` mutually referencing, Text-reachable records and one
/// structural equality over `R0`.
pub fn text_cluster(records: usize) -> PackageDeclarations {
    let bounds = crate::route::bounds(crate::world::AMPLE);
    let storage = crate::route::builder();
    let declarations: Vec<_> = (0..records)
        .map(|index| record(index, records, &bounds, &storage))
        .collect();
    equality_package(declarations, "R0", &bounds, &storage)
}

/// The review's deep-and-wide chain length.
pub const DEEP_WIDE_CHAIN: usize = 46;

/// The review's deep-and-wide tree depth: `2^16` = 65,536 text leaves.
pub const DEEP_WIDE_LEVELS: usize = 17;

/// A `chain`-record chain `C0 .. C{chain-1}` of optional fields into a
/// binary tree `T0 .. T{levels-1}` of optional fields, whose last level
/// holds one text field, every field name `name_bytes` long, and one
/// structural equality over `C0`: `2^(levels - 1)` text leaves, each under
/// a path of `2 * (chain + levels - 1) + 1` segments.
///
/// # Panics
///
/// Panics when `name_bytes` is zero, or when FR-143 refuses the records,
/// which a harness defect alone causes.
pub fn deep_wide(chain: usize, levels: usize, name_bytes: usize) -> PackageDeclarations {
    assert!(name_bytes > 0, "a field name is at least one byte");
    let bounds = crate::route::bounds(crate::world::AMPLE);
    let storage = crate::route::builder();
    let name = |tag: char| format!("{tag}{}", "x".repeat(name_bytes - 1));
    let optional = |field: String, to: usize| {
        FieldDeclaration::new(
            field,
            ValueType::Composite(handle(to, &bounds, &storage)),
            Presence::Optional,
        )
    };
    let mut declarations: Vec<CompositeDeclaration> = (0..chain)
        .map(|at| {
            CompositeDeclaration::new(
                handle(at, &bounds, &storage),
                format!("C{at}"),
                CompositeShape::Record(vec![optional(name('c'), at + 1)]),
            )
        })
        .collect();
    declarations.extend((0..levels).map(|level| {
        let at = chain + level;
        let fields = if level + 1 < levels {
            vec![optional(name('l'), at + 1), optional(name('r'), at + 1)]
        } else {
            let label = TextType::new(0, 8, TextProfile::Nfc).expect("a valid text type");
            vec![FieldDeclaration::new(
                name('t'),
                ValueType::Text(label),
                Presence::Required,
            )]
        };
        CompositeDeclaration::new(
            handle(at, &bounds, &storage),
            format!("T{level}"),
            CompositeShape::Record(fields),
        )
    }));
    equality_package(declarations, "C0", &bounds, &storage)
}

/// `declarations` and one structural equality over `compared`.
fn equality_package(
    declarations: Vec<CompositeDeclaration>,
    compared: &str,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> PackageDeclarations {
    let operand = || TypeForm::name(compared, SPAN);
    let eq = FunctionDeclaration::new(
        "eq",
        vec![("a".to_owned(), operand()), ("b".to_owned(), operand())],
        TypeForm::builtin(BuiltinType::Boolean, SPAN),
        None,
        Expression::binary(
            BinaryOperator::Equal,
            Expression::name("a".to_owned()),
            Expression::name("b".to_owned()),
        ),
    );
    {
        let mut package_declarations = PackageDeclarations::new(
            source(),
            "fsl-bench",
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        package_declarations.types = TypeEnvironment::bounded(
            [],
            declarations,
            filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
            bounds,
            storage,
        )
        .expect("FR-143 admits the records");
        package_declarations.functions = vec![eq];
        package_declarations
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::check;

    #[test]
    fn a_small_cluster_checks_at_default_limits() {
        assert!(check(text_cluster(3)).is_ok());
    }

    #[test]
    fn a_small_deep_wide_package_checks_at_default_limits() {
        assert!(check(deep_wide(2, 3, 4)).is_ok());
    }
}
