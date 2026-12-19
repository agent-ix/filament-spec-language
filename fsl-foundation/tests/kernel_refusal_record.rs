// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-428 steps 4 and 5 (FR-096-AC-8): `kernel_refusal_record` builds each
//! kernel value refusal's record from the variant's own target domain or
//! width, spelled as the catalog spells it.
//!
//! The kernel builds domain refusals whose targets sit in shared storage only
//! through its own operations, so the domain spellings are checked through the
//! `spell_*` functions the record calls, over targets built under real
//! bounds.

use std::collections::BTreeMap;

use filament_exact::{
    Bounds, Cancel, DecimalType, IeeeFlag, IeeeWidth, Integer, IntegerInterval, Location, NodeKey,
    Origin, PathSegment, RationalDomain, Refusal, Role, RoundingMode, StorageBudget, StorageClass,
    TextProfile, TextType, UnitId, ValueLimits,
};
use filament_semantic_value::catalog::{CatalogCode, Category};
use fsl_foundation::diagnostic::{
    kernel_refusal_record, spell_decimal, spell_int, spell_rational, unit_spelling, Locus, Spelling,
};
use ix_trace_rs::trace;

fn bounds() -> Bounds {
    Bounds::new(
        ValueLimits {
            integer_bits: 1 << 12,
            decimal_digits: 1 << 12,
            scale_expansion: 1 << 12,
            text_input_bytes: 1 << 16,
            text_scalars: 1 << 16,
            normalized_scalars: 1 << 16,
            unit_edges: 64,
            value_occurrences: 1 << 16,
        },
        Cancel::new(),
    )
}

fn storage() -> StorageBudget {
    StorageBudget::new(StorageClass::Builder, 1 << 22)
}

fn int(value: i64) -> Integer {
    Integer::from(value)
}

fn interval(lower: i64, upper: i64, bounds: &Bounds, storage: &StorageBudget) -> IntegerInterval {
    IntegerInterval::construct(int(lower), int(upper), bounds, storage).expect("interval")
}

fn locus(bounds: &Bounds, storage: &StorageBudget) -> Locus {
    let node = NodeKey::construct(
        "pkg".to_owned(),
        vec![PathSegment::Text("n".into())],
        7,
        bounds,
        storage,
    )
    .expect("node key");
    let role = Role::construct("body".to_owned(), bounds, storage).expect("role");
    let origin = Origin::construct(role, 0, bounds, storage).expect("origin");
    Locus::Occurrence(Location::construct(node, origin, bounds, storage).expect("location"))
}

/// The record of `refusal` at the test locus, its catalog code and cause
/// checked against the refusal's own `code()`/`cause()`, its category and
/// locus, and its fields as `(key, value)` pairs.
fn record(
    refusal: &Refusal,
    code: &'static str,
    cause: &'static str,
) -> Vec<(&'static str, String)> {
    let (bounds, storage) = (bounds(), storage());
    assert_eq!(refusal.code(), Some(code));
    assert_eq!(refusal.cause(), Some(cause));
    let at = locus(&bounds, &storage);
    let record =
        kernel_refusal_record(refusal, Some(at.clone()), &Spelling::new(&bounds, &storage))
            .expect("within bounds")
            .expect("a record");
    assert_eq!(record.code(), CatalogCode::new(code, cause));
    assert_eq!(record.category(), Category::Refusal);
    assert_eq!(record.locus(), Some(&at));
    let fields: &BTreeMap<&'static str, String> = record.fields();
    fields
        .iter()
        .map(|(key, value)| (*key, value.clone()))
        .collect()
}

fn expected(value: &str) -> Vec<(&'static str, String)> {
    vec![("expected", value.to_owned())]
}

/// FR-096-AC-8: each domain's `expected` spelling is the declared target's
/// exact spelling, each bound written as FSpec FR-038 writes an integer.
#[trace("TC-428", "FR-096-AC-8")]
#[test]
fn a_domain_is_spelled_as_the_catalog_spells_it() {
    let (bounds, storage) = (bounds(), storage());
    let spelling = Spelling::new(&bounds, &storage);
    assert_eq!(
        spell_int(&interval(-5, 9, &bounds, &storage), &spelling).unwrap(),
        "Int[-5, 9]"
    );
    let decimal = DecimalType::from_bounds(
        int(-100),
        int(100),
        0,
        2,
        RoundingMode::Exact,
        &bounds,
        &storage,
    )
    .expect("within bounds")
    .expect("a decimal type");
    assert_eq!(
        spell_decimal(&decimal, &spelling).unwrap(),
        "Decimal[-100, 100; 0, 2]"
    );
    let rational = RationalDomain::construct(
        interval(-9, 9, &bounds, &storage),
        interval(1, 9, &bounds, &storage),
        &bounds,
        &storage,
    )
    .expect("rational domain");
    assert_eq!(
        spell_rational(&rational, &spelling).unwrap(),
        "Rational[-9, 9; 1, 9]"
    );
}

/// A unit's spelling carries its complete structural identity: the declared
/// node's key, or each compound factor as `key^exponent`.
#[trace("TC-428", "FR-096-AC-8")]
#[test]
fn a_compound_unit_is_spelled_by_its_full_node_keys() {
    let (bounds, storage) = (bounds(), storage());
    let spelling = Spelling::new(&bounds, &storage);
    for package in ["acme/rpc", "other/rpc"] {
        let key = NodeKey::construct(
            package.to_owned(),
            vec![PathSegment::Text("cm".into())],
            0,
            &bounds,
            &storage,
        )
        .expect("unit key");
        let compound = UnitId::from_compound_terms(vec![(key, int(2))], &bounds, &storage)
            .expect("compound unit");
        assert_eq!(
            unit_spelling(&compound, &spelling).unwrap(),
            format!("{package}:[\"cm\",]:0^2")
        );
    }
}

/// A spelling that exceeds its bound is a stop, never a truncated string.
#[trace("TC-428", "FR-096-AC-8")]
#[test]
fn a_spelling_beyond_its_bound_is_a_stop() {
    let tight = Bounds::new(
        ValueLimits {
            integer_bits: 8,
            decimal_digits: 8,
            scale_expansion: 8,
            text_input_bytes: 8,
            text_scalars: 8,
            normalized_scalars: 8,
            unit_edges: 8,
            value_occurrences: 8,
        },
        Cancel::new(),
    );
    let storage = storage();
    let spelling = Spelling::new(&tight, &storage);
    let wide = Integer::from(i64::MAX);
    assert!(spelling.integer(&wide).is_err());
}

#[trace("TC-428", "FR-096-AC-8")]
#[test]
fn a_text_length_refusal_renders_its_declared_type() {
    assert_eq!(
        record(
            &Refusal::TextLengthOutOfDomain {
                target: TextType::new(1, 8, TextProfile::Nfc).unwrap()
            },
            "text_length_out_of_domain",
            "outside-domain"
        ),
        expected("Text[1, 8; nfc]")
    );
}

/// FR-096-AC-8: the IEEE refusals render widths and the flag set in
/// vocabulary order, joined by `,`.
#[trace("TC-428", "FR-096-AC-8")]
#[test]
fn an_ieee_refusal_renders_widths_and_ordered_flags() {
    // Given in reverse of vocabulary order: the record still orders them.
    let would_be = [IeeeFlag::Inexact, IeeeFlag::Overflow]
        .into_iter()
        .collect();
    assert_eq!(
        record(
            &Refusal::IeeeNotExact {
                target: IeeeWidth::Binary32,
                would_be
            },
            "ieee_not_exact",
            "rounding-required"
        ),
        vec![
            ("expected", "binary32".to_owned()),
            ("flags", "overflow,inexact".to_owned())
        ]
    );
    assert_eq!(
        record(
            &Refusal::IeeeNanPayloadNotRepresentable {
                target: IeeeWidth::Binary32,
                source: IeeeWidth::Binary64
            },
            "ieee_nan_payload_not_representable",
            "payload-exceeds-target"
        ),
        vec![
            ("actual", "binary64".to_owned()),
            ("expected", "binary32".to_owned())
        ]
    );
}

/// FR-096-AC-8: the checked-invariant refusal builds no record.
#[trace("TC-428", "FR-096-AC-8")]
#[test]
fn a_checked_invariant_builds_no_record() {
    let (bounds, storage) = (bounds(), storage());
    let built = kernel_refusal_record(
        &Refusal::CheckedInvariant {
            cause: filament_exact::CheckedInvariantCause::CollectionElementNotAdmitted,
        },
        Some(locus(&bounds, &storage)),
        &Spelling::new(&bounds, &storage),
    );
    assert_eq!(built, Ok(None));
}
