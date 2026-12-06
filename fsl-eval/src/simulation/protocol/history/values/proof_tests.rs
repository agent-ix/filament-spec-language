// SPDX-License-Identifier: AGPL-3.0-or-later
//! Component controls over actual native production, retention and proof
//! comparison. These do not substitute for the connected H route controls.

use filament_exact::{
    admit_text, Cancel, CancelCause, CollectionKind, Decimal, Integer, LimitKind, OptionValue,
    Outcome, ScalarLimits, TextPayload, TextProfile, TextType, Value, ValueType,
};
use filament_semantic_value::admission::PathStep;
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget, DiagnosticUsage};
use fsl_foundation::diagnostic::LimitExceeded;
use fsl_foundation::Setting;
use fsl_semantics::model::object_environment::{
    ReferenceOriginLocus, ReferenceOrigins, UnavailableReferenceOrigin,
};
use ix_trace_rs::trace;

use super::super::origins::LogicalOriginRetention;
use super::{BaselineRoots, NativeValues, ProjectionStop, ValueIndex};

fn limits(work: u64) -> ScalarLimits {
    ScalarLimits {
        integer_bits: 100_000,
        decimal_digits: 100_000,
        scale_expansion: 100_000,
        text_input_bytes: 100_000,
        projection_bytes: 100_000,
        text_scalars: 100_000,
        normalized_scalars: 100_000,
        unit_edges: 100_000,
        value_occurrences: 100_000,
        work_units: work,
        result_units: 100_000,
    }
}

fn text(owner: &DiagnosticBudget, spelling: &str) -> Value {
    let payload = TextPayload::from_source_literal("a", spelling);
    let kind = TextType::new(0, 1, TextProfile::UnicodeScalars).expect("native bounds");
    match owner.with_invocation_meter(|meter| admit_text(&payload, &kind, meter)) {
        Outcome::Completed(value) => Value::Text(value),
        _ => panic!("the actual native text producer completes"),
    }
}

#[trace("FR-226-AC-13")]
#[test]
fn proof_keeps_original_literal_decimal_and_option_type_metadata() {
    let request = Cancel::new();
    let owner = DiagnosticBudget::new(1_000_000, limits(1_000_000), &request);
    let mut values = NativeValues::new(&owner);
    let first = values
        .promote(text(&owner, r#""\u0061""#))
        .expect("native text");
    let same = values
        .promote(text(&owner, r#""\u0061""#))
        .expect("native text");
    let spelling = values.promote(text(&owner, r#""a""#)).expect("native text");
    let before = values.values[first.0]
        .as_ref()
        .expect("original root")
        .as_ref();
    let Value::Text(before) = before else {
        panic!("native text")
    };
    let payload = before.payload().as_str().as_ptr();
    assert!(values.proof_equal(first, same).expect("same original data"));
    assert!(!values
        .proof_equal(first, spelling)
        .expect("different literal provenance"));
    let Value::Text(after) = values.value(first).expect("borrow").expect("live root") else {
        panic!("native text")
    };
    assert_eq!(
        after.payload().as_str().as_ptr(),
        payload,
        "comparison changes no payload"
    );
    let raw = values
        .promote(Value::Decimal(Decimal::new(Integer::from(1200_i64), 2)))
        .expect("decimal");
    let canonical = values
        .promote(Value::Decimal(Decimal::new(Integer::from(12_i64), 0)))
        .expect("decimal");
    assert!(!values
        .proof_equal(raw, canonical)
        .expect("authored decimal data stays distinct"));
    let boolean = values
        .promote(OptionValue::none(ValueType::Boolean))
        .expect("native option");
    let integer = values
        .promote(OptionValue::none(ValueType::Integer))
        .expect("native option");
    assert!(!values
        .proof_equal(boolean, integer)
        .expect("absent values retain actual payload type"));
}

fn origins(kind: CollectionKind) -> ReferenceOrigins {
    ReferenceOrigins::from_parts(
        Vec::new(),
        vec![UnavailableReferenceOrigin {
            path: vec![PathStep::Index(0)],
            collection: kind,
        }],
    )
}

#[trace("FR-226-AC-13")]
#[test]
fn proof_compares_distinct_original_origin_backings_views_and_loci() {
    let request = Cancel::new();
    let owner = DiagnosticBudget::new(1_000_000, limits(1_000_000), &request);
    let mut values = NativeValues::new(&owner);
    let mut retained = LogicalOriginRetention::new(&owner);
    let left = origins(CollectionKind::Set).with_locus(ReferenceOriginLocus::Result);
    let equal = origins(CollectionKind::Set).with_locus(ReferenceOriginLocus::Result);
    let locus =
        origins(CollectionKind::Set).with_locus(ReferenceOriginLocus::Parameter("p".into()));
    let kind = origins(CollectionKind::Bag).with_locus(ReferenceOriginLocus::Result);
    let selected = left.select(&PathStep::Index(0));
    for value in [&left, &equal, &locus, &kind, &selected] {
        retained
            .retain(value, &mut values)
            .expect("actual origin storage retained");
    }
    assert!(retained
        .proof_equal(&left, &equal, &mut values)
        .expect("equal data in separate backings"));
    assert!(!retained
        .proof_equal(&left, &locus, &mut values)
        .expect("original locus"));
    assert!(!retained
        .proof_equal(&left, &kind, &mut values)
        .expect("original unavailable kind"));
    assert!(!retained
        .proof_equal(&left, &selected, &mut values)
        .expect("original selected prefix"));
    assert_eq!(left.prefix_count(), 1);
    assert_eq!(selected.unavailable_selection(), Some(CollectionKind::Set));
}

fn probe(
    retained: u64,
    work: u64,
) -> (
    Result<bool, ProjectionStop>,
    DiagnosticUsage,
    DiagnosticUsage,
) {
    let request = Cancel::new();
    let owner = DiagnosticBudget::new(retained, limits(work), &request);
    let mut values = NativeValues::new(&owner);
    let left = values
        .promote(OptionValue::none(ValueType::Boolean))
        .expect("setup fits the independently measured grant");
    let right = values
        .promote(OptionValue::none(ValueType::Boolean))
        .expect("setup fits the independently measured grant");
    let before = owner.usage();
    let result = values.proof_equal(left, right);
    (result, before, owner.usage())
}

#[trace("FR-226-AC-13")]
#[test]
fn proof_comparison_obeys_its_actual_retained_and_work_boundaries() {
    let (result, before, total) = probe(1_000_000, 1_000_000);
    assert!(result.expect("funded native comparison"));
    assert!(total.retained_bytes > before.retained_bytes + 1);
    assert!(total.work_units > before.work_units + 1);
    let n = total.retained_bytes;
    let (denied, _, usage) = probe(n - 1, 1_000_000);
    assert!(
        matches!(denied, Err(ProjectionStop::Owned(BudgetStop::Limit(stop)))
        if stop == LimitExceeded::new(Setting::AnalysisRetainedBytes, n - 1, u128::from(n)))
    );
    assert!(usage.retained_bytes < n);
    for bound in [n, n + 1] {
        assert!(probe(bound, 1_000_000)
            .0
            .expect("exact native retained boundary"));
    }
    let n = total.work_units;
    assert!(matches!(probe(1_000_000, n - 1).0,
        Err(ProjectionStop::Owned(BudgetStop::Accounting(record)))
            if record.limit_kind == LimitKind::WorkUnits && record.limit == n - 1));
    for bound in [n, n + 1] {
        assert!(probe(1_000_000, bound)
            .0
            .expect("exact native work boundary"));
    }
}

#[trace("FR-226-AC-13")]
#[test]
fn proof_preserves_cancellation_and_rejects_collected_or_foreign_roots() {
    let request = Cancel::new();
    let owner = DiagnosticBudget::new(1_000_000, limits(1_000_000), &request);
    let mut values = NativeValues::new(&owner);
    let mut origins = LogicalOriginRetention::new(&owner);
    let keep = values
        .promote(Value::Boolean(true))
        .expect("live native root");
    let dead = values
        .promote(Value::Boolean(false))
        .expect("native root before collection");
    let baseline = BaselineRoots {
        contracts: &[],
        references: &[],
        enum_members: &[],
        origin_indices: &[],
        states: &[],
        origin_environments: &[],
        origin_writes: &[],
        fields: &[],
        values: &[],
        types: &[],
        nodes: &[],
        origins: &[],
    };
    values
        .collect(&[keep], &[], &baseline, &mut origins)
        .expect("actual funded collection");
    assert!(matches!(
        values.proof_equal(dead, dead),
        Err(ProjectionStop::Fault(_))
    ));
    assert!(matches!(
        values.proof_equal(ValueIndex(usize::MAX), keep),
        Err(ProjectionStop::Fault(_))
    ));
    owner.cancel(CancelCause::Requested);
    assert!(matches!(
        values.proof_equal(keep, keep),
        Err(ProjectionStop::Owned(BudgetStop::Cancelled(
            CancelCause::Requested
        )))
    ));
    assert!(
        request.cause().is_none(),
        "diagnostic stop does not trip the request token"
    );
}

/// Qualified native unavailable-sequence markers remain actual inline data;
/// payload-sharing shortcuts never equate them to a readable scalar.
#[trace("FR-226-AC-13")]
#[test]
fn proof_keeps_native_sequence_marker_distinct_from_readable_data() {
    let owner = DiagnosticBudget::new(65536, limits(4096), &Cancel::new());
    let mut values = NativeValues::new(&owner);
    let first = values
        .promote(Value::UnavailableSequenceOccurrence)
        .expect("original marker");
    let copied = values
        .copy_from(&Value::UnavailableSequenceOccurrence)
        .expect("original marker copy");
    let readable = values
        .promote(Value::Boolean(false))
        .expect("readable native datum");
    assert!(values
        .proof_equal(first, copied)
        .expect("same original inline marker"));
    assert!(!values
        .proof_equal(first, readable)
        .expect("distinct actual native kinds"));
    assert!(matches!(
        values.value(first).expect("borrow").expect("original root"),
        Value::UnavailableSequenceOccurrence
    ));
}
