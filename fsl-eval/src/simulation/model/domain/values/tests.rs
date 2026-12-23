// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded construction of numbers, text and copies.

use filament_eval::StorageLimits;
use filament_exact::{
    Bounds, Cancel, CancelCause, Integer, NonZeroInteger, Stop, TextProfile, TextType, Value,
    ValueLimits,
};
use ix_trace_rs::trace;

use super::{admit_text_value, Values};
use crate::context::{EvalContext, StorageSettings};
use crate::simulation::model::{ModelKeyError, ModelKeyExpansionError};

pub(in crate::simulation::model) const SETTINGS: StorageSettings = StorageSettings {
    builder: "storage.builder_bytes",
    pending: "storage.pending_bytes",
};

/// Value limits wide enough for every fixture of the model tests.
pub(in crate::simulation::model) fn roomy_bounds(cancel: Cancel) -> Bounds {
    Bounds::new(
        ValueLimits {
            integer_bits: 100_000,
            decimal_digits: 100_000,
            scale_expansion: 100_000,
            text_input_bytes: 100_000,
            text_scalars: 100_000,
            normalized_scalars: 100_000,
            unit_edges: 1_000,
            value_occurrences: 100_000,
        },
        cancel,
    )
}

/// Storage bounds of `bytes` for both owners.
pub(in crate::simulation::model) fn storage(bytes: u64) -> StorageLimits {
    StorageLimits {
        pending_bytes: bytes,
        builder_bytes: bytes,
    }
}

pub(in crate::simulation::model) fn context(bounds: &Bounds) -> EvalContext<'_> {
    EvalContext::route_root(bounds, storage(1 << 30), SETTINGS)
}

fn integer(text: &str, values: &mut Values<'_>) -> Integer {
    let parsed = Integer::parse_canonical(text, values.bounds(), values.budget());
    values.bounded(parsed).expect("a canonical integer")
}

#[test]
#[trace("FR-226-AC-13")]
fn integer_arithmetic_is_exact() {
    let bounds = roomy_bounds(Cancel::new());
    let ctx = context(&bounds);
    let mut values = Values::new(&ctx);
    let left = integer("123456789012345678901234567890", &mut values);
    let right = integer("987654321", &mut values);
    let sum = values.integer_add(&left, &right).expect("sum");
    let text = values.integer_text(&sum).expect("text");
    assert_eq!(text, "123456789012345678902222222211");
    let difference = values.integer_sub(&right, &left).expect("difference");
    assert!(difference.is_negative());
    let magnitude = values.integer_abs(&difference).expect("magnitude");
    assert_eq!(
        values.integer_text(&magnitude).expect("text"),
        "123456789012345678900246913569"
    );
    let product = values.integer_mul(&right, &right).expect("product");
    assert_eq!(
        values.integer_text(&product).expect("text"),
        "975461057789971041"
    );
    let power = values
        .integer_pow(&Integer::from(3_u64), &Integer::from(40_u64))
        .expect("power");
    assert_eq!(
        values.integer_text(&power).expect("text"),
        "12157665459056928801"
    );
    assert!(values.stopped.is_none());
}

#[test]
#[trace("FR-226-AC-13")]
fn integer_order_and_floor_division_follow_the_kernel() {
    let bounds = roomy_bounds(Cancel::new());
    let ctx = context(&bounds);
    let mut values = Values::new(&ctx);
    let seven = Integer::from(7_u64);
    let two = Integer::from(2_u64);
    assert_eq!(
        values.integer_order(&two, &seven),
        Some(std::cmp::Ordering::Less)
    );
    assert_eq!(
        values.integer_order(&seven, &two),
        Some(std::cmp::Ordering::Greater)
    );
    assert_eq!(
        values.integer_order(&seven, &seven),
        Some(std::cmp::Ordering::Equal)
    );
    let divisor = NonZeroInteger::try_from(&two).expect("a nonzero divisor");
    let negative = Integer::from(-7_i64);
    let (quotient, remainder) = values
        .integer_div_mod_floor(&negative, divisor)
        .expect("floor division");
    assert_eq!(quotient.to_u64(), None);
    assert!(quotient.is_negative());
    assert_eq!(remainder.to_u64(), Some(1));
}

#[test]
#[trace("FR-226-AC-13")]
fn index_integer_spells_every_width() {
    let bounds = roomy_bounds(Cancel::new());
    let ctx = context(&bounds);
    let mut values = Values::new(&ctx);
    assert_eq!(values.index_integer(0).and_then(|n| n.to_u64()), Some(0));
    let wide = values.index_integer(u128::MAX).expect("a wide index");
    assert_eq!(
        values.integer_text(&wide).expect("text"),
        "340282366920938463463374607431768211455"
    );
    assert_eq!(values.count_u128(&wide), Some(u128::MAX));
}

#[test]
#[trace("FR-226-AC-13")]
fn text_is_copied_and_grown_through_the_builder_bound() {
    let bounds = roomy_bounds(Cancel::new());
    let ctx = context(&bounds);
    let mut values = Values::new(&ctx);
    let copied = values.text("abc").expect("a copy");
    assert_eq!(copied, "abc");
    let mut grown = String::new();
    for character in ['a', 'é', '\u{1F600}'] {
        values.push_char(&mut grown, character).expect("room");
    }
    assert_eq!(grown, "aé\u{1F600}");
    assert_eq!(
        values.formatted(format_args!("{}-{}", 1, "x")).as_deref(),
        Some("1-x")
    );
}

#[test]
#[trace("FR-226-AC-13", "FR-226-AC-16")]
fn a_storage_bound_refusal_keeps_the_kernel_stop() {
    let bounds = roomy_bounds(Cancel::new());
    let ctx = EvalContext::route_root(&bounds, storage(8), SETTINGS);
    let mut values = Values::new(&ctx);
    assert_eq!(values.text("0123456789"), None);
    let Some(ModelKeyExpansionError::Key(ModelKeyError::Stopped(stop))) = values.stopped.take()
    else {
        panic!("the storage stop is kept as it arose");
    };
    assert_eq!(
        stop.cause,
        fsl_foundation::stop_record::StopCause::StorageLimit
    );
}

#[test]
#[trace("FR-226-AC-13", "FR-226-AC-16")]
fn a_cancellation_is_kept_and_stops_every_later_step() {
    let cancel = Cancel::new();
    let bounds = roomy_bounds(cancel.clone());
    let ctx = context(&bounds);
    let mut values = Values::new(&ctx);
    assert!(values.text("a").is_some());
    cancel.cancel(CancelCause::Requested);
    assert_eq!(values.text("b"), None);
    assert!(matches!(
        &values.stopped,
        Some(ModelKeyExpansionError::Key(ModelKeyError::Stopped(stop)))
            if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
    ));
    assert_eq!(values.text("c"), None);
}

#[test]
#[trace("FR-226-AC-13", "FR-226-AC-16")]
fn text_outside_its_type_is_absence_and_a_stop_is_not() {
    let kind = TextType::new(0, 2, TextProfile::UnicodeScalars).expect("a text type");
    let cancel = Cancel::new();
    let bounds = roomy_bounds(cancel.clone());
    let ctx = context(&bounds);
    let fits = admit_text_value(&kind, "ab", ctx.bounds(), ctx.builder()).expect("no stop");
    assert!(matches!(fits, Some(Value::Text(_))));
    let outside = admit_text_value(&kind, "abc", ctx.bounds(), ctx.builder()).expect("no stop");
    assert!(outside.is_none());
    cancel.cancel(CancelCause::Requested);
    assert!(matches!(
        admit_text_value(&kind, "ab", ctx.bounds(), ctx.builder()),
        Err(Stop::Cancelled { .. })
    ));
}

#[test]
#[trace("FR-226-AC-13")]
fn copies_preserve_the_original_value() {
    let bounds = roomy_bounds(Cancel::new());
    let ctx = context(&bounds);
    let mut values = Values::new(&ctx);
    let original = Value::Integer(integer("-98765432109876543210", &mut values));
    let copied = values.copied_value(&original).expect("a copy");
    // A value's `Debug` names only its kind.
    assert!(matches!(
        filament_exact::member_equal(
            &copied,
            &original,
            &bounds,
            &filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1 << 30),
        ),
        filament_exact::Outcome::Completed(true)
    ));
    let rational = values
        .integral_rational(&Integer::from(9_u64))
        .expect("rational");
    assert_eq!(rational.numerator().to_u64(), Some(9));
    assert_eq!(rational.denominator().to_u64(), Some(1));
}
