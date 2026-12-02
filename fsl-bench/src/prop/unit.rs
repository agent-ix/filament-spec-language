// SPDX-License-Identifier: AGPL-3.0-or-later
//! Typed package-round-trip inputs.
use super::value::{self, TypedExpression};
use proptest::prelude::{BoxedStrategy, Just, Strategy};

/// Typed units use the same independent expression description as value suites.
/// These units select no external model, so package admission needs no library data.
pub fn package_units() -> BoxedStrategy<TypedExpression> {
    value::expressions()
}

/// Bounded payload types admitted by the checker, emitter and strict reader.
///
/// This generator keeps the unit form fixed to a bounded channel payload;
/// the agreement suite supplies the model and protocol scaffolding.
pub fn bounded_channel_payloads() -> BoxedStrategy<&'static str> {
    proptest::prop_oneof![
        Just("Int[0, 5]"),
        Just("Text[0, 8; nfc]"),
        Just("Decimal[-100,100;0,0;nearest-even]"),
        Just("Rational[-100, 100; 1, 1]"),
        Just("Sequence<Boolean>[0, 3]"),
        Just("Set<Boolean>[0, 3]"),
        Just("Bag<Boolean>[0, 3]"),
    ]
    .boxed()
}

/// Names used for generated FIFO channels with a model-owned value-type key.
pub fn fifo_value_key_names() -> BoxedStrategy<String> {
    (0_u8..32)
        .prop_map(|index| format!("Channel{index}"))
        .boxed()
}

/// Positive dividend literals for a protocol capture with an unproved zero divisor.
pub fn unproved_capture_dividends() -> BoxedStrategy<i64> {
    (1_i64..32).boxed()
}

/// Names used for generated static roles bound to a whole model.
pub fn whole_model_role_names() -> BoxedStrategy<String> {
    (0_u8..32)
        .prop_map(|index| format!("WholeModelRole{index}"))
        .boxed()
}
