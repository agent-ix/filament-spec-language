// SPDX-License-Identifier: AGPL-3.0-or-later
#![forbid(unsafe_code)]
mod bounded;
mod launcher;
mod source_substitution;
mod cyclic;
#[path = "../../../../fsl-analyze/tests/it/provider_schema_support.rs"]
mod provider_schema_support;
#[path = "../../../../tests/support/published_fspec.rs"]
mod published_fspec;
mod reward;
mod roundtrip;
mod state_predicate;

mod cyclic_reward;

mod cyclic_mdp;

mod bounded_fair;
mod cyclic_mdp_reward;

mod certificate_kinds;

mod delay_long_run;
mod timed_product;

mod on_each;
mod undefined_on_each;

mod fair_mdp;
mod routes;
mod value_bounds;

pub(crate) fn fixture_rational(numerator: i64, denominator: i64) -> filament_exact::Rational {
    let bounds = filament_exact::Bounds::new(
        filament_exact::ValueLimits {
            integer_bits: 65_536,
            decimal_digits: 65_536,
            scale_expansion: 65_536,
            text_input_bytes: 1_048_576,
            text_scalars: 1_048_576,
            normalized_scalars: 18_874_368,
            unit_edges: 65_536,
            value_occurrences: 1_000_000,
        },
        filament_exact::Cancel::new(),
    );
    let storage = filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1 << 20);
    filament_exact::Rational::from_parts(
        &filament_exact::Integer::from(numerator),
        &filament_exact::Integer::from(denominator),
        &bounds,
        &storage,
    )
    .expect("bounded rational fixture")
}

pub(crate) fn fixture_rational_order(
    left: &filament_exact::Rational,
    right: &filament_exact::Rational,
    operator: filament_exact::numeric::OrderingOperator,
) -> filament_exact::Outcome<bool> {
    let bounds = filament_exact::Bounds::new(
        filament_exact::ValueLimits {
            integer_bits: 65_536,
            decimal_digits: 65_536,
            scale_expansion: 65_536,
            text_input_bytes: 1_048_576,
            text_scalars: 1_048_576,
            normalized_scalars: 18_874_368,
            unit_edges: 65_536,
            value_occurrences: 1_000_000,
        },
        filament_exact::Cancel::new(),
    );
    let storage = filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1 << 20);
    filament_exact::order_numbers(
        operator,
        filament_exact::OrderedOperands::Rationals(left, right),
        &bounds,
        &storage,
    )
}
