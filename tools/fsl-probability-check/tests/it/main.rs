// SPDX-License-Identifier: AGPL-3.0-or-later
#![forbid(unsafe_code)]

pub(crate) fn fixture_compare_rationals(
    left: &filament_exact::Rational,
    right: &filament_exact::Rational,
) -> filament_exact::Outcome<std::cmp::Ordering> {
    let cancel = filament_exact::Cancel::new();
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay::CallerLimits::default().value,
        &cancel,
    );
    let context = fsl_replay_spine::route::route_ctx(
        &bounds,
        filament_eval::StorageLimits {
            pending_bytes: 1 << 28,
            builder_bytes: 1 << 28,
        },
    );
    let operands = filament_exact::OrderedOperands::Rationals(left, right);
    match filament_exact::order_numbers(
        filament_exact::OrderingOperator::Less,
        operands,
        context.bounds(),
        context.builder(),
    ) {
        filament_exact::Outcome::Stopped(stop) => filament_exact::Outcome::Stopped(stop),
        filament_exact::Outcome::Completed(true) => {
            filament_exact::Outcome::Completed(std::cmp::Ordering::Less)
        }
        filament_exact::Outcome::Completed(false) => {
            match filament_exact::order_numbers(
                filament_exact::OrderingOperator::Greater,
                operands,
                context.bounds(),
                context.builder(),
            ) {
                filament_exact::Outcome::Stopped(stop) => {
                    filament_exact::Outcome::Stopped(stop)
                }
                filament_exact::Outcome::Completed(true) => {
                    filament_exact::Outcome::Completed(std::cmp::Ordering::Greater)
                }
                filament_exact::Outcome::Completed(false) => {
                    filament_exact::Outcome::Completed(std::cmp::Ordering::Equal)
                }
            }
        }
    }
}

pub(crate) fn fixture_copy_rational(value: &filament_exact::Rational) -> filament_exact::Rational {
    let cancel = filament_exact::Cancel::new();
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay::CallerLimits::default().value,
        &cancel,
    );
    let context = fsl_replay_spine::route::route_ctx(
        &bounds,
        filament_eval::StorageLimits {
            pending_bytes: 1 << 28,
            builder_bytes: 1 << 28,
        },
    );
    filament_exact::Rational::from_parts(
        value.numerator(),
        value.denominator(),
        context.bounds(),
        context.builder(),
    )
    .expect("the fixture rational copy fits the bounded context")
}

pub(crate) fn fixture_integer_text(value: &filament_exact::Integer) -> String {
    let cancel = filament_exact::Cancel::new();
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay::CallerLimits::default().value,
        &cancel,
    );
    let context = fsl_replay_spine::route::route_ctx(
        &bounds,
        filament_eval::StorageLimits {
            pending_bytes: 1 << 28,
            builder_bytes: 1 << 28,
        },
    );
    value
        .to_decimal_text(context.bounds(), context.builder())
        .expect("the small fixture integer text fits the bounded context")
        .to_string()
}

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
    operator: filament_exact::OrderingOperator,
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
