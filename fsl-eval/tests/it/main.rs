// SPDX-License-Identifier: AGPL-3.0-or-later
//! `fsl-eval`'s integration tests of values, numerics, collections, equality
//! and calls. The other areas have their own binaries beside this one:
//! `qualification.rs`, `temporal.rs`, `model.rs` and `protocol.rs`. All use
//! only ADR-011 §6.1 layer 5 and the layers below it.

#[allow(
    dead_code,
    unused_imports,
    reason = "this binary uses part of the shared support"
)]
pub(crate) mod support;

/// The package name test fixtures assemble under.
const TEST_PACKAGE_NAME: &str = "fsl-eval-integration-tests";

#[macro_use]
#[path = "support/cause_assertions.rs"]
mod cause_assertions;

mod absent_literal;
mod accounting_boundaries;
mod call_verdicts;
mod canonical_node_probe;
mod checked_package_call;
mod clause_read_paths;
mod collection_algebra;
mod collection_queries;
mod composite_values;
mod compound_conversion_frame;
mod decimal_source_forms;
mod division_law_run;
mod duplicate_preserving_queries;
mod enumeration_findings;
mod equality_matrix;
mod evaluation_ignores_display_strings;
mod evaluation_rulings;
mod evaluator_closure_cases;
mod family_sums;
mod float_callables;
mod float_rounding;
mod ieee_node_charges;
mod ieee_ordering_route_parity;
mod int_arithmetic_expected_type;
mod kernel_refusal_payloads;
mod mltl_differential;
mod narrowing_conversions;
mod native_literals;
mod native_scalar_equality;
mod native_scalars;
mod option_values;
mod parallel_exploration;
mod quantity_class_convert;
mod quantity_literals;
mod quantity_negation;
mod quantity_power;
mod removal_filter_decrease;
mod stack_safe_value;
mod text_size;
mod text_to_number;
mod total_functions;
mod typed_value_differential;
mod unbounded_set_call;
mod union_value_profile;
mod unit_diagnostic_vectors;
mod value_properties;
mod variant_fields;
