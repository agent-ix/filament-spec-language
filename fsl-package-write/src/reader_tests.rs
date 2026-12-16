// SPDX-License-Identifier: AGPL-3.0-or-later

mod bare;
mod occurrence_source;
mod bare_units;
mod source_enum_catalog;
mod verification_plan_structural;
mod timed_model_writer;

mod projection_order_tests;

#[path = "reader_tests/rational_tests.rs"]
mod rational_tests;

#[path = "reader_tests/location_tests.rs"]
mod location_tests;

#[path = "reader_tests/equality_precheck_tests.rs"]
mod equality_precheck_tests;
pub(crate) use equality_precheck_tests::tests::assert_paid_precheck;
