// SPDX-License-Identifier: AGPL-3.0-or-later
//! Integration test entry point for replay plan certificate checks.

mod package_clock_preflight;
mod plan_certificate;
#[path = "../../../tests/support/plan_counter_subject.rs"]
mod plan_counter_subject;
mod plan_policy_routes;
#[path = "../../../tests/support/refinement_cas.rs"]
mod refinement_fixture;
