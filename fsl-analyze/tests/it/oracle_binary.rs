// SPDX-License-Identifier: AGPL-3.0-or-later
//! oracle and false-claim integration tests.

#[path = "../support/claims.rs"]
pub mod claims;
#[path = "../support/world.rs"]
mod shared_world;

mod analyze_cli_support;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
#[path = "../support/counter.rs"]
mod counter;
mod false_claim_corpus;
mod false_claim_hyper;
mod false_claim_routes;
mod false_claim_timed;
mod fill;
mod fixture_ids;
mod graph_world;
mod hyper_world;
#[path = "../support/letters.rs"]
mod letters;
mod litmus;
mod native_plan_countercheck;
mod prob_world;
mod reference_model;
#[path = "../support/state_space_catalogue.rs"]
mod state_space_catalogue;
mod state_space_oracle;
#[path = "../support/state_space_oracle.rs"]
mod state_space_oracle_support;
mod timed_oracle;
mod timed_probability_checker;
#[path = "../support/timed_world.rs"]
mod timed_world;
#[path = "../support/units.rs"]
mod units;

use fsl_replay::spine::default_accounting as units_default_accounting;
