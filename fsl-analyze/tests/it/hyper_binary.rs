// SPDX-License-Identifier: AGPL-3.0-or-later
//! hyper integration tests.

#[path = "../support/claims.rs"]
pub mod claims;
#[path = "../support/world.rs"]
mod shared_world;
#[path = "../support/route.rs"]
mod route;

mod analyze_cli_support;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
#[path = "../support/counter.rs"]
mod counter;
mod fill;
mod finite_hyper_request;
mod fixture_ids;
mod graph_world;
mod hyper_closed;
mod hyper_lowering;
mod hyper_object_free;
mod hyper_parameters;
mod hyper_projected_support;
mod hyper_reductions;
mod hyper_replay;
mod hyper_settle;
mod hyper_single;
mod hyper_support;
mod hyper_swap;
mod hyper_ue6;
mod hyper_wire;
mod hyper_witness;
mod hyper_world;
#[path = "../support/letters.rs"]
mod letters;
mod litmus;
mod package_hyper_analysis;
mod package_hyper_match;
mod package_hyper_models;
mod relation_claims_support;
