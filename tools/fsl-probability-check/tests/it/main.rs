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
