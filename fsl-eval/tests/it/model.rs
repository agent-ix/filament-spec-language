// SPDX-License-Identifier: AGPL-3.0-or-later
//! `fsl-eval`'s integration tests of model evaluation: model simulation,
//! queries, relationships, refinement populations and source objects.

#[path = "../../../tests/support/ring_queue.rs"]
pub(crate) mod ring_queue;
#[allow(
    dead_code,
    unused_imports,
    reason = "this binary uses part of the shared support"
)]
pub(crate) mod support;
pub(crate) use support::kernel;

/// The package name test fixtures assemble under.
const TEST_PACKAGE_NAME: &str = "fsl-eval-integration-tests";

#[macro_use]
#[path = "support/cause_assertions.rs"]
mod cause_assertions;

mod child_composite;
mod clock_reference_v2;
mod deep_values;
mod dispatch_calls;
mod finite_simulation;
mod inherited_attributes;
mod model_based_tests;
mod model_operation_coverage;
mod model_operations;
mod model_reference_queries;
mod model_simulation;
mod named_population;
mod package_binder_names;
mod protocol_reference;
mod reference_adapter;
mod refinement_populations;
mod refinement_row_clock_places;
mod relationship_navigation;
mod relationship_reachability;
mod source_call;
mod source_clock_scope;
mod source_object_probabilistic;
mod source_objects;
mod source_operation_origins;
mod stack_safe_domain;
mod state_model_family;
mod weighted_sampler;
