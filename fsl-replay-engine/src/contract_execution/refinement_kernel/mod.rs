// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-owned refinement admission, mapping and judgement.

mod expression;
mod history;
mod liveness;
mod map;
mod package;
mod path;
mod position;
mod protocol_system;
mod read;
mod step;
mod step_view;
mod subject;

pub use history::initial_history;
pub use liveness::{
    abstract_classes, candidate_lasso_has_fair_run,
    candidate_lasso_has_fair_run_with_recurring_edge, AbstractClass,
};
pub use map::map_state;
pub use package::read_package_refinement;
#[cfg(feature = "test-support")]
pub use path::materialize_protocol_path_for_test;
pub use position::physical_clock_block_count;
pub use protocol_system::AbstractProtocolSystem;
pub use read::{
    abstract_internal_names, abstract_operation_fairness, abstract_side,
    concrete_operation_fairness, object_mappings, step_mappings, step_simulation_occurrences,
};
pub use step::{
    abstract_step_arguments, check_initial, check_protocol_initial_with_transition_limit,
    check_protocol_state_relations, check_protocol_step_with_transition_limit, check_step,
    check_step_for_model, ClosureSearch,
};
pub use step_view::projected::{
    refinement_view_over, ConcreteRefinementRun, ProtocolRefinementGraph, ProtocolRefinementView,
    RefinementEdge, RefinementLabel, RefinementPathError,
};
pub use step_view::step_view_over;
#[cfg(feature = "test-support")]
pub use subject::open_protocol_systems;
pub use subject::{
    open_systems, open_systems_with_initial_limit, with_bound_systems, with_source_abstract_world,
    RefinementSystems,
};

/// Resolve a protocol transition to the operation class used by refinement checks.
pub fn protocol_transition_class(
    system: &AbstractProtocolSystem<'_>,
    transition: &fsl_eval::simulation::protocol::ProtocolTransition,
) -> Option<String> {
    step::protocol_class(system, transition)
}
