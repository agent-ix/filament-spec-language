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

pub(crate) use history::initial_history;
pub(crate) use liveness::{
    abstract_classes, candidate_lasso_has_fair_run,
    candidate_lasso_has_fair_run_with_recurring_edge, AbstractClass,
};
pub(crate) use map::map_state;
pub use package::read_package_refinement;
#[cfg(test)]
pub(crate) use path::materialize_protocol_path;
pub(crate) use position::physical_clock_block_count;
pub(crate) use protocol_system::AbstractProtocolSystem;
pub(crate) use read::{
    abstract_internal_names, abstract_operation_fairness, abstract_side,
    concrete_operation_fairness, object_mappings, step_mappings, step_simulation_occurrences,
};
pub(crate) use step::{
    abstract_step_arguments, check_initial, check_protocol_initial_with_transition_limit,
    check_protocol_state_relations, check_protocol_step_with_transition_limit, check_step,
    check_step_for_model,
};
#[cfg(test)]
pub(crate) use step::{check_protocol_initial, check_protocol_step};
pub(crate) use step_view::step_view_over;
#[cfg(test)]
pub(crate) use subject::open_protocol_systems;
pub(crate) use subject::{
    open_systems, open_systems_with_initial_limit, with_protocol_systems_with_initial_limit,
    with_source_abstract_world, RefinementSystems,
};

pub(crate) fn protocol_transition_class(
    system: &AbstractProtocolSystem<'_>,
    transition: &fsl_eval::simulation::protocol::ProtocolTransition,
) -> Option<String> {
    step::protocol_class(system, transition)
}
