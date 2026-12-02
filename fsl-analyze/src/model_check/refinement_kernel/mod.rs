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

pub(crate) use history::{initial_history, step_history};
pub(crate) use liveness::{
    abstract_classes, candidate_edge_target_ordinal, candidate_lasso_has_fair_run,
    candidate_lasso_has_fair_run_with_recurring_edge, candidate_stutter_target_ordinal,
    AbstractClass,
};
pub(crate) use map::map_state;
pub(crate) use package::read_package_refinement;
pub(crate) use path::materialize_protocol_path;
pub(crate) use position::physical_clock_block_count;
pub(crate) use protocol_system::AbstractProtocolSystem;
pub(crate) use read::{
    abstract_internal, abstract_operation_fairness, abstract_side, concrete_operation_fairness,
    concrete_protocol, object_mappings, population_mappings, refinement_history, step_mappings,
};
pub(crate) use step::{
    abstract_step_arguments, check_initial, check_protocol_initial,
    check_protocol_initial_with_transition_limit, check_protocol_state_relations,
    check_protocol_step, check_protocol_step_with_transition_limit, check_step,
    check_step_for_model, protocol_observation_label,
};
pub(crate) use step_view::step_view_over;
pub(crate) use subject::{
    open_protocol_systems, open_protocol_systems_with_initial_limit, open_systems,
    open_systems_with_initial_limit, RefinementSystems,
};

pub(crate) fn protocol_transition_class(
    system: &AbstractProtocolSystem<'_>,
    transition: &fsl_eval::simulation::protocol::ProtocolTransition,
) -> Option<String> {
    step::protocol_class(system, transition)
}
