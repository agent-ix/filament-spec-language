// SPDX-License-Identifier: AGPL-3.0-or-later
//! Every recorded sharing, each under its FR-1051 exception row.

use super::super::{Entry, Rule};

const fn shared(row: &'static str, item: &'static str, count: usize) -> Entry {
    Entry {
        row,
        rule: Rule::SharedSemantics,
        item,
        takes: "",
        count,
    }
}

const fn call(row: &'static str, item: &'static str, count: usize) -> Entry {
    Entry {
        row,
        rule: Rule::ProducerCall,
        item,
        takes: "",
        count,
    }
}

pub(super) const ENTRIES: &[Entry] = &[
    shared(
        "S-1",
        "fsl_eval::automaton::translate::PropertyAutomaton",
        4,
    ),
    shared("S-4", "fsl_eval::fairness::constraint::Constraint::new", 7),
    shared("S-4", "fsl_eval::fairness::constraint::Strength::from", 3),
    shared("S-4", "fsl_eval::fairness::graph::Graph", 13),
    shared("S-4", "fsl_eval::fairness::graph::Graph::new", 6),
    shared("S-4", "fsl_eval::fairness::graph::Identity::new", 9),
    shared("S-4", "fsl_eval::fairness::lasso::LoopStep::new", 2),
    shared("S-4", "fsl_eval::fairness::refine::Analysis", 4),
    shared(
        "S-4",
        "fsl_eval::fairness::refine::Analysis::first_fair_in",
        2,
    ),
    shared("S-4", "fsl_eval::fairness::refine::analyze", 6),
    shared("S-4", "fsl_eval::fairness::scc::components", 21),
    shared("S-5", "fsl_eval::hyper::checked::CheckedStepMatch", 3),
    shared(
        "S-5",
        "fsl_eval::hyper::checked::CheckedStepMatch::for_evaluator",
        1,
    ),
    shared("S-5", "fsl_eval::hyper::closed::ClosedExecution", 9),
    shared("S-5", "fsl_eval::hyper::closed::closed_executions", 2),
    shared("S-5", "fsl_eval::hyper::closed::ClosedInputs", 4),
    shared("S-5", "fsl_eval::hyper::closed::ClosedStep", 3),
    shared("S-5", "fsl_eval::hyper::closed::ClosedStop", 3),
    shared("S-5", "fsl_eval::hyper::closed::ClosedVerdict", 14),
    shared("S-5", "fsl_eval::hyper::closed::horizon", 3),
    shared("S-5", "fsl_eval::hyper::closed::judge_closed_tuple", 3),
    shared("S-5", "fsl_eval::hyper::closed::PartnerSearch", 8),
    shared("S-5", "fsl_eval::hyper::closed::search_partner", 2),
    shared("S-5", "fsl_eval::hyper::copy_swap::CopySwapInputs", 3),
    shared("S-5", "fsl_eval::hyper::copy_swap::copy_symmetry", 1),
    shared("S-5", "fsl_eval::hyper::finite::FiniteFalseTuple", 5),
    shared("S-5", "fsl_eval::hyper::product::BodySense", 5),
    shared("S-5", "fsl_eval::hyper::product::HyperInputs", 4),
    shared("S-5", "fsl_eval::hyper::product::HyperProduct", 7),
    shared("S-5", "fsl_eval::hyper::product::HyperProduct::new", 2),
    shared("S-5", "fsl_eval::hyper::projected::ProjectedInputs", 2),
    shared("S-5", "fsl_eval::hyper::projected::ProjectedProduct", 3),
    shared(
        "S-5",
        "fsl_eval::hyper::projected::ProjectedProduct::new",
        1,
    ),
    shared("S-5", "fsl_eval::hyper::seam::HyperLetters", 6),
    shared("S-5", "fsl_eval::hyper::seam::StepMatch", 2),
    shared("S-5", "fsl_eval::hyper::witness::WitnessInputs", 4),
    shared("S-5", "fsl_eval::hyper::witness::WitnessProduct", 6),
    shared("S-5", "fsl_eval::hyper::witness::WitnessProduct::new", 2),
    shared(
        "S-5",
        "fsl_eval::simulation::model::hyper_letters::CheckedHyperLetters",
        8,
    ),
    shared(
        "S-5",
        "fsl_eval::simulation::model::hyper_letters::CheckedHyperLetters::for_evaluator",
        2,
    ),
    shared(
        "S-5",
        "fsl_eval::simulation::reduction::ConstraintValue",
        19,
    ),
    shared("S-5", "fsl_eval::simulation::reduction::Permutation", 1),
    shared("S-5", "fsl_eval::simulation::reduction::SymmetryGroup", 3),
    shared("S-6", "fsl_eval::temporal::engine::DecisiveSearch", 1),
    shared("S-6", "fsl_eval::temporal::evaluate_open_prefix", 3),
    shared("S-6", "fsl_eval::temporal::evaluate_with_enabledness", 3),
    shared("S-6", "fsl_eval::temporal::input::TemporalTrace", 5),
    shared("S-6", "fsl_eval::temporal::letters::CaptureReading", 10),
    shared("S-6", "fsl_eval::temporal::letters::LetterStop", 21),
    shared("S-6", "fsl_eval::temporal::letters::TemporalLetters", 2),
    shared("S-6", "fsl_eval::temporal::outcome::TemporalOutcome", 27),
    shared("S-6", "fsl_eval::temporal::outcome::TemporalRefusal", 8),
    shared("S-6", "fsl_eval::temporal::position::TemporalPosition", 15),
    shared(
        "S-6",
        "fsl_eval::temporal::position::TemporalPosition::new",
        2,
    ),
    shared("S-6", "fsl_eval::temporal::timed::evaluate_timed_at", 3),
    shared("S-6", "fsl_eval::temporal::timed::TimedTrace", 7),
    shared("S-6", "fsl_eval::temporal::timed::TimedTrace::lasso", 2),
    shared("S-6", "fsl_eval::temporal::timed::TimedTrace::new", 2),
    shared("S-6", "fsl_eval::temporal::tuple::ComponentPosition", 5),
    shared("S-6", "fsl_eval::temporal::tuple::ComponentTrace", 5),
    shared(
        "S-6",
        "fsl_eval::temporal::tuple::evaluate_projected_prefix",
        2,
    ),
    shared("S-6", "fsl_eval::temporal::tuple::evaluate_tuple", 4),
    shared("S-6", "fsl_eval::temporal::tuple::TupleLetters", 5),
    shared(
        "S-6",
        "fsl_eval::value::expression::ModelRelationEvaluation",
        11,
    ),
    shared(
        "S-8",
        "fsl_eval::simulation::model::task_product::TaskProductReplayRefusal",
        4,
    ),
    shared(
        "S-8",
        "fsl_eval::simulation::model::task_product::TaskProductStateKeyRefusal",
        1,
    ),
    shared(
        "S-8",
        "fsl_eval::simulation::model::task_product::TaskProductSystem",
        1,
    ),
    shared(
        "S-8",
        "fsl_eval::simulation::model::task_product::TaskProductSystem::new",
        1,
    ),
    shared(
        "S-8",
        "fsl_eval::simulation::model::task_product::TaskProductTrace",
        1,
    ),
    shared(
        "S-8",
        "fsl_eval::simulation::model::task_product::TaskProductTraceStep",
        2,
    ),
    shared(
        "S-8",
        "fsl_eval::simulation::model::task_product::TaskProductTransition",
        1,
    ),
    shared(
        "S-9",
        "fsl_eval::simulation::protocol::activates_on_each",
        2,
    ),
    shared(
        "S-9",
        "fsl_eval::simulation::protocol::fairness::FairnessOrigin",
        5,
    ),
    shared(
        "S-9",
        "fsl_eval::simulation::protocol::fairness::ProtocolClass",
        2,
    ),
    shared(
        "S-9",
        "fsl_eval::simulation::protocol::fairness::protocol_constraints",
        2,
    ),
    shared(
        "S-9",
        "fsl_eval::simulation::protocol::fairness::ProtocolFairness",
        12,
    ),
    shared(
        "S-9",
        "fsl_eval::simulation::protocol::fairness::ProtocolFairnessError",
        13,
    ),
    shared(
        "S-9",
        "fsl_eval::simulation::protocol::ProtocolLoopProofFailure",
        7,
    ),
    shared(
        "S-9",
        "fsl_eval::simulation::protocol::ProtocolLoopProofKind",
        8,
    ),
    shared(
        "S-9",
        "fsl_eval::simulation::protocol::ProtocolLoopProofTarget",
        8,
    ),
    shared("S-10", "fsl_eval::simulation::progress::ZeroProgress", 2),
    shared(
        "S-10",
        "fsl_eval::simulation::progress::ZeroProgressError",
        5,
    ),
    shared(
        "S-10",
        "fsl_eval::simulation::progress::ZeroProgress::new",
        1,
    ),
    shared(
        "S-11",
        "fsl_replay::model_check::digital_state_graph::DigitalStateGraph",
        1,
    ),
    shared(
        "S-11",
        "fsl_replay::model_check::digital_state_graph::explore_digital_state_graph",
        1,
    ),
    shared(
        "S-12",
        "fsl_replay::product_action::ProductAction::free_delays",
        1,
    ),
    shared(
        "S-12",
        "fsl_replay::product_action::ProductAction::parse",
        6,
    ),
    shared(
        "S-12",
        "fsl_replay::product_action::ProductAction::to_bytes",
        1,
    ),
    shared("S-12", "fsl_replay::product_action::Schedule::of", 23),
    shared(
        "S-12",
        "fsl_replay::product_action::Schedule::read_transition",
        3,
    ),
    shared(
        "S-13",
        "fsl_replay::model_check::counterexample::undefined_finding",
        2,
    ),
    shared(
        "S-14",
        "fsl_replay::model_check::identity::ClauseIdentity::of_admitted",
        2,
    ),
    shared(
        "S-14",
        "fsl_replay::model_check::identity::HyperIdentity::resolve",
        1,
    ),
    shared(
        "S-14",
        "fsl_replay::model_check::identity::StateGraphIdentity::resolve",
        1,
    ),
    call(
        "P-9",
        "fsl_replay::certificate::task_product::wire::same_source_transition",
        1,
    ),
    call(
        "P-9",
        "fsl_replay::certificate::task_product::wire::source_transition",
        1,
    ),
    call(
        "P-11",
        "fsl_replay::hybrid_replay::certificate::probe_flowpipe_claim",
        1,
    ),
    call(
        "P-11",
        "fsl_replay::hybrid_replay::certificate::reader::box_advance",
        2,
    ),
    call(
        "P-11",
        "fsl_replay::hybrid_replay::certificate::reader::box_hull",
        1,
    ),
    call(
        "P-11",
        "fsl_replay::hybrid_replay::certificate::reader::box_tube",
        3,
    ),
    call("P-11", "fsl_replay::hybrid_replay::trace::admit", 6),
    call(
        "P-11",
        "fsl_replay::hybrid_replay::certificate::reader::box_within",
        1,
    ),
    call(
        "P-11",
        "fsl_replay::hybrid_replay::certificate::reader::ModelReader::new",
        1,
    ),
    call(
        "P-11",
        "fsl_replay::hybrid_replay::class::polynomial_class_gap",
        1,
    ),
    call(
        "P-11",
        "fsl_replay::hybrid_replay::interval::Interval::point",
        1,
    ),
    call(
        "P-13",
        "fsl_replay::certificate::zone::Zone::from_matrix",
        2,
    ),
    call("P-13", "fsl_replay::certificate::zone::Zone::zero", 1),
];
