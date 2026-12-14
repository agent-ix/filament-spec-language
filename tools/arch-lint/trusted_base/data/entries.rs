// SPDX-License-Identifier: AGPL-3.0-or-later
//! Every recorded sharing, each under its FR-1051 exception row.

use super::super::{Entry, Rule};

const fn shared(row: &'static str, item: &'static str) -> Entry {
    Entry {
        row,
        rule: Rule::SharedSemantics,
        item,
        takes: "",
    }
}

const fn call(row: &'static str, item: &'static str) -> Entry {
    Entry {
        row,
        rule: Rule::ProducerCall,
        item,
        takes: "",
    }
}

pub(super) const ENTRIES: &[Entry] = &[
    shared(
        "S-1",
        "fsl_eval_kernel::automaton::translate::PropertyAutomaton",
    ),
    shared("S-5", "fsl_eval::hyper::checked::CheckedStepMatch"),
    shared(
        "S-5",
        "fsl_eval::hyper::checked::CheckedStepMatch::for_evaluator",
    ),
    shared("S-5", "fsl_eval::hyper::closed::ClosedExecution"),
    shared("S-5", "fsl_eval::hyper::closed::closed_executions"),
    shared("S-5", "fsl_eval::hyper::closed::ClosedInputs"),
    shared("S-5", "fsl_eval::hyper::closed::ClosedStep"),
    shared("S-5", "fsl_eval::hyper::closed::ClosedStop"),
    shared("S-5", "fsl_eval::hyper::closed::horizon"),
    shared("S-5", "fsl_eval::hyper::closed::judge_closed_tuple"),
    shared("S-5", "fsl_eval::hyper::closed::PartnerSearch"),
    shared("S-5", "fsl_eval::hyper::closed::search_partner"),
    shared("S-5", "fsl_eval::hyper::copy_swap::CopySwapInputs"),
    shared("S-5", "fsl_eval::hyper::copy_swap::copy_symmetry"),
    shared("S-5", "fsl_eval::hyper::product::BodySense"),
    shared("S-5", "fsl_eval::hyper::product::HyperInputs"),
    shared("S-5", "fsl_eval::hyper::product::HyperProduct"),
    shared("S-5", "fsl_eval::hyper::product::HyperProduct::new"),
    shared("S-5", "fsl_eval::hyper::projected::ProjectedInputs"),
    shared("S-5", "fsl_eval::hyper::projected::ProjectedProduct"),
    shared("S-5", "fsl_eval::hyper::projected::ProjectedProduct::new"),
    shared("S-5", "fsl_eval::hyper::seam::HyperLetters"),
    shared("S-5", "fsl_eval::hyper::seam::StepMatch"),
    shared("S-5", "fsl_eval::hyper::witness::WitnessInputs"),
    shared("S-5", "fsl_eval::hyper::witness::WitnessProduct"),
    shared("S-5", "fsl_eval::hyper::witness::WitnessProduct::new"),
    shared(
        "S-5",
        "fsl_eval::simulation::model::hyper_letters::CheckedHyperLetters",
    ),
    shared(
        "S-5",
        "fsl_eval::simulation::model::hyper_letters::CheckedHyperLetters::for_evaluator",
    ),
    shared("S-5", "fsl_eval::simulation::reduction::Permutation"),
    shared("S-5", "fsl_eval::simulation::reduction::SymmetryGroup"),
    shared("S-6", "fsl_eval::temporal::engine::DecisiveSearch"),
    shared("S-6", "fsl_eval::temporal::evaluate_open_prefix"),
    shared("S-6", "fsl_eval::temporal::evaluate_with_enabledness"),
    shared("S-6", "fsl_eval::temporal::input::TemporalTrace"),
    shared("S-6", "fsl_eval::temporal::letters::CaptureReading"),
    shared("S-6", "fsl_eval::temporal::letters::LetterStop"),
    shared("S-6", "fsl_eval::temporal::letters::TemporalLetters"),
    shared("S-6", "fsl_eval::temporal::position::TemporalPosition"),
    shared("S-6", "fsl_eval::temporal::position::TemporalPosition::new"),
    shared("S-6", "fsl_eval::temporal::timed::evaluate_timed_at"),
    shared("S-6", "fsl_eval::temporal::timed::TimedTrace"),
    shared("S-6", "fsl_eval::temporal::timed::TimedTrace::lasso"),
    shared("S-6", "fsl_eval::temporal::timed::TimedTrace::new"),
    shared("S-6", "fsl_eval::temporal::tuple::ComponentPosition"),
    shared("S-6", "fsl_eval::temporal::tuple::ComponentTrace"),
    shared(
        "S-6",
        "fsl_eval::temporal::tuple::evaluate_projected_prefix",
    ),
    shared("S-6", "fsl_eval::temporal::tuple::evaluate_tuple"),
    shared("S-6", "fsl_eval::temporal::tuple::TupleLetters"),
    shared(
        "S-6",
        "fsl_eval::value::expression::ModelRelationEvaluation",
    ),
    shared(
        "S-8",
        "fsl_eval::simulation::model::task_product::TaskProductSystem",
    ),
    shared(
        "S-8",
        "fsl_eval::simulation::model::task_product::TaskProductSystem::new",
    ),
    shared(
        "S-8",
        "fsl_eval::simulation::model::task_product::TaskProductTraceStep",
    ),
    shared(
        "S-9",
        "fsl_eval::simulation::protocol::ProtocolLoopProofKind",
    ),
    shared(
        "S-9",
        "fsl_eval::simulation::protocol::ProtocolLoopProofTarget",
    ),
    shared(
        "S-12",
        "fsl_replay_base::product_action::ProductAction::free_delays",
    ),
    shared(
        "S-12",
        "fsl_replay_base::product_action::ProductAction::parse",
    ),
    shared(
        "S-12",
        "fsl_replay_base::product_action::ProductAction::to_bytes",
    ),
    shared("S-12", "fsl_replay_base::product_action::Schedule::of"),
    shared(
        "S-12",
        "fsl_replay_base::product_action::Schedule::read_transition",
    ),
    call("P-11", "fsl_replay_base::hybrid_replay::trace::admit"),
    call(
        "P-11",
        "fsl_replay_certificate_check::hybrid_replay::class::polynomial_class_gap",
    ),
];
