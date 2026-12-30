// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public settlement paths and the remaining coordinated zone adapter.

pub use fsl_replay_base::statistical::settle::vocabulary::UnsettledRefusal;
pub use fsl_replay_settle::model_check::finite_hyper;
pub use fsl_replay_settle::result::wire::replay::replay_result_function_json;
pub use fsl_replay_settle::settle::closed_form::{closed_form_terminal, ClosedFormTerminalRefusal};
pub use fsl_replay_settle::settle::zone_check;
pub use fsl_replay_settle::settle::{
    plugin_counterexample_record, settle_contract_report, settle_value_outcome,
    ContractRecordRefusal, ProofBasisSettlement, TerminalRecordCrossCheck,
    TerminalRecordSettlement,
};
pub use fsl_replay_settle::statistical::settle::{
    settle_statistical, settle_statistical_refusal, statistical_terminal_record,
};

/// Model-checking settlement operations used by analyzer adapters.
///
/// These are the replay facade's supported entry points for translating
/// native model-checker outcomes into replay records. The implementation and
/// its ownership remain in `fsl-replay-settle`.
pub mod model_check {
    /// Native graph-completion settlement used by the digital graph adapter.
    pub mod digital_graph_settle {
        pub use fsl_replay_settle::model_check::digital_graph_settle::settle_digital_graph_completion;
    }

    /// Native state-graph completion and refutation settlement.
    pub mod graph_settle {
        pub use fsl_replay_settle::model_check::graph_settle::{
            settle_graph_refutation, settle_timed_graph_completion, settle_timed_graph_unchecked,
        };
    }

    /// Native per-step simulation record settlement.
    pub mod step_records {
        pub use fsl_replay_settle::model_check::step_records::{
            settle_step_simulations, StepRecordResult, StepSimulationItem, StepSimulationRecord,
            StepSimulationRecords, StepSimulationRefusal, StepSimulationSafety,
        };
        pub use fsl_replay_settle::model_check::step_safety::{
            settle_linked_refinement_proof, RefinementSolverTrust,
        };
    }

    /// Native task-product counterexample settlement.
    pub mod task_settle {
        pub use fsl_replay_settle::model_check::task_settle::{
            settle_task_counterexample, TaskCounterexample, TaskTerminalRefusal,
        };
    }
}

/// Composition outcomes checked against their original premise and owner.
pub mod composition {
    pub use fsl_replay_settle::settle::composition::{
        settle_package_component_refutation, settle_source_component_refutation,
        ComponentRefutationRefusal,
    };
}

/// Hybrid answer settlement against the original selected claim.
pub mod hybrid {
    pub use fsl_replay_settle::settle::hybrid::{
        settle_hybrid_answer, settle_hybrid_answer_with_evidence, HybridTerminalRefusal,
        HybridTerminalSubject,
    };
}

/// Interface-mismatch settlement for source and admitted package declarations.
pub mod mismatch {
    pub use fsl_replay_settle::settle::mismatch::{
        settle_package_declared_mismatch, settle_package_interface_mismatch_bounded,
        settle_source_declared_mismatch, settle_source_interface_mismatch,
        MismatchSettlementRefusal, PackageMismatchRefusal,
    };
}

/// Original native premise decisions consumed by composition settlement.
pub mod premise {
    pub use fsl_replay_settle::settle::premise::PremiseDecision;
}

/// Protocol-analysis completion and recording settlement.
pub mod protocol_analysis {
    pub use fsl_replay_base::proof_result::protocol_key::ProtocolPremises;
    pub use fsl_replay_base::protocol_analysis::refusal::{
        RealizabilityOutcome, RealizabilityRefusal,
    };
    pub use fsl_replay_base::protocol_analysis::request::RealizabilityRequest;
    pub use fsl_replay_base::protocol_analysis::strategy::{
        RealizabilityCounterexample, RealizabilityWitness,
    };
    pub use fsl_replay_settle::settle::protocol_analysis::{
        settle_protocol_projection, settle_protocol_realizability, settle_recording_native,
        ProtocolAnalysisArtifact,
    };
}
