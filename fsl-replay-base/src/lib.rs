// SPDX-License-Identifier: AGPL-3.0-or-later
#![forbid(unsafe_code)]
//! ADR-039 rank 0: replay envelopes, shared vocabulary and wire codecs.
//!
//! Only a request decoder may construct an admitted dependency.
//!
//! ```compile_fail
//! # use ix_trace_rs::trace;
//! #[trace("FR-071-AC-9")]
//! fn unchecked_dependency() { use fsl_replay_base::request::decoded_dependency; }
//! ```
//!
//! Unvalidated bytes cannot be wrapped as a canonical subsystem document.
//!
//! ```compile_fail
//! # use ix_trace_rs::trace;
//! #[trace("FR-059-AC-25")]
//! fn unchecked_certificate() {
//!     use fsl_replay_base::exact_probabilistic::{ProbabilitySubsystemCertificate as C, ProbabilitySubsystemCertificateExt};
//!     let _ = C::from_canonical_bytes(Box::from([0u8]));
//! }
//! ```

#[cfg(test)]
extern crate self as fsl_replay_base;

macro_rules! test_support_public {
    ($fallback:vis, $(#[$attr:meta])* enum $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$attr])*
        pub enum $($item)*

        #[cfg(not(feature = "test-support"))]
        $(#[$attr])*
        $fallback enum $($item)*
    };
    ($fallback:vis, $(#[$attr:meta])* struct $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$attr])*
        pub struct $($item)*

        #[cfg(not(feature = "test-support"))]
        $(#[$attr])*
        $fallback struct $($item)*
    };
    ($fallback:vis, $(#[$attr:meta])* fn $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$attr])*
        pub fn $($item)*

        #[cfg(not(feature = "test-support"))]
        $(#[$attr])*
        $fallback fn $($item)*
    };
}

pub mod bounds;
pub mod document_selection;
pub mod exact_probabilistic;
pub mod fault;
#[cfg(any(test, feature = "test-support"))]
#[doc(hidden)]
pub mod heavy_test;
pub mod id_text;
pub mod identity;
mod package_history;
use identity::DefinitionSourceRef;
pub mod limits;
pub mod outcome;
pub mod plan_certificate_transport;
pub mod probability_certificate_data;
pub mod product_action;
pub mod proof_result;
pub mod reference_budget;
pub mod reference_codec;
pub mod request;
pub mod result;
pub mod shared_wire;
/// Shared solver completion and refusal status.
pub mod solver_status;
pub mod source_provision;
pub mod supplied_limits;
pub mod target;
pub mod task_transition;
#[cfg(test)]
mod test_clock_reference;
pub mod timed;
pub mod witness;
pub mod witness_entry_name;
pub mod witness_payload;
pub mod written_operation;

pub use proof_result::native_prefix_refusal::{
    NativeProtocolPrefixMember, NativeProtocolPrefixRefusal,
};
pub use reference_codec::clone_recording_json_with_budget;

#[cfg(test)]
pub mod test_support;
#[cfg(all(not(test), feature = "test-support"))]
#[doc(hidden)]
pub mod test_support;

/// Certificate vocabulary shared by producers and independent readers.
pub mod certificate {
    /// Closed-form certificate data.
    pub mod closed_form {
        /// Closed-form task-set certificate vocabulary.
        pub mod task_set {
            pub mod vocabulary;
        }
    }
    /// Certificate closure and rejection vocabulary.
    pub mod closure {
        pub mod vocabulary;
    }
    /// Verification-plan certificate data.
    pub mod plan {
        /// Plan certificate checker vocabulary.
        pub mod checker {
            pub mod vocabulary;
        }
    }
    /// Product-certificate vocabulary.
    pub mod product {
        pub mod vocabulary;
    }
    /// Simulation and protocol candidate vocabulary.
    pub mod simulation {
        pub mod vocabulary;
    }
    /// Checked certificate subject vocabulary.
    pub mod subject {
        pub(crate) use vocabulary::{
            CheckedProductSubject, CheckedSubject, ModelTraceSubject, ProtocolCheckSubject,
            SubjectBinding,
        };
        pub mod vocabulary;
    }
    /// Task-product certificate and scheduler-key vocabulary.
    pub mod task_product {
        pub(crate) use vocabulary::TaskProductCertificate;
        pub mod key;
        pub mod vocabulary;
    }
    /// Stored zone-certificate vocabulary.
    pub mod zone_certificate {
        pub mod vocabulary;
    }
}

/// Stored operation-contract data.
pub mod contract_check {
    pub mod vocabulary;
}

/// Execution refusal data shared across replay layers.
pub mod execute {
    /// Replay execution refusal vocabulary.
    pub mod refusal {
        /// Typed causes of replay execution refusals.
        pub mod causes {
            pub mod vocabulary;
        }
    }
}

/// Hybrid replay records, traces and counterexamples.
pub mod hybrid_replay {
    pub mod counterexample;
    pub mod locus;
    pub mod poly;
    pub mod real;
    pub mod record;
    #[cfg(test)]
    #[doc(hidden)]
    pub mod stack;
    pub mod trace;
    pub mod vocabulary;

    pub use record::{ExactCheck, ExactRecord, ReplayRecord, StaticCheck, StaticReplay};
    pub use trace::{
        ExactInterval, HybridTrace, HybridWireRefusal, TraceBefore, TraceJump, TraceState,
    };
    pub use vocabulary::UnsupportedConstruct;
}

/// Per-instance verification records and combined verdicts.
pub mod instance_records {
    pub mod record;
    pub mod vocabulary;

    pub use record::InstanceRecord;
    pub use vocabulary::{Combined, InstanceRecordStep, InstanceVerdict};
}

/// Model-checking results, witnesses and replay vocabulary.
pub mod model_check {
    pub mod bound;
    pub mod counterexample;
    pub mod existential_outcome;
    pub mod fingerprint;
    pub mod graph_evidence;
    pub mod graph_replay_request;
    /// Finite hyperproperty replay vocabulary.
    pub mod finite_hyper_replay {
        /// Data retained by finite hyperproperty replay.
        pub mod data {
            pub mod vocabulary;
        }
        pub mod vocabulary;
    }
    /// State-graph settlement vocabulary.
    pub mod graph_settle {
        pub mod vocabulary;
    }
    pub mod hyper_counterexample;
    pub mod hyper_outcome;
    /// Hyperproperty replay subjects.
    pub mod hyper_replay {
        /// Checked subjects used by hyperproperty replay.
        pub mod subject {
            pub mod vocabulary;
        }
    }
    pub mod hyper_smt_outcome;
    pub mod identity;
    pub mod item;
    pub mod limits;
    pub mod outcome;
    pub mod refusal;
    /// Model replay inputs and refusal vocabulary.
    pub mod replay {
        pub mod vocabulary;
    }
    /// Model-check settlement vocabulary.
    pub mod settle {
        pub mod vocabulary;
    }
    pub mod spill;
    pub mod state_graph;
    pub mod state_graph_certificate;
    pub mod subject_identity;
}

/// Test-only observations for resource accounting diagnostics.
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub mod measurement_support;

/// Typed reasons a model cannot use digital discretization.
pub mod not_digitisable {
    pub mod vocabulary;
}

/// Plan request, result and refusal vocabulary.
pub mod plan_certificate {
    /// Plan certificate reader vocabulary.
    pub mod reader {
        pub mod vocabulary;
    }
    /// Plan certificate result and refusal types.
    pub mod types {
        pub mod vocabulary;
    }
}

/// Probability certificates, document data and timed-chain vocabulary.
pub mod probability_certificate {
    use monitor_member::MonitorMember;
    /// Probability certificate document vocabulary.
    pub mod document {
        pub mod vocabulary;
    }
    pub mod monitor_member;
    /// Probability region-key data.
    pub mod region_key {
        pub mod types;
    }
    /// Timed probability-chain vocabulary.
    pub mod timed_chain {
        pub mod vocabulary;
    }
    pub mod vocabulary;
}

/// Protocol analysis records and stored artifact data.
pub mod protocol_analysis {
    pub use crate::proof_result::{
        protocol_causes::InconclusiveCause, protocol_key::ProtocolAnalysisKey,
    };
    /// Protocol arena names and control data.
    pub mod arena {
        pub mod vocabulary;
    }
    /// Stored protocol-analysis artifact vocabulary.
    pub mod artifact {
        pub mod vocabulary;
    }
    /// Protocol realizability replay vocabulary.
    pub mod realizability_replay {
        pub mod vocabulary;
    }
    pub mod refusal;
    pub mod request;
    pub mod strategy;
    /// Protocol structural-analysis vocabulary.
    pub mod structure {
        pub mod vocabulary;
    }
    pub mod vocabulary;
}

/// Refinement data and sealed stored projections.
pub mod refinement {
    /// Refinement failure vocabulary.
    pub mod failure {
        pub mod vocabulary;
    }
    /// Refinement history vocabulary.
    pub mod history {
        pub mod vocabulary;
    }
    /// Refinement-map vocabulary.
    pub mod map {
        pub mod vocabulary;
    }
    /// Refinement outcome vocabulary.
    pub mod outcome {
        pub mod vocabulary;
    }
    /// Refinement package-provision vocabulary.
    pub mod package {
        pub mod history;
        pub use crate::package_history::prepare_package_history;
        pub use history::PreparedPackageHistory;
        pub mod vocabulary;
    }
    /// Protocol refinement-system vocabulary.
    pub mod protocol_system {
        pub mod vocabulary;
    }
    /// Refinement reader vocabulary.
    pub mod read {
        pub mod vocabulary;
    }
    /// Refinement step vocabulary.
    pub mod step {
        pub mod vocabulary;
    }
    pub mod vocabulary;
}

/// Protocol structure data consumed by the replay spine.
pub mod spine {
    /// Replay-spine protocol structure vocabulary.
    pub mod protocol_structure {
        pub mod vocabulary;
    }
}

/// Statistical claims, verdicts and stored results.
pub mod statistical {
    #[cfg(any(test, feature = "test-support"))]
    pub(crate) use crate::model_check::bound::verdict::BoundComparison;
    pub use crate::model_check::bound::verdict::{Decision, SampledUndefined};
    #[cfg(test)]
    pub(crate) use claim::MeasureValue;
    pub use claim::{ClaimForm, StatisticalMethod};
    #[cfg(any(test, feature = "test-support"))]
    pub(crate) use claim::{Coverage, VerdictBound};
    #[cfg(test)]
    pub(crate) use verdict::{SampledWitness, TestProvenance, TraceRange, WitnessValue};
    #[cfg(any(test, feature = "test-support"))]
    pub(crate) use verdict::{StatisticalBasis, StatisticalConfidence, StatisticalProvenance};
    pub mod claim;
    /// Statistical settlement vocabulary.
    pub mod settle {
        pub mod vocabulary;
    }
    pub mod verdict;
    pub mod vocabulary;
    pub mod wire;
    /// Statistical witness vocabulary.
    pub mod witness {
        pub mod vocabulary;
    }
}

/// Value-check domains, assignments and verdict data.
pub mod value_check {
    pub use crate::proof_result::claim_forms::ClaimForm;
    #[cfg(test)]
    use vocabulary::UnsupportedDomain;
    pub mod domain_walk;
    pub mod vocabulary;
}

#[cfg(test)]
use bounds::{ReplayLimits, DEFAULT_REPLAY_INPUT_BYTES};
#[cfg(test)]
use fsl_foundation::task_transition::TaskTransitionAction;
#[cfg(test)]
use fsl_foundation::{BackendId, RequestIndex};
#[cfg(test)]
use fsl_package_base::obligation_identity::ObligationIdentity;
#[cfg(test)]
use identity::TracePosition;
#[cfg(test)]
use model_check::hyper_counterexample::{
    HyperCounterexample, HyperCounterexampleKind, HyperLocus, HyperStep, HyperTrace, HyperUndefined,
};
#[cfg(test)]
use outcome::label::ItemLabel;
#[cfg(test)]
use outcome::{counterexample::task_transition_wire, OutcomeReadError};
#[cfg(test)]
use product_action::ProductAction;
#[cfg(any(test, feature = "test-support"))]
use proof_result::warning_retention::RecordWarning;
#[cfg(test)]
use proof_result::{RecordedWarning, TerminalRecord, UnavailabilityCause};
#[cfg(test)]
use result::terminal_data::{ModelCheckLimit, ReachedLimit};
#[cfg(test)]
use result::{
    runtime_value_path_json, DecidingElement, EvaluatedValue, InputArmResult,
    SeparatingWitnessRecord, SeparationReason, SeparationRefusal, WitnessArmResult, WitnessCheck,
    WitnessFailure,
};
#[cfg(any(test, feature = "test-support"))]
use shared_wire::DiagnosticStreamReservation;
#[cfg(test)]
use shared_wire::RecordedDiagnosticStream;
#[cfg(test)]
use shared_wire::{DiagnosticItemContext, DiagnosticReadContext, DiagnosticReadError};
#[cfg(test)]
use target::ReplayTargetMembers;
#[cfg(test)]
use test_support::{fixture_effective, fixture_node, fixture_universe};
#[cfg(test)]
use witness::{CanonicalAssignment, EnvelopeSource};
/// FR-286: the typed refusal pairs produced by replay and its spine.
pub const CATALOG_PAIRS: &[fsl_foundation::diagnostic::CatalogCode] =
    shared_wire::diagnostic::CATALOG_PAIRS;
