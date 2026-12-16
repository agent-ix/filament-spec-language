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
pub mod exact_probabilistic;
pub mod fault;
#[cfg(any(test, feature = "test-support"))]
#[doc(hidden)]
pub mod heavy_test;
pub mod id_text;
pub mod identity;
use identity::DefinitionSourceRef;
pub mod limits;
pub mod outcome;
pub mod plan_certificate_transport;
pub mod product_action;
pub mod probability_certificate_data;
pub mod proof_result;
pub mod reference_budget;
pub mod reference_codec;
pub mod request;
pub mod result;
pub mod shared_wire;
pub mod solver_status;
pub mod source_provision;
pub mod supplied_limits;
pub mod target;
pub mod task_transition;
#[cfg(test)]
mod test_clock_reference;
pub mod timed;
pub mod witness;
pub mod witness_payload;
pub mod witness_entry_name;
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

pub mod certificate {
    pub mod closed_form {
        pub mod task_set {
            pub mod vocabulary;
        }
    }
    pub mod closure {
        pub mod vocabulary;
    }
    pub mod plan {
        pub mod checker {
            pub mod vocabulary;
        }
    }
    pub mod product {
        pub mod vocabulary;
    }
    pub mod simulation {
        pub mod vocabulary;
    }
    pub mod subject {
        pub(crate) use vocabulary::{CheckedSubject, ProtocolCheckSubject, CheckedProductSubject, ModelTraceSubject, SubjectBinding};
        pub mod vocabulary;
    }
    pub mod task_product {
        pub(crate) use vocabulary::TaskProductCertificate;
        pub mod key;
        pub mod vocabulary;
    }
    pub mod zone_certificate {
        pub mod vocabulary;
    }
}

/// Stored operation-contract data.
pub mod contract_check {
    pub mod vocabulary;
}

pub mod execute {
    pub mod refusal {
        pub mod causes {
            pub mod vocabulary;
        }
    }
}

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

pub mod instance_records {
    pub mod record;
    pub mod vocabulary;

    pub use record::InstanceRecord;
    pub use vocabulary::{Combined, InstanceRecordStep, InstanceVerdict};
}

pub mod model_check {
    pub mod bound;
    pub mod counterexample;
    pub mod existential_outcome;
    pub mod graph_evidence;
    pub mod finite_hyper_replay {
        pub mod data {
            pub mod vocabulary;
        }
        pub mod vocabulary;
    }
    pub mod graph_settle {
        pub mod vocabulary;
    }
    pub mod hyper_counterexample;
    pub mod hyper_outcome;
    pub mod hyper_replay {
        pub mod subject {
            pub mod vocabulary;
        }
    }
    pub mod hyper_smt_outcome;
    pub mod identity;
    pub mod item;
    pub mod limits;
    pub mod outcome;
    pub mod replay {
        pub mod vocabulary;
    }
    pub mod settle {
        pub mod vocabulary;
    }
    pub mod state_graph;
    pub mod state_graph_certificate;
    pub mod subject_identity;
}

pub mod not_digitisable {
    pub mod vocabulary;
}

/// Plan request, result and refusal vocabulary.
pub mod plan_certificate {
    pub mod reader {
        pub mod vocabulary;
    }
    pub mod types {
        pub mod vocabulary;
    }
}

pub mod probability_certificate {
    use monitor_member::MonitorMember;
    pub mod document {
        pub mod vocabulary;
    }
    pub mod monitor_member;
    pub mod region_key {
        pub mod types;
    }
    pub mod timed_chain {
        pub mod vocabulary;
    }
    pub mod vocabulary;
}

/// Protocol analysis records and stored artifact data.
pub mod protocol_analysis {
    pub use crate::proof_result::{protocol_key::ProtocolAnalysisKey, protocol_causes::InconclusiveCause};
    pub mod arena {
        pub mod vocabulary;
    }
    pub mod artifact {
        pub mod vocabulary;
    }
    pub mod realizability_replay {
        pub mod vocabulary;
    }
    pub mod strategy;
    pub mod structure {
        pub mod vocabulary;
    }
    pub mod vocabulary;
}

/// Refinement data and sealed stored projections.
pub mod refinement {
    pub mod failure {
        pub mod vocabulary;
    }
    pub mod history {
        pub mod vocabulary;
    }
    pub mod map {
        pub mod vocabulary;
    }
    pub mod outcome {
        pub mod vocabulary;
    }
    pub mod package {
        mod history;
        pub use history::{prepare_package_history, PreparedPackageHistory};
        pub mod vocabulary;
    }
    pub mod protocol_system {
        pub mod vocabulary;
    }
    pub mod read {
        pub mod vocabulary;
    }
    pub mod step {
        pub mod vocabulary;
    }
    pub mod vocabulary;
}

pub mod spine {
    pub mod protocol_structure {
        pub mod vocabulary;
    }
}

/// Statistical claims, verdicts and stored results.
pub mod statistical {
    #[cfg(any(test, feature = "test-support"))]
    pub(crate) use claim::{Coverage, MeasureValue, VerdictBound};
    #[cfg(any(test, feature = "test-support"))]
    pub(crate) use verdict::{SampledWitness, StatisticalBasis, StatisticalConfidence, StatisticalProvenance, TestProvenance, TraceRange, WitnessValue};
    #[cfg(any(test, feature = "test-support"))]
    pub(crate) use crate::model_check::bound::verdict::BoundComparison;
    pub use claim::{ClaimForm, StatisticalMethod};
    pub use crate::model_check::bound::verdict::{Decision, SampledUndefined};
    pub mod claim;
    pub mod settle {
        pub mod vocabulary;
    }
    pub mod verdict;
    pub mod vocabulary;
    pub mod wire;
    pub mod witness {
        pub mod vocabulary;
    }
}

/// Value-check domains, assignments and verdict data.
pub mod value_check {
    #[cfg(any(test, feature = "test-support"))]
    use vocabulary::UnsupportedDomain;
    pub use crate::proof_result::claim_forms::ClaimForm;
    pub mod domain_walk;
    pub mod vocabulary;
}

#[cfg(any(test, feature = "test-support"))]
use fsl_foundation::task_transition::{TaskTransitionAction};
#[cfg(any(test, feature = "test-support"))]
use shared_wire::{DiagnosticItemContext, DiagnosticReadContext, DiagnosticReadError, DiagnosticStreamReservation, RecordedDiagnosticStream};
#[cfg(any(test, feature = "test-support"))]
use fsl_package_base::obligation_identity::ObligationIdentity;
#[cfg(any(test, feature = "test-support"))]
use bounds::{ReplayLimits, DEFAULT_REPLAY_INPUT_BYTES};
#[cfg(any(test, feature = "test-support"))]
use identity::{TracePosition};
#[cfg(any(test, feature = "test-support"))]
use model_check::hyper_counterexample::{HyperCounterexample, HyperCounterexampleKind, HyperLocus, HyperStep, HyperTrace, HyperUndefined};
#[cfg(any(test, feature = "test-support"))]
use result::terminal_data::{ModelCheckLimit, ReachedLimit};
#[cfg(any(test, feature = "test-support"))]
use fsl_foundation::{BackendId, RequestIndex};
#[cfg(any(test, feature = "test-support"))]
use outcome::label::{ItemLabel};
#[cfg(any(test, feature = "test-support"))]
use outcome::{counterexample::task_transition_wire, OutcomeReadError};
#[cfg(any(test, feature = "test-support"))]
use product_action::{ProductAction};
#[cfg(any(test, feature = "test-support"))]
use proof_result::warning_retention::{RecordWarning};
#[cfg(any(test, feature = "test-support"))]
use proof_result::{RecordedWarning, TerminalRecord, UnavailabilityCause};
#[cfg(any(test, feature = "test-support"))]
use result::{runtime_value_path_json, DecidingElement, EvaluatedValue, InputArmResult, SeparatingWitnessRecord, SeparationReason, SeparationRefusal, WitnessArmResult, WitnessCheck, WitnessFailure};
#[cfg(any(test, feature = "test-support"))]
use target::{ReplayTargetMembers};
#[cfg(any(test, feature = "test-support"))]
use witness::{CanonicalAssignment, EnvelopeSource};
#[cfg(any(test, feature = "test-support"))]
use test_support::{fixture_effective, fixture_node, fixture_universe};
/// FR-286: the typed refusal pairs produced by replay and its spine.
pub const CATALOG_PAIRS: &[fsl_foundation::diagnostic::CatalogCode] =
    shared_wire::diagnostic::CATALOG_PAIRS;
