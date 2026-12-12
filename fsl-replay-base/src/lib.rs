// SPDX-License-Identifier: AGPL-3.0-or-later
#![forbid(unsafe_code)]
//! ADR-039 rank 0: replay envelopes, shared vocabulary and wire codecs.

mod bounds;
mod exact_probabilistic;
mod fault;
#[cfg(test)]
mod heavy_test;
mod id_text;
mod identity;
mod limits;
pub mod outcome;
pub mod plan_certificate_transport;
mod product_action;
mod proof_result;
mod reference_budget;
mod reference_codec;
mod request;
mod result;
pub mod shared_wire;
mod solver_status;
mod supplied_limits;
mod target;
mod task_transition;
#[cfg(test)]
mod test_clock_reference;
mod timed;
mod witness;
mod witness_entry_name;
mod written_operation;

pub use proof_result::native_prefix_refusal::{
    NativeProtocolPrefixMember, NativeProtocolPrefixRefusal,
};
pub use reference_codec::clone_recording_json_with_budget;

#[cfg(test)]
pub(crate) mod test_support;
#[cfg(all(not(test), feature = "test-support"))]
#[doc(hidden)]
pub mod test_support;

mod certificate {
    mod closed_form {
        mod task_set {
            mod vocabulary;
        }
    }
    mod closure {
        pub(crate) mod vocabulary;
    }
    mod plan {
        mod checker {
            mod vocabulary;
        }
    }
    mod product {
        pub(crate) mod vocabulary;
    }
    mod simulation {
        pub(crate) mod vocabulary;
    }
    mod subject {
        mod vocabulary;
    }
    mod task_product {
        mod key;
        mod vocabulary;
    }
    mod zone_certificate {
        pub(crate) mod vocabulary;
    }
}

/// Stored operation-contract data.
pub mod contract_check {
    mod vocabulary;
}

mod execute {
    mod refusal {
        mod causes {
            mod vocabulary;
        }
    }
}

mod hybrid_replay {
    pub(crate) mod counterexample;
    mod locus;
    mod poly;
    mod real;
    mod record;
    #[cfg(test)]
    pub(crate) mod stack;
    pub(crate) mod trace;
    mod vocabulary;

    pub use record::{ExactCheck, ExactRecord, ReplayRecord, StaticCheck, StaticReplay};
    pub use trace::{
        ExactInterval, HybridTrace, HybridWireRefusal, TraceBefore, TraceJump, TraceState,
    };
    pub use vocabulary::UnsupportedConstruct;
}

mod instance_records {
    mod vocabulary;

    pub use vocabulary::{Combined, InstanceRecordStep, InstanceVerdict};
}

mod model_check {
    pub(crate) mod counterexample;
    pub(crate) mod existential_outcome;
    mod finite_hyper_replay {
        mod data {
            mod vocabulary;
        }
        mod vocabulary;
    }
    mod graph_settle {
        mod vocabulary;
    }
    pub(crate) mod hyper_counterexample;
    pub(crate) mod hyper_outcome;
    mod hyper_replay {
        pub(crate) mod subject {
            mod vocabulary;
        }
    }
    pub(crate) mod hyper_smt_outcome;
    pub(crate) mod identity;
    pub(crate) mod item;
    pub(crate) mod limits;
    pub(crate) mod outcome;
    mod replay {
        mod vocabulary;
    }
    mod settle {
        pub(crate) mod record;
        mod vocabulary;
    }
    pub(crate) mod state_graph;
    pub(crate) mod subject_identity;
}

mod not_digitisable {
    mod vocabulary;
}

/// Plan request, result and refusal vocabulary.
pub mod plan_certificate {
    mod reader {
        mod vocabulary;
    }
    mod types {
        mod vocabulary;
    }
}

mod probability_certificate {
    pub(crate) mod document {
        pub(crate) mod vocabulary;
    }
    mod monitor_member;
    mod region_key {
        mod types;
    }
    mod timed_chain {
        mod vocabulary;
    }
    mod vocabulary;
}

/// Protocol analysis records and stored artifact data.
pub mod protocol_analysis {
    pub(crate) mod arena {
        pub(crate) mod vocabulary;
    }
    mod artifact {
        mod vocabulary;
    }
    mod realizability_replay {
        mod vocabulary;
    }
    mod strategy;
    mod structure {
        mod vocabulary;
    }
    pub(crate) mod vocabulary;
}

/// Refinement data and sealed stored projections.
pub mod refinement {
    pub(crate) mod failure {
        mod vocabulary;
    }
    mod history {
        mod vocabulary;
    }
    pub(crate) mod map {
        pub(crate) mod vocabulary;
    }
    pub(crate) mod outcome {
        mod vocabulary;
    }
    pub(crate) mod package {
        mod vocabulary;
    }
    pub(crate) mod protocol_system {
        pub(crate) mod vocabulary;
    }
    pub(crate) mod read {
        pub(crate) mod vocabulary;
    }
    mod step {
        mod vocabulary;
    }
    pub(crate) mod vocabulary;
}

mod spine {
    mod protocol_structure {
        mod vocabulary;
    }
}

/// Statistical claims, verdicts and stored results.
pub mod statistical {
    pub(crate) mod claim;
    pub(crate) mod settle {
        mod vocabulary;
    }
    pub(crate) mod verdict;
    mod vocabulary;
    mod witness {
        pub(super) mod vocabulary;
    }
}

/// Value-check domains, assignments and verdict data.
pub mod value_check {
    mod domain_walk;
    mod vocabulary;
}
