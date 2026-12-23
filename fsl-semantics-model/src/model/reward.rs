// SPDX-License-Identifier: AGPL-3.0-or-later
//! S3's port to the one S6a reward expression evaluator (FR-185).

use std::string::String;
use std::vec::Vec;

use filament_checked::model::probabilistic::CheckedReward;
use filament_checked::CheckedGraph;
use filament_exact::{Bounds, StorageBudget, Value};
use filament_semantic_value::catalog::CatalogCode;
use fsl_foundation::diagnostic::Code;
use fsl_foundation::stop_record::StopRecord;
use ix_trace_rs::implements;

/// A kernel evaluation failure passed unchanged from S6a to S3.
///
/// Fields retain the evaluator's structured diagnostic payload. The reward
/// checker supplies the reward's source region when it turns this into an S3
/// refusal.
#[derive(Debug)]
pub struct RewardEvaluationFailure {
    /// The stable FSL diagnostic code associated with the kernel result.
    pub diagnostic_code: Code,
    /// The evaluator's original catalog code and cause.
    pub catalog: CatalogCode,
    /// The evaluator's original structured fields, in stable order.
    pub fields: Vec<(&'static str, String)>,
    /// Shared semantic-incomplete details, when evaluation was incomplete for
    /// a family reason.
    pub semantic_incomplete: Option<Box<fsl_foundation::semantic_incomplete::SemanticIncomplete>>,
}

/// The S6a evaluator S3 uses to check a reward over its finite arguments.
///
/// This port keeps expression evaluation out of layer 3. Implementations
/// evaluate the checked reward body against `graph` under the caller's `bounds`
/// and `storage`. Undefined and refused outcomes are returned as their
/// original diagnostic record, never as a value; a kernel stop (a limit,
/// storage or cancellation) is returned as the outer error and is never a
/// verdict on the reward.
#[implements("FR-400-AC-78")]
pub trait RewardEvaluator {
    /// Evaluate `reward` for one argument vector against the checked graph.
    fn evaluate(
        &self,
        graph: &CheckedGraph,
        reward: &CheckedReward,
        arguments: Vec<Value>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Result<Value, RewardEvaluationFailure>, StopRecord>;
}
