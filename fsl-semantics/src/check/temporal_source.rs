// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authored temporal members captured before normalization under their caller.

use filament_contract_model::NativeJoinChargeKind;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use ix_trace_rs::implements;

use crate::model::reward::RewardEvaluator;
use super::{
    SourceCheckedGraph, PackageDeclarations, SemanticCheckRefusal, SourceUseBudget,
    SourceUseLocus, SourceUseRefusal,
};

/// Process-local witness of the checked graph whose source captures were retained.
#[derive(Clone, Debug)]
pub struct SourceUseIdentity(filament_checked::GraphIdentity);

impl SourceUseIdentity {
    /// Whether this is the same original source check, including its clones.
    #[implements("FSpec-FR-322-AC-666")]
    pub fn matches(&self, graph: &SourceCheckedGraph) -> bool {
        self.0.ptr_eq(graph.checked.identity())
    }
}

/// A prepared source check preserves its original budget or semantic refusal.
#[derive(Debug, thiserror::Error)]
pub enum SourcePreparedCheckRefusal<E: std::fmt::Debug> {
    /// The original source-use caller refused capture before retention.
    #[error("original temporal source capture refused: {0:?}")]
    Source(SourceUseRefusal<E>),
    /// Ordinary source checking refused without changing its diagnostics.
    #[error("source checking refused")]
    Check(Vec<SemanticCheckRefusal>),
}

impl PackageDeclarations {
    /// Check source for later emission under the owner the caller will lend to
    /// that emission. Authored interval pairs are captured by lowering itself
    /// (FSpec FR-322 "Authored temporal interval members").
    ///
    /// # Errors
    /// Preserves the caller's original denial or ordinary check refusal.
    #[implements("FSpec-FR-322-AC-666")]
    pub fn check_with_source_use_budget<B: SourceUseBudget>(
        self,
        mode: CheckMode,
        limits: CheckingLimits,
        evaluator: &dyn RewardEvaluator,
        cancel: &filament_exact::Cancel,
        budget: &mut B,
        continue_protocols: bool,
    ) -> Result<SourceCheckedGraph, SourcePreparedCheckRefusal<B::Error>>
    where
        B::Error: std::fmt::Debug,
    {
        budget
            .charge(NativeJoinChargeKind::Work, 0, SourceUseLocus::Root(0))
            .map_err(|error| SourcePreparedCheckRefusal::Source(SourceUseRefusal::Budget(error)))?;
        if continue_protocols {
            self.check_with_protocol_continuation_and_cancel(mode, limits, evaluator, cancel)
        } else {
            self.check_with_cancel(mode, limits, evaluator, cancel)
        }
        .map_err(SourcePreparedCheckRefusal::Check)
    }
}

impl SourceCheckedGraph {
    /// Borrow the identity already assigned to this original source check.
    #[implements("FSpec-FR-322-AC-666")]
    pub fn source_use_identity(&self) -> SourceUseIdentity {
        SourceUseIdentity(self.checked.identity().clone())
    }
}
