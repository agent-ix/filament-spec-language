// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authored temporal members captured before normalization under their caller.

use filament_contract_model::NativeJoinChargeKind;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_foundation::exec::Exec;
use ix_trace_rs::implements;

use super::{
    PackageDeclarations, SemanticCheckRefusal, SourceCheckedGraph, SourceUseBudget, SourceUseLocus,
    SourceUseRefusal,
};
use crate::model::reward::RewardEvaluator;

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

/// A single source check whose result stays with the caller of S3.
///
/// An emission owner can fund this check and retain its identity. It cannot
/// replace the declarations, mode, limits or evaluator, or supply a graph.
pub struct SourcePreparation<'a> {
    declarations: PackageDeclarations,
    mode: CheckMode,
    limits: CheckingLimits,
    evaluator: &'a dyn RewardEvaluator,
    exec: &'a Exec<'a>,
    continue_protocols: bool,
    output: &'a mut Option<SourceCheckedGraph>,
}

impl<'a> SourcePreparation<'a> {
    /// Reserve the caller's result slot for this one set of declarations.
    pub fn new(
        declarations: PackageDeclarations,
        mode: CheckMode,
        limits: CheckingLimits,
        evaluator: &'a dyn RewardEvaluator,
        exec: &'a Exec<'a>,
        continue_protocols: bool,
        output: &'a mut Option<SourceCheckedGraph>,
    ) -> Self {
        *output = None;
        Self {
            declarations,
            mode,
            limits,
            evaluator,
            exec,
            continue_protocols,
            output,
        }
    }

    /// The route's cancellation handle, which the original charging owner must share.
    pub fn cancel(&self) -> &filament_exact::Cancel {
        self.exec.bounds().cancel()
    }

    /// Charge and check the original input once. Only successful checking can
    /// fill the caller's result slot. The budget owner gets its identity.
    #[implements("FSpec-FR-322-AC-666")]
    pub fn check<B: SourceUseBudget>(
        self,
        budget: &mut B,
    ) -> Result<SourceUseIdentity, SourcePreparedCheckRefusal<B::Error>>
    where
        B::Error: std::fmt::Debug,
    {
        let graph = self.declarations.check_with_source_use_budget(
            self.mode,
            self.limits,
            self.evaluator,
            self.exec,
            budget,
            self.continue_protocols,
        )?;
        let identity = graph.source_use_identity();
        *self.output = Some(graph);
        Ok(identity)
    }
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
        exec: &Exec<'_>,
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
            self.check_with_protocol_continuation(mode, limits, evaluator, exec)
        } else {
            self.check(mode, limits, evaluator, exec)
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
