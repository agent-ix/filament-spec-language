// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authored temporal members captured before normalization under their caller.

use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use ix_trace_rs::implements;

use filament_exact::{Bounds, Stop, StorageBudget};
use crate::model::reward::RewardEvaluator;
use super::{
    PackageDeclarations, ProtocolRefusals, SemanticCheckRefusal, SourceCheckedGraph,
    SourceUseBudget, SourceUseLocus, SourceUseRefusal, StateClauseRefusals,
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

/// The refusal of a source check routed through an existing execution context.
#[derive(Debug, thiserror::Error)]
pub enum ContextSourcePreparedCheckRefusal<E: std::fmt::Debug> {
    /// The original source-use caller refused capture before retention.
    #[error("original temporal source capture refused: {0:?}")]
    Source(SourceUseRefusal<E>),
    /// Ordinary source checking refused without changing its diagnostics.
    #[error("source checking refused")]
    Check(Vec<SemanticCheckRefusal>),
    /// The caller's bounded execution context stopped the check.
    #[error("source checking stopped")]
    Stopped(Stop),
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
    cancel: &'a filament_exact::Cancel,
    continue_protocols: bool,
    output: &'a mut Option<SourceCheckedGraph>,
    execution: Option<(&'a Bounds, &'a StorageBudget)>,
}

impl<'a> SourcePreparation<'a> {
    /// Reserve the caller's result slot for this one set of declarations.
    pub fn new(
        declarations: PackageDeclarations,
        mode: CheckMode,
        limits: CheckingLimits,
        evaluator: &'a dyn RewardEvaluator,
        cancel: &'a filament_exact::Cancel,
        continue_protocols: bool,
        output: &'a mut Option<SourceCheckedGraph>,
    ) -> Self {
        *output = None;
        Self {
            declarations,
            mode,
            limits,
            evaluator,
            cancel,
            continue_protocols,
            output,
            execution: None,
        }
    }

    /// Reserve the result slot for one source check under the route's live
    /// value bounds and construction storage.
    #[implements("FSpec-FR-322-AC-666")]
    pub fn new_with_execution(
        declarations: PackageDeclarations,
        mode: CheckMode,
        limits: CheckingLimits,
        evaluator: &'a dyn RewardEvaluator,
        bounds: &'a Bounds,
        storage: &'a StorageBudget,
        continue_protocols: bool,
        output: &'a mut Option<SourceCheckedGraph>,
    ) -> Self {
        *output = None;
        Self {
            declarations,
            mode,
            limits,
            evaluator,
            cancel: bounds.cancel(),
            continue_protocols,
            output,
            execution: Some((bounds, storage)),
        }
    }

    /// The cancellation identity the original charging owner must share.
    pub fn cancel(&self) -> &filament_exact::Cancel {
        self.cancel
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
        let graph = match self.execution {
            Some((bounds, storage)) => self
                .declarations
                .check_with_source_use_budget_in_context(
                    self.mode,
                    self.limits,
                    self.evaluator,
                    self.cancel,
                    budget,
                    self.continue_protocols,
                    bounds,
                    storage,
                ),
            None => self.declarations.check_with_source_use_budget(
                self.mode,
                self.limits,
                self.evaluator,
                self.cancel,
                budget,
                self.continue_protocols,
            ),
        };
        let graph = graph?;
        let identity = graph.source_use_identity();
        *self.output = Some(graph);
        Ok(identity)
    }

    /// Check under the caller's live bounds and storage, preserving a Stop as
    /// a route result instead of folding cancellation into check refusals.
    #[implements("FSpec-FR-322-AC-666")]
    pub fn check_in_context<B: SourceUseBudget>(
        self,
        budget: &mut B,
    ) -> Result<SourceUseIdentity, ContextSourcePreparedCheckRefusal<B::Error>>
    where
        B::Error: std::fmt::Debug,
    {
        let execution = self.execution;
        match self.check(budget) {
            Ok(identity) => Ok(identity),
            Err(SourcePreparedCheckRefusal::Source(source)) => {
                Err(ContextSourcePreparedCheckRefusal::Source(source))
            }
            Err(SourcePreparedCheckRefusal::Check(refusals)) => {
                if let Some((bounds, _)) = execution {
                    if let Err(stop) = bounds.poll() {
                        return Err(ContextSourcePreparedCheckRefusal::Stopped(stop));
                    }
                }
                Err(ContextSourcePreparedCheckRefusal::Check(refusals))
            }
        }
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
        cancel: &filament_exact::Cancel,
        budget: &mut B,
        continue_protocols: bool,
    ) -> Result<SourceCheckedGraph, SourcePreparedCheckRefusal<B::Error>>
    where
        B::Error: std::fmt::Debug,
    {
        self.check_source_with_execution(
            mode,
            limits,
            evaluator,
            cancel,
            budget,
            continue_protocols,
            None,
        )
    }

    /// Check source with the caller's already-rooted bounds and storage.
    pub(crate) fn check_with_source_use_budget_in_context<B: SourceUseBudget>(
        self,
        mode: CheckMode,
        limits: CheckingLimits,
        evaluator: &dyn RewardEvaluator,
        cancel: &filament_exact::Cancel,
        budget: &mut B,
        continue_protocols: bool,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<SourceCheckedGraph, SourcePreparedCheckRefusal<B::Error>>
    where
        B::Error: std::fmt::Debug,
    {
        self.check_source_with_execution(
            mode,
            limits,
            evaluator,
            cancel,
            budget,
            continue_protocols,
            Some((bounds, storage)),
        )
    }

    fn check_source_with_execution<B: SourceUseBudget>(
        self,
        mode: CheckMode,
        limits: CheckingLimits,
        evaluator: &dyn RewardEvaluator,
        cancel: &filament_exact::Cancel,
        budget: &mut B,
        continue_protocols: bool,
        execution: Option<(&Bounds, &StorageBudget)>,
    ) -> Result<SourceCheckedGraph, SourcePreparedCheckRefusal<B::Error>>
    where
        B::Error: std::fmt::Debug,
    {
        budget
            .visit(0, SourceUseLocus::Root(0))
            .map_err(|error| SourcePreparedCheckRefusal::Source(SourceUseRefusal::Budget(error)))?;
        if continue_protocols {
            self.check_retaining_protocols_with_execution(
                mode,
                limits,
                cancel,
                evaluator,
                ProtocolRefusals::KeepIndependent(StateClauseRefusals::KeepOnUnit),
                &mut Vec::new(),
                execution,
            )
        } else {
            self.check_retaining_protocols_with_execution(
                mode,
                limits,
                cancel,
                evaluator,
                ProtocolRefusals::StopAfterRefinements,
                &mut Vec::new(),
                execution,
            )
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
