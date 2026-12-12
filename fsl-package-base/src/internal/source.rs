// SPDX-License-Identifier: AGPL-3.0-or-later
//! Data exchanged with the producer during compilation of a source unit.

use alloc::{collections::BTreeMap, string::String, vec::Vec};
use filament_exact::{Cancel, NodeKey};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_semantics::check::{
    PackageDeclarations, SourceCheckedGraph, SourcePreparedCheckRefusal, SourceUseRefusal,
};
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::reward::RewardEvaluator;

use crate::{
    CheckedPackage, Emission, EmitLimits, EmitRefusal, Import, LinkRefusal, TemporalClockSelection,
};

/// A protocol's result from checked-package emission (FR-383).
#[derive(Debug)]
pub enum ProtocolEmissionResult<'a> {
    /// The declaration emitted its checked clause and owned nodes. The node
    /// records retain structural operand ids, so a sibling protocol cannot
    /// change their bytes by shifting package-level index segments.
    Emitted {
        /// The authored protocol declaration name.
        declaration: String,
        /// The structural identity of the emitted clause.
        clause_key: NodeKey,
        /// The protocol-owned semantic nodes in canonical package order,
        /// with structural operand ids and no package-level index segments.
        nodes: Vec<serde_json::Value>,
    },
    /// The declaration was refused during checking. Independent results are
    /// retained alongside this refusal.
    Refused {
        /// The authored protocol declaration name.
        declaration: String,
        /// The declaration's index in the original source unit.
        source_index: usize,
        /// The span of the declaration's name.
        declaration_span: fsl_foundation::Span,
        /// The first typed refusal attributed to this declaration.
        refusal: &'a fsl_semantics::check::SemanticCheckRefusal,
    },
    /// The protocol could not finish within its shared checking budget.
    Incomplete {
        /// The authored protocol declaration name.
        declaration: String,
        /// The typed S3 work-limit refusal.
        limit: fsl_semantics::check::StageLimitCause,
    },
}

/// The unit-level result of emitting independent protocol results.
#[derive(Debug)]
pub enum ProtocolEmissionAggregate<'a> {
    /// Every protocol declaration emitted successfully.
    Emitted,
    /// At least one protocol was refused; no package is admitted.
    Refused {
        /// The first refused protocol's primary record.
        primary: &'a fsl_semantics::check::SemanticCheckRefusal,
    },
    /// No protocol was refused, but at least one is incomplete.
    Incomplete {
        /// The first incomplete protocol's typed limit.
        primary: fsl_semantics::check::StageLimitCause,
    },
}

/// The results returned together by the producer's single protocol emission.
pub struct ProtocolProvision<'a> {
    /// In source declaration order.
    pub results: Vec<ProtocolEmissionResult<'a>>,
    /// Aggregate result of this same operation.
    pub aggregate: ProtocolEmissionAggregate<'a>,
    /// Present on complete emission only.
    pub emission: Option<Emission>,
}

/// Producer operations needed during source compilation. One value owns the
/// original source-use allowance from preparation through linking. The caller
/// supplies the model inputs, evaluator, checking mode, bounds and cancellation.
pub trait SourceWriter: Sized {
    /// Strict dependency reads already held by the compiler.
    type Admitted;
    /// Failure while assembling dependency evidence.
    type ClosureError;

    /// Start one operation with the specified allowance.
    fn begin(limits: EmitLimits, cancel: &Cancel) -> Self;

    /// Prepare the declarations under this operation's budget.
    fn prepare(
        &mut self,
        declarations: PackageDeclarations,
        mode: CheckMode,
        limits: CheckingLimits,
        evaluator: &dyn RewardEvaluator,
        continue_protocols: bool,
    ) -> Result<SourceCheckedGraph, SourcePreparedCheckRefusal<EmitRefusal>>;

    /// Preserve the original cause of a refused capture.
    fn source_refusal(refusal: SourceUseRefusal<EmitRefusal>) -> EmitRefusal;

    /// Consume the owner when linking its checked graph and imports.
    fn link(
        self,
        graph: SourceCheckedGraph,
        imports: Vec<Import>,
        limits: EmitLimits,
    ) -> Result<CheckedPackage, LinkRefusal>;

    /// Configure one source declaration under the producer's clock profile.
    fn selection(
        source: fsl_foundation::source::provenance::RawSourceRef,
        span: fsl_foundation::Span,
        clock: filament_contract_model::ClockConfiguration,
    ) -> TemporalClockSelection;

    /// Continue a dependency's original prepared operation.
    fn dependency(
        package: &CheckedPackage,
        selections: &[TemporalClockSelection],
        limits: EmitLimits,
        cancel: &Cancel,
    ) -> Result<Emission, EmitRefusal>;

    /// Emit protocol evidence under an independent caller allowance.
    fn protocols<'a>(
        &'a mut self,
        package: &'a CheckedPackage,
        selections: &[TemporalClockSelection],
        limits: EmitLimits,
        cancel: &Cancel,
    ) -> Result<ProtocolProvision<'a>, EmitRefusal>;

    /// Supply the missing dependency emissions for an independent reader.
    fn dependencies(
        package: &CheckedPackage,
        limits: EmitLimits,
        admitted: Option<&Self::Admitted>,
    ) -> Result<BTreeMap<LibraryName, Emission>, Self::ClosureError>;
}
