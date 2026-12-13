// SPDX-License-Identifier: AGPL-3.0-or-later
//! Data exchanged with the producer during compilation of a source unit.

use crate::Emission;
use alloc::{string::String, vec::Vec};
use filament_exact::NodeKey;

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
