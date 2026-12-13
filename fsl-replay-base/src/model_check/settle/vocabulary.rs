// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stored row data shared by the model-check settlement maps.

use crate::proof_result::verdict_label::{Execution, ResultLabel, Truth};
use crate::proof_result::{SettlementBasis, TerminalValue};
use crate::result::terminal_data::ReachedLimit;

/// One row of an EN-1 settlement map: the terminal value with its label,
/// basis, execution and truth, and the limit a stopped row names. FR-127's
/// map and FR-169's build their records from it, so the two settle each
/// shared row alike.
#[doc(hidden)]
pub struct Row {
    #[doc(hidden)]
    pub canonical_refusal: Option<fsl_foundation::diagnostic::EncodingRefusal>,
    #[doc(hidden)]
    pub value: TerminalValue,
    #[doc(hidden)]
    pub label: ResultLabel,
    #[doc(hidden)]
    pub basis: SettlementBasis,
    #[doc(hidden)]
    pub execution: Execution,
    #[doc(hidden)]
    pub truth: Truth,
    #[doc(hidden)]
    pub limit_reached: Option<ReachedLimit>,
}
