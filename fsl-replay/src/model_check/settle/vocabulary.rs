// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stored row data shared by the model-check settlement maps.

use crate::model_check::limits::ReachedLimit;
use crate::proof_result::verdict_label::{Execution, ResultLabel, Truth};
use crate::proof_result::{SettlementBasis, TerminalValue};

/// One row of an EN-1 settlement map: the terminal value with its label,
/// basis, execution and truth, and the limit a stopped row names. FR-127's
/// map and FR-169's build their records from it, so the two settle each
/// shared row alike.
pub(in crate::model_check) struct Row {
    pub(in crate::model_check) canonical_refusal: Option<fsl_eval::simulation::EncodingRefusal>,
    pub(in crate::model_check) value: TerminalValue,
    pub(in crate::model_check) label: ResultLabel,
    pub(in crate::model_check) basis: SettlementBasis,
    pub(in crate::model_check) execution: Execution,
    pub(in crate::model_check) truth: Truth,
    pub(in crate::model_check) limit_reached: Option<ReachedLimit>,
}
