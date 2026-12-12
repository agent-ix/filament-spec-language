// SPDX-License-Identifier: AGPL-3.0-or-later
//! Data shared by the hybrid provider and its certificate checker.

use fsl_semantics::check::{ModeIndex, VariableIndex};

use super::counterexample::{ExpressionSite, TermLocus};

/// A construct of the model the provider's method does not decide (FR-750,
/// FSpec FR-193 "Solver result on the wire").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnsupportedConstruct {
    /// The recognized construct, as FSpec FR-272 names it.
    pub form: String,
    /// The flow, guard, reset, invariant or initial entry holding it.
    pub site: ExpressionSite,
    /// The construct within that expression.
    pub term: TermLocus,
    /// The mode of the model the construct is in.
    pub mode: ModeIndex,
    /// For a flow, the variable whose rate it is.
    pub variable: Option<VariableIndex>,
}
