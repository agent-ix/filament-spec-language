// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-259 cross-check values a proof result records; the check itself is in
//! `cross_check`.

use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};

/// A solver's result for the shared SMT query, in FSpec FR-331's spelling.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum CrossCheckVerdict {
    /// The query's claim holds.
    Proved,
    /// A counterexample exists.
    Refuted,
    /// The solver did not decide.
    Inconclusive,
}

/// The independent SMT cross-check tool FR-290's SMT row settles beside.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SmtCrossCheckTool {
    /// The Z3 solver.
    Z3,
}

impl SmtCrossCheckTool {
    /// The tool's name in a cross-check report.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Z3 => "z3",
        }
    }

    /// The tool a reported `name` names; `None` for any other tool.
    #[implements("FR-290-AC-16")]
    #[ix_trace_rs::string_edge]
    pub fn from_name(name: &str) -> Option<Self> {
        (name == Self::Z3.name()).then_some(Self::Z3)
    }
}

/// Why a cross-check could not be settled against a record.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum CrossCheckRefusal {
    /// The report names no tool.
    #[error("the cross-check names no tool")]
    EmptyTool,
    /// FSpec FR-331 gives `cross_check` to no such proof: it is `trusted`, or
    /// its basis is neither `bounded-complete` nor `inductive`.
    #[error("the proof is not an SMT proof a cross-check applies to")]
    NotAnSmtProof,
    /// The cross-check table has no row for a verdict beside a `tested` or
    /// `measured` result.
    #[error("the cross-check table has no row for this result")]
    NoTableRow,
}

/// The independent solver's run on the same query: FSpec FR-331's
/// `cross_check` member of a `proved` result.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CrossCheck {
    /// The cross-checking tool, for example `z3`.
    #[serde(deserialize_with = "tool_name")]
    pub tool: String,
    /// The result the tool's run alone settles.
    pub verdict: CrossCheckVerdict,
}

/// What the SMT backend reports about its cross-check.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CrossCheckRun {
    /// The cross-check ran.
    Ran(CrossCheck),
    /// No cross-check ran: FSpec FR-349's `cross-check-absent{tool}` warning.
    Absent {
        /// The cross-checking tool that did not run.
        tool: String,
    },
}

pub(super) fn tool_name<'de, D: serde::Deserializer<'de>>(
    deserializer: D,
) -> Result<String, D::Error> {
    let tool = String::deserialize(deserializer)?;
    if tool.is_empty() {
        return Err(serde::de::Error::custom("the cross-check names no tool"));
    }
    Ok(tool)
}
