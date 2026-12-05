// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public refinement replay facts from the actual typed replay settlement.

use serde::{Deserialize, Serialize};

/// The replay target retained by a native refinement result.
#[derive(Clone, Debug, Deserialize, Serialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct RefinementReplayTarget {
    /// The original selected refinement declaration, never a state-clause name.
    pub refinement: String,
}

/// The public spelling of one actual refinement replay settlement.
#[derive(Clone, Debug, Deserialize, Serialize, PartialEq)]
#[serde(tag = "status", rename_all = "kebab-case", deny_unknown_fields)]
pub enum RefinementReplayOutput {
    /// Actual replay reached the engine's recorded evaluated failure.
    ReproducedWithEvaluatedWitness {
        /// The original selected refinement.
        target: RefinementReplayTarget,
    },
    /// Actual replay disagreed with the recorded failure.
    Inconclusive {
        /// The original selected refinement.
        target: RefinementReplayTarget,
        /// The existing FR-269 typed disagreement codec's value.
        cause: serde_json::Value,
    },
    /// An actual replay allowance stopped evaluation.
    Stopped {
        /// The original selected refinement.
        target: RefinementReplayTarget,
        /// The reached model-check limit's public name.
        limit: String,
        /// Its original configured allowance.
        value: u64,
        /// The owning setting that raises the allowance.
        setting: String,
    },
}

impl RefinementReplayOutput {
    /// Project the settlement returned by this invocation's real replay.
    ///
    /// # Errors
    /// Preserves the existing disagreement-cause codec refusal.
    pub fn from_settlement(
        refinement: &str,
        settlement: &crate::RefinementTraceSettlement,
    ) -> Result<Self, crate::CauseCodecError> {
        let target = RefinementReplayTarget {
            refinement: refinement.to_owned(),
        };
        Ok(match settlement {
            crate::RefinementTraceSettlement::Reproduced { .. } => {
                Self::ReproducedWithEvaluatedWitness { target }
            }
            crate::RefinementTraceSettlement::Inconclusive(cause) => Self::Inconclusive {
                target,
                cause: serde_json::from_str(&cause.to_json(None)?)?,
            },
            crate::RefinementTraceSettlement::Stopped(reached) => Self::Stopped {
                target,
                limit: reached.limit.as_str().to_owned(),
                value: reached.value,
                setting: reached.limit.setting().to_owned(),
            },
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-630-AC-14", "FSpec-FR-379-AC-15")]
    fn actual_replay_stop_retains_its_limit_and_refinement_target() {
        let settlement = crate::RefinementTraceSettlement::Stopped(crate::ReachedLimit {
            limit: crate::ModelCheckLimit::MaxStates,
            value: 17,
        });
        let output = RefinementReplayOutput::from_settlement("CasTwice", &settlement).unwrap();
        let wire = serde_json::to_value(&output).unwrap();
        assert_eq!(wire["status"], "stopped");
        assert_eq!(wire["target"]["refinement"], "CasTwice");
        assert_eq!(wire["limit"], "max_states");
        assert_eq!(wire["value"], 17);
        assert_eq!(wire["setting"], crate::ModelCheckLimit::MaxStates.setting());
        assert_eq!(
            serde_json::from_value::<RefinementReplayOutput>(wire.clone()).unwrap(),
            output
        );
        let mut contradicting = wire;
        contradicting["status"] = serde_json::json!("reproduced-with-evaluated-witness");
        assert!(serde_json::from_value::<RefinementReplayOutput>(contradicting).is_err());
    }
}
