// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public refinement replay facts from the actual typed replay settlement.

use fsl_foundation::stop_record::StopRecord;
use fsl_replay_base::proof_result::refinement_values::RefinementTraceSettlement;
use fsl_replay_base::result::wire::CauseFamily;
use fsl_replay_base::result::CauseCodecError;
use fsl_replay_base::result::DisagreementCause;
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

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
        /// The FR-286 stop cause.
        cause: String,
        /// The owning setting that raises the allowance, when bounded.
        setting: Option<String>,
        /// The configured allowance, when bounded.
        bound: Option<u64>,
        /// The measured need and unit, when present.
        needed: Option<String>,
    },
}

impl RefinementReplayOutput {
    /// Validate shared cause syntax and the original limit owner's closed tuple.
    /// This does not resolve witness declarations or authenticate the target;
    /// those checks belong to the original bound replay operation.
    ///
    /// # Errors
    /// Returns the shared cause refusal or an unknown/inconsistent limit tuple.
    #[implements("FR-630-AC-14", "FR-630-AC-15")]
    pub fn validate_shape(&self) -> Result<(), CauseCodecError> {
        let target = match self {
            Self::ReproducedWithEvaluatedWitness { target }
            | Self::Inconclusive { target, .. }
            | Self::Stopped { target, .. } => target,
        };
        if target.refinement.is_empty() {
            return Err(CauseCodecError::Shape("/target/refinement"));
        }
        match self {
            Self::ReproducedWithEvaluatedWitness { .. } => Ok(()),
            Self::Inconclusive { cause, .. } => DisagreementCause::validate_json_shape_for(
                &serde_json::to_string(cause)?,
                CauseFamily::Refinement,
                super::writer_wire_limits(),
            ),
            Self::Stopped {
                cause,
                setting,
                bound,
                needed,
                ..
            } => {
                if cause.is_empty() || setting.as_ref().is_some_and(String::is_empty) {
                    return Err(CauseCodecError::Shape("replay stop record"));
                }
                if bound.is_some() != setting.is_some()
                    || needed.as_ref().is_some_and(String::is_empty)
                {
                    return Err(CauseCodecError::Shape("replay stop record"));
                }
                Ok(())
            }
        }
    }

    /// Project the settlement returned by this invocation's real replay.
    ///
    /// # Errors
    /// Preserves the existing disagreement-cause codec refusal.
    #[implements("FR-630-AC-14", "FR-630-AC-15")]
    pub fn from_settlement(
        refinement: &str,
        settlement: &RefinementTraceSettlement,
    ) -> Result<Self, CauseCodecError> {
        let target = RefinementReplayTarget {
            refinement: refinement.to_owned(),
        };
        let output = match settlement {
            RefinementTraceSettlement::Reproduced { .. } => {
                Self::ReproducedWithEvaluatedWitness { target }
            }
            RefinementTraceSettlement::Inconclusive(cause) => Self::Inconclusive {
                target,
                cause: serde_json::from_str(&cause.to_json(None, super::writer_wire_limits())?)?,
            },
            RefinementTraceSettlement::Stopped(reached) => Self::Stopped {
                target,
                cause: reached.cause.as_str().to_owned(),
                setting: reached.setting.map(str::to_owned),
                bound: reached.bound,
                needed: reached
                    .needed
                    .map(|needed| format!("{:?} {:?}", needed.amount, needed.unit)),
            },
        };
        output.validate_shape()?;
        Ok(output)
    }

    /// Project this native result to the FSpec FR-323 refinement arm.
    ///
    /// # Errors
    /// Rejects a cause or limit outside the refinement vocabulary.
    #[implements("FR-630-AC-15", "FSpec-FR-323-AC-53")]
    #[cfg(feature = "test-support")]
    pub fn replay_row(&self) -> Result<Value, CauseCodecError> {
        self.replay_row_value()
    }

    #[implements("FR-630-AC-15", "FSpec-FR-323-AC-53")]
    #[cfg(not(feature = "test-support"))]
    pub(crate) fn replay_row(&self) -> Result<Value, CauseCodecError> {
        self.replay_row_value()
    }

    #[implements("FR-630-AC-15", "FSpec-FR-323-AC-53")]
    fn replay_row_value(&self) -> Result<Value, CauseCodecError> {
        self.validate_shape()?;
        Ok(match self {
            Self::ReproducedWithEvaluatedWitness { target } => json!({
                "arm":"refinement", "target":target,
                "settlement":"reproduced-with-evaluated-witness", "category":"success"
            }),
            Self::Inconclusive { target, cause } => json!({
                "arm":"refinement", "target":target, "settlement":"inconclusive",
                "category":"inconclusive", "disagreement":rename(cause.clone(), "cause", "kind")?
            }),
            Self::Stopped {
                target,
                cause,
                setting,
                bound,
                needed,
            } => json!({
                "arm":"refinement", "target":target, "settlement":"incomplete",
                "category":"incomplete", "stop":{"cause":cause, "setting":setting, "bound":bound, "needed":needed}
            }),
        })
    }

    /// Read only the refinement arm, preserving its exact native disagreement.
    ///
    /// # Errors
    /// Rejects unknown or contradictory members, including equal failures.
    #[implements("FR-630-AC-15", "FSpec-FR-323-AC-53")]
    pub(crate) fn read_row(row: &Value) -> Result<Self, CauseCodecError> {
        let invalid = || CauseCodecError::Shape("refinement result");
        let target: RefinementReplayTarget = serde_json::from_value(row["target"].clone())?;
        let output = match row["settlement"].as_str() {
            Some("reproduced-with-evaluated-witness") => {
                Self::ReproducedWithEvaluatedWitness { target }
            }
            Some("inconclusive") => Self::Inconclusive {
                target,
                cause: rename(row["disagreement"].clone(), "kind", "cause")?,
            },
            Some("incomplete") => {
                let stop = &row["stop"];
                Self::Stopped {
                    target,
                    cause: stop["cause"].as_str().ok_or_else(invalid)?.to_owned(),
                    setting: stop["setting"].as_str().map(str::to_owned),
                    bound: stop["bound"].as_u64(),
                    needed: stop["needed"].as_str().map(str::to_owned),
                }
            }
            _ => return Err(invalid()),
        };
        if output.replay_row()? != *row {
            return Err(invalid());
        }
        Ok(output)
    }
}

#[implements("FR-630-AC-15")]
fn rename(mut cause: Value, from: &str, to: &str) -> Result<Value, CauseCodecError> {
    let malformed = || CauseCodecError::Shape("/disagreement");
    let fields = cause.as_object_mut().ok_or_else(malformed)?;
    let tag = fields.remove(from).ok_or_else(malformed)?;
    if fields.insert(to.to_owned(), tag).is_some() {
        return Err(malformed());
    }
    Ok(cause)
}

/// Apply the arm restriction before a row is admitted into the outcome.
#[implements("FR-630-AC-15", "FSpec-FR-323-AC-53")]
pub(super) fn validate_row(row: &Value) -> Result<(), CauseCodecError> {
    if row["arm"] == "refinement" {
        return RefinementReplayOutput::read_row(row).map(drop);
    }
    let disagreement = &row["disagreement"];
    if disagreement["kind"] == "failure" || disagreement["cause"] == "failure" {
        return Err(CauseCodecError::Shape("/disagreement"));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::Undefined;
    use filament_semantic_value::model_transition::ModelTransition;
    use fsl_eval::temporal::UndefinedCause;
    use fsl_replay_base::model_check::counterexample::{
        MappingRowRef, MappingSite, RefinementFailure, TimedPoint, UndefinedEvaluation,
        UndefinedLocus, UndefinedSite,
    };
    use fsl_replay_base::result::FailureEvidence;
    use ix_trace_rs::trace;

    fn mapping() -> FailureEvidence {
        let row = MappingRowRef::Object {
            concrete_type: filament_checked::key::DeclarationKey {
                package: "unit".into(),
                node: "T".into(),
            },
        };
        FailureEvidence {
            failure: RefinementFailure::Undefined {
                position: 2,
                row: row.clone(),
            },
            evaluation: Some(UndefinedEvaluation {
                site: UndefinedSite {
                    position: 2,
                    state_key: b"state1".to_vec().into(),
                    locus: UndefinedLocus::Mapping(Box::new(MappingSite { row, object: None })),
                    transition: None,
                    time: None,
                },
                cause: UndefinedCause::Kernel(Undefined::DivisionByZero),
            }),
        }
    }

    fn written(
        expected: FailureEvidence,
        recomputed: FailureEvidence,
    ) -> Result<Value, CauseCodecError> {
        let settlement = RefinementTraceSettlement::Inconclusive(DisagreementCause::Failure {
            expected: Box::new(expected),
            recomputed: Box::new(recomputed),
        });
        let output = RefinementReplayOutput::from_settlement("HandoverRefinesLock", &settlement)?;
        let row = output.replay_row()?;
        assert_eq!(row["target"], json!({"refinement":"HandoverRefinesLock"}));
        assert_eq!(row["disagreement"]["kind"], "failure");
        assert_eq!(row["category"], "inconclusive");
        assert_eq!(RefinementReplayOutput::read_row(&row)?, output);
        Ok(row)
    }

    #[test]
    #[trace("FR-630-AC-15", "FSpec-FR-323-AC-53")]
    fn failure_pair_changed_reason_only() {
        let mut other = mapping();
        other.evaluation.as_mut().unwrap().cause = UndefinedCause::Kernel(Undefined::NoElement);
        let row = written(mapping(), other).unwrap();
        assert_eq!(
            row["disagreement"]["expected"]["reason"],
            "division-by-zero"
        );
        assert_eq!(row["disagreement"]["recomputed"]["reason"], "no-element");
    }

    #[test]
    #[trace("FR-630-AC-15", "FSpec-FR-323-AC-53")]
    fn failure_pair_changed_state_key_only() {
        let mut other = mapping();
        other.evaluation.as_mut().unwrap().site.state_key = b"state2".to_vec().into();
        let row = written(mapping(), other).unwrap();
        assert_eq!(
            row["disagreement"]["expected"]["where"]["state_key"],
            "c3RhdGUx"
        );
        assert_eq!(
            row["disagreement"]["recomputed"]["where"]["state_key"],
            "c3RhdGUy"
        );
    }

    #[test]
    #[trace("FR-630-AC-15", "FSpec-FR-323-AC-53")]
    fn failure_pair_changed_time_only() {
        let timed = |stamp: u64| {
            let mut value = mapping();
            value.evaluation.as_mut().unwrap().site.time = Some(Box::new(TimedPoint {
                stamp: fsl_replay_base::test_support::fixture_rational(stamp, 2),
                clocks: vec![],
            }));
            value
        };
        let row = written(timed(1), timed(3)).unwrap();
        assert_eq!(
            row["disagreement"]["recomputed"]["where"]["time"]["stamp"],
            json!({"numerator":"3","denominator":"2"})
        );
    }

    #[test]
    #[trace("FR-630-AC-15", "FSpec-FR-323-AC-53")]
    fn failure_pair_changed_guarded_transition_only() {
        let guarded = |name: &str| {
            let mut value = mapping();
            value.failure = RefinementFailure::UndefinedContract {
                position: 2,
                clause: "guard".into(),
            };
            let site = &mut value.evaluation.as_mut().unwrap().site;
            site.locus = UndefinedLocus::Contract("guard".into());
            site.transition = Some(
                ModelTransition::new(
                    json!(name).to_string(),
                    None,
                    vec![],
                    filament_canonical::Limits::new(u64::MAX),
                )
                .unwrap(),
            );
            value
        };
        let row = written(guarded("open"), guarded("close")).unwrap();
        assert_eq!(
            row["disagreement"]["recomputed"]["where"]["transition"]["operation"],
            "close"
        );
    }

    #[test]
    #[trace("FR-630-AC-15", "FSpec-FR-379-AC-15")]
    fn failure_pair_requires_each_evaluation_to_name_its_own_row_or_clause() {
        let contract = |name: &str| {
            let mut value = mapping();
            value.failure = RefinementFailure::UndefinedContract {
                clause: name.into(),
                position: 2,
            };
            value.evaluation.as_mut().unwrap().site.locus = UndefinedLocus::Contract(name.into());
            value
        };
        let row_pair = || {
            let mut other = mapping();
            let row = MappingRowRef::Object {
                concrete_type: filament_checked::key::DeclarationKey {
                    package: "unit".into(),
                    node: "U".into(),
                },
            };
            other.failure = RefinementFailure::Undefined {
                position: 2,
                row: row.clone(),
            };
            other.evaluation.as_mut().unwrap().site.locus =
                UndefinedLocus::Mapping(Box::new(MappingSite { row, object: None }));
            (mapping(), other)
        };
        let clause_pair = || (contract("guard"), contract("post"));
        let cases: [(&str, Box<dyn Fn() -> (FailureEvidence, FailureEvidence)>); 2] = [
            ("row", Box::new(row_pair)),
            ("clause", Box::new(clause_pair)),
        ];
        for (member, make_pair) in cases {
            let (expected, recomputed) = make_pair();
            let mut wire = written(expected, recomputed).unwrap();
            wire["disagreement"]["recomputed"]["where"]["locus"][member] =
                wire["disagreement"]["expected"][member].clone();
            assert!(RefinementReplayOutput::read_row(&wire).is_err(), "{wire}");

            let (expected, recomputed) = make_pair();
            let mut wrong = expected;
            wrong.failure = recomputed.failure.clone();
            let cause = DisagreementCause::Failure {
                expected: Box::new(wrong),
                recomputed: Box::new(recomputed),
            };
            assert!(
                cause
                    .to_json(None, crate::outcome::writer_wire_limits())
                    .is_err(),
                "{member}"
            );
        }
    }

    #[test]
    #[trace("FR-630-AC-15", "FSpec-FR-323-AC-53")]
    fn failure_pair_refuses_equal_evaluations() {
        assert!(written(mapping(), mapping()).is_err());
        let mut other = mapping();
        other.evaluation.as_mut().unwrap().cause = UndefinedCause::Kernel(Undefined::NoElement);
        let row = written(mapping(), other).unwrap();
        for (side, pointer) in [
            ("expected", "/disagreement/expected/where/position"),
            ("recomputed", "/disagreement/recomputed/where/position"),
        ] {
            let mut wrong = row.clone();
            wrong["disagreement"][side]["where"]["position"] = json!("3");
            assert!(
                matches!(validate_row(&wrong), Err(CauseCodecError::Shape(path)) if path == pointer)
            );
        }
        let mut equal = row.clone();
        equal["disagreement"]["recomputed"] = equal["disagreement"]["expected"].clone();
        assert!(validate_row(&equal).is_err());
        let mut missing = row.clone();
        missing["disagreement"]["expected"]["where"]
            .as_object_mut()
            .unwrap()
            .remove("state_key");
        assert!(validate_row(&missing).is_err());
        for field in ["extra", "transition"] {
            let mut extra = row.clone();
            extra["disagreement"]["expected"]["where"][field] =
                json!({"type":"transition","operation":"open","receiver":null,"arguments":[]});
            assert!(validate_row(&extra).is_err());
        }
        for disagreement in [
            json!({"kind":"witness","proved":"success","replayed":"violation","failure":{"failure":"mismatch"}}),
            json!({"kind":"hybrid-trace","disagreement":{}}),
        ] {
            let mut wrong = row.clone();
            wrong["disagreement"] = disagreement;
            assert!(validate_row(&wrong).is_err());
        }
        for family in [
            "witness",
            "input",
            "model-graph",
            "hybrid",
            "protocol-analysis",
        ] {
            let mut wrong = row.clone();
            wrong["arm"] = json!(family);
            assert!(validate_row(&wrong).is_err());
        }
    }

    #[test]
    #[trace("FR-630-AC-14", "FSpec-FR-379-AC-15")]
    fn actual_replay_stop_retains_its_limit_and_refinement_target() {
        let settlement =
            fsl_replay_base::proof_result::refinement_values::RefinementTraceSettlement::Stopped(
                fsl_replay_base::result::terminal_data::ModelCheckLimit::MaxStates.stop_record(
                    17,
                    Some(fsl_foundation::stop_record::StopNeeded {
                        amount: filament_exact::Needed::Exact(18),
                        unit: fsl_foundation::stop_record::StopUnit::Count,
                    }),
                ),
            );
        let output = RefinementReplayOutput::from_settlement("CasTwice", &settlement).unwrap();
        let row = output.replay_row().unwrap();
        assert_eq!(row["limit"]["value"], "17");
        assert_eq!(row["settlement"], "incomplete");
        assert_eq!(RefinementReplayOutput::read_row(&row).unwrap(), output);
        output
            .validate_shape()
            .expect("the actual limit tuple is admitted");
        let wire = serde_json::to_value(&output).unwrap();
        assert_eq!(wire["status"], "stopped");
        assert_eq!(wire["target"]["refinement"], "CasTwice");
        assert_eq!(wire["limit"], "max_states");
        assert_eq!(wire["value"], 17);
        assert_eq!(
            wire["setting"],
            fsl_replay_base::result::terminal_data::ModelCheckLimit::MaxStates.setting()
        );
        assert_eq!(
            serde_json::from_value::<RefinementReplayOutput>(wire.clone()).unwrap(),
            output
        );
        let mut contradicting = wire;
        contradicting["setting"] = serde_json::json!("model_check.max_transitions");
        let wrong: RefinementReplayOutput = serde_json::from_value(contradicting.clone()).unwrap();
        assert!(wrong.validate_shape().is_err());
        contradicting["setting"] = serde_json::json!(
            fsl_replay_base::result::terminal_data::ModelCheckLimit::MaxStates.setting()
        );
        contradicting["status"] = serde_json::json!("reproduced-with-evaluated-witness");
        assert!(serde_json::from_value::<RefinementReplayOutput>(contradicting).is_err());
    }
}
