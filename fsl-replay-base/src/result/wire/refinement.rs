// SPDX-License-Identifier: AGPL-3.0-or-later
//! Closed FR-323 failure objects. A counterexample by itself lacks the
//! evaluation that distinguishes two undefined failures of the same row.

use filament_checked::key::DeclarationKey;
use filament_exact::Rational;
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::fairness::FairnessConstraint;
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use serde_json::Value;

use super::fairness::{fairness_wire, nullable, DeclarationKeyWire, FairnessRead, FairnessReadExt};
use super::present;
use crate::model_check::counterexample::refinement::{ObservationLabel, TerminalSuccessDirection};
use crate::model_check::counterexample::{
    MappingRowRef, MappingSite, ObjectKey, RefinementFailure as Failure, StepArgument,
    StepRejection, TimedPoint, UndefinedEvaluation, UndefinedLocus, UndefinedSite,
};
use crate::outcome::counterexample::mapping_row;
use crate::result::{CauseCodecError as Error, DisagreementCause, FailureEvidence};
use crate::shared_wire::{
    diagnostic::{read_undefined_with_detail, undefined_reason, MalformedNumberDetail},
    state_key_from_text, state_key_text, typed_value, RationalObject, TransitionIdentity,
};
use fsl_foundation::identity_text::WireLimits;

fn invalid() -> Error {
    Error::Shape("/disagreement")
}

impl FailureEvidence {
    /// Account for both boxed records without first materializing their wire output.
    #[implements("FR-072-AC-5")]
    pub(crate) fn measured_bytes(&self) -> usize {
        let transition_bytes = |transition| {
            usize::try_from(TransitionIdentity::borrowed(transition).retained_payload_bytes())
                .unwrap_or(usize::MAX)
        };
        let payload = match &self.failure {
            Failure::InitialNotAbstract { .. }
            | Failure::StutterChanged { .. }
            | Failure::NoAbstractMatch { .. }
            | Failure::TerminalSuccessMismatch { .. } => 0,
            Failure::AbstractClockGuard { operation, .. } => operation.len(),
            Failure::AbstractTimeInvariant { model, .. } => model.len(),
            Failure::AbstractStepRejected {
                transition, cause, ..
            } => transition_bytes(transition).saturating_add(match cause {
                StepRejection::Precondition { clause } => clause.len(),
                StepRejection::Frame { .. } | StepRejection::Postcondition => 0,
            }),
            Failure::AbstractUnfair { constraint } | Failure::HiddenUnfair { constraint } => {
                constraint.operation().name().len()
            }
            Failure::Divergence {
                constraint,
                protocol_class,
            } => constraint
                .as_ref()
                .map_or(0, |constraint| constraint.operation().name().len())
                .saturating_add(protocol_class.as_ref().map_or(0, String::len)),
            Failure::RefusalNotPermitted { label, .. } => {
                label.binder.iter().fold(label.step.len(), |total, field| {
                    total
                        .saturating_add(field.field.len())
                        .saturating_add(crate::shared_wire::encoded_bytes(&field.value))
                })
            }
            Failure::Undefined { row, .. } => row.retained_bytes(),
            Failure::UndefinedContract { clause, .. } => clause.len(),
        };
        let bytes = std::mem::size_of_val(self).saturating_add(payload);
        let Some(evaluation) = &self.evaluation else {
            return bytes;
        };
        let site = &evaluation.site;
        let locus = match &site.locus {
            UndefinedLocus::Mapping(mapping) => mapping
                .row
                .retained_bytes()
                .saturating_add(std::mem::size_of::<MappingSite>())
                .saturating_add(mapping.object.as_ref().map_or(0, |object| {
                    object
                        .population
                        .package
                        .len()
                        .saturating_add(object.population.node.len())
                        .saturating_add(object.key.len())
                })),
            UndefinedLocus::Contract(clause) => clause.len(),
            _ => return usize::MAX,
        };
        bytes
            .saturating_add(site.state_key.as_bytes().len())
            .saturating_add(locus)
            .saturating_add(site.transition.as_ref().map_or(0, transition_bytes))
            .saturating_add(site.time.as_ref().map_or(0, |point| {
                std::mem::size_of::<TimedPoint>()
                    .saturating_add(std::mem::size_of_val(point.clocks.as_slice()))
            }))
    }
}

#[derive(PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
#[doc(hidden)]
pub enum FailureObject {
    InitialNotAbstract {
        initial: String,
    },
    StutterChanged {
        position: String,
    },
    NoAbstractMatch {
        position: String,
    },
    AbstractClockGuard {
        position: String,
        operation: String,
    },
    AbstractTimeInvariant {
        position: String,
        model: String,
    },
    AbstractStepRejected {
        position: String,
        transition: TransitionIdentity<'static>,
        cause: Rejection,
    },
    Undefined {
        position: String,
        row: String,
        #[serde(rename = "where")]
        site: Site,
        reason: String,
        #[serde(
            default,
            deserialize_with = "fsl_foundation::serde_object::present",
            skip_serializing_if = "Option::is_none"
        )]
        detail: Option<MalformedNumberDetail>,
    },
    UndefinedContract {
        position: String,
        clause: String,
        #[serde(rename = "where")]
        site: Site,
        reason: String,
        #[serde(
            default,
            deserialize_with = "fsl_foundation::serde_object::present",
            skip_serializing_if = "Option::is_none"
        )]
        detail: Option<MalformedNumberDetail>,
    },
    Divergence {
        #[serde(deserialize_with = "nullable")]
        constraint: Option<Value>,
        #[serde(deserialize_with = "nullable")]
        protocol_class: Option<String>,
    },
    AbstractUnfair {
        constraint: Value,
    },
    HiddenUnfair {
        constraint: Value,
    },
    RefusalNotPermitted {
        position: String,
        label: ObservationLabel,
    },
    TerminalSuccessMismatch {
        position: String,
        direction: TerminalSuccessDirection,
    },
}

#[derive(PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
#[doc(hidden)]
pub enum Rejection {
    Precondition { clause: String },
    Frame { code: String },
    Postcondition {},
}

#[derive(PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct Site {
    position: String,
    state_key: String,
    locus: Locus,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    transition: Option<TransitionIdentity<'static>>,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    time: Option<Time>,
}

#[derive(PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
enum Locus {
    Mapping {
        row: String,
        #[serde(deserialize_with = "nullable")]
        object: Option<Object>,
    },
    Contract {
        clause: String,
    },
}

#[derive(PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Object {
    population: DeclarationKeyWire,
    key: String,
}

#[derive(PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Time {
    stamp: Value,
    clocks: Vec<Value>,
}

#[implements("FR-072-AC-8")]
fn count(text: &str) -> Result<u64, Error> {
    let value = text.parse::<u64>().map_err(|_| invalid())?;
    (value.to_string() == text)
        .then_some(value)
        .ok_or_else(invalid)
}

fn row_text(row: &MappingRowRef) -> Result<String, Error> {
    mapping_row(row).map_err(|_| invalid())
}

// Declaration identities are JSON objects. Split only after a complete
// object, so a space or an escaped quote within a name stays in the name.
#[implements("FR-072-AC-8")]
fn declaration(text: &str) -> Result<(DeclarationKey, &str), Error> {
    let mut keys = serde_json::Deserializer::from_str(text).into_iter::<DeclarationKeyWire>();
    let key = keys.next().ok_or_else(invalid)??;
    Ok((key.typed(), &text[keys.byte_offset()..]))
}

#[implements("FR-072-AC-8")]
fn read_row(text: &str) -> Result<MappingRowRef, Error> {
    let (kind, rest) = text.split_once(' ').ok_or_else(invalid)?;
    let (first, suffix) = declaration(rest)?;
    let row = match kind {
        "field" => MappingRowRef::Field {
            object_type: first,
            field: declaration(suffix)?.0,
        },
        "object" => MappingRowRef::Object {
            concrete_type: first,
        },
        "argument" => MappingRowRef::Argument {
            operation: first,
            argument: if suffix == " receiver" {
                StepArgument::Receiver
            } else {
                let index = suffix.strip_prefix(" parameter ").ok_or_else(invalid)?;
                StepArgument::Parameter(usize::try_from(count(index)?).map_err(|_| invalid())?)
            },
        },
        "history" => {
            let (field, operation) = suffix
                .strip_prefix(' ')
                .and_then(|s| s.split_once(' '))
                .ok_or_else(invalid)?;
            MappingRowRef::History {
                object_type: first,
                field: field.to_owned(),
                operation: declaration(operation)?.0,
            }
        }
        _ => return Err(invalid()),
    };
    (row_text(&row)? == text).then_some(row).ok_or_else(invalid)
}

fn constraint_wire(constraint: &FairnessConstraint) -> Result<Value, Error> {
    Ok(serde_json::from_str(fairness_wire(constraint)?.get())?)
}

fn read_constraint(value: Value, w: &WireLimits<'_>) -> Result<FairnessConstraint, Error> {
    Ok(serde_json::from_value::<FairnessRead>(value)?.typed(w.bounds, w.storage)?)
}

#[implements("FSpec-FR-379-AC-15")]
fn matches_locus(failure: &Failure, locus: &UndefinedLocus) -> bool {
    match (failure, locus) {
        (Failure::Undefined { row, .. }, UndefinedLocus::Mapping(site)) => row == &site.row,
        (Failure::UndefinedContract { clause, .. }, UndefinedLocus::Contract(actual)) => {
            clause == actual
        }
        _ => false,
    }
}

impl Site {
    #[implements("FR-072-AC-8")]
    fn of(site: &UndefinedSite, w: &WireLimits<'_>) -> Result<Self, Error> {
        let locus = match &site.locus {
            UndefinedLocus::Mapping(mapping) if site.transition.is_none() => Locus::Mapping {
                row: row_text(&mapping.row)?,
                object: mapping.object.as_ref().map(|object| Object {
                    population: (&object.population).into(),
                    key: object.key.clone(),
                }),
            },
            UndefinedLocus::Contract(clause) => Locus::Contract {
                clause: clause.clone(),
            },
            _ => return Err(invalid()),
        };
        Ok(Self {
            position: site.position.to_string(),
            state_key: state_key_text(&site.state_key),
            locus,
            transition: site.transition.clone().map(TransitionIdentity::owned),
            time: site
                .time
                .as_ref()
                .map(|point| {
                    let value = |rational| RationalObject::value(rational, w.bounds, w.storage);
                    Ok::<_, Error>(Time {
                        stamp: value(&point.stamp)?,
                        clocks: point.clocks.iter().map(value).collect::<Result<_, _>>()?,
                    })
                })
                .transpose()?,
        })
    }

    #[implements("FR-072-AC-8")]
    fn read(
        self,
        failure: &Failure,
        reason: &str,
        detail: Option<MalformedNumberDetail>,
        path: &'static str,
        w: &WireLimits<'_>,
    ) -> Result<UndefinedEvaluation, Error> {
        let position = count(&self.position)?;
        if failure.position() != Some(position) {
            return Err(Error::Shape(path));
        }
        let locus = match self.locus {
            Locus::Mapping { row, object } if self.transition.is_none() => {
                UndefinedLocus::Mapping(Box::new(MappingSite {
                    row: read_row(&row)?,
                    object: object
                        .map(|object| {
                            Ok::<_, Error>(ObjectKey {
                                population: object.population.typed(),
                                key: object.key,
                            })
                        })
                        .transpose()?,
                }))
            }
            Locus::Contract { clause } => UndefinedLocus::Contract(clause),
            Locus::Mapping { .. } => return Err(invalid()),
        };
        if !matches_locus(failure, &locus) {
            return Err(invalid());
        }
        let time = self
            .time
            .map(|time| {
                let read = |value: &Value| -> Result<Rational, Error> {
                    RationalObject::read(value, w.bounds, w.storage)?.map_err(|_| invalid())
                };
                Ok::<_, Error>(Box::new(TimedPoint {
                    stamp: read(&time.stamp)?,
                    clocks: time.clocks.iter().map(read).collect::<Result<_, _>>()?,
                }))
            })
            .transpose()?;
        Ok(UndefinedEvaluation {
            site: UndefinedSite {
                position,
                state_key: state_key_from_text(&self.state_key).ok_or_else(invalid)?,
                locus,
                transition: self.transition.map(TransitionIdentity::into_model),
                time,
            },
            cause: read_undefined_with_detail(reason, detail).ok_or_else(invalid)?,
        })
    }
}

impl FailureObject {
    #[implements("FR-072-AC-8")]
    pub(super) fn of(evidence: &FailureEvidence, w: &WireLimits<'_>) -> Result<Self, Error> {
        let failure = &evidence.failure;
        if let Some(evaluation) = &evidence.evaluation {
            if !matches_locus(failure, &evaluation.site.locus) {
                return Err(invalid());
            }
            let site = Site::of(&evaluation.site, w)?;
            let reason = undefined_reason(&evaluation.cause).to_owned();
            let detail = MalformedNumberDetail::from_cause(&evaluation.cause);
            if failure.position() != Some(evaluation.site.position)
                || read_undefined_with_detail(&reason, detail).is_none()
            {
                return Err(invalid());
            }
            let position = site.position.clone();
            return match failure {
                Failure::Undefined { row, .. } => Ok(Self::Undefined {
                    position,
                    row: row_text(row)?,
                    site,
                    reason,
                    detail,
                }),
                Failure::UndefinedContract { clause, .. } => Ok(Self::UndefinedContract {
                    position,
                    clause: clause.clone(),
                    site,
                    reason,
                    detail,
                }),
                _ => Err(invalid()),
            };
        }
        Ok(match failure {
            Failure::InitialNotAbstract { initial } => Self::InitialNotAbstract {
                initial: initial.to_string(),
            },
            Failure::StutterChanged { position } => Self::StutterChanged {
                position: position.to_string(),
            },
            Failure::NoAbstractMatch { position } => Self::NoAbstractMatch {
                position: position.to_string(),
            },
            Failure::AbstractClockGuard {
                position,
                operation,
            } => Self::AbstractClockGuard {
                position: position.to_string(),
                operation: operation.clone(),
            },
            Failure::AbstractTimeInvariant { position, model } => Self::AbstractTimeInvariant {
                position: position.to_string(),
                model: model.clone(),
            },
            Failure::AbstractStepRejected {
                position,
                transition,
                cause,
            } => Self::AbstractStepRejected {
                position: position.to_string(),
                transition: TransitionIdentity::owned(transition.clone()),
                cause: match cause {
                    StepRejection::Precondition { clause } => Rejection::Precondition {
                        clause: clause.clone(),
                    },
                    StepRejection::Frame { code } => Rejection::Frame {
                        code: code.code().to_owned(),
                    },
                    StepRejection::Postcondition => Rejection::Postcondition {},
                },
            },
            Failure::Undefined { .. } | Failure::UndefinedContract { .. } => return Err(invalid()),
            Failure::Divergence {
                constraint,
                protocol_class,
            } => Self::Divergence {
                constraint: constraint.as_ref().map(constraint_wire).transpose()?,
                protocol_class: protocol_class.clone(),
            },
            Failure::AbstractUnfair { constraint } => Self::AbstractUnfair {
                constraint: constraint_wire(constraint)?,
            },
            Failure::HiddenUnfair { constraint } => Self::HiddenUnfair {
                constraint: constraint_wire(constraint)?,
            },
            Failure::RefusalNotPermitted { position, label } => Self::RefusalNotPermitted {
                position: position.to_string(),
                label: label.clone(),
            },
            Failure::TerminalSuccessMismatch {
                position,
                direction,
            } => Self::TerminalSuccessMismatch {
                position: position.to_string(),
                direction: *direction,
            },
        })
    }

    #[implements("FR-072-AC-8")]
    fn read(self, path: &'static str, w: &WireLimits<'_>) -> Result<Box<FailureEvidence>, Error> {
        let mut evaluation = None;
        let failure = match self {
            Self::InitialNotAbstract { initial } => Failure::InitialNotAbstract {
                initial: usize::try_from(count(&initial)?).map_err(|_| invalid())?,
            },
            Self::StutterChanged { position } => Failure::StutterChanged {
                position: count(&position)?,
            },
            Self::NoAbstractMatch { position } => Failure::NoAbstractMatch {
                position: count(&position)?,
            },
            Self::AbstractClockGuard {
                position,
                operation,
            } => Failure::AbstractClockGuard {
                position: count(&position)?,
                operation,
            },
            Self::AbstractTimeInvariant { position, model } => Failure::AbstractTimeInvariant {
                position: count(&position)?,
                model,
            },
            Self::AbstractStepRejected {
                position,
                transition,
                cause,
            } => Failure::AbstractStepRejected {
                position: count(&position)?,
                transition: transition.into_model(),
                cause: match cause {
                    Rejection::Precondition { clause } => StepRejection::Precondition { clause },
                    Rejection::Frame { code } if code == "frame_violation" => {
                        StepRejection::Frame {
                            code: CatalogCode::new("frame_violation", "unauthorized-change"),
                        }
                    }
                    Rejection::Frame { .. } => return Err(invalid()),
                    Rejection::Postcondition {} => StepRejection::Postcondition,
                },
            },
            Self::Undefined {
                position,
                row,
                site,
                reason,
                detail,
            } => {
                let failure = Failure::Undefined {
                    position: count(&position)?,
                    row: read_row(&row)?,
                };
                evaluation = Some(site.read(&failure, &reason, detail, path, w)?);
                failure
            }
            Self::UndefinedContract {
                position,
                clause,
                site,
                reason,
                detail,
            } => {
                let failure = Failure::UndefinedContract {
                    position: count(&position)?,
                    clause,
                };
                evaluation = Some(site.read(&failure, &reason, detail, path, w)?);
                failure
            }
            Self::Divergence {
                constraint,
                protocol_class,
            } => Failure::Divergence {
                constraint: constraint
                    .map(|constraint| read_constraint(constraint, w))
                    .transpose()?,
                protocol_class,
            },
            Self::AbstractUnfair { constraint } => Failure::AbstractUnfair {
                constraint: read_constraint(constraint, w)?,
            },
            Self::HiddenUnfair { constraint } => Failure::HiddenUnfair {
                constraint: read_constraint(constraint, w)?,
            },
            Self::RefusalNotPermitted { position, label } => {
                for field in &label.binder {
                    typed_value(&field.value, "/value").map_err(|_| invalid())?;
                }
                Failure::RefusalNotPermitted {
                    position: count(&position)?,
                    label,
                }
            }
            Self::TerminalSuccessMismatch {
                position,
                direction,
            } => Failure::TerminalSuccessMismatch {
                position: count(&position)?,
                direction,
            },
        };
        Ok(Box::new(FailureEvidence {
            failure,
            evaluation,
        }))
    }

    #[implements("FR-072-AC-8")]
    pub(super) fn pair(
        expected: Self,
        recomputed: Self,
        w: &WireLimits<'_>,
    ) -> Result<DisagreementCause, Error> {
        let expected = expected.read("/disagreement/expected/where/position", w)?;
        let recomputed = recomputed.read("/disagreement/recomputed/where/position", w)?;
        if expected == recomputed {
            return Err(invalid());
        }
        Ok(DisagreementCause::Failure {
            expected,
            recomputed,
        })

    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::result::wire::{CauseFamily, CauseWire, ElementSlot};
    use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind, FairnessOperation};
    use filament_semantic_value::model_transition::ModelTransition;
    use ix_trace_rs::trace;
    use serde_json::json;
    fn w() -> WireLimits<'static> {
        WireLimits::new(
            crate::test_support::fixture_bounds(),
            crate::test_support::fixture_storage(),
        )
    }

    fn pair(expected: Failure, recomputed: Failure) -> DisagreementCause {
        let member = |failure| {
            Box::new(FailureEvidence {
                failure,
                evaluation: None,
            })
        };
        DisagreementCause::Failure {
            expected: member(expected),
            recomputed: member(recomputed),
        }
    }

    fn round_trip(cause: DisagreementCause) -> Value {
        let text = cause.to_json(None, w()).unwrap();
        let CauseWire::Failure {
            expected,
            recomputed,
        } = serde_json::from_str::<CauseWire<ElementSlot>>(&text).unwrap()
        else {
            panic!("refinement disagreement lost")
        };
        let decoded = FailureObject::pair(*expected, *recomputed, &w()).unwrap();
        assert_eq!(decoded.to_json(None, w()).unwrap(), text);
        assert!(decoded.proved().is_none() && decoded.replayed().is_none());
        serde_json::from_str(&text).unwrap()
    }

    #[test]
    #[trace("FR-072-AC-8", "FSpec-FR-323-AC-53")]
    fn failure_wire_round_trips_a_lasso() {
        let constraint = FairnessConstraint::new(
            FairnessKind::Strong,
            FairnessOperation::new(
                crate::test_support::fixture_effective(1),
                "release".into(),
            ),
            FairnessGranularity::Each,
        );
        let value = round_trip(pair(
            Failure::AbstractUnfair {
                constraint: constraint.clone(),
            },
            Failure::HiddenUnfair { constraint },
        ));
        assert_eq!(value["expected"]["kind"], "abstract-unfair");
        assert_eq!(value["recomputed"]["kind"], "hidden-unfair");
        let mut extra = value;
        extra["recomputed"]["position"] = json!("2");
        assert!(DisagreementCause::validate_json_shape_for(
            &extra.to_string(),
            CauseFamily::Refinement,
            w()
        )
        .is_err());
    }

    #[test]
    #[trace("FR-072-AC-8", "FSpec-FR-323-AC-53")]
    fn failure_wire_round_trips_same_kind_same_position_changed_cause() {
        let rejected = |cause| Failure::AbstractStepRejected {
            position: 3,
            transition: ModelTransition::new(
                r#""acquire""#.into(),
                None,
                vec![],
                filament_canonical::Limits::new(u64::MAX),
            )
            .unwrap(),
            cause,
        };
        let value = round_trip(pair(
            rejected(StepRejection::Precondition {
                clause: "free".into(),
            }),
            rejected(StepRejection::Frame {
                code: CatalogCode::new("frame_violation", "unauthorized-change"),
            }),
        ));
        assert_eq!(value["expected"]["cause"]["kind"], "precondition");
        assert_eq!(value["recomputed"]["cause"]["kind"], "frame");
    }

    #[test]
    #[trace("FSpec-FR-478-AC-13")]
    fn failure_wire_compares_the_required_malformed_number_scalar_index() {
        let member = |scalar_index| {
            let clause = "requires-number".to_owned();
            Box::new(FailureEvidence {
                failure: Failure::UndefinedContract {
                    position: 2,
                    clause: clause.clone(),
                },
                evaluation: Some(UndefinedEvaluation {
                    site: UndefinedSite {
                        position: 2,
                        state_key: fsl_eval::simulation::StateKey::from_canonical_bytes(
                            b"[1,[]]".to_vec(),
                        ),
                        locus: UndefinedLocus::Contract(clause),
                        transition: None,
                        time: None,
                    },
                    cause: fsl_eval::temporal::UndefinedCause::Kernel(
                        filament_exact::Undefined::MalformedNumber { scalar_index },
                    ),
                }),
            })
        };
        let value = round_trip(DisagreementCause::Failure {
            expected: member(3),
            recomputed: member(4),
        });
        assert_eq!(value["expected"]["detail"], json!({"scalar_index": "3"}));
        assert_eq!(value["recomputed"]["detail"], json!({"scalar_index": "4"}));
        let accepts = |value: &Value| {
            DisagreementCause::validate_json_shape_for(
                &value.to_string(),
                CauseFamily::Refinement,
                w(),
            )
            .is_ok()
        };
        assert!(accepts(&value));
        let mut equal = value.clone();
        equal["recomputed"]["detail"] = value["expected"]["detail"].clone();
        assert!(!accepts(&equal));
        let mut missing = value;
        missing["expected"]
            .as_object_mut()
            .unwrap()
            .remove("detail");
        assert!(!accepts(&missing));
    }

    #[test]
    #[trace("FR-072-AC-8", "FR-630-AC-15", "FSpec-FR-323-AC-53")]
    fn failure_wire_refuses_equal_missing_extra_wrong_variant() {
        let value = round_trip(pair(
            Failure::StutterChanged { position: 2 },
            Failure::NoAbstractMatch { position: 2 },
        ));
        assert_eq!(
            value,
            json!({"cause":"failure","expected":{"kind":"stutter-changed","position":"2"},"recomputed":{"kind":"no-abstract-match","position":"2"}})
        );
        let accepts = |row: &Value| {
            DisagreementCause::validate_json_shape_for(&row.to_string(), CauseFamily::Refinement, w())
                .is_ok()
        };
        assert!(accepts(&value));
        for family in [CauseFamily::Other, CauseFamily::Witness] {
            assert!(
                DisagreementCause::validate_json_shape_for(&value.to_string(), family, w()).is_err()
            );
        }
        for bad in [
            value["expected"].clone(),
            json!({"kind":"unknown"}),
            json!({"kind":"hidden-unfair","position":"2"}),
            json!({"kind":"stutter-changed","position":"2","constraint":null}),
            json!({"kind":"initial-not-abstract","initial":"18446744073709551616"}),
            json!({"kind":"no-abstract-match","position":2}),
            json!({"kind":"no-abstract-match","position":"02"}),
        ] {
            let mut row = value.clone();
            row["recomputed"] = bad;
            assert!(!accepts(&row), "{row}");
        }
        let mut missing = value.clone();
        missing.as_object_mut().unwrap().remove("recomputed");
        assert!(!accepts(&missing));
        let mut extra = value;
        extra["proved"] = json!("violation");
        assert!(!accepts(&extra));
    }
}
