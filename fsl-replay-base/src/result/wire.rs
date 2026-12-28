// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-269: the [`DisagreementCause`] wire codec and its strict reader.
//!
//! A `Witness` cause's `given` and `derived` records are each present in
//! full or absent (FSpec FR-351 has no partial record). An absent member is
//! an absent JSON member, never `null` or a default (FSpec FR-352-AC-7).
//! The record's members follow FSpec FR-352's `witness` table and its value
//! path FSpec FR-207's `runtime_value` form. The reader refuses an unknown
//! member, an unknown tag, a `null` member and a record missing a component
//! its family assigns.

use std::cell::RefCell;
use std::collections::BTreeMap;

use filament_canonical::{Document, Encode, Limits, Node, NodeRef, Sink, Writer};
#[cfg(test)]
use filament_exact::Value;
#[cfg(test)]
use filament_semantic_value::provenance::OccurrenceKey;
#[cfg(test)]
use filament_semantic_value::value_path::{
    InvocationBinding, InvocationDocumentRef, InvocationIdentity, ObservationIdentity,
    RuntimeValuePath, ValuePathStep, ValuePathSubject,
};
use fsl_foundation::diagnostic::catalog_category;
use fsl_foundation::expression_location_wire::ExpressionLocationWire;
use fsl_foundation::identity_text::WireLimits;
#[cfg(test)]
use fsl_foundation::runtime_value_path_wire::RuntimeValuePathWire;
use fsl_foundation::witness::SeparationStep;
use fsl_package_base::CheckedPackage;
use fsl_semantics::check::CheckedHybridModel;
use ix_trace_rs::{implements, string_edge};
use serde::{Deserialize, Deserializer, Serialize};
use serde_json::value::RawValue;

use super::{
    CauseCodecError, DecidingElement, DisagreementCause, HybridTraceDisagreement,
    ReplayResultVerdict, SeparationReason, SeparationRefusal, WitnessFailure,
};
use crate::hybrid_replay::counterexample::{HybridCounterexample, HybridCounterexampleKind};
use crate::shared_wire::diagnostic::MalformedNumberDetail;
use filament_semantic_value::catalog::Category;

pub mod fairness;
mod refinement;
use refinement::FailureObject;
pub mod temporal;
#[cfg(test)]
mod value;
pub mod witness_record;
use crate::result::wire::witness_record::{present, ElementSlot, Elements, RecordWire};
use fsl_foundation::value_wire::{decode_element, ValueWireContext};

/// The replay arm that owns a typed disagreement.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CauseFamily {
    /// Refinement evidence may name two different failures.
    Refinement,
    /// Function, frame or clause evidence may name a separating witness.
    Witness,
    /// All other replay rows exclude refinement failure pairs.
    Other,
}

impl DisagreementCause {
    /// Validate the closed cause syntax without resolving package declarations.
    ///
    /// This establishes shape only. Full admission still uses [`Self::from_json`]
    /// with the actual owning package. Hybrid causes require that contextual
    /// reader and its original checked hybrid model.
    ///
    /// # Errors
    /// Returns the shared member/value refusal or missing hybrid context.
    #[implements("FR-630-AC-14", "FR-630-AC-15")]
    pub fn validate_json_shape_for(
        text: &str,
        family: CauseFamily,
        w: WireLimits<'_>,
    ) -> Result<(), CauseCodecError> {
        let document = filament_canonical::read(text.as_bytes(), u64::MAX)?;
        let splice = Splice {
            document: &document,
            elements: RefCell::new(Vec::new()),
        };
        let bytes = filament_canonical::to_vec(&splice, Limits::new(u64::MAX))?;
        let wire: CauseWire<ElementSlot> =
            serde_json::from_slice(&bytes).map_err(|_| CauseCodecError::Shape("/disagreement"))?;
        match wire {
            CauseWire::Verdicts { .. } | CauseWire::NoValue { .. } => Ok(()),
            CauseWire::Failure {
                expected,
                recomputed,
            } if family == CauseFamily::Refinement => {
                FailureObject::pair(*expected, *recomputed, &w).map(drop)
            }
            CauseWire::Failure { .. } => Err(CauseCodecError::Shape("/disagreement")),
            CauseWire::Witness { .. } if family != CauseFamily::Witness => {
                Err(CauseCodecError::Shape("/disagreement"))
            }
            CauseWire::Witness {
                given,
                derived,
                failure,
                ..
            } => {
                let elements = splice.elements.into_inner();
                for record in given.into_iter().chain(derived) {
                    record.validate_syntax(&elements, &w)?;
                }
                failure.read()?;
                Ok(())
            }
            CauseWire::HybridTrace { .. } => Err(CauseCodecError::MissingHybridModel),
        }
    }

    /// FR-269: this cause's JSON document.
    #[implements("FR-072-AC-8")]
    pub fn to_json(
        &self,
        hybrid_model: Option<&CheckedHybridModel>,
        w: WireLimits<'_>,
    ) -> Result<String, CauseCodecError> {
        Ok(serde_json::to_string(&CauseWire::<Box<RawValue>>::encode(
            self,
            hybrid_model,
            &w,
        )?)?)
    }

    /// FR-269: read a cause from `text`, refusing any document that is not
    /// exactly a cause this codec writes. Declaration identities resolve
    /// among those `package` admitted.
    #[implements("FR-072-AC-8")]
    pub fn from_json(
        text: &str,
        package: &CheckedPackage,
        hybrid_model: Option<&CheckedHybridModel>,
        w: WireLimits<'_>,
    ) -> Result<Self, CauseCodecError> {
        // The deciding element nests as deep as the value it holds, which
        // serde_json's recursive reader refuses past 128 levels. The shared
        // reader keeps it as a document on the heap; the cause's own members
        // are read by serde from that document with each deciding element
        // replaced by its index, and each element is decoded from its
        // document node on an explicit stack.
        let document = filament_canonical::read(text.as_bytes(), u64::MAX)?;
        let splice = Splice {
            document: &document,
            elements: RefCell::new(Vec::new()),
        };
        let bytes = filament_canonical::to_vec(&splice, Limits::new(u64::MAX))?;
        let wire = serde_json::from_slice::<CauseWire<ElementSlot>>(&bytes)?;
        let keys = ValueWireContext::new(package.checked().scope().types(), w);
        let mut elements = splice
            .elements
            .into_inner()
            .into_iter()
            .map(|node| read_deciding(node, keys).map(Some))
            .collect::<Result<Vec<_>, _>>()?;
        wire.read(keys, &mut elements, hybrid_model)
    }
}

/// A cause document copied as the shared reader holds it, each record's
/// `deciding_element` replaced by its index among `elements`.
struct Splice<'d> {
    document: &'d Document,
    /// The deciding element nodes, in the order their indexes were handed out.
    elements: RefCell<Vec<NodeRef<'d>>>,
}

impl Encode for Splice<'_> {
    /// `#[string_edge]`: finds a cause document's `given`, `derived` and
    /// `deciding_element` members by their wire names.
    #[string_edge]
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        let root = self.document.root();
        let Node::Object(members) = root.node() else {
            return root.encode_into(writer);
        };
        writer.begin_object()?;
        for (name, member) in members {
            writer.name(name)?;
            match (name, member.node()) {
                ("given" | "derived", Node::Object(record)) => {
                    writer.begin_object()?;
                    for (name, member) in record {
                        writer.name(name)?;
                        if name == "deciding_element" {
                            let mut elements = self.elements.borrow_mut();
                            let slot = elements.len();
                            elements.push(member);
                            writer.integer(i128::try_from(slot).unwrap_or(i128::MAX))?;
                        } else {
                            member.encode_into(writer)?;
                        }
                    }
                    writer.end_object()?;
                }
                _ => member.encode_into(writer)?,
            }
        }
        writer.end_object()
    }
}

/// A deciding element read from its document node: a JSON string is a
/// protocol element's canonical string (ADR-036 PA-24), every other form a
/// kernel value.
fn read_deciding(
    node: NodeRef<'_>,
    keys: ValueWireContext<'_>,
) -> Result<DecidingElement, CauseCodecError> {
    match node.node() {
        Node::String(text) => {
            crate::shared_wire::node_id_text::read_node_text(text)
                .map_err(|_| CauseCodecError::Shape("deciding_element"))?;
            Ok(DecidingElement::Protocol(text.to_owned()))
        }
        _ => Ok(DecidingElement::Value(decode_element(node, keys)?)),
    }
}

#[derive(Serialize, Deserialize)]
#[serde(
    tag = "cause",
    rename_all = "kebab-case",
    deny_unknown_fields,
    bound(serialize = "E: Serialize", deserialize = "E: Deserialize<'de>")
)]
#[doc(hidden)]
pub enum CauseWire<E> {
    Failure {
        expected: Box<FailureObject>,
        recomputed: Box<FailureObject>,
    },
    Verdicts {
        proved: VerdictWire,
        replayed: VerdictWire,
    },
    NoValue {
        proved: VerdictWire,
        replayed: VerdictWire,
    },
    Witness {
        proved: VerdictWire,
        replayed: VerdictWire,
        #[serde(
            default,
            deserialize_with = "present",
            skip_serializing_if = "Option::is_none"
        )]
        given: Option<Box<RecordWire<E>>>,
        #[serde(
            default,
            deserialize_with = "present",
            skip_serializing_if = "Option::is_none"
        )]
        derived: Option<Box<RecordWire<E>>>,
        failure: FailureWire,
    },
    HybridTrace {
        disagreement: Box<HybridDisagreementWire>,
    },
}

impl CauseWire<Box<RawValue>> {
    /// Encode the disagreement of a non-refinement replay row.
    #[doc(hidden)]
    #[implements("FR-630-AC-15")]
    pub fn of(
        cause: &DisagreementCause,
        hybrid_model: Option<&CheckedHybridModel>,
        w: &WireLimits<'_>,
    ) -> Result<Self, CauseCodecError> {
        if matches!(cause, DisagreementCause::Failure { .. }) {
            return Err(CauseCodecError::Shape("/disagreement"));
        }
        Self::encode(cause, hybrid_model, w)
    }

    #[implements("FR-072-AC-8")]
    fn encode(
        cause: &DisagreementCause,
        hybrid_model: Option<&CheckedHybridModel>,
        w: &WireLimits<'_>,
    ) -> Result<Self, CauseCodecError> {
        Ok(match cause {
            DisagreementCause::Failure {
                expected,
                recomputed,
            } => {
                let expected = FailureObject::of(expected, w)?;
                let recomputed = FailureObject::of(recomputed, w)?;
                if expected == recomputed {
                    return Err(CauseCodecError::Shape("/disagreement"));
                }
                Self::Failure {
                    expected: Box::new(expected),
                    recomputed: Box::new(recomputed),
                }
            }
            DisagreementCause::Verdicts { proved, replayed } => Self::Verdicts {
                proved: VerdictWire::of(*proved),
                replayed: VerdictWire::of(*replayed),
            },
            DisagreementCause::NoValue { proved, replayed } => Self::NoValue {
                proved: VerdictWire::of(*proved),
                replayed: VerdictWire::of(*replayed),
            },
            DisagreementCause::Witness {
                proved,
                replayed,
                given,
                derived,
                failure,
            } => Self::Witness {
                proved: VerdictWire::of(*proved),
                replayed: VerdictWire::of(*replayed),
                given: given
                    .as_deref()
                    .map(|record| RecordWire::of(record, w))
                    .transpose()?
                    .map(Box::new),
                derived: derived
                    .as_deref()
                    .map(|record| RecordWire::of(record, w))
                    .transpose()?
                    .map(Box::new),
                failure: FailureWire::of(failure),
            },
            DisagreementCause::HybridTrace(disagreement) => Self::HybridTrace {
                disagreement: Box::new(HybridDisagreementWire::of(
                    disagreement,
                    hybrid_model.ok_or(CauseCodecError::MissingHybridModel)?,
                    w,
                )?),
            },
        })
    }
}

impl CauseWire<ElementSlot> {
    #[implements("FR-072-AC-8")]
    fn read(
        self,
        keys: ValueWireContext<'_>,
        elements: &mut Elements,
        hybrid_model: Option<&CheckedHybridModel>,
    ) -> Result<DisagreementCause, CauseCodecError> {
        Ok(match self {
            Self::Failure {
                expected,
                recomputed,
            } => FailureObject::pair(*expected, *recomputed, &keys.limits())?,
            Self::Verdicts { proved, replayed } => DisagreementCause::Verdicts {
                proved: proved.read(),
                replayed: replayed.read(),
            },
            Self::NoValue { proved, replayed } => DisagreementCause::NoValue {
                proved: proved.read(),
                replayed: replayed.read(),
            },
            Self::Witness {
                proved,
                replayed,
                given,
                derived,
                failure,
            } => DisagreementCause::Witness {
                proved: proved.read(),
                replayed: replayed.read(),
                given: given
                    .map(|record| record.read(keys, elements))
                    .transpose()?
                    .map(Box::new),
                derived: derived
                    .map(|record| record.read(keys, elements))
                    .transpose()?
                    .map(Box::new),
                failure: failure.read()?,
            },
            Self::HybridTrace { disagreement } => DisagreementCause::HybridTrace(
                disagreement.read(
                    hybrid_model.ok_or(CauseCodecError::MissingHybridModel)?,
                    &keys.limits(),
                )?,
            ),
        })
    }
}

#[derive(Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "kebab-case", deny_unknown_fields)]
/// Raw serialized hybrid-disagreement data; semantic reading remains model-bound.
#[doc(hidden)]
pub enum HybridDisagreementWire {
    NotReproduced {
        #[serde(deserialize_with = "crate::shared_wire::unique_value")]
        counterexample: serde_json::Value,
    },
    NotExact {
        #[serde(deserialize_with = "crate::shared_wire::unique_value")]
        counterexample: serde_json::Value,
    },
}

impl HybridDisagreementWire {
    fn of(
        disagreement: &HybridTraceDisagreement,
        model: &CheckedHybridModel,
        w: &WireLimits<'_>,
    ) -> Result<Self, CauseCodecError> {
        match disagreement {
            HybridTraceDisagreement::NotReproduced { counterexample } => Ok(Self::NotReproduced {
                counterexample: counterexample_wire(counterexample, model, w)?,
            }),
            HybridTraceDisagreement::NotExact { counterexample } => Ok(Self::NotExact {
                counterexample: counterexample_wire(counterexample, model, w)?,
            }),
        }
    }

    fn read(
        self,
        model: &CheckedHybridModel,
        w: &WireLimits<'_>,
    ) -> Result<HybridTraceDisagreement, CauseCodecError> {
        match self {
            Self::NotReproduced { counterexample } => Ok(HybridTraceDisagreement::NotReproduced {
                counterexample: Box::new(HybridCounterexample::from_wire(&counterexample, model, w)?),
            }),
            Self::NotExact { counterexample } => Ok(HybridTraceDisagreement::NotExact {
                counterexample: Box::new(HybridCounterexample::from_wire(&counterexample, model, w)?),
            }),
        }
    }
}

/// The `hybrid-counterexample` wire of a formula counterexample: the one
/// FR-331 writer, [`HybridCounterexample::to_wire`].
fn counterexample_wire(
    counterexample: &HybridCounterexample,
    model: &CheckedHybridModel,
    w: &WireLimits<'_>,
) -> Result<serde_json::Value, CauseCodecError> {
    let HybridCounterexampleKind::Formula = counterexample.kind else {
        return Err(CauseCodecError::HybridKind);
    };
    crate::hybrid_replay::trace::admit(model, &counterexample.trace, w)?
        .map_err(|_| CauseCodecError::HybridIndex("trace"))?;
    Ok(counterexample.to_wire(model, &|_| serde_json::Value::Null, w)?)
}

/// A verdict on the wire: its category's [`Category::as_str`] label. A
/// proof or replay verdict is never `undefined` (FR-285), so the reader
/// refuses that label and every label `Category` does not spell.
#[derive(Clone, Copy)]
#[doc(hidden)]
pub struct VerdictWire(Category);

impl VerdictWire {
    fn of(verdict: ReplayResultVerdict) -> Self {
        Self(verdict.category())
    }

    fn read(self) -> ReplayResultVerdict {
        ReplayResultVerdict::from_category(self.0)
    }
}

impl Serialize for VerdictWire {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(self.0.as_str())
    }
}

impl<'de> Deserialize<'de> for VerdictWire {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let label = String::deserialize(deserializer)?;
        Category::ALL
            .into_iter()
            .filter(|category| *category != Category::Undefined)
            .find(|category| category.as_str() == label)
            .map(Self)
            .ok_or_else(|| serde::de::Error::custom(format!("not a verdict: {label}")))
    }
}

#[cfg(test)]
mod verdict_tests {
    use super::VerdictWire;
    use filament_semantic_value::catalog::Category;

    /// Every verdict category round-trips through its `as_str` label, and
    /// `undefined` and an unknown label are refused.
    #[test]
    fn verdict_labels_round_trip_and_undefined_is_refused() {
        for category in Category::ALL {
            let label = serde_json::to_string(&VerdictWire(category)).unwrap();
            assert_eq!(label, format!("\"{}\"", category.as_str()));
            let read = serde_json::from_str::<VerdictWire>(&label);
            if category == Category::Undefined {
                assert!(read.is_err(), "undefined must not read");
            } else {
                assert_eq!(read.unwrap().0, category);
            }
        }
        assert!(serde_json::from_str::<VerdictWire>("\"maybe\"").is_err());
    }
}

/// The raw serialized mismatch or separating-witness fields of a disagreement.

#[derive(Serialize, Deserialize)]
#[serde(tag = "failure", rename_all = "kebab-case", deny_unknown_fields)]
#[doc(hidden)]
pub enum FailureWire {
    Mismatch,
    Separation { step: StepName, reason: ReasonWire },
}

/// FR-268's step names.
#[derive(Clone, Copy, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
#[doc(hidden)]
pub enum StepName {
    Quantifier,
    Domain,
    Element,
    Body,
}

#[derive(Serialize, Deserialize)]
#[serde(tag = "reason", rename_all = "kebab-case", deny_unknown_fields)]
/// Raw serialized separation-reason fields; the reader retains catalog validation.
#[doc(hidden)]
pub enum ReasonWire {
    Unmet,
    UndefinedEvaluation {
        expression: ExpressionLocationWire,
        cause: String,
        #[serde(
            default,
            deserialize_with = "present",
            skip_serializing_if = "Option::is_none"
        )]
        detail: Option<MalformedNumberDetail>,
    },
    Refused {
        code: String,
        cause: String,
        fields: BTreeMap<String, String>,
    },
}

impl FailureWire {
    fn of(failure: &WitnessFailure) -> Self {
        match failure {
            WitnessFailure::Mismatch => Self::Mismatch,
            WitnessFailure::Separation { step, reason } => Self::Separation {
                step: match step {
                    SeparationStep::Quantifier => StepName::Quantifier,
                    SeparationStep::Domain => StepName::Domain,
                    SeparationStep::Element => StepName::Element,
                    SeparationStep::Body => StepName::Body,
                },
                reason: match reason {
                    SeparationReason::Unmet => ReasonWire::Unmet,
                    SeparationReason::UndefinedEvaluation {
                        expression,
                        cause,
                        detail,
                    } => ReasonWire::UndefinedEvaluation {
                        expression: ExpressionLocationWire::of(expression),
                        cause: cause.clone(),
                        detail: *detail,
                    },
                    SeparationReason::Refused(refusal) => ReasonWire::Refused {
                        code: refusal.code.clone(),
                        cause: refusal.cause.clone(),
                        fields: refusal.fields.clone(),
                    },
                },
            },
        }
    }

    fn read(self) -> Result<WitnessFailure, CauseCodecError> {
        Ok(match self {
            Self::Mismatch => WitnessFailure::Mismatch,
            Self::Separation { step, reason } => WitnessFailure::Separation {
                step: match step {
                    StepName::Quantifier => SeparationStep::Quantifier,
                    StepName::Domain => SeparationStep::Domain,
                    StepName::Element => SeparationStep::Element,
                    StepName::Body => SeparationStep::Body,
                },
                reason: match reason {
                    ReasonWire::Unmet => SeparationReason::Unmet,
                    ReasonWire::UndefinedEvaluation {
                        expression,
                        cause,
                        detail,
                    } => {
                        if (cause == "malformed-number") != detail.is_some() {
                            return Err(CauseCodecError::Shape("/failure/reason/detail"));
                        }
                        SeparationReason::UndefinedEvaluation {
                            expression: expression.read(),
                            cause,
                            detail,
                        }
                    }
                    ReasonWire::Refused {
                        code,
                        cause,
                        fields,
                    } => SeparationReason::Refused(refusal(code, cause, fields)?),
                },
            },
        })
    }
}

#[cfg(test)]
mod separation_detail_tests {
    use super::*;
    use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
    use fsl_foundation::scalar_wire::U64String;
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    #[test]
    #[trace("FSpec-FR-478-AC-13")]
    fn separation_readback_requires_malformed_number_detail() {
        let reason = |scalar_index| WitnessFailure::Separation {
            step: SeparationStep::Body,
            reason: SeparationReason::UndefinedEvaluation {
                expression: ExpressionLocation::at(ExpressionOwner::Expression, &[1]),
                cause: "malformed-number".to_owned(),
                detail: Some(MalformedNumberDetail {
                    scalar_index: U64String(scalar_index),
                }),
            },
        };
        let original = reason(3);
        let full = serde_json::to_value(FailureWire::of(&original)).unwrap();
        assert_eq!(full["reason"]["detail"], json!({"scalar_index": "3"}));
        let read = |wire: Value| serde_json::from_value::<FailureWire>(wire)?.read();
        assert_eq!(read(full.clone()).unwrap(), original);
        let mut changed = full.clone();
        changed["reason"]["detail"]["scalar_index"] = json!("4");
        assert_eq!(read(changed).unwrap(), reason(4));
        assert_ne!(reason(4), original);
        let mut missing = full.clone();
        missing["reason"].as_object_mut().unwrap().remove("detail");
        assert!(read(missing).is_err());
        let mut wrong_kind = full.clone();
        wrong_kind["reason"]["detail"]["scalar_index"] = json!(3);
        assert!(read(wrong_kind).is_err());
        let mut wrong_cause = full;
        wrong_cause["reason"]["cause"] = json!("division-by-zero");
        assert!(read(wrong_cause).is_err());
    }
}

/// A refusal read from the wire: its code is a catalog code, and its cause
/// and each field name are catalog spellings, lower-case words joined by
/// `-` or `_`.
fn refusal(
    code: String,
    cause: String,
    fields: BTreeMap<String, String>,
) -> Result<SeparationRefusal, CauseCodecError> {
    if catalog_category(&code).is_none() {
        return Err(CauseCodecError::Spelling("code"));
    }
    if !is_spelling(&cause) {
        return Err(CauseCodecError::Spelling("cause"));
    }
    if !fields.keys().all(|name| is_spelling(name)) {
        return Err(CauseCodecError::Spelling("field"));
    }
    Ok(SeparationRefusal {
        code,
        cause,
        fields,
    })
}

/// Whether `text` is a catalog spelling: lower-case ASCII words of letters
/// and digits, joined by single `-` or `_`.
fn is_spelling(text: &str) -> bool {
    !text.is_empty()
        && text.split(['-', '_']).all(|word| {
            !word.is_empty()
                && word
                    .bytes()
                    .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())
        })
}

#[cfg(test)]
fn wire_limits() -> fsl_foundation::identity_text::WireLimits<'static> {
    fsl_foundation::identity_text::WireLimits::new(
        crate::test_support::fixture_bounds(),
        crate::test_support::fixture_storage(),
    )
}

#[cfg(test)]
mod tc235_path_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FSpec-TC-235", "FSpec-FR-207-AC-8", "FSpec-FR-047-AC-9")]
    #[test]
    fn tc235_m22_invocation_binding_paths_use_the_production_codec() {
        let identity = |name: &str| ObservationIdentity {
            authority: "test".to_owned(),
            identity: name.to_owned(),
        };
        let path = |binding| RuntimeValuePath {
            observation: identity("q1"),
            subject: ValuePathSubject::Invocation {
                invocation: InvocationIdentity::Observation(identity("i1")),
                binding,
            },
            steps: vec![ValuePathStep::Field("placed".to_owned())],
        };
        let (bounds, storage) = crate::shared_wire::serde_context();
        let receiver = path(InvocationBinding::Receiver);
        let parameter = path(InvocationBinding::Parameter("flags".to_owned()));
        let mut owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                projected_nodes: 1_000_000,
            },
        );
        assert_eq!(
            fsl_foundation::runtime_value_path::runtime_value_path_cmp(
                &parameter, &receiver, bounds, storage, &mut owner,
            )
            .unwrap(),
            std::cmp::Ordering::Less,
        );
        let encode = |path: &RuntimeValuePath| {
            serde_json::to_value(RuntimeValuePathWire::of(path, &wire_limits()).unwrap()).unwrap()
        };
        let receiver_json = encode(&receiver);
        let parameter_json = encode(&parameter);
        assert_ne!(receiver_json, parameter_json);
        assert_eq!(receiver_json["kind"], "runtime_value");
        assert_eq!(receiver_json["root"]["observation"]["identity"], "q1");
        assert_eq!(
            receiver_json["root"]["subject"]["invocation"]["identity"],
            "i1"
        );
        assert_eq!(receiver_json["root"]["subject"]["binding"], "receiver");
        assert!(receiver_json["root"]["subject"].get("parameter").is_none());
        assert_eq!(parameter_json["root"]["subject"]["binding"], "parameter");
        assert_eq!(parameter_json["root"]["subject"]["parameter"], "flags");
        for json in [&receiver_json, &parameter_json] {
            assert_eq!(json["steps"].as_array().unwrap().len(), 1);
            assert_eq!(json["steps"][0]["tag"], "field");
            assert_eq!(json["steps"][0]["name"], "placed");
            let wire: RuntimeValuePathWire = serde_json::from_value(json.clone()).unwrap();
            wire.validate_shape(&wire_limits()).unwrap();
        }
        assert_ne!(receiver_json, parameter_json);
        let process = RuntimeValuePath {
            observation: identity("q1"),
            subject: ValuePathSubject::Object(crate::test_support::fixture_object_reference(
                crate::fixture_universe(1),
                crate::fixture_effective(2),
                "r1",
            )),
            steps: vec![ValuePathStep::Member("attempts".to_owned())],
        };
        let process_json = encode(&process);
        assert_eq!(process_json["root"]["subject"]["tag"], "object");
        assert!(process_json["root"]["subject"].get("binding").is_none());
        for (path, expected_binding) in
            [(&receiver_json, "receiver"), (&parameter_json, "parameter")]
        {
            let wire: RuntimeValuePathWire = serde_json::from_value(path.clone()).unwrap();
            assert_eq!(serde_json::to_value(wire).unwrap(), *path);
            assert_eq!(path["root"]["subject"]["binding"], expected_binding);
        }
        let mut missing_parameter = parameter_json.clone();
        missing_parameter["root"]["subject"]
            .as_object_mut()
            .unwrap()
            .remove("parameter");
        let wire: RuntimeValuePathWire = serde_json::from_value(missing_parameter).unwrap();
        assert!(matches!(
            wire.validate_shape(&wire_limits()),
            Err(fsl_foundation::value_wire::ValueWireError::Shape(
                "invocation_binding"
            ))
        ));
        let mut unknown_binding = receiver_json;
        unknown_binding["root"]["subject"]["binding"] = serde_json::json!("context");
        assert!(serde_json::from_value::<RuntimeValuePathWire>(unknown_binding).is_err());
    }

    #[trace("FSpec-TC-429", "FSpec-FR-207-AC-13", "FSpec-FR-323-AC-50")]
    #[test]
    fn function_parameter_paths_keep_the_four_label_invocation_identity() {
        let path = |revision: &str| RuntimeValuePath {
            observation: ObservationIdentity {
                authority: "test".to_owned(),
                identity: "q1".to_owned(),
            },
            subject: ValuePathSubject::Invocation {
                invocation: InvocationIdentity::Document(InvocationDocumentRef {
                    authority: "test".to_owned(),
                    identity: "ix://test/invocation".to_owned(),
                    revision_namespace: "commits".to_owned(),
                    revision: revision.to_owned(),
                }),
                binding: InvocationBinding::Parameter("q".to_owned()),
            },
            steps: vec![ValuePathStep::Index(2)],
        };
        let first = path("a1");
        let second = path("b2");
        let json = serde_json::to_value(RuntimeValuePathWire::of(&first, &wire_limits()).unwrap()).unwrap();
        let second_json = serde_json::to_value(RuntimeValuePathWire::of(&second, &wire_limits()).unwrap()).unwrap();
        assert_ne!(json, second_json);
        assert_eq!(json["root"]["subject"]["tag"], "invocation");
        assert_eq!(json["root"]["subject"]["invocation"]["authority"], "test");
        assert_eq!(
            json["root"]["subject"]["invocation"]["identity"],
            "ix://test/invocation"
        );
        assert_eq!(
            json["root"]["subject"]["invocation"]["revision_namespace"],
            "commits"
        );
        assert_eq!(json["root"]["subject"]["invocation"]["revision"], "a1");
        assert_eq!(json["root"]["subject"]["binding"], "parameter");
        assert_eq!(json["root"]["subject"]["parameter"], "q");
        assert_eq!(
            json["steps"],
            serde_json::json!([{"tag": "index", "index": 2}])
        );
        let wire: RuntimeValuePathWire = serde_json::from_value(json.clone()).unwrap();
        wire.validate_shape(&wire_limits()).unwrap();
        assert_eq!(serde_json::to_value(wire).unwrap(), json);
    }

    #[trace("FSpec-FR-207-AC-13")]
    #[test]
    fn map_key_path_steps_use_the_canonical_typed_value_encoding() {
        let path = RuntimeValuePath {
            observation: ObservationIdentity {
                authority: "test".to_owned(),
                identity: "q1".to_owned(),
            },
            subject: ValuePathSubject::Built(OccurrenceKey::new(
                crate::fixture_node(1),
                crate::test_support::fixture_origin("test", 0),
            )),
            steps: vec![ValuePathStep::MapKey(Value::Boolean(true))],
        };
        let encoded = serde_json::to_value(RuntimeValuePathWire::of(&path, &wire_limits()).unwrap()).unwrap();
        let equivalent = RuntimeValuePath {
            observation: path.observation.clone(),
            subject: path.subject.clone(),
            steps: vec![ValuePathStep::MapKey(Value::Boolean(true))],
        };
        let (bounds, storage) = crate::shared_wire::serde_context();
        let mut owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                projected_nodes: 1_000,
            },
        );
        assert!(
            fsl_foundation::runtime_value_path::runtime_value_path_equal(
                &path,
                &equivalent,
                bounds,
                storage,
                &mut owner,
            )
            .unwrap()
        );
        assert_eq!(
            serde_json::to_vec(&RuntimeValuePathWire::of(&path, &wire_limits()).unwrap()).unwrap(),
            serde_json::to_vec(&RuntimeValuePathWire::of(&equivalent, &wire_limits()).unwrap()).unwrap(),
            "typed equality and the established path wire have identical identity semantics"
        );
        let different_key = RuntimeValuePath {
            observation: path.observation.clone(),
            subject: path.subject.clone(),
            steps: vec![ValuePathStep::MapKey(Value::Boolean(false))],
        };
        // Admission is cumulative, so each comparison is funded by its own
        // owner under the same caps.
        let mut second = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                projected_nodes: 1_000,
            },
        );
        assert!(
            !fsl_foundation::runtime_value_path::runtime_value_path_equal(
                &path,
                &different_key,
                bounds,
                storage,
                &mut second,
            )
            .unwrap()
        );
        let mut denied = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                projected_nodes: 0,
            },
        );
        assert!(matches!(
            fsl_foundation::runtime_value_path::runtime_value_path_equal(
                &path,
                &equivalent,
                bounds,
                storage,
                &mut denied,
            ),
            Err(
                fsl_foundation::runtime_value_path::RuntimeValuePathCompareFailure::Admission(
                    fsl_foundation::budget::OutputAdmissionFailure::ProjectedNodes { limit: 0, .. }
                )
            )
        ));
        let key = encoded["steps"][0]["key"].as_object().unwrap();
        assert_eq!(key.get("kind"), Some(&serde_json::json!("boolean")));
        assert_eq!(key.get("value"), Some(&serde_json::json!(true)));
        assert_eq!(
            serde_json::to_string(&encoded["steps"][0]["key"]).unwrap(),
            "{\"kind\":\"boolean\",\"value\":true}"
        );
    }

    /// A `reference` step carries the referenced object's declared identity
    /// as `object` (FSpec FR-207's serialization), and a malformed identity
    /// refuses at shape validation.
    #[trace("FSpec-FR-207-AC-10")]
    #[test]
    fn a_reference_step_serializes_the_referenced_object_identity() {
        let object = |key: &str| {
            crate::test_support::fixture_object_reference(
                crate::fixture_universe(1),
                crate::fixture_effective(2),
                key,
            )
        };
        let path = RuntimeValuePath {
            observation: ObservationIdentity {
                authority: "test".to_owned(),
                identity: "q1".to_owned(),
            },
            subject: ValuePathSubject::Object(object("child")),
            steps: vec![
                ValuePathStep::Member("parent".to_owned()),
                ValuePathStep::Reference(object("root")),
            ],
        };
        let json = serde_json::to_value(RuntimeValuePathWire::of(&path, &wire_limits()).unwrap()).unwrap();
        assert_eq!(
            json["steps"][1],
            serde_json::json!({
                "tag": "reference",
                "object": {
                    "universe": crate::id_text::universe_text(&crate::fixture_universe(1), &wire_limits()).unwrap(),
                    "type": crate::id_text::effective_text(&crate::fixture_effective(2)).unwrap(),
                    "object_identity": "root",
                },
            })
        );
        let wire: RuntimeValuePathWire = serde_json::from_value(json.clone()).unwrap();
        wire.validate_shape(&wire_limits()).unwrap();
        let mut malformed = json;
        malformed["steps"][1]["object"]["universe"] = serde_json::json!("not hex");
        let wire: RuntimeValuePathWire = serde_json::from_value(malformed).unwrap();
        assert!(wire.validate_shape(&wire_limits()).is_err());
    }
}

#[cfg(test)]
mod hybrid_duplicate_member_tests {
    use super::HybridDisagreementWire;
    use ix_trace_rs::trace;

    /// FR-450-AC-21: the cause codec refuses a member written twice on the
    /// counterexample wire, at any depth, as the declared structs did.
    #[trace("FR-450-AC-21")]
    #[test]
    fn a_duplicate_member_of_the_counterexample_wire_is_refused() {
        let once = r#"{"type":"not-reproduced","counterexample":{"type":"hybrid-counterexample","kind":"formula","trace":{"jumps":[],"start":{}}}}"#;
        assert!(serde_json::from_str::<HybridDisagreementWire>(once).is_ok());
        for twice in [
            r#"{"type":"not-reproduced","counterexample":{"type":"hybrid-counterexample","kind":"formula","kind":"formula","trace":{"jumps":[],"start":{}}}}"#,
            r#"{"type":"not-reproduced","counterexample":{"type":"hybrid-counterexample","kind":"formula","trace":{"jumps":[],"start":{},"start":{}}}}"#,
            r#"{"type":"not-reproduced","counterexample":{"type":"hybrid-counterexample","kind":"formula","trace":{"jumps":[{"a":1,"a":1}],"start":{}}}}"#,
        ] {
            let refusal = serde_json::from_str::<HybridDisagreementWire>(twice)
                .err()
                .expect(twice);
            assert!(
                refusal.to_string().contains("duplicate member"),
                "{refusal}"
            );
        }
    }
}
