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
use filament_exact::{Origin, Role, Value};
use filament_semantic_value::declaration::EnvironmentFailure;
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Declaration, OperationClauseKind,
};
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::value_path::{
    InvocationBinding, InvocationDocumentRef, InvocationIdentity, ObservationIdentity,
    RuntimeValuePath, ValuePathStep, ValuePathSubject,
};
use fsl_foundation::diagnostic::catalog_category;
use fsl_foundation::witness::SeparationStep;
use fsl_package::CheckedPackage;
use fsl_semantics::check::CheckedHybridModel;
use ix_trace_rs::{implements, string_edge};
use serde::{Deserialize, Deserializer, Serialize};
use serde_json::value::RawValue;

use super::{
    DecidingElement, DisagreementCause, HybridTraceDisagreement, SeparatingWitnessRecord,
    SeparationReason, SeparationRefusal, Verdict, WitnessFailure,
};
use crate::hybrid_replay::{HybridCounterexample, HybridCounterexampleKind};
use crate::identity::TracePosition;
use filament_semantic_value::catalog::Category;

mod replay;
mod value;
use value::{
    decode_element, encode_element, encoded_element_len, reference_of,
    validate_boolean_element_shape, validate_element_shape, Keys,
};

/// Why a [`DisagreementCause`] did not encode or read.
#[derive(Debug, thiserror::Error)]
pub enum CauseCodecError {
    /// The document is not a cause this reader admits: malformed JSON, an
    /// unknown or missing member, an unknown tag, or a `null` member.
    #[error("the cause document does not read: {0}")]
    Malformed(#[from] serde_json::Error),
    /// A digest member is not 64 lowercase hexadecimal digits.
    #[error("the member {0} is not a 32-byte lowercase hex digest")]
    Digest(&'static str),
    /// An integer member is not a decimal integer.
    #[error("the member {0} is not a decimal integer")]
    Integer(&'static str),
    /// An identity member is empty.
    #[error("the member {0} is empty")]
    Empty(&'static str),
    /// A record naming a deciding quantifier carries no index: a collection
    /// quantifier's family assigns one (FSpec FR-351).
    #[error("a record naming a deciding quantifier carries no index")]
    MissingIndex,
    /// The document is not well-formed JSON the shared reader admits.
    #[error("the cause document is not readable JSON: {0}")]
    Read(#[from] filament_canonical::ReadError),
    /// `filament-canonical` refused to write or re-write a form.
    #[error("the cause document does not encode canonically: {0}")]
    Canonical(#[from] filament_canonical::Error),
    /// A deciding element's document is not one of the typed forms: a form
    /// that is no object, or lacks, repeats or adds a member.
    #[error("the deciding element is malformed: {0}")]
    Shape(&'static str),
    /// A deciding element of a kind this codec has no encoding for: a
    /// population, which no claim's domain holds.
    #[error("the deciding element's kind has no encoding")]
    UnsupportedElement,
    /// A declaration identity the checked package does not hold.
    #[error("the member {0} names no declaration of the checked package")]
    Unresolved(&'static str),
    /// A value member outside its kind's domain, or not in canonical form.
    #[error("the {0} is not a canonical value of its kind")]
    Value(&'static str),
    /// A refusal's code is not a catalog code, or its cause or a field name
    /// is empty or not a catalog spelling.
    #[error("the refusal's {0} is not a catalog spelling")]
    Spelling(&'static str),
    /// A semantic-incomplete snapshot has not completed its owner-funded projection.
    #[error("semantic-incomplete fields are unavailable at the wire boundary: {0:?}")]
    IncompleteProjection(fsl_foundation::semantic_incomplete::IncompleteProjectionState),
    /// Owner-funded projection stopped at the request's output owner.
    #[error("semantic-incomplete projection admission stopped: {0:?}")]
    IncompleteProjectionAdmission(fsl_foundation::budget::OutputAdmissionFailure),
    /// Projection's native reserve/initialization failed after owner admission.
    #[error("semantic-incomplete projection could not materialize native output: {0:?}")]
    IncompleteProjectionNative(IncompleteProjectionNativeFailure),
    /// A runtime value path reached an output boundary without its request owner.
    #[error("runtime value path output has no request admission owner")]
    OutputAdmissionUnavailable,
    /// The request owner refused path-encoding work or retained output bytes.
    #[error("runtime value path output admission stopped: {0:?}")]
    OutputAdmission(fsl_foundation::budget::OutputAdmissionFailure),
    /// Path work or byte counts overflowed native addressable size.
    #[error("runtime value path output size overflowed")]
    PathAdmissionSizeOverflow,
    /// A shared structural node comparison could not reserve its continuation.
    #[error("checked node comparison allocation failed: {0:?}")]
    NodeComparisonAllocation(
        filament_contract_model::CheckedNodeComparisonError<core::convert::Infallible>,
    ),
    /// A shared exact identity decoder refused its typed input or allocation.
    #[error("exact identity read failed: {0}")]
    IdentityRead(filament_exact::node_wire::NodeWireError),
    /// A shared exact identity comparison retained its native or caller failure.
    #[error("exact identity comparison failed: {0:?}")]
    IdentityComparison(
        filament_exact::ValueFundingError<fsl_foundation::budget::OutputAdmissionFailure>,
    ),
    /// A member's membership in its declared type was not decided because
    /// the type environment could not reserve storage (`resource_exhausted`):
    /// never a [`Self::Value`] refusal.
    #[error("the {member} could not be admitted: {failure:?}")]
    Storage {
        /// The member whose admission was undecided.
        member: &'static str,
        /// The kernel's storage failure.
        failure: EnvironmentFailure,
    },
    /// A hybrid trace cause requires the checked model whose names it uses.
    #[error("a hybrid trace cause requires its checked model")]
    MissingHybridModel,
    /// A typed trace index does not name an entry in its checked model.
    #[error("the hybrid trace's {0} index is not present in the checked model")]
    HybridIndex(&'static str),
    /// A hybrid counterexample wire value `HybridCounterexample::from_wire` refuses.
    #[error(transparent)]
    HybridWire(#[from] crate::hybrid_replay::HybridWireRefusal),
    /// This cause codec currently admits only the formula counterexample arm.
    #[error("the hybrid counterexample kind is not supported by this codec")]
    HybridKind,
}

/// A native failure distinct from an output-owner refusal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IncompleteProjectionNativeFailure {
    /// The allocator denied an admitted reserve.
    Allocation { requested: usize },
    /// A projected native layout could not be represented.
    Capacity { requested: usize },
}

/// A [`CauseCodecError::Shape`] refusal.
impl DisagreementCause {
    /// Validate the closed cause syntax without resolving package declarations.
    ///
    /// This establishes shape only. Full admission still uses [`Self::from_json`]
    /// with the actual owning package. Hybrid causes require that contextual
    /// reader and its original checked hybrid model.
    ///
    /// # Errors
    /// Returns the shared member/value refusal or missing hybrid context.
    #[implements("FR-630-AC-14")]
    pub fn validate_json_shape(text: &str) -> Result<(), CauseCodecError> {
        let document = filament_canonical::read(text.as_bytes(), u64::MAX)?;
        let splice = Splice {
            document: &document,
            elements: RefCell::new(Vec::new()),
        };
        let bytes = filament_canonical::to_vec(&splice, Limits::new(u64::MAX))?;
        let wire: CauseWire<ElementSlot> = serde_json::from_slice(&bytes)?;
        match wire {
            CauseWire::Verdicts { .. } | CauseWire::NoValue { .. } => Ok(()),
            CauseWire::Witness {
                given,
                derived,
                failure,
                ..
            } => {
                let elements = splice.elements.into_inner();
                for record in given.into_iter().chain(derived) {
                    record.validate_syntax(&elements)?;
                }
                failure.read()?;
                Ok(())
            }
            CauseWire::HybridTrace { .. } => Err(CauseCodecError::MissingHybridModel),
        }
    }

    /// FR-269: this cause's JSON document.
    pub fn to_json(
        &self,
        hybrid_model: Option<&CheckedHybridModel>,
    ) -> Result<String, CauseCodecError> {
        Ok(serde_json::to_string(&CauseWire::<Box<RawValue>>::of(
            self,
            hybrid_model,
        )?)?)
    }

    /// FR-269: read a cause from `text`, refusing any document that is not
    /// exactly a cause this codec writes. Declaration identities resolve
    /// among those `package` admitted.
    pub fn from_json(
        text: &str,
        package: &CheckedPackage,
        hybrid_model: Option<&CheckedHybridModel>,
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
        let keys = Keys::new(package);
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

/// The index of a deciding element among those a [`Splice`] collected.
#[derive(Clone, Copy, Deserialize)]
#[serde(transparent)]
struct ElementSlot(usize);

/// The deciding elements read from a document, each taken once.
type Elements = [Option<DecidingElement>];

/// The deciding element at `slot`, moved out of `elements`.
fn take(elements: &mut Elements, slot: ElementSlot) -> Result<DecidingElement, CauseCodecError> {
    elements
        .get_mut(slot.0)
        .and_then(Option::take)
        .ok_or_else(|| crate::fault::malformed_cause("a deciding element is read twice"))
}

/// A deciding element read from its document node: a JSON string is a
/// protocol element's canonical string (ADR-036 PA-24), every other form a
/// kernel value.
fn read_deciding(node: NodeRef<'_>, keys: Keys<'_>) -> Result<DecidingElement, CauseCodecError> {
    match node.node() {
        Node::String(text) => {
            crate::protocol_analysis::read_node_text(text)
                .map_err(|_| CauseCodecError::Shape("deciding_element"))?;
            Ok(DecidingElement::Protocol(text.to_owned()))
        }
        _ => decode_element(node, keys).map(DecidingElement::Value),
    }
}

/// An optional member that must be absent rather than `null`: present, it
/// reads as `T` (so `null` refuses); absent, `#[serde(default)]` gives
/// `None`.
fn present<'de, D, T>(deserializer: D) -> Result<Option<T>, D::Error>
where
    D: Deserializer<'de>,
    T: Deserialize<'de>,
{
    T::deserialize(deserializer).map(Some)
}

#[derive(Serialize, Deserialize)]
#[serde(
    tag = "cause",
    rename_all = "kebab-case",
    deny_unknown_fields,
    bound(serialize = "E: Serialize", deserialize = "E: Deserialize<'de>")
)]
enum CauseWire<E> {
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
    fn of(
        cause: &DisagreementCause,
        hybrid_model: Option<&CheckedHybridModel>,
    ) -> Result<Self, CauseCodecError> {
        Ok(match cause {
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
                    .map(RecordWire::of)
                    .transpose()?
                    .map(Box::new),
                derived: derived
                    .as_deref()
                    .map(RecordWire::of)
                    .transpose()?
                    .map(Box::new),
                failure: FailureWire::of(failure),
            },
            DisagreementCause::HybridTrace(disagreement) => Self::HybridTrace {
                disagreement: Box::new(HybridDisagreementWire::of(
                    disagreement,
                    hybrid_model.ok_or(CauseCodecError::MissingHybridModel)?,
                )?),
            },
        })
    }
}

impl CauseWire<ElementSlot> {
    fn read(
        self,
        keys: Keys<'_>,
        elements: &mut Elements,
        hybrid_model: Option<&CheckedHybridModel>,
    ) -> Result<DisagreementCause, CauseCodecError> {
        Ok(match self {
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
                disagreement.read(hybrid_model.ok_or(CauseCodecError::MissingHybridModel)?)?,
            ),
        })
    }
}

#[derive(Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "kebab-case", deny_unknown_fields)]
enum HybridDisagreementWire {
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
    ) -> Result<Self, CauseCodecError> {
        match disagreement {
            HybridTraceDisagreement::NotReproduced { counterexample } => Ok(Self::NotReproduced {
                counterexample: counterexample_wire(counterexample, model)?,
            }),
            HybridTraceDisagreement::NotExact { counterexample } => Ok(Self::NotExact {
                counterexample: counterexample_wire(counterexample, model)?,
            }),
        }
    }

    fn read(self, model: &CheckedHybridModel) -> Result<HybridTraceDisagreement, CauseCodecError> {
        match self {
            Self::NotReproduced { counterexample } => Ok(HybridTraceDisagreement::NotReproduced {
                counterexample: Box::new(HybridCounterexample::from_wire(&counterexample, model)?),
            }),
            Self::NotExact { counterexample } => Ok(HybridTraceDisagreement::NotExact {
                counterexample: Box::new(HybridCounterexample::from_wire(&counterexample, model)?),
            }),
        }
    }
}

/// The `hybrid-counterexample` wire of a formula counterexample: the one
/// FR-331 writer, [`HybridCounterexample::to_wire`].
fn counterexample_wire(
    counterexample: &HybridCounterexample,
    model: &CheckedHybridModel,
) -> Result<serde_json::Value, CauseCodecError> {
    let HybridCounterexampleKind::Formula = counterexample.kind else {
        return Err(CauseCodecError::HybridKind);
    };
    crate::hybrid_replay::admit(model, &counterexample.trace)
        .map_err(|_| CauseCodecError::HybridIndex("trace"))?;
    Ok(counterexample.to_wire(model, &|_| serde_json::Value::Null))
}

/// A verdict on the wire: its category's [`Category::as_str`] label. A
/// proof or replay verdict is never `undefined` (FR-285), so the reader
/// refuses that label and every label `Category` does not spell.
#[derive(Clone, Copy)]
struct VerdictWire(Category);

impl VerdictWire {
    fn of(verdict: Verdict) -> Self {
        Self(verdict.category())
    }

    fn read(self) -> Verdict {
        Verdict::from_category(self.0)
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

/// FSpec FR-352's `witness` record.
#[derive(Serialize, Deserialize)]
#[serde(
    deny_unknown_fields,
    bound(serialize = "E: Serialize", deserialize = "E: Deserialize<'de>")
)]
pub(crate) struct RecordWire<E> {
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    quantifier: Option<OccurrenceWire>,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    deciding_comparison: Option<OccurrenceWire>,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    operands: Option<Vec<Box<RawValue>>>,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    decision_path: Option<Vec<OccurrenceWire>>,
    deciding_element: E,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    index: Option<u64>,
    value_path: PathWire,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    trace_position: Option<String>,
}

impl RecordWire<Box<RawValue>> {
    pub(crate) fn of(record: &SeparatingWitnessRecord) -> Result<Self, CauseCodecError> {
        let comparison = match (
            &record.deciding_comparison,
            &record.operands,
            &record.decision_path,
        ) {
            (None, None, None) => None,
            (Some(comparison), Some(operands), Some(path))
                if record.quantifier.is_none()
                    && record.index.is_none()
                    && !path.is_empty()
                    && operands.len() == 2 =>
            {
                Some((comparison, operands, path))
            }
            _ => return Err(CauseCodecError::Shape("deciding_comparison")),
        };
        let deciding_element = match &record.deciding_element {
            DecidingElement::Value(value) => {
                if comparison.is_none() && record.index.is_none() {
                    return Err(CauseCodecError::MissingIndex);
                }
                if comparison.is_none() && record.quantifier.is_none() {
                    return Err(CauseCodecError::Shape("quantifier"));
                }
                encode_element(value)?
            }
            DecidingElement::Protocol(node) => {
                if record.quantifier.is_some() {
                    return Err(CauseCodecError::Shape("quantifier"));
                }
                if record.index.is_some() {
                    return Err(CauseCodecError::Shape("index"));
                }
                if record.trace_position.is_none() {
                    return Err(CauseCodecError::Shape("trace_position"));
                }
                if comparison.is_some() {
                    return Err(CauseCodecError::Shape("deciding_comparison"));
                }
                crate::protocol_analysis::read_node_text(node)
                    .map_err(|_| CauseCodecError::Shape("deciding_element"))?;
                RawValue::from_string(serde_json::to_string(node)?)?
            }
        };
        let operands = comparison
            .map(|(_, operands, _)| {
                operands
                    .iter()
                    .map(encode_element)
                    .collect::<Result<Vec<_>, _>>()
            })
            .transpose()?;
        Ok(Self {
            quantifier: record.quantifier.as_ref().map(OccurrenceWire::of),
            deciding_comparison: record.deciding_comparison.as_ref().map(OccurrenceWire::of),
            operands,
            decision_path: record
                .decision_path
                .as_ref()
                .map(|path| path.iter().map(OccurrenceWire::of).collect()),
            deciding_element,
            index: record.index,
            value_path: PathWire::of(&record.value_path)?,
            trace_position: record
                .trace_position
                .as_ref()
                .map(|position| position.as_str().to_owned()),
        })
    }

    /// Validate the state-clause subset of the shared witness shape without
    /// resolving its deciding value against an in-memory checked package.
    pub(crate) fn validate_state(&self) -> Result<(), CauseCodecError> {
        if self.trace_position.is_some() {
            return Err(CauseCodecError::Shape("trace_position"));
        }
        match (
            &self.deciding_comparison,
            &self.operands,
            &self.decision_path,
        ) {
            (Some(comparison), Some(operands), Some(path)) => {
                if self.quantifier.is_some() {
                    return Err(CauseCodecError::Shape("quantifier"));
                }
                if self.index.is_some() {
                    return Err(CauseCodecError::Shape("index"));
                }
                comparison.clone().read()?;
                if operands.len() != 2 {
                    return Err(CauseCodecError::Shape("operands"));
                }
                if path.is_empty() {
                    return Err(CauseCodecError::Shape("decision_path"));
                }
                for occurrence in path {
                    occurrence.clone().read()?;
                }
                let value =
                    filament_canonical::read(self.deciding_element.get().as_bytes(), u64::MAX)
                        .map_err(|_| CauseCodecError::Shape("deciding_element"))?;
                validate_boolean_element_shape(value.root())
                    .map_err(|_| CauseCodecError::Shape("deciding_element"))?;
                for operand in operands {
                    let value = filament_canonical::read(operand.get().as_bytes(), u64::MAX)
                        .map_err(|_| CauseCodecError::Shape("operands"))?;
                    validate_element_shape(value.root())
                        .map_err(|_| CauseCodecError::Shape("operands"))?;
                }
            }
            (Some(_), None, Some(_)) => return Err(CauseCodecError::Shape("operands")),
            (None, None, None) => {
                if self.index.is_none() {
                    return Err(CauseCodecError::MissingIndex);
                }
                self.quantifier
                    .clone()
                    .ok_or(CauseCodecError::Shape("quantifier"))?
                    .read()?;
                let value =
                    filament_canonical::read(self.deciding_element.get().as_bytes(), u64::MAX)
                        .map_err(|_| CauseCodecError::Shape("deciding_element"))?;
                validate_element_shape(value.root())
                    .map_err(|_| CauseCodecError::Shape("deciding_element"))?;
            }
            _ => return Err(CauseCodecError::Shape("deciding_comparison")),
        }
        self.value_path
            .validate_shape()
            .map_err(|_| CauseCodecError::Shape("value_path"))?;
        Ok(())
    }

    /// Decode a state-clause witness against the exact checked package that
    /// owns its declaration keys. The wire reader can validate shape alone;
    /// a consumer supplies the package for semantic identity resolution.
    pub(crate) fn read_state(
        &self,
        package: &CheckedPackage,
        element: NodeRef<'_>,
    ) -> Result<SeparatingWitnessRecord, CauseCodecError> {
        let keys = Keys::new(package);
        let deciding_comparison = self
            .deciding_comparison
            .clone()
            .map(OccurrenceWire::read)
            .transpose()?;
        let operands = self
            .operands
            .as_ref()
            .map(|values| {
                let [left, right] = values.as_slice() else {
                    return Err(CauseCodecError::Shape("operands"));
                };
                let left = filament_canonical::read(left.get().as_bytes(), u64::MAX)
                    .map_err(|_| CauseCodecError::Shape("operands"))?;
                let right = filament_canonical::read(right.get().as_bytes(), u64::MAX)
                    .map_err(|_| CauseCodecError::Shape("operands"))?;
                Ok([
                    decode_element(left.root(), keys)?,
                    decode_element(right.root(), keys)?,
                ])
            })
            .transpose()?;
        let decision_path = self
            .decision_path
            .clone()
            .map(|path| path.into_iter().map(OccurrenceWire::read).collect())
            .transpose()?;
        let quantifier = self
            .quantifier
            .clone()
            .map(OccurrenceWire::read)
            .transpose()?;
        Ok(SeparatingWitnessRecord {
            quantifier,
            deciding_comparison,
            operands,
            decision_path,
            deciding_element: DecidingElement::Value(decode_element(element, keys)?),
            index: self.index,
            value_path: self.value_path.clone().read(keys)?,
            trace_position: self
                .trace_position
                .as_ref()
                .map(|p| TracePosition::new(p.clone())),
        })
    }
}

/// Package-independent shape check for a `/2` deciding element.
pub(crate) fn validate_state_element(node: NodeRef<'_>) -> Result<(), CauseCodecError> {
    validate_element_shape(node).map_err(|_| CauseCodecError::Shape("deciding_element"))
}

/// FR-269's element encoding of `value`, as the canonical JSON text a carried
/// clause state writes a capture in (FR-820 "Bytes"); `None` when a
/// `filament-canonical` limit or number bound refuses it.
pub(crate) fn encode_state_value(value: &Value) -> Option<String> {
    encode_element(value).ok().map(|raw| raw.get().to_owned())
}

/// The value [`encode_state_value`] wrote, read against `package`'s admitted
/// declarations; `None` for text that is not one closed element form.
pub(crate) fn decode_state_value(package: &CheckedPackage, text: &str) -> Option<Value> {
    let document = filament_canonical::read(text.as_bytes(), u64::MAX).ok()?;
    validate_element_shape(document.root()).ok()?;
    decode_element(document.root(), Keys::new(package)).ok()
}

/// FSpec FR-352's `witness` on a protocol-analysis record: FR-351's protocol
/// family, with no `quantifier` and no `index` (members the closed shape
/// refuses), a `deciding_element` holding a node id's canonical text, a
/// `value_path` at the assessed root with no steps, and a canonical decimal
/// `trace_position`.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct ProtocolWitnessWire {
    deciding_element: String,
    value_path: PathWire,
    trace_position: String,
}

impl ProtocolWitnessWire {
    /// The wire form of a protocol family's record.
    pub(crate) fn of(record: &SeparatingWitnessRecord) -> Result<Self, CauseCodecError> {
        let DecidingElement::Protocol(node) = &record.deciding_element else {
            return Err(CauseCodecError::Shape("deciding_element"));
        };
        if record.quantifier.is_some() {
            return Err(CauseCodecError::Shape("quantifier"));
        }
        if record.index.is_some() {
            return Err(CauseCodecError::Shape("index"));
        }
        let position = record
            .trace_position
            .as_ref()
            .ok_or(CauseCodecError::Shape("trace_position"))?;
        let wire = Self {
            deciding_element: node.clone(),
            value_path: PathWire::of(&record.value_path)?,
            trace_position: position.as_str().to_owned(),
        };
        wire.validate()?;
        Ok(wire)
    }

    /// Refuse a deciding element that is not a node id's canonical text, a
    /// value path whose root subject is not `object` or that has a step, and
    /// a trace position that is not a canonical decimal string.
    pub(crate) fn validate(&self) -> Result<(), CauseCodecError> {
        crate::protocol_analysis::read_node_text(&self.deciding_element)
            .map_err(|_| CauseCodecError::Shape("deciding_element"))?;
        if !matches!(self.value_path.root.subject, SubjectWire::Object { .. })
            || !self.value_path.steps.is_empty()
        {
            return Err(CauseCodecError::Shape("value_path"));
        }
        self.value_path
            .validate_shape()
            .map_err(|_| CauseCodecError::Shape("value_path"))?;
        canonical_decimal(&self.trace_position).ok_or(CauseCodecError::Shape("trace_position"))?;
        Ok(())
    }

    /// Compare the closed protocol witness against its native record with the
    /// originating output owner. Reject nonprotocol members before any payload read.
    #[implements("FSpec-FR-352-AC-14", "FR-574-AC-8", "FSpec-FR-331-AC-87")]
    pub(crate) fn equal_record_using(
        &self,
        record: &SeparatingWitnessRecord,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<bool, CauseCodecError> {
        use crate::id_text::funded::{effective_matches_node, identity_document, text_equal};
        owner
            .admit_work(1)
            .map_err(CauseCodecError::OutputAdmission)?;
        let DecidingElement::Protocol(node) = &record.deciding_element else {
            return Err(CauseCodecError::Shape("deciding_element"));
        };
        if record.quantifier.is_some()
            || record.index.is_some()
            || !record.value_path.steps.is_empty()
            || !self.value_path.steps.is_empty()
        {
            return Err(CauseCodecError::Shape("protocol_witness"));
        }
        let ValuePathSubject::Object(object) = &record.value_path.subject else {
            return Err(CauseCodecError::Shape("value_path"));
        };
        let SubjectWire::Object {
            universe,
            object_type,
            object_identity,
        } = &self.value_path.root.subject
        else {
            return Err(CauseCodecError::Shape("value_path"));
        };
        if object_identity.is_empty() {
            return Err(CauseCodecError::Empty("object_identity"));
        }
        let position = record
            .trace_position
            .as_ref()
            .ok_or(CauseCodecError::Shape("trace_position"))?;
        let left_node = read_protocol_node(&self.deciding_element, owner)?;
        let right_node = read_protocol_node(node, owner)?;
        let node_equal = protocol_nodes_equal(&left_node, &right_node, owner)?;
        owner
            .admit_work(
                u64::try_from(self.trace_position.len())
                    .map_err(|_| CauseCodecError::PathAdmissionSizeOverflow)?,
            )
            .map_err(CauseCodecError::OutputAdmission)?;
        canonical_decimal(&self.trace_position).ok_or(CauseCodecError::Shape("trace_position"))?;
        let position_equal = text_equal(&self.trace_position, position.as_str(), owner)?;
        let universe = read_protocol_universe(universe, owner)?;
        let universe_equal = universe
            .compare_with_funding(object.universe().root_type(), &mut |event| {
                owner.admit_value_funding(event)
            })
            .map_err(CauseCodecError::IdentityComparison)?
            .is_eq();
        let effective = identity_document(object_type, owner, false)?;
        let effective_equal =
            effective_matches_node(effective.root(), object.object_type(), owner)?;
        let observation = &record.value_path.observation;
        let authority_equal = text_equal(
            &self.value_path.root.observation.authority,
            &observation.authority,
            owner,
        )?;
        let observation_equal = text_equal(
            &self.value_path.root.observation.identity,
            &observation.identity,
            owner,
        )?;
        let object_equal = text_equal(object_identity, object.object().as_str(), owner)?;
        Ok(node_equal
            && position_equal
            && universe_equal
            && effective_equal
            && authority_equal
            && observation_equal
            && object_equal)
    }

    /// Compare two admitted protocol rows through their typed identity components.
    #[implements("FSpec-FR-352-AC-14", "FR-574-AC-8", "FSpec-FR-331-AC-87")]
    pub(crate) fn equal_using(
        &self,
        other: &Self,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<bool, CauseCodecError> {
        use crate::id_text::funded::{effective_nodes_equal, identity_document, text_equal};
        owner
            .admit_work(2)
            .map_err(CauseCodecError::OutputAdmission)?;
        if !self.value_path.steps.is_empty() || !other.value_path.steps.is_empty() {
            return Err(CauseCodecError::Shape("value_path"));
        }
        let SubjectWire::Object {
            universe: lu,
            object_type: lt,
            object_identity: li,
        } = &self.value_path.root.subject
        else {
            return Err(CauseCodecError::Shape("value_path"));
        };
        let SubjectWire::Object {
            universe: ru,
            object_type: rt,
            object_identity: ri,
        } = &other.value_path.root.subject
        else {
            return Err(CauseCodecError::Shape("value_path"));
        };
        if li.is_empty() || ri.is_empty() {
            return Err(CauseCodecError::Empty("object_identity"));
        }
        let ln = read_protocol_node(&self.deciding_element, owner)?;
        let rn = read_protocol_node(&other.deciding_element, owner)?;
        let node = protocol_nodes_equal(&ln, &rn, owner)?;
        for position in [&self.trace_position, &other.trace_position] {
            owner
                .admit_work(
                    u64::try_from(position.len())
                        .map_err(|_| CauseCodecError::PathAdmissionSizeOverflow)?,
                )
                .map_err(CauseCodecError::OutputAdmission)?;
            canonical_decimal(position).ok_or(CauseCodecError::Shape("trace_position"))?;
        }
        let position = text_equal(&self.trace_position, &other.trace_position, owner)?;
        let lu = read_protocol_universe(lu, owner)?;
        let ru = read_protocol_universe(ru, owner)?;
        let universe = lu
            .compare_with_funding(&ru, &mut |event| owner.admit_value_funding(event))
            .map_err(CauseCodecError::IdentityComparison)?
            .is_eq();
        let lt = identity_document(lt, owner, false)?;
        let rt = identity_document(rt, owner, false)?;
        let effective = effective_nodes_equal(lt.root(), rt.root(), owner)?;
        let authority = text_equal(
            &self.value_path.root.observation.authority,
            &other.value_path.root.observation.authority,
            owner,
        )?;
        let observation = text_equal(
            &self.value_path.root.observation.identity,
            &other.value_path.root.observation.identity,
            owner,
        )?;
        let object = text_equal(li, ri, owner)?;
        Ok(node && position && universe && effective && authority && observation && object)
    }

    /// The deciding node, `None` for a record that did not validate.
    pub(crate) fn deciding_node(&self) -> Option<filament_contract_model::CheckedNodeId> {
        crate::protocol_analysis::read_node_text(&self.deciding_element).ok()
    }

    /// The trace position, `None` for a record that did not validate.
    pub(crate) fn trace_position(&self) -> Option<u64> {
        canonical_decimal(&self.trace_position)
    }
}

#[implements("FSpec-FR-331-AC-87")]
fn read_protocol_node(
    text: &str,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<filament_contract_model::CheckedNodeId, CauseCodecError> {
    let document = crate::id_text::funded::identity_document(text, owner, true)?;
    let locus = filament_contract_model::NativeJoinLocus {
        source: filament_contract_model::NativeJoinLocusSource::PreparationSelection(0),
        form: "protocol_witness_node",
    };
    filament_contract_model::read_checked_node_id_with_budget(
        document.root(),
        &mut crate::id_text::funded::IdentityAdmission::new(owner),
        locus,
    )?
    .ok_or(CauseCodecError::Shape("deciding_element"))
}

#[implements("FSpec-FR-331-AC-87")]
fn protocol_nodes_equal(
    left: &filament_contract_model::CheckedNodeId,
    right: &filament_contract_model::CheckedNodeId,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<bool, CauseCodecError> {
    use filament_contract_model::CheckedNodeComparisonError;
    let locus = filament_contract_model::NativeJoinLocus {
        source: filament_contract_model::NativeJoinLocusSource::PreparationSelection(0),
        form: "protocol_witness_node",
    };
    filament_contract_model::compare_checked_node_ids(
        left,
        right,
        &mut crate::id_text::funded::IdentityAdmission::new(owner),
        locus,
    )
    .map(|order| order.is_eq())
    .map_err(|error| match error {
        CheckedNodeComparisonError::Budget(error) => error,
        CheckedNodeComparisonError::Allocation { requested, source } => {
            CauseCodecError::NodeComparisonAllocation(CheckedNodeComparisonError::Allocation {
                requested,
                source,
            })
        }
    })
}

#[implements("FSpec-FR-331-AC-87")]
fn read_protocol_universe(
    text: &str,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<filament_exact::NodeKey, CauseCodecError> {
    let mut admission = crate::id_text::funded::IdentityAdmission::new(owner);
    let key = fsl_foundation::node_wire::node_key_from_text_with_budget(text, &mut admission);
    admission.stopped()?;
    key.map_err(CauseCodecError::IdentityRead)
}

/// The value of a canonical decimal string: ASCII digits only, with no sign
/// and no leading zero.
fn canonical_decimal(text: &str) -> Option<u64> {
    let digits = text.as_bytes();
    let leading_zero = digits.len() > 1 && digits.first() == Some(&b'0');
    if digits.is_empty() || leading_zero || !digits.iter().all(u8::is_ascii_digit) {
        return None;
    }
    text.parse().ok()
}

impl RecordWire<ElementSlot> {
    #[implements("FR-630-AC-14")]
    fn validate_syntax(self, elements: &[NodeRef<'_>]) -> Result<(), CauseCodecError> {
        let element = elements
            .get(self.deciding_element.0)
            .ok_or(CauseCodecError::Shape("deciding_element"))?;
        let bytes = filament_canonical::to_vec(element, Limits::new(u64::MAX))?;
        let mut record = RecordWire {
            quantifier: self.quantifier,
            deciding_comparison: self.deciding_comparison,
            operands: self.operands,
            decision_path: self.decision_path,
            deciding_element: serde_json::from_slice::<Box<RawValue>>(&bytes)?,
            index: self.index,
            value_path: self.value_path,
            trace_position: self.trace_position,
        };
        if let Node::String(node) = element.node() {
            if record.quantifier.is_some()
                || record.index.is_some()
                || record.deciding_comparison.is_some()
                || record.operands.is_some()
                || record.decision_path.is_some()
            {
                return Err(CauseCodecError::Shape("deciding_element"));
            }
            ProtocolWitnessWire {
                deciding_element: node.to_owned(),
                value_path: record.value_path,
                trace_position: record
                    .trace_position
                    .ok_or(CauseCodecError::Shape("trace_position"))?,
            }
            .validate()
        } else {
            if let Some(position) = record.trace_position.take() {
                canonical_decimal(&position).ok_or(CauseCodecError::Shape("trace_position"))?;
            }
            record.validate_state()
        }
    }

    fn read(
        mut self,
        keys: Keys<'_>,
        elements: &mut Elements,
    ) -> Result<SeparatingWitnessRecord, CauseCodecError> {
        let deciding_element = take(elements, self.deciding_element)?;
        let (quantifier, deciding_comparison, operands, decision_path, index) =
            match &deciding_element {
                DecidingElement::Value(_) if self.deciding_comparison.is_some() => {
                    if self.quantifier.is_some() {
                        return Err(CauseCodecError::Shape("quantifier"));
                    }
                    if self.index.is_some() {
                        return Err(CauseCodecError::Shape("index"));
                    }
                    let comparison = self
                        .deciding_comparison
                        .take()
                        .ok_or(CauseCodecError::Shape("deciding_comparison"))?
                        .read()?;
                    let operands = decode_operands(
                        self.operands
                            .take()
                            .ok_or(CauseCodecError::Shape("operands"))?,
                        keys,
                    )?;
                    let path = self
                        .decision_path
                        .take()
                        .ok_or(CauseCodecError::Shape("decision_path"))?
                        .into_iter()
                        .map(OccurrenceWire::read)
                        .collect::<Result<Vec<_>, _>>()?;
                    (None, Some(comparison), Some(operands), Some(path), None)
                }
                // A record naming a deciding quantifier is a collection
                // quantifier's family, which assigns an index (FSpec FR-351).
                DecidingElement::Value(_) => {
                    if self.operands.is_some() || self.decision_path.is_some() {
                        return Err(CauseCodecError::Shape("deciding_comparison"));
                    }
                    (
                        Some(
                            self.quantifier
                                .ok_or(CauseCodecError::Shape("quantifier"))?
                                .read()?,
                        ),
                        None,
                        None,
                        None,
                        Some(self.index.ok_or(CauseCodecError::MissingIndex)?),
                    )
                }
                // A protocol family has no quantifier occurrence and assigns no
                // index, and always names a trace position (FSpec FR-351,
                // ADR-036 PA-24).
                DecidingElement::Protocol(_) => {
                    if self.quantifier.is_some() {
                        return Err(CauseCodecError::Shape("quantifier"));
                    }
                    if self.index.is_some() {
                        return Err(CauseCodecError::Shape("index"));
                    }
                    if self.trace_position.is_none() {
                        return Err(CauseCodecError::Shape("trace_position"));
                    }
                    if self.deciding_comparison.is_some()
                        || self.operands.is_some()
                        || self.decision_path.is_some()
                    {
                        return Err(CauseCodecError::Shape("deciding_comparison"));
                    }
                    (None, None, None, None, None)
                }
            };
        Ok(SeparatingWitnessRecord {
            quantifier,
            deciding_comparison,
            operands,
            decision_path,
            deciding_element,
            index,
            value_path: self.value_path.read(keys)?,
            trace_position: self.trace_position.map(TracePosition::new),
        })
    }
}

fn decode_operands(
    values: Vec<Box<RawValue>>,
    keys: Keys<'_>,
) -> Result<[Value; 2], CauseCodecError> {
    let [left, right] = values.as_slice() else {
        return Err(CauseCodecError::Shape("operands"));
    };
    let left = filament_canonical::read(left.get().as_bytes(), u64::MAX)
        .map_err(|_| CauseCodecError::Shape("operands"))?;
    let right = filament_canonical::read(right.get().as_bytes(), u64::MAX)
        .map_err(|_| CauseCodecError::Shape("operands"))?;
    Ok([
        decode_element(left.root(), keys)?,
        decode_element(right.root(), keys)?,
    ])
}

/// FR-283's `decisive` member of a temporal violation's monitor record and
/// item: `quantifier` and `index` absent when no quantifier decides.
#[derive(Serialize)]
pub(crate) struct DecisiveWire {
    #[serde(skip_serializing_if = "Option::is_none")]
    quantifier: Option<OccurrenceWire>,
    element: Box<RawValue>,
    #[serde(skip_serializing_if = "Option::is_none")]
    index: Option<u64>,
    value_path: PathWire,
    #[serde(skip_serializing_if = "Option::is_none")]
    aggregate: Option<OccurrenceWire>,
    #[serde(skip_serializing_if = "Option::is_none")]
    position: Option<u64>,
}

impl DecisiveWire {
    pub(crate) fn of(decisive: &super::TemporalDecisive) -> Result<Self, CauseCodecError> {
        Ok(Self {
            quantifier: decisive.quantifier.as_ref().map(OccurrenceWire::of),
            element: encode_element(&decisive.element)?,
            index: decisive.index,
            value_path: PathWire::of(&decisive.value_path)?,
            aggregate: decisive.aggregate.as_ref().map(OccurrenceWire::of),
            position: decisive.position,
        })
    }
}

/// An occurrence key: `node_id`, `role`, `ordinal` (FSpec FR-322).
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct OccurrenceWire {
    node_id: String,
    role: String,
    ordinal: u64,
}

impl OccurrenceWire {
    fn of(occurrence: &OccurrenceKey) -> Self {
        Self {
            node_id: crate::id_text::node_text(occurrence.node()).unwrap_or_default(),
            role: occurrence.origin().role().as_str().to_owned(),
            ordinal: occurrence.origin().ordinal(),
        }
    }

    fn read(self) -> Result<OccurrenceKey, CauseCodecError> {
        Ok(OccurrenceKey::new(
            spelled(crate::id_text::node_from_text, &self.node_id, "node_id")?,
            Origin::new(Role::new(self.role), self.ordinal),
        ))
    }
}

/// FSpec FR-207's `runtime_value` wire form.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PathWire {
    kind: PathKind,
    root: RootWire,
    steps: Vec<StepWire>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum PathKind {
    RuntimeValue,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct RootWire {
    observation: ObservationWire,
    subject: SubjectWire,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ObservationWire {
    authority: String,
    identity: String,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct InvocationDocumentWire {
    authority: String,
    identity: String,
    revision_namespace: String,
    revision: String,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(untagged)]
enum InvocationWire {
    Snapshot(ObservationWire),
    Function(InvocationDocumentWire),
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "tag", rename_all = "snake_case", deny_unknown_fields)]
enum SubjectWire {
    Object {
        universe: String,
        #[serde(rename = "type")]
        object_type: String,
        object_identity: String,
    },
    Invocation {
        invocation: InvocationWire,
        binding: InvocationBindingWire,
        #[serde(skip_serializing_if = "Option::is_none")]
        parameter: Option<String>,
    },
    Population {
        universe: String,
    },
    Built {
        occurrence: OccurrenceWire,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum InvocationBindingWire {
    Parameter,
    Result,
    Receiver,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "tag", rename_all = "snake_case", deny_unknown_fields)]
enum StepWire {
    Field { name: String },
    OptionValue,
    Member { name: String },
    Index { index: u64 },
    MapKey { key: Box<RawValue> },
    Reference { object: ObjectWire },
}

/// A declared object identity in a `reference` step.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ObjectWire {
    universe: String,
    #[serde(rename = "type")]
    object_type: String,
    object_identity: String,
}

impl PathWire {
    /// Bytes of owned wire structure allocated by `of`, before string payloads.
    #[implements("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    pub(super) fn materialized_structure_bytes(
        path: &RuntimeValuePath,
    ) -> Result<usize, CauseCodecError> {
        std::mem::size_of::<Self>()
            .checked_add(
                path.steps
                    .len()
                    .checked_mul(std::mem::size_of::<StepWire>())
                    .ok_or(CauseCodecError::PathAdmissionSizeOverflow)?,
            )
            .ok_or(CauseCodecError::PathAdmissionSizeOverflow)
    }

    /// Count the canonical MapKey payloads before `of` allocates their RawValue storage.
    #[implements("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    pub(super) fn map_key_wire_bytes(path: &RuntimeValuePath) -> Result<usize, CauseCodecError> {
        path.steps.iter().try_fold(0_usize, |total, step| {
            let ValuePathStep::MapKey(key) = step else {
                return Ok(total);
            };
            total
                .checked_add(encoded_element_len(key)?)
                .ok_or(CauseCodecError::PathAdmissionSizeOverflow)
        })
    }

    /// Count the canonical JSON bytes without retaining a serialized buffer.
    pub(super) fn serialized_len(&self) -> Result<usize, CauseCodecError> {
        struct Counter(usize);

        impl std::io::Write for Counter {
            fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
                self.0 = self
                    .0
                    .checked_add(bytes.len())
                    .ok_or_else(|| std::io::Error::other("path output size overflow"))?;
                Ok(bytes.len())
            }

            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }

        let mut counter = Counter(0);
        serde_json::to_writer(&mut counter, self)?;
        Ok(counter.0)
    }

    /// Validate the path's package-independent identifiers at strict read.
    fn validate_shape(&self) -> Result<(), CauseCodecError> {
        match &self.root.subject {
            SubjectWire::Object {
                universe,
                object_type,
                object_identity,
            } => {
                spelled(crate::id_text::universe_from_text, universe, "universe")?;
                spelled(crate::id_text::effective_from_text, object_type, "type")?;
                filament_exact::ObjectId::new(object_identity.clone())
                    .map_err(|_| CauseCodecError::Empty("object_identity"))?;
            }
            SubjectWire::Invocation {
                invocation,
                binding,
                parameter,
            } => {
                match invocation {
                    InvocationWire::Snapshot(invocation) => {
                        if invocation.authority.is_empty() {
                            return Err(CauseCodecError::Empty("authority"));
                        }
                        if invocation.identity.is_empty() {
                            return Err(CauseCodecError::Empty("identity"));
                        }
                    }
                    InvocationWire::Function(invocation) => {
                        if invocation.authority.is_empty() {
                            return Err(CauseCodecError::Empty("authority"));
                        }
                        if invocation.identity.is_empty() {
                            return Err(CauseCodecError::Empty("identity"));
                        }
                        if invocation.revision_namespace.is_empty() {
                            return Err(CauseCodecError::Empty("revision_namespace"));
                        }
                        if invocation.revision.is_empty() {
                            return Err(CauseCodecError::Empty("revision"));
                        }
                    }
                }
                match (binding, parameter) {
                    (InvocationBindingWire::Parameter, Some(parameter))
                        if !parameter.is_empty() => {}
                    (InvocationBindingWire::Result | InvocationBindingWire::Receiver, None) => {}
                    (InvocationBindingWire::Parameter, Some(_)) => {
                        return Err(CauseCodecError::Empty("parameter"));
                    }
                    _ => return Err(CauseCodecError::Shape("invocation_binding")),
                }
            }
            SubjectWire::Population { universe } => {
                spelled(crate::id_text::universe_from_text, universe, "universe")?;
            }
            SubjectWire::Built { occurrence } => {
                occurrence.clone().read()?;
            }
        }
        for step in &self.steps {
            match step {
                StepWire::Reference { object } => {
                    spelled(
                        crate::id_text::universe_from_text,
                        &object.universe,
                        "universe",
                    )?;
                    spelled(
                        crate::id_text::effective_from_text,
                        &object.object_type,
                        "type",
                    )?;
                    filament_exact::ObjectId::new(object.object_identity.clone())
                        .map_err(|_| CauseCodecError::Empty("object_identity"))?;
                }
                StepWire::MapKey { key } => {
                    let document = filament_canonical::read(key.get().as_bytes(), u64::MAX)?;
                    validate_element_shape(document.root())?;
                }
                StepWire::Field { .. }
                | StepWire::OptionValue
                | StepWire::Member { .. }
                | StepWire::Index { .. } => {}
            }
        }
        Ok(())
    }

    #[implements("FSpec-FR-207-AC-13")]
    pub(super) fn of(path: &RuntimeValuePath) -> Result<Self, CauseCodecError> {
        let observation = &path.observation;
        Ok(Self {
            kind: PathKind::RuntimeValue,
            root: RootWire {
                observation: ObservationWire {
                    authority: observation.authority.clone(),
                    identity: observation.identity.clone(),
                },
                subject: match &path.subject {
                    ValuePathSubject::Object(object) => SubjectWire::Object {
                        universe: crate::id_text::universe_text(object.universe())
                            .ok_or(CauseCodecError::Shape("universe"))?,
                        object_type: crate::id_text::effective_text(object.object_type())
                            .ok_or(CauseCodecError::Shape("type"))?,
                        object_identity: object.object().as_str().to_owned(),
                    },
                    ValuePathSubject::Invocation {
                        invocation,
                        binding,
                    } => {
                        let (binding, parameter) = match binding {
                            InvocationBinding::Parameter(parameter) => {
                                (InvocationBindingWire::Parameter, Some(parameter.clone()))
                            }
                            InvocationBinding::Result => (InvocationBindingWire::Result, None),
                            InvocationBinding::Receiver => (InvocationBindingWire::Receiver, None),
                        };
                        let invocation = match invocation {
                            InvocationIdentity::Observation(invocation) => {
                                InvocationWire::Snapshot(ObservationWire {
                                    authority: invocation.authority.clone(),
                                    identity: invocation.identity.clone(),
                                })
                            }
                            InvocationIdentity::Document(invocation) => {
                                InvocationWire::Function(InvocationDocumentWire {
                                    authority: invocation.authority.clone(),
                                    identity: invocation.identity.clone(),
                                    revision_namespace: invocation.revision_namespace.clone(),
                                    revision: invocation.revision.clone(),
                                })
                            }
                        };
                        SubjectWire::Invocation {
                            invocation,
                            binding,
                            parameter,
                        }
                    }
                    ValuePathSubject::Population(universe) => SubjectWire::Population {
                        universe: crate::id_text::universe_text(universe)
                            .ok_or(CauseCodecError::Shape("universe"))?,
                    },
                    ValuePathSubject::Built(occurrence) => SubjectWire::Built {
                        occurrence: OccurrenceWire::of(occurrence),
                    },
                },
            },
            steps: path
                .steps
                .iter()
                .map(|step| {
                    Ok(match step {
                        ValuePathStep::Field(name) => StepWire::Field { name: name.clone() },
                        ValuePathStep::OptionValue => StepWire::OptionValue,
                        ValuePathStep::Member(name) => StepWire::Member { name: name.clone() },
                        ValuePathStep::Index(index) => StepWire::Index { index: *index },
                        ValuePathStep::MapKey(key) => StepWire::MapKey {
                            key: encode_element(key)?,
                        },
                        ValuePathStep::Reference(object) => StepWire::Reference {
                            object: ObjectWire {
                                universe: crate::id_text::universe_text(object.universe())
                                    .ok_or(CauseCodecError::Shape("universe"))?,
                                object_type: crate::id_text::effective_text(object.object_type())
                                    .ok_or(CauseCodecError::Shape("type"))?,
                                object_identity: object.object().as_str().to_owned(),
                            },
                        },
                    })
                })
                .collect::<Result<_, CauseCodecError>>()?,
        })
    }

    #[implements("FSpec-FR-207-AC-13")]
    fn read(self, keys: Keys<'_>) -> Result<RuntimeValuePath, CauseCodecError> {
        let PathKind::RuntimeValue = self.kind;
        let observation = self.root.observation;
        Ok(RuntimeValuePath {
            observation: ObservationIdentity {
                authority: observation.authority,
                identity: observation.identity,
            },
            subject: match self.root.subject {
                SubjectWire::Object {
                    universe,
                    object_type,
                    object_identity,
                } => ValuePathSubject::Object(reference_of(
                    keys,
                    &universe,
                    &object_type,
                    object_identity,
                )?),
                SubjectWire::Invocation {
                    invocation,
                    binding,
                    parameter,
                } => {
                    let binding = match (binding, parameter) {
                        (InvocationBindingWire::Parameter, Some(parameter)) => {
                            InvocationBinding::Parameter(parameter)
                        }
                        (InvocationBindingWire::Result, None) => InvocationBinding::Result,
                        (InvocationBindingWire::Receiver, None) => InvocationBinding::Receiver,
                        _ => return Err(CauseCodecError::Shape("invocation_binding")),
                    };
                    match invocation {
                        InvocationWire::Snapshot(invocation) => ValuePathSubject::Invocation {
                            invocation: InvocationIdentity::Observation(ObservationIdentity {
                                authority: invocation.authority,
                                identity: invocation.identity,
                            }),
                            binding,
                        },
                        InvocationWire::Function(invocation) => ValuePathSubject::Invocation {
                            invocation: InvocationIdentity::Document(InvocationDocumentRef {
                                authority: invocation.authority,
                                identity: invocation.identity,
                                revision_namespace: invocation.revision_namespace,
                                revision: invocation.revision,
                            }),
                            binding,
                        },
                    }
                }
                SubjectWire::Population { universe } => ValuePathSubject::Population(spelled(
                    crate::id_text::universe_from_text,
                    &universe,
                    "universe",
                )?),
                SubjectWire::Built { occurrence } => ValuePathSubject::Built(occurrence.read()?),
            },
            steps: self
                .steps
                .into_iter()
                .map(|step| {
                    Ok(match step {
                        StepWire::Field { name } => ValuePathStep::Field(name),
                        StepWire::OptionValue => ValuePathStep::OptionValue,
                        StepWire::Member { name } => ValuePathStep::Member(name),
                        StepWire::Index { index } => ValuePathStep::Index(index),
                        StepWire::MapKey { key } => {
                            let document =
                                filament_canonical::read(key.get().as_bytes(), u64::MAX)?;
                            ValuePathStep::MapKey(decode_element(document.root(), keys)?)
                        }
                        StepWire::Reference { object } => ValuePathStep::Reference(reference_of(
                            keys,
                            &object.universe,
                            &object.object_type,
                            object.object_identity,
                        )?),
                    })
                })
                .collect::<Result<_, CauseCodecError>>()?,
        })
    }
}

#[derive(Serialize, Deserialize)]
#[serde(tag = "failure", rename_all = "kebab-case", deny_unknown_fields)]
enum FailureWire {
    Mismatch,
    Separation { step: StepName, reason: ReasonWire },
}

/// FR-268's step names.
#[derive(Clone, Copy, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
enum StepName {
    Quantifier,
    Domain,
    Element,
    Body,
}

#[derive(Serialize, Deserialize)]
#[serde(tag = "reason", rename_all = "kebab-case", deny_unknown_fields)]
enum ReasonWire {
    Unmet,
    UndefinedEvaluation {
        expression: LocationWire,
        cause: String,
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
                    SeparationReason::UndefinedEvaluation { expression, cause } => {
                        ReasonWire::UndefinedEvaluation {
                            expression: LocationWire::of(expression),
                            cause: cause.clone(),
                        }
                    }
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
                    ReasonWire::UndefinedEvaluation { expression, cause } => {
                        SeparationReason::UndefinedEvaluation {
                            expression: expression.read(),
                            cause,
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

/// An expression location: its declaration and child-index path.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct LocationWire {
    declaration: DeclarationWire,
    path: Vec<usize>,
}

#[derive(Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
enum DeclarationWire {
    Body {
        function: String,
        index: usize,
    },
    Measure {
        function: String,
        index: usize,
    },
    Expression,
    TypeDeclaration {
        name: String,
    },
    StateClause {
        clause: String,
        index: usize,
    },
    ProtocolAttempt {
        protocol: usize,
        attempt: usize,
    },
    ModelOperationClause {
        operation: String,
        clause: OperationClauseWire,
        position: usize,
    },
}

/// Which list of a model operation a clause belongs to, as it is spelled on
/// the wire.
#[derive(Clone, Copy, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
enum OperationClauseWire {
    Requires,
    Ensures,
}

impl From<OperationClauseKind> for OperationClauseWire {
    fn from(kind: OperationClauseKind) -> Self {
        match kind {
            OperationClauseKind::Requires => Self::Requires,
            OperationClauseKind::Ensures => Self::Ensures,
        }
    }
}

impl From<OperationClauseWire> for OperationClauseKind {
    fn from(kind: OperationClauseWire) -> Self {
        match kind {
            OperationClauseWire::Requires => Self::Requires,
            OperationClauseWire::Ensures => Self::Ensures,
        }
    }
}

impl LocationWire {
    fn of(location: &Location) -> Self {
        Self {
            declaration: match &location.origin {
                Declaration::Body { function, index } => DeclarationWire::Body {
                    function: function.clone(),
                    index: *index,
                },
                Declaration::Measure { function, index } => DeclarationWire::Measure {
                    function: function.clone(),
                    index: *index,
                },
                Declaration::Expression => DeclarationWire::Expression,
                Declaration::TypeDeclaration { name } => {
                    DeclarationWire::TypeDeclaration { name: name.clone() }
                }
                Declaration::StateClause { clause, index } => DeclarationWire::StateClause {
                    clause: clause.clone(),
                    index: *index,
                },
                Declaration::ProtocolAttempt { protocol, attempt } => {
                    DeclarationWire::ProtocolAttempt {
                        protocol: *protocol,
                        attempt: *attempt,
                    }
                }
                Declaration::ModelOperationClause {
                    operation,
                    kind,
                    position,
                } => DeclarationWire::ModelOperationClause {
                    operation: operation.clone(),
                    clause: (*kind).into(),
                    position: *position,
                },
            },
            path: location.path(),
        }
    }

    fn read(self) -> Location {
        Location::at(
            match self.declaration {
                DeclarationWire::Body { function, index } => Declaration::Body { function, index },
                DeclarationWire::Measure { function, index } => {
                    Declaration::Measure { function, index }
                }
                DeclarationWire::Expression => Declaration::Expression,
                DeclarationWire::TypeDeclaration { name } => Declaration::TypeDeclaration { name },
                DeclarationWire::StateClause { clause, index } => {
                    Declaration::StateClause { clause, index }
                }
                DeclarationWire::ProtocolAttempt { protocol, attempt } => {
                    Declaration::ProtocolAttempt { protocol, attempt }
                }
                DeclarationWire::ModelOperationClause {
                    operation,
                    clause,
                    position,
                } => Declaration::ModelOperationClause {
                    operation,
                    kind: clause.into(),
                    position,
                },
            },
            &self.path,
        )
    }
}

pub(super) fn expression_location_json(location: &Location) -> serde_json::Value {
    serde_json::to_value(LocationWire::of(location))
        .expect("expression location wire form is serializable")
}

/// Whether `left` and `right` have the same typed value encoding; a value
/// with no encoding is the same as nothing.
pub(super) fn same_encoding(left: &Value, right: &Value) -> bool {
    matches!(
        (encode_element(left), encode_element(right)),
        (Ok(left), Ok(right)) if left.get() == right.get()
    )
}

/// A structural identity read back from its text spelling, or the refusal
/// naming the member.
pub(super) fn spelled<T>(
    read: fn(&str) -> Option<T>,
    text: &str,
    member: &'static str,
) -> Result<T, CauseCodecError> {
    read(text).ok_or(CauseCodecError::Digest(member))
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
        let receiver = path(InvocationBinding::Receiver);
        let parameter = path(InvocationBinding::Parameter("flags".to_owned()));
        assert!(InvocationBinding::Parameter("flags".to_owned()) < InvocationBinding::Receiver);
        let encode =
            |path: &RuntimeValuePath| serde_json::to_value(PathWire::of(path).unwrap()).unwrap();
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
            let wire: PathWire = serde_json::from_value(json.clone()).unwrap();
            wire.validate_shape().unwrap();
        }
        assert_ne!(receiver_json, parameter_json);
        let process = RuntimeValuePath {
            observation: identity("q1"),
            subject: ValuePathSubject::Object(filament_exact::ObjectReference::new(
                crate::fixture_universe(1),
                crate::fixture_effective(2),
                filament_exact::ObjectId::new("r1").unwrap(),
            )),
            steps: vec![ValuePathStep::Member("attempts".to_owned())],
        };
        let process_json = encode(&process);
        assert_eq!(process_json["root"]["subject"]["tag"], "object");
        assert!(process_json["root"]["subject"].get("binding").is_none());
        for (path, expected_binding) in
            [(&receiver_json, "receiver"), (&parameter_json, "parameter")]
        {
            let wire: PathWire = serde_json::from_value(path.clone()).unwrap();
            assert_eq!(serde_json::to_value(wire).unwrap(), *path);
            assert_eq!(path["root"]["subject"]["binding"], expected_binding);
        }
        let mut missing_parameter = parameter_json.clone();
        missing_parameter["root"]["subject"]
            .as_object_mut()
            .unwrap()
            .remove("parameter");
        let wire: PathWire = serde_json::from_value(missing_parameter).unwrap();
        assert!(matches!(
            wire.validate_shape(),
            Err(CauseCodecError::Shape("invocation_binding"))
        ));
        let mut unknown_binding = receiver_json;
        unknown_binding["root"]["subject"]["binding"] = serde_json::json!("context");
        assert!(serde_json::from_value::<PathWire>(unknown_binding).is_err());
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
        let json = serde_json::to_value(PathWire::of(&first).unwrap()).unwrap();
        let second_json = serde_json::to_value(PathWire::of(&second).unwrap()).unwrap();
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
        let wire: PathWire = serde_json::from_value(json.clone()).unwrap();
        wire.validate_shape().unwrap();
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
                Origin::new(filament_exact::Role::new("test"), 0),
            )),
            steps: vec![ValuePathStep::MapKey(Value::Boolean(true))],
        };
        let encoded = serde_json::to_value(PathWire::of(&path).unwrap()).unwrap();
        let equivalent = RuntimeValuePath {
            observation: path.observation.clone(),
            subject: path.subject.clone(),
            steps: vec![ValuePathStep::MapKey(Value::Boolean(true))],
        };
        let mut owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: 1_000,
                output_bytes: 1_000,
            },
        );
        assert!(
            fsl_foundation::runtime_value_path::runtime_value_path_equal_with_funding(
                &path,
                &equivalent,
                &mut owner,
            )
            .unwrap()
        );
        assert_eq!(
            serde_json::to_vec(&PathWire::of(&path).unwrap()).unwrap(),
            serde_json::to_vec(&PathWire::of(&equivalent).unwrap()).unwrap(),
            "typed equality and the established path wire have identical identity semantics"
        );
        let different_key = RuntimeValuePath {
            observation: path.observation.clone(),
            subject: path.subject.clone(),
            steps: vec![ValuePathStep::MapKey(Value::Boolean(false))],
        };
        assert!(
            !fsl_foundation::runtime_value_path::runtime_value_path_equal_with_funding(
                &path,
                &different_key,
                &mut owner,
            )
            .unwrap()
        );
        let mut denied = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: 0,
                output_bytes: 1_000,
            },
        );
        assert!(matches!(
            fsl_foundation::runtime_value_path::runtime_value_path_equal_with_funding(
                &path,
                &equivalent,
                &mut denied,
            ),
            Err(
                fsl_foundation::runtime_value_path::RuntimeValuePathCompareFailure::Admission(
                    fsl_foundation::budget::OutputAdmissionFailure::Work { limit: 0, .. }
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
            filament_exact::ObjectReference::new(
                crate::fixture_universe(1),
                crate::fixture_effective(2),
                filament_exact::ObjectId::new(key).unwrap(),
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
        let json = serde_json::to_value(PathWire::of(&path).unwrap()).unwrap();
        assert_eq!(
            json["steps"][1],
            serde_json::json!({
                "tag": "reference",
                "object": {
                    "universe": crate::id_text::universe_text(&crate::fixture_universe(1)).unwrap(),
                    "type": crate::id_text::effective_text(&crate::fixture_effective(2)).unwrap(),
                    "object_identity": "root",
                },
            })
        );
        let wire: PathWire = serde_json::from_value(json.clone()).unwrap();
        wire.validate_shape().unwrap();
        let mut malformed = json;
        malformed["steps"][1]["object"]["universe"] = serde_json::json!("not hex");
        let wire: PathWire = serde_json::from_value(malformed).unwrap();
        assert!(wire.validate_shape().is_err());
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
