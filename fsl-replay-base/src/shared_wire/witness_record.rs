// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-352's `witness` record codec: [`RecordWire`], the record of a
//! disagreement cause or a result row, and [`ProtocolWitnessWire`], FR-351's
//! protocol family of it. An absent member is an absent JSON member, never
//! `null` or a default.

use filament_canonical::{Limits, Node, NodeRef};
use filament_exact::Value;
use filament_semantic_value::value_path::ValuePathSubject;
#[cfg(test)]
use filament_semantic_value::value_path::{ObservationIdentity, RuntimeValuePath};
use fsl_foundation::runtime_value_path_wire::{OccurrenceWire, RuntimeValuePathWire};
use fsl_foundation::value_wire::{
    decode_element, encode_element, validate_boolean_element_shape, validate_element_shape,
    ValueWireContext,
};
use fsl_package_base::CheckedPackage;
use ix_trace_rs::implements;
use serde::{Deserialize, Deserializer, Serialize};
use serde_json::value::RawValue;

use crate::identity::TracePosition;
use crate::result::{CauseCodecError, DecidingElement, SeparatingWitnessRecord};

/// The index of a deciding element among those a [`Splice`] collected.
#[derive(Clone, Copy, Deserialize)]
#[serde(transparent)]
pub(crate) struct ElementSlot(usize);

/// The deciding elements read from a document, each taken once.
pub(crate) type Elements = [Option<DecidingElement>];

/// The deciding element at `slot`, moved out of `elements`.
fn take(elements: &mut Elements, slot: ElementSlot) -> Result<DecidingElement, CauseCodecError> {
    elements
        .get_mut(slot.0)
        .and_then(Option::take)
        .ok_or_else(|| CauseCodecError::Shape("a deciding element is read twice"))
}

/// An optional member that must be absent rather than `null`: present, it
/// reads as `T` (so `null` refuses); absent, `#[serde(default)]` gives
/// `None`.
pub(crate) fn present<'de, D, T>(deserializer: D) -> Result<Option<T>, D::Error>
where
    D: Deserializer<'de>,
    T: Deserialize<'de>,
{
    T::deserialize(deserializer).map(Some)
}

/// FSpec FR-352's `witness` record.
#[derive(Serialize, Deserialize)]
#[serde(
    deny_unknown_fields,
    bound(serialize = "E: Serialize", deserialize = "E: Deserialize<'de>")
)]
#[doc(hidden)]
pub struct RecordWire<E> {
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
    value_path: RuntimeValuePathWire,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    trace_position: Option<String>,
}

impl RecordWire<Box<RawValue>> {
    #[doc(hidden)]
    pub fn of(record: &SeparatingWitnessRecord) -> Result<Self, CauseCodecError> {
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
                crate::shared_wire::node_id_text::read_node_text(node)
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
            value_path: RuntimeValuePathWire::of(&record.value_path)?,
            trace_position: record
                .trace_position
                .as_ref()
                .map(|position| position.as_str().to_owned()),
        })
    }

    /// Validate the state-clause subset of the shared witness shape without
    /// resolving its deciding value against an in-memory checked package.
    #[doc(hidden)]
    pub fn validate_state(&self) -> Result<(), CauseCodecError> {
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
    #[doc(hidden)]
    pub fn read_state(
        &self,
        package: &CheckedPackage,
        element: NodeRef<'_>,
    ) -> Result<SeparatingWitnessRecord, CauseCodecError> {
        let keys = ValueWireContext::new(package.checked().scope().types());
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

/// FSpec FR-352's `witness` on a protocol-analysis record: FR-351's protocol
/// family, with no `quantifier` and no `index` (members the closed shape
/// refuses), a `deciding_element` holding a node id's canonical text, a
/// `value_path` at the assessed root with no steps, and a canonical decimal
/// `trace_position`.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct ProtocolWitnessWire {
    deciding_element: String,
    value_path: RuntimeValuePathWire,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    trace_position: Option<String>,
}

impl ProtocolWitnessWire {
    /// Representation-only recording projection. The caller retains the actual
    /// typed witness and native facts; no shape or supplied root grants authority.
    #[implements("FR-896-AC-12", "FR-895-AC-58", "FR-895-AC-60", "FR-895-AC-61")]
    #[doc(hidden)]
    pub fn recording(
        deciding_element: String,
        value_path: RuntimeValuePathWire,
        trace_position: Option<String>,
    ) -> Self {
        Self {
            deciding_element,
            value_path,
            trace_position,
        }
    }

    /// Encode the same existing protocol witness field table without a Serde
    /// Value roundtrip. Valid protocol witnesses already have an object root
    /// and empty steps; recording's optional position is representation only.
    #[implements("FR-896-AC-12", "FR-895-AC-58", "FR-895-AC-60", "FR-895-AC-61")]
    #[doc(hidden)]
    pub fn encode_recording_into<S: filament_canonical::Sink + ?Sized>(
        &self,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        let Some(path) = self.value_path.object_root() else {
            return Err(filament_canonical::Error::ReservationDenied { requested: 0 });
        };
        writer.begin_object()?;
        writer.name("deciding_element")?;
        writer.string(&self.deciding_element)?;
        writer.name("value_path")?;
        writer.begin_object()?;
        writer.name("kind")?;
        writer.string("runtime_value")?;
        writer.name("root")?;
        writer.begin_object()?;
        writer.name("observation")?;
        writer.begin_object()?;
        writer.name("authority")?;
        writer.string(path.authority)?;
        writer.name("identity")?;
        writer.string(path.identity)?;
        writer.end_object()?;
        writer.name("subject")?;
        writer.begin_object()?;
        writer.name("tag")?;
        writer.string("object")?;
        writer.name("universe")?;
        writer.string(path.universe)?;
        writer.name("type")?;
        writer.string(path.object_type)?;
        writer.name("object_identity")?;
        writer.string(path.object_identity)?;
        writer.end_object()?;
        writer.end_object()?;
        writer.name("steps")?;
        writer.begin_array()?;
        writer.end_array()?;
        writer.end_object()?;
        if let Some(position) = &self.trace_position {
            writer.name("trace_position")?;
            writer.string(position)?;
        }
        writer.end_object()
    }

    /// The wire form of a protocol family's record.
    #[doc(hidden)]
    pub fn of(record: &SeparatingWitnessRecord) -> Result<Self, CauseCodecError> {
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
            value_path: RuntimeValuePathWire::of(&record.value_path)?,
            trace_position: Some(position.as_str().to_owned()),
        };
        wire.validate()?;
        Ok(wire)
    }

    /// Refuse a deciding element that is not a node id's canonical text, a
    /// value path whose root subject is not `object` or that has a step, and
    /// a trace position that is not a canonical decimal string.
    #[implements("FSpec-FR-351-AC-5", "FR-574-AC-2")]
    #[doc(hidden)]
    pub fn validate(&self) -> Result<(), CauseCodecError> {
        self.trace_position
            .as_ref()
            .ok_or(CauseCodecError::Shape("trace_position"))?;
        self.validate_recording()
    }

    /// Recording syntax may omit an absent observation position. This is
    /// representation only; the original recording owner proves applicability.
    #[implements("FR-895-AC-60", "FR-895-AC-61")]
    pub(crate) fn validate_recording(&self) -> Result<(), CauseCodecError> {
        crate::shared_wire::node_id_text::read_node_text(&self.deciding_element)
            .map_err(|_| CauseCodecError::Shape("deciding_element"))?;
        if !self.value_path.is_object_root_without_steps() {
            return Err(CauseCodecError::Shape("value_path"));
        }
        self.value_path
            .validate_shape()
            .map_err(|_| CauseCodecError::Shape("value_path"))?;
        if let Some(position) = &self.trace_position {
            canonical_decimal(position).ok_or(CauseCodecError::Shape("trace_position"))?;
        }
        Ok(())
    }

    /// Compare the closed protocol witness against its native record with the
    /// originating output owner. Reject nonprotocol members before any payload read.
    #[implements("FSpec-FR-352-AC-14", "FR-574-AC-8", "FSpec-FR-331-AC-87")]
    #[doc(hidden)]
    pub fn equal_record_using(
        &self,
        record: &SeparatingWitnessRecord,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<bool, CauseCodecError> {
        use crate::result::identity_admission::{
            effective_matches_node, identity_document, text_equal,
        };
        owner
            .admit_work(1)
            .map_err(CauseCodecError::OutputAdmission)?;
        let DecidingElement::Protocol(node) = &record.deciding_element else {
            return Err(CauseCodecError::Shape("deciding_element"));
        };
        if record.quantifier.is_some()
            || record.index.is_some()
            || !record.value_path.steps.is_empty()
        {
            return Err(CauseCodecError::Shape("protocol_witness"));
        }
        let Some(path) = self.value_path.object_root() else {
            return Err(CauseCodecError::Shape("value_path"));
        };
        let ValuePathSubject::Object(object) = &record.value_path.subject else {
            return Err(CauseCodecError::Shape("value_path"));
        };
        if path.object_identity.is_empty() {
            return Err(CauseCodecError::Empty("object_identity"));
        }
        let left_node = read_protocol_node(&self.deciding_element, owner)?;
        let right_node = read_protocol_node(node, owner)?;
        let node_equal = protocol_nodes_equal(&left_node, &right_node, owner)?;
        let position_equal = match (&self.trace_position, &record.trace_position) {
            (Some(wire), Some(native)) => {
                owner
                    .admit_work(
                        u64::try_from(wire.len())
                            .map_err(|_| CauseCodecError::PathAdmissionSizeOverflow)?,
                    )
                    .map_err(CauseCodecError::OutputAdmission)?;
                if canonical_decimal(wire).is_none() {
                    return Err(CauseCodecError::Shape("trace_position"));
                }
                text_equal(wire, native.as_str(), owner)?
            }
            (None, None) => true,
            _ => false,
        };
        let universe = read_protocol_universe(path.universe, owner)?;
        let universe_equal = universe
            .compare_with_funding(object.universe().root_type(), &mut |event| {
                owner.admit_value_funding(event)
            })
            .map_err(CauseCodecError::IdentityComparison)?
            .is_eq();
        let effective = identity_document(path.object_type, owner, false)?;
        let effective_equal =
            effective_matches_node(effective.root(), object.object_type(), owner)?;
        let observation = &record.value_path.observation;
        let authority_equal = text_equal(path.authority, &observation.authority, owner)?;
        let observation_equal = text_equal(path.identity, &observation.identity, owner)?;
        let object_equal = text_equal(path.object_identity, object.object().as_str(), owner)?;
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
        use crate::result::identity_admission::{
            effective_nodes_equal, identity_document, text_equal,
        };
        owner
            .admit_work(2)
            .map_err(CauseCodecError::OutputAdmission)?;
        let (Some(left_path), Some(right_path)) = (
            self.value_path.object_root(),
            other.value_path.object_root(),
        ) else {
            return Err(CauseCodecError::Shape("value_path"));
        };
        if left_path.object_identity.is_empty() || right_path.object_identity.is_empty() {
            return Err(CauseCodecError::Empty("object_identity"));
        }
        let ln = read_protocol_node(&self.deciding_element, owner)?;
        let rn = read_protocol_node(&other.deciding_element, owner)?;
        let node = protocol_nodes_equal(&ln, &rn, owner)?;
        let position = match (&self.trace_position, &other.trace_position) {
            (Some(left), Some(right)) => {
                for value in [left, right] {
                    owner
                        .admit_work(
                            u64::try_from(value.len())
                                .map_err(|_| CauseCodecError::PathAdmissionSizeOverflow)?,
                        )
                        .map_err(CauseCodecError::OutputAdmission)?;
                    canonical_decimal(value).ok_or(CauseCodecError::Shape("trace_position"))?;
                }
                text_equal(left, right, owner)?
            }
            (None, None) => true,
            _ => false,
        };
        let lu = read_protocol_universe(left_path.universe, owner)?;
        let ru = read_protocol_universe(right_path.universe, owner)?;
        let universe = lu
            .compare_with_funding(&ru, &mut |event| owner.admit_value_funding(event))
            .map_err(CauseCodecError::IdentityComparison)?
            .is_eq();
        let lt = identity_document(left_path.object_type, owner, false)?;
        let rt = identity_document(right_path.object_type, owner, false)?;
        let effective = effective_nodes_equal(lt.root(), rt.root(), owner)?;
        let authority = text_equal(left_path.authority, right_path.authority, owner)?;
        let observation = text_equal(left_path.identity, right_path.identity, owner)?;
        let object = text_equal(left_path.object_identity, right_path.object_identity, owner)?;
        Ok(node && position && universe && effective && authority && observation && object)
    }

    /// The deciding node, `None` for a record that did not validate.
    #[doc(hidden)]
    pub fn deciding_node(&self) -> Option<filament_contract_model::CheckedNodeId> {
        crate::shared_wire::node_id_text::read_node_text(&self.deciding_element).ok()
    }

    /// The trace position, `None` for a record that did not validate.
    #[doc(hidden)]
    pub fn trace_position(&self) -> Option<u64> {
        self.trace_position.as_deref().and_then(canonical_decimal)
    }
}

#[implements("FSpec-FR-331-AC-87")]
fn read_protocol_node(
    text: &str,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<filament_contract_model::CheckedNodeId, CauseCodecError> {
    let document = crate::result::identity_admission::identity_document(text, owner, true)?;
    let locus = filament_contract_model::NativeJoinLocus {
        source: filament_contract_model::NativeJoinLocusSource::PreparationSelection(0),
        form: "protocol_witness_node",
    };
    filament_contract_model::read_checked_node_id_with_budget(
        document.root(),
        &mut crate::result::identity_admission::IdentityAdmission::new(owner),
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
        &mut crate::result::identity_admission::IdentityAdmission::new(owner),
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
    let mut admission = crate::result::identity_admission::IdentityAdmission::new(owner);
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
    pub(crate) fn validate_syntax(self, elements: &[NodeRef<'_>]) -> Result<(), CauseCodecError> {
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
                trace_position: Some(
                    record
                        .trace_position
                        .ok_or(CauseCodecError::Shape("trace_position"))?,
                ),
            }
            .validate()
        } else {
            if let Some(position) = record.trace_position.take() {
                canonical_decimal(&position).ok_or(CauseCodecError::Shape("trace_position"))?;
            }
            record.validate_state()
        }
    }

    pub(crate) fn read(
        mut self,
        keys: ValueWireContext<'_>,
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
    keys: ValueWireContext<'_>,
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

#[cfg(test)]
mod recording_protocol_trace_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FSpec-FR-207-AC-13")]
    fn funded_protocol_witness_projection_accepts_an_object_root_without_steps() {
        let path = RuntimeValuePath {
            observation: ObservationIdentity {
                authority: "test".to_owned(),
                identity: "selected-origin-claim".to_owned(),
            },
            subject: ValuePathSubject::Object(filament_exact::ObjectReference::new(
                crate::test_support::fixture_universe(1),
                crate::test_support::fixture_effective(2),
                filament_exact::ObjectId::new("core").unwrap(),
            )),
            steps: Vec::new(),
        };
        let mut admit = |_: filament_exact::ValueFundingRequest| Ok::<(), ()>(());

        let projected = RuntimeValuePathWire::project_object_root(&path, &mut admit)
            .expect("protocol witness object roots are a supported funded projection");

        assert!(projected.is_object_root_without_steps());
        projected
            .validate_shape()
            .expect("the projected witness path has a valid wire shape");
    }

    #[test]
    #[trace("FSpec-FR-351-AC-5")]
    fn recording_trace_syntax_is_optional_only_in_its_scoped_reader_and_never_null() {
        let record = SeparatingWitnessRecord {
            quantifier: None,
            deciding_comparison: None,
            operands: None,
            decision_path: None,
            deciding_element: DecidingElement::Protocol(
                crate::id_text::node_text(&crate::test_support::fixture_node(7)).unwrap(),
            ),
            index: None,
            value_path: RuntimeValuePath {
                observation: ObservationIdentity {
                    authority: "test".to_owned(),
                    identity: "syntax-only".to_owned(),
                },
                subject: ValuePathSubject::Object(filament_exact::ObjectReference::new(
                    crate::test_support::fixture_universe(1),
                    crate::test_support::fixture_effective(2),
                    filament_exact::ObjectId::new("object").unwrap(),
                )),
                steps: Vec::new(),
            },
            trace_position: None,
        };
        assert!(matches!(
            ProtocolWitnessWire::of(&record),
            Err(CauseCodecError::Shape("trace_position"))
        ));
        let DecidingElement::Protocol(deciding) = &record.deciding_element else {
            unreachable!()
        };
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: u64::MAX,
                output_bytes: u64::MAX,
            },
        );
        let value = serde_json::json!({
            "deciding_element": deciding,
            "value_path": crate::runtime_value_path_json(
                &record.value_path,
                Some(&mut output_owner),
            )
            .expect("the test owner admits value-path output"),
        });
        let wire: ProtocolWitnessWire = serde_json::from_value(value.clone()).unwrap();
        wire.validate_recording().unwrap();
        assert!(matches!(
            wire.validate(),
            Err(CauseCodecError::Shape("trace_position"))
        ));
        let mut null = value.clone();
        null["trace_position"] = serde_json::Value::Null;
        assert!(serde_json::from_value::<ProtocolWitnessWire>(null).is_err());
        let mut present = value;
        present["trace_position"] = serde_json::json!("3");
        let wire: ProtocolWitnessWire = serde_json::from_value(present.clone()).unwrap();
        wire.validate().unwrap();
        wire.validate_recording().unwrap();
        present["trace_position"] = serde_json::json!("03");
        let malformed: ProtocolWitnessWire = serde_json::from_value(present).unwrap();
        assert!(matches!(
            malformed.validate_recording(),
            Err(CauseCodecError::Shape("trace_position"))
        ));
    }
}
