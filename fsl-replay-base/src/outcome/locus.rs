// SPDX-License-Identifier: AGPL-3.0-or-later
//! A diagnostic's and a claim's position, as the outcome wire writes it.

use filament_exact::NodeKey;
use fsl_foundation::diagnostic::{Code, Locus};
use fsl_foundation::source::provenance::RawSourceRef;
use fsl_foundation::LocatedSpan;
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize, Serializer};

/// A checked-package node id on the wire: the structural
/// `{"package", "path", "ordinal"}` object (FSpec FR-322), a path segment
/// being a string or a nested node id.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WireNode(NodeKey);

/// Internal operations on [`WireNode`] used by higher replay layers.
#[doc(hidden)]
pub trait WireNodeExt: Sized {
    fn of(key: &NodeKey) -> Self;
}

impl WireNodeExt for WireNode {
    fn of(key: &NodeKey) -> Self {
        Self(key.clone())
    }
}

impl WireNode {
    #[cfg(any(test, feature = "test-support"))]
    pub fn into_key(self) -> NodeKey {
        self.0
    }
}

impl<'de> serde::Deserialize<'de> for WireNode {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        // `discard_node_json` drops the value iteratively, so a deep key
        // meets no recursion limit on the way out.
        let value = <serde_json::Value as serde::Deserialize>::deserialize(deserializer)?;
        let key = fsl_foundation::node_wire::node_key_from_json(&value);
        fsl_foundation::node_wire::discard_node_json(value);
        key.map(Self).map_err(serde::de::Error::custom)
    }
}

impl Serialize for WireNode {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let value = fsl_foundation::node_wire::node_key_to_json(&self.0)
            .map_err(serde::ser::Error::custom)?;
        let written = Serialize::serialize(&value, serializer);
        fsl_foundation::node_wire::discard_node_json(value);
        written
    }
}

/// A claim's checked-package `{node, occurrence}` locus on the wire (FSpec
/// FR-331's Locus); `node` is the claim's declaration `NodeRef`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WireLocus {
    node: WireNode,
    #[serde(deserialize_with = "fsl_foundation::serde_object::from_object")]
    occurrence: WireOccurrence,
}

/// A node occurrence's `{role, ordinal}`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct WireOccurrence {
    #[serde(deserialize_with = "read_occurrence_role")]
    role: String,
    ordinal: u64,
}

#[implements("FSpec-FR-331-AC-80")]
pub(super) fn read_occurrence_role<'de, D: serde::Deserializer<'de>>(
    decoder: D,
) -> Result<String, D::Error> {
    let role = String::deserialize(decoder)?;
    if filament_contract_model::CheckedOccurrenceRole::from_wire(&role).is_none() {
        return Err(serde::de::Error::custom("unknown FR-322 occurrence role"));
    }
    Ok(role)
}

impl WireLocus {
    #[implements("FR-069-AC-4")]
    pub(crate) fn diagnostic_payload_bytes<E>(
        &self,
        node_bytes: &mut impl FnMut(&NodeKey) -> Result<u128, E>,
    ) -> Result<u128, E> {
        Ok(node_bytes(&self.node.0)?
            .saturating_add(u128::try_from(self.occurrence.role.len()).unwrap_or(u128::MAX))
            .saturating_add(u128::try_from(std::mem::size_of::<Self>()).unwrap_or(u128::MAX)))
    }


    #[implements("FSpec-FR-331-AC-80")]
    pub(crate) fn of_parts(node: &NodeKey, origin: &filament_exact::Origin) -> Self {
        Self {
            node: WireNode::of(node),
            occurrence: WireOccurrence {
                role: origin.role().as_str().to_owned(),
                ordinal: origin.ordinal(),
            },
        }
    }
}

/// Internal operations on [`WireLocus`] used by higher replay layers.
#[doc(hidden)]
pub trait WireLocusExt: Sized {
    /// The occurrence this claim locus names, or `None` when its role is not
    /// `claim`. The one place the wire role spelling selects a claim.
    fn claim_key(&self) -> Option<filament_semantic_value::provenance::OccurrenceKey>;
    fn of(claim: &filament_semantic_value::provenance::OccurrenceKey) -> Self;
}

impl WireLocusExt for WireLocus {
    #[ix_trace_rs::string_edge]
    #[implements("FR-267-AC-40")]
    fn claim_key(&self) -> Option<filament_semantic_value::provenance::OccurrenceKey> {
        let role =
            filament_contract_model::CheckedOccurrenceRole::from_wire(&self.occurrence.role)?;
        (role == filament_contract_model::CheckedOccurrenceRole::Claim).then(|| {
            filament_semantic_value::provenance::OccurrenceKey::new(
                self.node.0.clone(),
                filament_exact::Origin::new(
                    filament_exact::Role::new(role.as_wire()),
                    self.occurrence.ordinal,
                ),
            )
        })
    }
    fn of(claim: &filament_semantic_value::provenance::OccurrenceKey) -> Self {
        Self::of_parts(claim.node(), claim.origin())
    }
}

#[doc(hidden)]
pub fn hex_bytes(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut encoded = String::with_capacity(bytes.len().saturating_mul(2));
    for byte in bytes {
        encoded.extend(
            [*byte >> 4, *byte & 0x0f]
                .iter()
                .filter_map(|nibble| HEX.get(usize::from(*nibble)))
                .map(|digit| char::from(*digit)),
        );
    }
    encoded
}

/// A diagnostic's position (ADR-013 T-5), as the document writes it.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum OutcomeLocus {
    /// An O-07 source region.
    Region {
        /// The source the offsets index.
        source: RawSourceRef,
        /// The region's start offset.
        start: u64,
        /// The region's end offset.
        end: u64,
    },
    /// A region rendered over its source, as an evaluation records it.
    Located {
        /// The authored path of the source.
        file: String,
        /// The region's span.
        span: LocatedSpan,
    },
    /// Imported source coordinates, whose origin supplies no byte offsets.
    #[serde(rename = "located")]
    ImportedLocated {
        /// Exact authored path.
        file: String,
        /// Exact admitted FCD source identity, without native labels.
        #[serde(rename = "sourceIdentity")]
        source_identity: String,
        /// Authored coordinates with no asserted byte offsets.
        span: fsl_foundation::SourceCoordinates,
    },
    /// A kernel occurrence key, as its display form.
    Occurrence {
        /// The occurrence key's display form.
        occurrence: String,
    },
    /// An artifact and a JSON pointer into it.
    Artifact {
        /// The FR-001 identity of the artifact.
        identity: RawSourceRef,
        /// The RFC 6901 pointer into the artifact.
        pointer: String,
    },
    /// A position in an input named by the caller, not an FR-001 artifact.
    Input {
        /// The operand exactly as the caller wrote it.
        operand: String,
        /// The member file relative to a directory operand, when present.
        member: Option<String>,
        /// The RFC 6901 pointer into the input, when present.
        pointer: Option<String>,
    },
    /// A refusal located in a snapshot or invocation document.
    Document {
        /// The document's FR-001 labels.
        document: Option<RawSourceRef>,
        /// The caller's path for the document, when retained.
        path: Option<String>,
        /// The RFC 6901 pointer to the failing member or containing object.
        pointer: String,
        /// The population and key of the object, when the refusal names one.
        object: Option<DocumentObjectLocus>,
        /// The failing member, when the refusal names one.
        member: Option<String>,
    },
}

/// The population and snapshot object key named by a document locus.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct DocumentObjectLocus {
    /// The model population.
    pub population: fsl_semantics::model::key::PopulationKey,
    /// The snapshot object key.
    pub key: String,
}

#[implements("FR-663-AC-3", "FR-663-AC-5")]
#[doc(hidden)]
pub fn snapshot_admission_locus(
    record: &fsl_semantics::model::observation::AdmissionRecord,
    document: &fsl_semantics::model::observation::DocumentRef,
    path: Option<&str>,
) -> Option<OutcomeLocus> {
    use filament_semantic_value::admission::PathStep;
    // The snapshot refusal's `path` member is the RFC 6901 pointer to the
    // failing member in the document's own spelling (FR-663); a refusal that
    // names none is located by its typed steps.
    let folded = || {
        record.path.iter().fold(String::new(), |mut pointer, step| {
            match step {
                PathStep::Field(member) => {
                    pointer.push('/');
                    pointer.push_str(&member.replace('~', "~0").replace('/', "~1"));
                }
                PathStep::Index(index) => {
                    pointer.push('/');
                    pointer.push_str(&index.to_string());
                }
                PathStep::OptionValue => {}
            }
            pointer
        })
    };
    let pointer = match record.fields.get("path") {
        Some(path) if path.starts_with('/') => path.clone(),
        _ => folded(),
    };
    let identity = fsl_foundation::source::provenance::RawSourceRef::new(
        document.authority.clone(),
        document.identity.clone(),
    )
    .ok();
    let object = record
        .fields
        .get("object")
        .zip(record.fields.get("population"))
        .map(|(key, population)| DocumentObjectLocus {
            population: fsl_semantics::model::key::PopulationKey::decode(population.clone()),
            key: key.clone(),
        });
    Some(OutcomeLocus::Document {
        document: identity,
        path: path.map(str::to_owned),
        pointer,
        object,
        member: failing_member(record).cloned(),
    })
}

/// The document member that failed (FR-663). A refusal whose `path` is a
/// document pointer names it in `field`: the field, parameter or `result`
/// whose value was refused. A `member` the refusal names is nearer the
/// defect, a member inside that value, and is the one reported, except for
/// `ill_typed`, whose `member` names the model declaration that has no
/// checked type (FR-056-AC-43).
#[implements("FR-663-AC-5")]
pub(super) fn failing_member(
    record: &fsl_semantics::model::observation::AdmissionRecord,
) -> Option<&String> {
    let member = record.fields.get("member");
    let field = record
        .fields
        .get("path")
        .filter(|path| path.starts_with('/'))
        .and_then(|_| record.fields.get("field"));
    if record.catalog.code() == Code::IllTyped.as_str() {
        field.or(member)
    } else {
        member.or(field)
    }
}

impl From<&Locus> for OutcomeLocus {
    fn from(locus: &Locus) -> Self {
        match locus {
            Locus::Region(region) => Self::Region {
                source: region.source().clone(),
                start: region.start(),
                end: region.end(),
            },
            Locus::Occurrence(location) => Self::Occurrence {
                occurrence: fsl_foundation::source::provenance::occurrence_key(location)
                    .to_string(),
            },
            Locus::Artifact { identity, pointer } => Self::Artifact {
                identity: identity.clone(),
                pointer: pointer.to_string(),
            },
            Locus::Input {
                operand,
                member,
                pointer,
            } => Self::Input {
                operand: operand.clone(),
                member: member.clone(),
                pointer: pointer.as_ref().map(ToString::to_string),
            },
        }
    }
}
