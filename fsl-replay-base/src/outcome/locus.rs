// SPDX-License-Identifier: AGPL-3.0-or-later
//! Outcome adapters for checked-package loci and source locations.

use fsl_foundation::diagnostic::{Code, Locus};
use fsl_foundation::source::provenance::RawSourceRef;
use fsl_foundation::LocatedSpan;
use ix_trace_rs::implements;
use serde::Serialize;

pub use crate::shared_wire::{WireLocus, WireNode, WireNodeExt};

/// Internal operations on [`WireLocus`] used by higher replay layers.
#[doc(hidden)]
pub trait WireLocusExt: Sized {
    /// The occurrence this claim locus names, or `None` when its role is not
    /// `claim`. The one place the wire role spelling selects a claim.
    fn claim_key(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<filament_semantic_value::provenance::OccurrenceKey>, filament_exact::Stop>;
    fn of(claim: &filament_semantic_value::provenance::OccurrenceKey) -> Self;
}

impl WireLocusExt for WireLocus {
    #[ix_trace_rs::string_edge]
    #[implements("FR-267-AC-40")]
    fn claim_key(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<filament_semantic_value::provenance::OccurrenceKey>, filament_exact::Stop>
    {
        let Some(role) =
            filament_contract_model::CheckedOccurrenceRole::from_wire(&self.occurrence.role)
        else {
            return Ok(None);
        };
        if role != filament_contract_model::CheckedOccurrenceRole::Claim {
            return Ok(None);
        }
        let role = filament_exact::Role::construct(role.as_wire().to_owned(), bounds, storage)?;
        Ok(Some(
            filament_semantic_value::provenance::OccurrenceKey::new(
                self.node.0.clone(),
                filament_exact::Origin::construct(role, self.occurrence.ordinal, bounds, storage)?,
            ),
        ))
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
        pointer: snapshot_admission_pointer(record),
        object,
        member: failing_member(record).cloned(),
    })
}

/// The file-local pointer named by the refusal or derived from its typed path.
#[doc(hidden)]
pub fn snapshot_admission_pointer(
    record: &fsl_semantics::model::observation::AdmissionRecord,
) -> String {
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
    match record.fields.get("path") {
        Some(path) if path.starts_with('/') => path.clone(),
        _ => folded(),
    }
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

impl OutcomeLocus {
    /// The locus of a source region.
    #[must_use]
    pub fn of_region(region: &fsl_foundation::source::provenance::SourceRegion) -> Self {
        Self::Region {
            source: region.source().clone(),
            start: region.start(),
            end: region.end(),
        }
    }

    /// The outcome locus of `locus`; an occurrence is spelled under the
    /// caller's bounds and storage.
    ///
    /// # Errors
    /// The kernel stop of the occurrence's node spelling.
    pub fn of(
        locus: &Locus,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        Ok(match locus {
            Locus::Region(region) => Self::of_region(region),
            Locus::Occurrence(location) => Self::Occurrence {
                occurrence: fsl_foundation::source::provenance::occurrence_key(location)
                    .render(bounds, storage)?,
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
        })
    }
}
