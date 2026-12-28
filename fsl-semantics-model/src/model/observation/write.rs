// SPDX-License-Identifier: AGPL-3.0-or-later
//! Write FR-106 current snapshot documents through the canonical encoder.

use std::cell::RefCell;

use filament_canonical::{
    Encode, Error, Limits, Reservation, ReservationDenied, ReservationRequest, Sink, Writer,
};
use filament_checked::key::DeclarationKey;
use filament_exact::{Bounds, Needed, PhysicalStop, Stop, StorageBudget, StorageLease};

use super::{fault, input_bytes_exceeded, AdmissionFailure, SnapshotValue};
use crate::model::key::PopulationKey;

/// The two FR-001 labels of a document. Admission never compares these with the
/// document's own identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnvironmentLabels {
    /// The `authority` label.
    pub authority: String,
    /// The `identity` label.
    pub identity: String,
}

/// One object of a population: its `key`, its object type's declaration
/// identity and every declared field's value.
#[derive(Clone, Debug)]
pub struct EnvironmentObject {
    /// The object's declared key.
    pub key: String,
    /// The object type's declaration. The document names it by its `node`
    /// identity; the package is the model's, named once by the document.
    pub type_identity: DeclarationKey,
    /// Each declared field, by member name.
    pub fields: Vec<(String, SnapshotValue)>,
}

/// One population of the document with the objects it lists.
#[derive(Clone, Debug)]
pub struct EnvironmentPopulation {
    /// The population's declaration identity.
    pub population: PopulationKey,
    /// Whether the document lists the population completely.
    pub complete: bool,
    /// The objects it lists, in document order.
    pub objects: Vec<EnvironmentObject>,
}

/// The selected model the document names: its identity.
#[derive(Clone, Debug)]
pub struct EnvironmentModel {
    /// The domain package identity.
    pub identity: String,
}

/// The population-qualified name used for one relationship endpoint.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EnvironmentRelationshipEnd<'a> {
    /// The exact population declaration named by this endpoint.
    pub population: &'a str,
    /// The object's authored key in that population.
    pub key: &'a str,
}

/// One relationship instance in snapshot document order.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EnvironmentRelationshipInstance<'a> {
    /// The source and target names in that order.
    pub ends: [EnvironmentRelationshipEnd<'a>; 2],
    /// Original ordered source and target coordinates, when supplied.
    pub positions: [Option<u64>; 2],
}

/// One listed relationship in a candidate snapshot.
#[derive(Clone, Copy, Debug)]
pub struct EnvironmentRelationship<'a> {
    /// The model's exact relationship declaration name.
    pub relationship: &'a str,
    /// Whether the listed instances form a complete extent.
    pub complete: bool,
    /// Supplied instances in document order.
    pub instances: &'a [EnvironmentRelationshipInstance<'a>],
}

/// The canonical bytes of a current snapshot of `populations`, labelled
/// `identity` and selecting `model`.
///
/// The snapshot's anchor is the handler `replay`: a function has no anchor,
/// and admission reads it for form and never compares it.
///
/// # Errors
///
/// A `Fault` when the document has no canonical form.
pub fn write_environment_document(
    identity: &EnvironmentLabels,
    model: &EnvironmentModel,
    populations: &[EnvironmentPopulation],
) -> Result<Vec<u8>, AdmissionFailure> {
    let document = Document::new(
        &identity.authority,
        &identity.identity,
        &model.identity,
        populations,
        &[],
    );
    let result = filament_canonical::to_vec(&document, Limits::new(u64::MAX));
    if let Some(failure) = document.failure.into_inner() {
        return Err(failure);
    }
    result.map_err(|_| fault("environment-document-has-a-canonical-form"))
}

/// A candidate document backed by its original output reservation.
#[derive(Debug)]
pub struct EnvironmentDocument {
    bytes: Vec<u8>,
    _storage: StorageLease,
}

impl EnvironmentDocument {
    /// Borrow the canonical bytes without releasing the original reservation.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
}

/// Write typed population and relationship rows for checked snapshot intake.
///
/// The byte ceiling is the original snapshot reader's document-byte ceiling.
/// This operation owns its canonical writer scratch and result buffer under
/// the supplied storage budget. The document is published only on success.
pub fn write_environment_candidate(
    identity: &super::DocumentRef,
    model: &filament_checked::model::domain_package::DomainPackageRef,
    populations: &[EnvironmentPopulation],
    relationships: &[EnvironmentRelationship<'_>],
    byte_limit: u64,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<EnvironmentDocument, AdmissionFailure> {
    bounds.poll()?;
    let document = Document::new(
        &identity.authority,
        &identity.identity,
        &model.identity,
        populations,
        relationships,
    );
    let mut scratch = CanonicalScratch {
        bounds,
        storage: storage.reserve(0)?,
        stop: None,
    };
    let mut output = SnapshotOutput {
        bounds,
        storage: storage.reserve(0)?,
        bytes: Vec::new(),
        stop: None,
    };
    let result = filament_canonical::encode_with_reservation(
        &mut output,
        &document,
        Limits::new(byte_limit),
        &mut scratch,
    );
    if let Some(stop) = scratch.stop.or(output.stop) {
        return Err(stop.into());
    }
    if let Some(failure) = document.failure.into_inner() {
        return Err(failure);
    }
    match result {
        Ok(_) => Ok(EnvironmentDocument {
            bytes: output.bytes,
            _storage: output.storage,
        }),
        Err(Error::Limit(limit)) => Err(input_bytes_exceeded(
            limit.bound,
            u128::from(limit.required),
        )),
        Err(Error::Allocation { requested }) => Err(Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: requested,
        })
        .into()),
        Err(Error::DuplicateMemberName { .. }) => Err(super::refuse(super::admission_record(
            fsl_foundation::diagnostic::Code::InvalidRuntimeInput,
            "invalid-value",
        ))),
        Err(_) => Err(fault("environment-document-has-a-canonical-form")),
    }
}

struct Document<'a> {
    authority: &'a str,
    identity: &'a str,
    model: &'a str,
    populations: &'a [EnvironmentPopulation],
    relationships: &'a [EnvironmentRelationship<'a>],
    failure: RefCell<Option<AdmissionFailure>>,
}

impl<'a> Document<'a> {
    fn new(
        authority: &'a str,
        identity: &'a str,
        model: &'a str,
        populations: &'a [EnvironmentPopulation],
        relationships: &'a [EnvironmentRelationship<'a>],
    ) -> Self {
        Self {
            authority,
            identity,
            model,
            populations,
            relationships,
            failure: RefCell::new(None),
        }
    }

    fn population<S: Sink + ?Sized>(
        &self,
        population: &EnvironmentPopulation,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), Error> {
        writer.begin_object()?;
        writer.name("population")?;
        writer.string(population.population.as_str())?;
        writer.name("complete")?;
        writer.bool(population.complete)?;
        writer.name("objects")?;
        writer.begin_array()?;
        for object in &population.objects {
            writer.begin_object()?;
            writer.name("key")?;
            writer.string(&object.key)?;
            writer.name("type")?;
            writer.string(&object.type_identity.node)?;
            writer.name("fields")?;
            writer.begin_object()?;
            for (name, field) in &object.fields {
                writer.name(name)?;
                let field = field.to_json().map_err(|failure| {
                    self.failure.replace(Some(failure));
                    Error::Internal {
                        invariant: "snapshot value has a canonical form",
                    }
                })?;
                let result = field.encode_into(writer);
                fsl_foundation::node_wire::discard_node_json(field);
                result?;
            }
            writer.end_object()?;
            writer.end_object()?;
        }
        writer.end_array()?;
        writer.end_object()
    }
}

impl Encode for Document<'_> {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        writer.begin_object()?;
        writer.name("format")?;
        writer.string("filament.state.snapshot/v1")?;
        writer.name("identity")?;
        writer.begin_object()?;
        writer.name("authority")?;
        writer.string(self.authority)?;
        writer.name("identity")?;
        writer.string(self.identity)?;
        writer.end_object()?;
        writer.name("observation")?;
        writer.string("current")?;
        writer.name("anchor")?;
        writer.begin_object()?;
        writer.name("kind")?;
        writer.string("handler")?;
        writer.name("name")?;
        writer.string("replay")?;
        writer.end_object()?;
        writer.name("model")?;
        writer.begin_object()?;
        writer.name("identity")?;
        writer.string(self.model)?;
        writer.end_object()?;
        writer.name("populations")?;
        writer.begin_array()?;
        for population in self.populations {
            self.population(population, writer)?;
        }
        writer.end_array()?;
        if !self.relationships.is_empty() {
            writer.name("relationships")?;
            writer.begin_array()?;
            for relationship in self.relationships {
                relationship.encode_into(writer)?;
            }
            writer.end_array()?;
        }
        writer.end_object()
    }
}

impl Encode for EnvironmentRelationship<'_> {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        writer.begin_object()?;
        writer.name("relationship")?;
        writer.string(self.relationship)?;
        writer.name("complete")?;
        writer.bool(self.complete)?;
        writer.name("instances")?;
        writer.begin_array()?;
        for instance in self.instances {
            writer.begin_object()?;
            for (side, end) in ["source", "target"].into_iter().zip(instance.ends) {
                writer.name(side)?;
                writer.begin_object()?;
                writer.name("population")?;
                writer.string(end.population)?;
                writer.name("key")?;
                writer.string(end.key)?;
                writer.end_object()?;
            }
            if instance.positions.iter().any(Option::is_some) {
                writer.name("positions")?;
                writer.begin_object()?;
                for (side, position) in ["source", "target"].into_iter().zip(instance.positions) {
                    if let Some(position) = position {
                        writer.name(side)?;
                        writer.string(&position.to_string())?;
                    }
                }
                writer.end_object()?;
            }
            writer.end_object()?;
        }
        writer.end_array()?;
        writer.end_object()
    }
}

struct CanonicalScratch<'a> {
    bounds: &'a Bounds,
    storage: StorageLease,
    stop: Option<Stop>,
}

impl Reservation for CanonicalScratch<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.request(ReservationRequest::Capacity { bytes })
    }

    fn request(&mut self, request: ReservationRequest) -> Result<(), ReservationDenied> {
        let result = (|| {
            self.bounds.poll()?;
            match request {
                ReservationRequest::Capacity { bytes } => {
                    let required = self
                        .storage
                        .bytes()
                        .checked_add(u64::try_from(bytes).map_err(|_| capacity())?)
                        .ok_or_else(capacity)?;
                    self.storage.resize(required)?;
                }
                ReservationRequest::Work { .. } | ReservationRequest::Initialized { .. } => {}
                _ => return Err(capacity()),
            }
            Ok(())
        })();
        result.map_err(|stop| {
            self.stop = Some(stop);
            ReservationDenied
        })
    }
}

struct SnapshotOutput<'a> {
    bounds: &'a Bounds,
    storage: StorageLease,
    bytes: Vec<u8>,
    stop: Option<Stop>,
}

impl Sink for SnapshotOutput<'_> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), Error> {
        let result = (|| {
            self.bounds.poll()?;
            let required = self
                .bytes
                .len()
                .checked_add(bytes.len())
                .ok_or_else(capacity)?;
            if required > self.bytes.capacity() {
                let target = u64::try_from(required).map_err(|_| capacity())?;
                let peak = self
                    .storage
                    .bytes()
                    .checked_add(target)
                    .ok_or_else(capacity)?;
                self.storage.resize(peak)?;
                self.bytes
                    .try_reserve_exact(required - self.bytes.len())
                    .map_err(|_| {
                        Stop::Physical(PhysicalStop::Allocation {
                            requested_bytes: required,
                        })
                    })?;
                self.storage.resize(target)?;
            }
            self.bytes.extend_from_slice(bytes);
            Ok(())
        })();
        result.map_err(|stop| {
            self.stop = Some(stop);
            Error::ReservationDenied {
                requested: bytes.len(),
            }
        })
    }
}

fn capacity() -> Stop {
    Stop::Physical(PhysicalStop::Capacity {
        requested: Needed::Unrepresentable,
    })
}

#[cfg(test)]
mod tests {
    use filament_checked::model::domain_package::DomainPackageRef;
    use filament_exact::{Cancel, StorageClass};
    use ix_trace_rs::trace;
    use serde_json::json;

    use super::*;

    #[test]
    #[trace("FSpec-FR-840-AC-6", "FR-106-AC-72")]
    fn candidate_relationships_preserve_supplied_endpoint_names_order_and_positions() {
        let cancel = Cancel::new();
        let bounds = Bounds::new(crate::value::limits::VALUE_LIMITS_UNLIMITED, cancel);
        let storage = StorageBudget::new(StorageClass::Workspace, 1 << 20);
        let identity = super::super::DocumentRef {
            authority: "unit".to_owned(),
            identity: "candidate".to_owned(),
        };
        let model = DomainPackageRef {
            identity: "model".to_owned(),
        };
        let end = |population, key| EnvironmentRelationshipEnd { population, key };
        let instances = [
            EnvironmentRelationshipInstance {
                ends: [end("alias-items", "z"), end("items", "a")],
                positions: [Some(17), Some(31)],
            },
            EnvironmentRelationshipInstance {
                ends: [end("items", "a"), end("alias-items", "z")],
                positions: [None, None],
            },
        ];
        let relationships = [
            EnvironmentRelationship {
                relationship: "links",
                complete: false,
                instances: &instances,
            },
            EnvironmentRelationship {
                relationship: "empty",
                complete: true,
                instances: &[],
            },
        ];
        let document = write_environment_candidate(
            &identity,
            &model,
            &[],
            &relationships,
            1 << 16,
            &bounds,
            &storage,
        )
        .unwrap();
        let wire: serde_json::Value = serde_json::from_slice(document.bytes()).unwrap();
        assert_eq!(
            wire["relationships"],
            json!([
                {
                    "relationship": "links",
                    "complete": false,
                    "instances": [
                        {
                            "source": {"population": "alias-items", "key": "z"},
                            "target": {"population": "items", "key": "a"},
                            "positions": {"source": "17", "target": "31"}
                        },
                        {
                            "source": {"population": "items", "key": "a"},
                            "target": {"population": "alias-items", "key": "z"}
                        }
                    ]
                },
                {"relationship": "empty", "complete": true, "instances": []}
            ])
        );
        assert_eq!(storage.live(), document.bytes().len() as u64);
        drop(document);
        assert_eq!(storage.live(), 0);
    }
}
