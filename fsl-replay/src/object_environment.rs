// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-071: the request's optional `object_environment` member.
//!
//! The member names one `filament.state.snapshot/v1` document of the request's
//! documents by its two identity labels, in the form FR-106's invocation
//! uses for its `pre` and `post` members. The
//! reader reads the member alone. It reads no document and requires no
//! provided document: the executor admits the document by FR-106
//! (FR-098).

use crate::witness::WitnessValue;
use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use fsl_foundation::Code;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{
    declared_type_universe_for, write_environment_document, AdmissionFailure,
};
pub use fsl_semantics::model::observation::{
    EnvironmentLabels, EnvironmentModel, EnvironmentObject, EnvironmentPopulation,
};
use serde_json::{Map, Value};

const MEMBER: &str = "object_environment";
const LABELS: [&str; 2] = ["authority", "identity"];

/// The `object_environment` member of a replay request.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObjectEnvironmentRef {
    identity: EnvironmentLabels,
}

/// Why the member is refused at decode: always
/// `invalid_runtime_input`, naming the member or the member inside it.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ObjectEnvironmentRefusal {
    /// The member, `identity`, or an identity label, is of the wrong JSON
    /// kind.
    #[error("invalid_runtime_input/wrong-value-kind: `{member}`")]
    WrongValueKind {
        /// The member at fault, as a dotted path.
        member: String,
    },
    /// `identity` or an identity label is missing.
    #[error("invalid_runtime_input/missing-member: `{member}`")]
    MissingMember {
        /// The missing member, as a dotted path.
        member: String,
    },
    /// The first member in document order the closed object does not name.
    #[error("invalid_runtime_input/unknown-member: `{member}`")]
    UnknownMember {
        /// The unknown member, as a dotted path.
        member: String,
    },
}

impl ObjectEnvironmentRefusal {
    /// The catalog code of this refusal.
    pub const fn code(&self) -> Code {
        Code::InvalidRuntimeInput
    }

    /// The catalog cause tag.
    pub const fn cause(&self) -> &'static str {
        match self {
            Self::WrongValueKind { .. } => "wrong-value-kind",
            Self::MissingMember { .. } => "missing-member",
            Self::UnknownMember { .. } => "unknown-member",
        }
    }

    /// The member the refusal names, as a dotted path.
    pub fn member(&self) -> &str {
        match self {
            Self::WrongValueKind { member }
            | Self::MissingMember { member }
            | Self::UnknownMember { member } => member,
        }
    }
}

impl ObjectEnvironmentRef {
    /// The member naming the document by its labels.
    pub fn new(identity: EnvironmentLabels) -> Self {
        Self { identity }
    }

    /// The labels naming the document.
    pub fn identity(&self) -> &EnvironmentLabels {
        &self.identity
    }

    /// The member in its wire form.
    pub fn to_value(&self) -> Value {
        let labels = &self.identity;
        let mut identity = Map::new();
        for (name, label) in LABELS
            .into_iter()
            .zip([&labels.authority, &labels.identity])
        {
            identity.insert(name.to_owned(), Value::String(label.clone()));
        }
        let mut member = Map::new();
        member.insert("identity".to_owned(), Value::Object(identity));
        Value::Object(member)
    }
}

fn path(inner: &str) -> String {
    format!("{MEMBER}.{inner}")
}

fn labels(identity: &Value) -> Result<EnvironmentLabels, ObjectEnvironmentRefusal> {
    let Value::Object(members) = identity else {
        return Err(ObjectEnvironmentRefusal::WrongValueKind {
            member: path("identity"),
        });
    };
    if let Some(unknown) = members.keys().find(|name| !LABELS.contains(&name.as_str())) {
        return Err(ObjectEnvironmentRefusal::UnknownMember {
            member: path(&format!("identity.{unknown}")),
        });
    }
    let label = |name: &str| match members.get(name) {
        None => Err(ObjectEnvironmentRefusal::MissingMember {
            member: path(&format!("identity.{name}")),
        }),
        Some(Value::String(text)) => Ok(text.clone()),
        Some(_) => Err(ObjectEnvironmentRefusal::WrongValueKind {
            member: path(&format!("identity.{name}")),
        }),
    };
    Ok(EnvironmentLabels {
        authority: label("authority")?,
        identity: label("identity")?,
    })
}

/// Read a wire `object_environment` member (FR-071): a closed object with
/// exactly `identity`, the two identity labels.
///
/// # Errors
///
/// [`ObjectEnvironmentRefusal`] for a member that is not an object, an
/// `identity` of the wrong JSON kind, a missing member or an unknown member.
#[ix_trace_rs::string_edge]
pub fn read_object_environment(
    value: &Value,
) -> Result<ObjectEnvironmentRef, ObjectEnvironmentRefusal> {
    let Value::Object(members) = value else {
        return Err(ObjectEnvironmentRefusal::WrongValueKind {
            member: MEMBER.to_owned(),
        });
    };
    if let Some(unknown) = members.keys().find(|name| name.as_str() != "identity") {
        return Err(ObjectEnvironmentRefusal::UnknownMember {
            member: path(unknown),
        });
    }
    let member = |name: &str| {
        members
            .get(name)
            .ok_or_else(|| ObjectEnvironmentRefusal::MissingMember { member: path(name) })
    };
    let identity = labels(member("identity")?)?;
    Ok(ObjectEnvironmentRef::new(identity))
}

/// An object environment document written for a request: its canonical
/// bytes and the `object_environment` member that names it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObjectEnvironmentDocument {
    bytes: Vec<u8>,
    member: ObjectEnvironmentRef,
}

/// Why a document could not be written: a broken invariant of the writer.
#[derive(Debug, thiserror::Error)]
#[error("the object environment document could not be written: {0:?}")]
pub struct ObjectEnvironmentWriteError(fsl_semantics::model::observation::AdmissionFailure);

impl ObjectEnvironmentDocument {
    /// The document's canonical bytes.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// The `object_environment` member: the labels.
    pub fn member(&self) -> &ObjectEnvironmentRef {
        &self.member
    }

    /// The document as a `ReplayRequestWire::documents` entry.
    pub fn provision_document(&self) -> Vec<u8> {
        self.bytes.clone()
    }
}

/// Write the `filament.state.snapshot/v1` document of `populations`, the
/// objects listed by full reference (population and key) with every
/// declared field, as the FR-106 admission the replay runs reads it
/// (FR-098). It returns the bytes and the labels as the FR-071
/// `object_environment` member.
///
/// ```
/// use fsl_replay::{
///     write_object_environment, DeclarationKey, EnvironmentLabels, EnvironmentModel, EnvironmentObject,
///     EnvironmentPopulation, SnapshotValue,
/// };
///
/// let node = EnvironmentObject {
///     key: "a".to_owned(),
///     type_identity: DeclarationKey {
///         package: "test/graph".to_owned(),
///         node: "ix://test/graph/Node".to_owned(),
///     },
///     fields: vec![
///         (
///             "items".to_owned(),
///             SnapshotValue::sequence(vec![SnapshotValue::integer("3")]),
///         ),
///         ("next".to_owned(), SnapshotValue::absent()),
///     ],
/// };
/// let document = write_object_environment(
///     EnvironmentLabels {
///         authority: "agent-ix".to_owned(),
///         identity: "ix://test/graph/environment".to_owned(),
///     },
///     &EnvironmentModel {
///         identity: "test/graph".to_owned(),
///     },
///     &[EnvironmentPopulation {
///         population: fsl_semantics::model::key::PopulationKey::decode(
///             "ix://test/graph/G".to_owned(),
///         ),
///         complete: true,
///         objects: vec![node],
///     }],
/// )
/// .unwrap();
/// assert_eq!(document.member().identity().identity, "ix://test/graph/environment");
/// ```
///
/// # Errors
///
/// [`ObjectEnvironmentWriteError`] when the document has no canonical form.
pub fn write_object_environment(
    identity: EnvironmentLabels,
    model: &EnvironmentModel,
    populations: &[EnvironmentPopulation],
) -> Result<ObjectEnvironmentDocument, ObjectEnvironmentWriteError> {
    let bytes = write_environment_document(&identity, model, populations)
        .map_err(ObjectEnvironmentWriteError)?;
    let member = ObjectEnvironmentRef::new(identity);
    Ok(ObjectEnvironmentDocument { bytes, member })
}

/// Why a reference witness could not be built.
#[derive(Debug, thiserror::Error)]
pub enum ObjectReferenceError {
    /// No selected model declares the object's type.
    #[error("no selected model declares the object type `{}`", .0.node)]
    UndeclaredType(DeclarationKey),
    /// The selected models did not re-resolve (FR-106).
    #[error("the object type could not be resolved: {0}")]
    Admission(AdmissionFailure),
}

/// The `Reference` witness of the environment object `key` of
/// `type_identity` (FR-070, FR-098): the universe the replay requires of a
/// `Reference<T>` argument, the object's effective type and its key,
/// resolved by the code the replay itself resolves an argument with.
/// `model_selections`, `packages` and `model_limits` are those the request
/// compiles under.
///
/// ```
/// use fsl_replay::{object_reference_witness, DeclarationKey, ObjectReferenceError, ModelNormalizationLimits};
///
/// let limits = ModelNormalizationLimits::default();
/// let node = DeclarationKey { package: "test/graph".to_owned(), node: "ix://test/graph/Node".to_owned() };
/// // No model is selected, so no model declares `Node`.
/// let refusal = object_reference_witness(
///     &[],
///     &fsl_semantics::model::intake::ModelPackageInput::new(),
///     limits,
///     &node,
///     "a",
/// );
/// assert!(matches!(refusal, Err(ObjectReferenceError::UndeclaredType(_))));
/// ```
///
/// # Errors
///
/// [`ObjectReferenceError::UndeclaredType`] when no selected model declares
/// `type_identity`; [`ObjectReferenceError::Admission`] when the models do
/// not re-resolve.
pub fn object_reference_witness(
    model_selections: &[DomainPackageRef],
    packages: &ModelPackageInput,
    model_limits: ModelNormalizationLimits,
    type_identity: &DeclarationKey,
    key: &str,
) -> Result<WitnessValue, ObjectReferenceError> {
    let (object_type, universe) =
        declared_type_universe_for(model_selections, packages, model_limits, type_identity)
            .map_err(ObjectReferenceError::Admission)?
            .ok_or_else(|| ObjectReferenceError::UndeclaredType(type_identity.clone()))?;
    Ok(WitnessValue::Reference {
        universe,
        object_type,
        identity: key.as_bytes().to_vec(),
    })
}
