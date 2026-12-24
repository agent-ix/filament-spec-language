// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-106 checks 1, 5 to 10: reading one snapshot or invocation document
//! (check 1), admitting its populations and objects (checks 5 to 8) and
//! resolving `self`, `parameters` and `result` (checks 9 and 10).

use super::{admission_record, AdmissionRecordExt};
mod clock_size;
#[cfg(feature = "test-support")]
pub use super::ObservationFixtureRefusal;
use std::collections::{BTreeMap, BTreeSet, HashMap};

use filament_exact::{
    Bounds, CollectionKind, FieldValue, Integer, ObjectId, ObjectReference, SemanticStop, Stop,
    StorageBudget, UniverseId, Value, ValueType,
};

use fsl_foundation::diagnostic::Code;
use ix_trace_rs::implements;

use super::helpers::object_reference;
use super::tree::{read_raw_value, Json, Object};
use super::{
    check_document_valid, collection_tag, completed, fault, incomplete, population_universe,
    refuse, AdmissionFailure, AdmissionRecord, DocumentRef, ModelView, NativeKind,
    ObservationLimits, OutOfRange, PathStep, PostStateRange, RawForm, RawNative, RawNativeKind,
    RawValue, ReadSteps, RecordFailure, SelectedObject, SnapshotValue,
};
use crate::model::key::PopulationKey;
use crate::model::object_environment::{
    ObjectEnvironment, ReferenceOriginBuilder, ReferenceOriginLocus, ReferenceOriginPrefix,
    ReferenceOrigins,
};
use filament_checked::key::DeclarationKey;
use filament_checked::model::operation::OperationDeclaration;
use filament_semantic_value::declaration::{
    CompositeDeclaration, CompositeShape, EnvironmentError, FieldDeclaration, FieldRef,
    ObjectTypeDeclaration, TypeEnvironment, TypeEnvironmentLimits,
};
use filament_semantic_value::object_closure::{
    ObjectClosure, ObjectClosureCause, ObjectClosureError, ObjectClosureRefusal,
};
use filament_semantic_value::value_path::InvocationDocumentRef;

/// Which wire format a document is read as (FR-106 "Document forms").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum DocumentKind {
    Snapshot,
    /// An invocation read whole: its call and its post side, for a
    /// postcondition or a `Frame` run.
    Invocation,
    /// An invocation read for a precondition: its call alone. Its `post`,
    /// `result`, `created` and `deleted` members are neither required nor
    /// read (FR-106 "Behavior": a precondition's input is the pre-call
    /// observation).
    InvocationCall,
    /// An invocation read for a state machine's invariant on side `pre`: its
    /// call alone, and not its `parameters` either, which an invariant binds
    /// none of (FR-106 "Behavior").
    InvocationContext,
}

#[derive(Clone, Debug)]
pub(super) struct ModelHeader {
    /// The `model` member's `identity`; `None` for a document with no `model`
    /// member, which only a package that selects no domain package admits.
    pub(super) identity: Option<String>,
}

#[derive(Clone, Debug)]
pub(super) struct DocAnchor {
    pub(super) kind: super::AnchorKind,
    pub(super) name: String,
}

/// An object's own `"type"` member: a raw producer identity string, not
/// yet resolved against a re-derived view (`find_declaration` does that
/// resolution, matching a [`DeclarationKey`](filament_checked::key::DeclarationKey)'s
/// `node` half only -- this document reader never learns the matching
/// `package` half, only the domain package's own intake does, TC-260's
/// own typestate rule (FR-088-AC-8): no "type"-named field under `model`
/// is a bare `String`.
macro_rules! raw_observation_types {
    ($type_visibility:vis, $field_visibility:vis) => {
        #[derive(Clone, Debug, Eq, PartialEq)]
        /// Unresolved type identity as written by an observation producer.
        $type_visibility struct RawTypeIdentity($field_visibility String);

        impl RawTypeIdentity {
            /// Borrow the original unresolved identity text.
            $field_visibility fn as_str(&self) -> &str {
                &self.0
            }
        }

        #[derive(Clone, Debug)]
        /// One raw object row, before its identity and fields are admitted.
        $type_visibility struct RawObject {
            /// The object's original key within its wire population.
            $field_visibility key: String,
            /// The object's unresolved producer type identity.
            $field_visibility type_identity: RawTypeIdentity,
            /// The object's own `fields` member, in document order (FR-106 check
            /// 6.4's "unknown-member" detection needs "the first ... in walk
            /// order").
            $field_visibility fields: Vec<(String, SnapshotValue)>,
        }

        #[derive(Clone, Debug)]
        /// A raw population row and its objects, before model admission.
        $type_visibility struct RawPopulation {
            /// The population identity written in the observation.
            $field_visibility population: String,
            /// Whether the producer marks this population as complete.
            $field_visibility complete: bool,
            /// Object rows retained in their document order.
            $field_visibility objects: Vec<RawObject>,
        }
    };
}

#[cfg(feature = "test-support")]
raw_observation_types!(pub, pub);
#[cfg(not(feature = "test-support"))]
raw_observation_types!(pub(super), pub(super));

/// The snapshot's own `observation` member (FR-106 "Document forms"): a
/// wire-reading edge (ADR-012 §9, mirroring [`super::AnchorKind`]'s own
/// pattern) converts it once, at read (`read_snapshot_body`), so no caller
/// compares `SnapshotDocument::observation` against a string literal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ObservationRole {
    /// `current`.
    Current,
    /// `pre`.
    Pre,
    /// `post`.
    Post,
}

#[derive(Clone, Debug)]
pub(super) struct SnapshotDocument {
    pub(super) observation: ObservationRole,
    pub(super) anchor: Option<DocAnchor>,
    /// The invocation this snapshot says it observes, when it names one.
    pub(super) invocation: Option<InvocationLabels>,
    pub(super) model: ModelHeader,
    pub(super) populations: Vec<RawPopulation>,
    /// The snapshot's `relationships` entries, in document order (FR-106).
    pub(super) relationships: Vec<super::relationships::RawEntry>,
    /// The snapshot's `contexts` member (FR-106 checks 6.10 to 6.12).
    pub(super) contexts: RawContexts,
}

/// One context of a `pre` or `post` snapshot: the state of one instance of a
/// state machine, as written (FR-106 "Document forms").
#[derive(Clone, Debug)]
pub(super) struct RawContext {
    /// The declaration identity of the most-specific state machine.
    pub(super) machine: String,
    /// The machine's effective field values, in document order.
    pub(super) fields: Vec<(String, SnapshotValue)>,
}

/// One entry of `contexts`, or the shape defect check 6.10 refuses it for.
/// A defect is kept with the entry at read and refused when the check walk
/// reaches it, so an earlier object's or relationship's defect is reported
/// first, as FR-106's walk order says.
#[derive(Clone, Debug)]
pub(super) struct RawContextEntry(Result<RawContext, AdmissionRecord>);

/// A snapshot's `contexts` member as read.
#[derive(Clone, Debug)]
pub(super) enum RawContexts {
    /// No `contexts` member.
    Absent,
    /// A `contexts` member that is not an array.
    Malformed(AdmissionRecord),
    /// The entries, in document order.
    Entries(Vec<RawContextEntry>),
}

impl RawContexts {
    /// The context entries that read as contexts, with their position.
    pub(super) fn contexts(&self) -> impl Iterator<Item = (usize, &RawContext)> {
        let entries: &[RawContextEntry] = match self {
            Self::Entries(entries) => entries,
            Self::Absent | Self::Malformed(_) => &[],
        };
        entries
            .iter()
            .enumerate()
            .filter_map(|(at, entry)| entry.0.as_ref().ok().map(|context| (at, context)))
    }
}

/// A member of a context entry, converted once at read.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ContextMember {
    Machine,
    Fields,
}

impl ContextMember {
    #[ix_trace_rs::string_edge]
    fn read(name: &str) -> Option<Self> {
        match name {
            "machine" => Some(Self::Machine),
            "fields" => Some(Self::Fields),
            _ => None,
        }
    }
}

/// The two FR-001 labels of an invocation document's own `identity`: how
/// a snapshot names the invocation it observes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct InvocationLabels {
    authority: String,
    identity: String,
}

impl InvocationLabels {
    fn names(&self, invocation: &DocumentRef) -> bool {
        self.authority == invocation.authority && self.identity == invocation.identity
    }
}

/// FR-106 check 5: a snapshot that names an invocation names the selected
/// invocation's own identity. A snapshot that names none is unbound.
#[implements("FR-106-AC-3")]
pub(super) fn check_snapshot_invocation(
    snapshot: &SnapshotDocument,
    snapshot_identity: &DocumentRef,
    invocation: &DocumentRef,
) -> Result<(), AdmissionFailure> {
    match &snapshot.invocation {
        Some(named) if !named.names(invocation) => Err(refuse(
            admission_record(Code::WrongSnapshot, "wrong-invocation")
                .with("document", snapshot_identity.identity.clone())
                .with("field", "invocation")
                .with("required", invocation.identity.clone())
                .with("actual", named.identity.clone()),
        )),
        Some(_) | None => Ok(()),
    }
}

#[derive(Clone, Debug)]
pub(super) enum ResultValue {
    Null,
    Value(SnapshotValue),
}

/// An invocation's pre-call half: what a precondition reads of it.
#[derive(Clone, Debug)]
pub(super) struct InvocationCall {
    pub(super) model: ModelHeader,
    pub(super) context: String,
    pub(super) operation: String,
    /// The invocation's `self`: an object reference, or `None` for JSON
    /// `null`, which check 9 decides against the receiver's kind.
    pub(super) self_object: Option<SelectedObject>,
    pub(super) pre: DocumentRef,
    /// The invocation's own `parameters` member, in document order (empty
    /// when the read skipped it).
    pub(super) parameters: Vec<(String, SnapshotValue)>,
}

/// A whole invocation: its call and its post side.
#[derive(Clone, Debug)]
pub(super) struct InvocationDocument {
    pub(super) call: InvocationCall,
    pub(super) post: DocumentRef,
    pub(super) result: ResultValue,
    pub(super) created: Vec<SelectedObject>,
    pub(super) deleted: Vec<SelectedObject>,
}

enum Body {
    Snapshot(Box<SnapshotDocument>),
    Invocation(Box<InvocationDocument>),
    InvocationCall(Box<InvocationCall>),
}

pub(super) struct ReadDocument {
    pub(super) identity: DocumentRef,
    /// Only function-source admission requires a closed identity pair.
    identity_is_pair: bool,
    /// FR-109 Outputs' admission usage: this document's own byte length
    /// and nesting depth (SR-751 FND-002 round 2).
    pub(super) usage: super::AdmissionUsage,
    body: Body,
}

impl ReadDocument {
    #[implements("FSpec-FR-197-AC-29")]
    pub(super) fn matches_source_invocation(&self, selected: &InvocationDocumentRef) -> bool {
        selected.is_named()
            && self.identity_is_pair
            && self.identity.authority == selected.authority
            && self.identity.identity == selected.identity
    }

    /// Rewrite every declaration name the document spells to the identity
    /// of the declaration it names (FR-106 "Document forms").
    fn resolve_names(&mut self, views: &[ModelView]) {
        if !views.iter().any(ModelView::is_source) {
            return;
        }
        let names = super::DeclarationNames::new(views);
        let rename = |name: &str| names.resolve(name);
        let rename_object = |object: &mut SelectedObject| {
            object.population = PopulationKey::decode(rename(object.population.as_str()));
        };
        let rename_fields = |fields: &mut Vec<(String, SnapshotValue)>| {
            for (_, value) in fields {
                value.rename_populations(&rename);
            }
        };
        let rename_call = |call: &mut InvocationCall| {
            call.context = rename(&call.context);
            if let Some(object) = &mut call.self_object {
                rename_object(object);
            }
            rename_fields(&mut call.parameters);
        };
        match &mut self.body {
            Body::Snapshot(snapshot) => {
                for population in &mut snapshot.populations {
                    population.population = rename(&population.population);
                    for object in &mut population.objects {
                        object.type_identity =
                            RawTypeIdentity(rename(object.type_identity.as_str()));
                        rename_fields(&mut object.fields);
                    }
                }
            }
            Body::Invocation(invocation) => {
                rename_call(&mut invocation.call);
                if let ResultValue::Value(value) = &mut invocation.result {
                    value.rename_populations(&rename);
                }
                invocation.created.iter_mut().for_each(rename_object);
                invocation.deleted.iter_mut().for_each(rename_object);
            }
            Body::InvocationCall(call) => rename_call(call),
        }
    }

    pub(super) fn as_snapshot(&self) -> Option<&SnapshotDocument> {
        match &self.body {
            Body::Snapshot(snapshot) => Some(snapshot.as_ref()),
            Body::Invocation(_) | Body::InvocationCall(_) => None,
        }
    }

    pub(super) fn as_snapshot_mut(&mut self) -> Option<&mut SnapshotDocument> {
        match &mut self.body {
            Body::Snapshot(snapshot) => Some(snapshot.as_mut()),
            Body::Invocation(_) | Body::InvocationCall(_) => None,
        }
    }

    pub(super) fn as_invocation(&self) -> Option<&InvocationDocument> {
        match &self.body {
            Body::Invocation(invocation) => Some(invocation),
            Body::Snapshot(_) | Body::InvocationCall(_) => None,
        }
    }

    /// The call half of an invocation read for a precondition
    /// ([`DocumentKind::InvocationCall`]).
    pub(super) fn as_invocation_call(&self) -> Option<&InvocationCall> {
        match &self.body {
            Body::InvocationCall(call) => Some(call),
            Body::Snapshot(_) | Body::Invocation(_) => None,
        }
    }
}

fn blank(text: &str) -> bool {
    text.is_empty() || text.chars().all(char::is_whitespace)
}

/// Check 1.7: the first blank label of `identity`, in the order `authority`,
/// `identity`.
fn first_blank_label(identity: &DocumentRef) -> Option<&'static str> {
    if blank(&identity.authority) {
        return Some("authority");
    }
    if blank(&identity.identity) {
        return Some("identity");
    }
    None
}

/// FR-106 check 1: read one document from `provision` under `selected`'s
/// reference, running the ordered conditions.
pub(super) fn read_document(
    kind: DocumentKind,
    provision: &BTreeMap<DocumentRef, Vec<u8>>,
    selected: &DocumentRef,
    limits: ObservationLimits,
    views: &[ModelView],
) -> Result<ReadDocument, AdmissionFailure> {
    // 1.1
    let bytes = provision.get(selected).ok_or_else(|| {
        incomplete(admission_record(
            Code::UnavailableObservation,
            "missing-required-artifact",
        ))
    })?;
    read_document_bytes(kind, bytes, limits, views)
}

/// Read one already-selected document without performing the provision
/// lookup. Source-provenance admission uses this same closed reader after it
/// resolves each artifact through the request's existing provisions.
pub(super) fn read_document_bytes(
    kind: DocumentKind,
    bytes: &[u8],
    limits: ObservationLimits,
    views: &[ModelView],
) -> Result<ReadDocument, AdmissionFailure> {
    // 1.2: input bytes.
    let document_bytes = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    if document_bytes > limits.document_bytes {
        return Err(super::input_bytes_exceeded(
            limits.document_bytes,
            u128::from(document_bytes),
        ));
    }
    // The one read of the document, through the shared reader at any depth
    // (FR-261): check 1.3 validates this tree, and every later check reads
    // members from it.
    let read = filament_canonical::read(bytes, limits.document_bytes);
    // 1.3: document validity, before any member is read.
    check_document_valid(&read, limits)?;
    // Bytes that parsed but are not a JSON object trivially hold no
    // `format` member at all: absent is not the expected format string, so
    // check 1.4 (which comes before 1.5's member-presence check, FR-106's
    // own order) refuses it here, never 1.5's `missing-member` (SR-750
    // FND-015 round 2) and never an `AdmissionFailure::Fault` (SR-750
    // FND-004): FR-106 settles every input defect at admission, and this
    // input is untrusted, not an internal invariant.
    let unsupported_wire = || refuse(admission_record(Code::UnknownWire, "unsupported-wire"));
    let Ok(document) = read else {
        return Err(unsupported_wire());
    };
    let object = Json::of(document.root())
        .as_object()
        .ok_or_else(unsupported_wire)?;
    let mut meter = ReadSteps::new(limits);

    // 1.4: format.
    let expected_format = match kind {
        DocumentKind::Snapshot => "filament.state.snapshot/v1",
        DocumentKind::Invocation
        | DocumentKind::InvocationCall
        | DocumentKind::InvocationContext => "filament.state.invocation/v1",
    };
    if object.member("format").and_then(|value| value.as_str()) != Some(expected_format) {
        return Err(refuse(admission_record(
            Code::UnknownWire,
            "unsupported-wire",
        )));
    }

    // 1.5/1.6: member presence, in the member order FR-106 states. An
    // invocation read for a precondition requires none of its post side
    // (`post`, `result`, `created`, `deleted`), but still names them, so
    // they are not unknown members.
    const INVOCATION_MEMBERS: &[&str] = &[
        "format",
        "identity",
        "model",
        "context",
        "operation",
        "self",
        "pre",
        "post",
        "parameters",
        "result",
        "created",
        "deleted",
    ];
    // `model` is required exactly when the package selects a domain
    // package, which `read_model` decides, so no list here requires it.
    const INVOCATION_REQUIRED: &[&str] = &[
        "format",
        "identity",
        "context",
        "operation",
        "self",
        "pre",
        "post",
        "parameters",
        "result",
        "created",
        "deleted",
    ];
    let always_required: &[&str] = match kind {
        DocumentKind::Snapshot => &["format", "identity", "observation", "populations"],
        DocumentKind::Invocation => INVOCATION_REQUIRED,
        DocumentKind::InvocationCall => &[
            "format",
            "identity",
            "context",
            "operation",
            "self",
            "pre",
            "parameters",
        ],
        DocumentKind::InvocationContext => {
            &["format", "identity", "context", "operation", "self", "pre"]
        }
    };
    let allowed: &[&str] = match kind {
        DocumentKind::Snapshot => &[
            "format",
            "identity",
            "observation",
            "anchor",
            "invocation",
            "model",
            "populations",
            "relationships",
            "contexts",
        ],
        DocumentKind::Invocation
        | DocumentKind::InvocationCall
        | DocumentKind::InvocationContext => INVOCATION_MEMBERS,
    };
    for member in always_required {
        if !object.contains_key(member) {
            return Err(refuse(
                admission_record(Code::InvalidRuntimeInput, "missing-member")
                    .with("field", *member),
            ));
        }
    }
    for key in object.keys() {
        if !allowed.contains(&key) {
            return Err(refuse(
                admission_record(Code::InvalidRuntimeInput, "unknown-member")
                    .with("field", key.to_owned()),
            ));
        }
    }

    // 1.7: the document's own authority and identity.
    let identity_member = object
        .member("identity")
        .and_then(|value| value.as_object())
        .ok_or_else(|| {
            refuse(
                admission_record(Code::InvalidRuntimeInput, "wrong-value-kind")
                    .with("field", "identity"),
            )
        })?;
    let label = |name: &'static str| {
        identity_member
            .member(name)
            .and_then(|value| value.as_str())
            .map(str::to_owned)
            .ok_or_else(|| {
                refuse(
                    admission_record(Code::InvalidRuntimeInput, "missing-member")
                        .with("field", name),
                )
            })
    };
    let document_identity = DocumentRef {
        authority: label("authority")?,
        identity: label("identity")?,
    };
    if let Some(blank_label) = first_blank_label(&document_identity) {
        return Err(refuse(
            admission_record(Code::InvalidSourceIdentity, "blank-label").with("label", blank_label),
        ));
    }

    // The canonical reader rejects duplicate keys. Both labels are required
    // above, so a third key suffices to detect any extra member.
    let identity_is_pair = identity_member.keys().take(3).count() == 2;
    let has_domain = views.iter().any(|view| !view.is_source());
    let model = read_model(object, has_domain)?;

    let body = match kind {
        DocumentKind::Snapshot => {
            Body::Snapshot(Box::new(read_snapshot_body(object, model, &mut meter)?))
        }
        DocumentKind::Invocation => {
            Body::Invocation(Box::new(read_invocation_body(object, model, &mut meter)?))
        }
        DocumentKind::InvocationCall => Body::InvocationCall(Box::new(read_invocation_call(
            object, model, true, &mut meter,
        )?)),
        DocumentKind::InvocationContext => Body::InvocationCall(Box::new(read_invocation_call(
            object, model, false, &mut meter,
        )?)),
    };
    let mut read = ReadDocument {
        identity: document_identity,
        identity_is_pair,
        usage: super::AdmissionUsage {
            document_bytes,
            objects: meter.objects,
            values: meter.values,
        },
        body,
    };
    read.resolve_names(views);
    Ok(read)
}

/// Reads the document's own `model` member into a [`ModelHeader`]: a
/// wire-reading edge (ADR-012 §9), converting `identity`
/// once, here, into the typed header [`check_model`] compares against the
/// package's own model selection. A missing `identity`
/// member refuses `invalid_runtime_input`/`missing-member` at that member
/// (check 1.5's own cause, generalized to a nested member).
#[ix_trace_rs::string_edge]
fn read_model(object: Object<'_>, has_domain: bool) -> Result<ModelHeader, AdmissionFailure> {
    // FR-106: the member is required exactly when the checked package
    // selects a domain package.
    let Some(member) = object.member("model") else {
        return if has_domain {
            Err(missing_member("model"))
        } else {
            Ok(ModelHeader { identity: None })
        };
    };
    if !has_domain {
        return Err(refuse(
            admission_record(Code::InvalidRuntimeInput, "unknown-member").with("field", "model"),
        ));
    }
    let model = member.as_object().ok_or_else(|| wrong_kind("model"))?;
    if let Some((unknown, _)) = model.iter().find(|(name, _)| *name != "identity") {
        let pointer = format!("/model/{}", json_pointer_segment(unknown));
        return Err(refuse(
            admission_record(Code::InvalidRuntimeInput, "unknown-member")
                .with("field", format!("model.{unknown}"))
                .with("member", unknown.to_owned())
                .with("path", pointer)
                .at(vec![
                    PathStep::Field("model".to_owned()),
                    PathStep::Field(unknown.to_owned()),
                ]),
        ));
    }
    let missing_member = |field: &'static str| {
        refuse(admission_record(Code::InvalidRuntimeInput, "missing-member").with("field", field))
    };
    let identity = model
        .member("identity")
        .and_then(|value| value.as_str())
        .ok_or_else(|| missing_member("identity"))?
        .to_owned();
    Ok(ModelHeader {
        identity: Some(identity),
    })
}

fn wrong_kind(field: impl Into<String>) -> AdmissionFailure {
    refuse(admission_record(Code::InvalidRuntimeInput, "wrong-value-kind").with("field", field))
}

fn missing_member(field: impl Into<String>) -> AdmissionFailure {
    refuse(admission_record(Code::InvalidRuntimeInput, "missing-member").with("field", field))
}

/// Reads a `{population, key}` object reference at `field`: a document
/// defect (a missing or wrong-kind member) is `invalid_runtime_input`,
/// never `AdmissionFailure::Fault` (SR-750 FND-004).
fn read_object_ref(
    value: Json<'_>,
    field: &'static str,
) -> Result<SelectedObject, AdmissionFailure> {
    let object = value.as_object().ok_or_else(|| wrong_kind(field))?;
    let population = object
        .member("population")
        .and_then(|value| value.as_str())
        .ok_or_else(|| missing_member(field))?
        .to_owned();
    let key = object
        .member("key")
        .and_then(|value| value.as_str())
        .ok_or_else(|| missing_member(field))?
        .to_owned();
    Ok(SelectedObject {
        population: PopulationKey::decode(population),
        key,
    })
}

/// The reference a document names itself by, from its root `identity`.
pub(super) fn reference_of(bytes: &[u8]) -> Option<DocumentRef> {
    let document = filament_canonical::read(bytes, u64::MAX).ok()?;
    read_document_ref(Json::of(document.root()), "document").ok()
}

/// The supported state-document format discriminator, when present.
pub(super) fn format_of(bytes: &[u8]) -> Option<&'static str> {
    let document = filament_canonical::read(bytes, u64::MAX).ok()?;
    let object = Json::of(document.root()).as_object()?;
    match object.member("format").and_then(|value| value.as_str())? {
        "filament.state.invocation/v1" => Some("filament.state.invocation/v1"),
        "filament.state.snapshot/v1" => Some("filament.state.snapshot/v1"),
        _ => None,
    }
}

/// Reads a `{identity: {...}}` document reference at `field`: a wire-reading
/// edge (ADR-012 §9), same as [`read_model`].
#[ix_trace_rs::string_edge]
fn read_document_ref(
    value: Json<'_>,
    field: &'static str,
) -> Result<DocumentRef, AdmissionFailure> {
    let object = value.as_object().ok_or_else(|| wrong_kind(field))?;
    let identity = object
        .member("identity")
        .and_then(|value| value.as_object())
        .ok_or_else(|| missing_member(field))?;
    let label = |name: &'static str| {
        identity
            .member(name)
            .and_then(|value| value.as_str())
            .map(str::to_owned)
            .ok_or_else(|| missing_member(field))
    };
    Ok(DocumentRef {
        authority: label("authority")?,
        identity: label("identity")?,
    })
}

/// Reads the snapshot's own body (`observation`, `anchor`, `populations`),
/// converting `observation` to [`ObservationRole`] once, here (a
/// wire-reading edge, ADR-012 §9): an unrecognized value refuses
/// `wrong_snapshot`/`wrong-observation`, the same cause every caller of
/// this document already reports for the "wrong role for this call" case,
/// since an unrecognized spelling is exactly that, one level earlier.
#[ix_trace_rs::string_edge]
fn read_snapshot_body(
    object: Object<'_>,
    model: ModelHeader,
    meter: &mut ReadSteps,
) -> Result<SnapshotDocument, AdmissionFailure> {
    let observation = match object
        .member("observation")
        .and_then(|value| value.as_str())
    {
        Some("current") => ObservationRole::Current,
        Some("pre") => ObservationRole::Pre,
        Some("post") => ObservationRole::Post,
        _ => {
            return Err(refuse(admission_record(
                Code::WrongSnapshot,
                "wrong-observation",
            )));
        }
    };
    let anchor = match object.member("anchor") {
        Some(value) => {
            let object = value.as_object().ok_or_else(|| wrong_kind("anchor"))?;
            let kind = match object.member("kind").and_then(|value| value.as_str()) {
                Some("initialization") => super::AnchorKind::Initialization,
                Some("handler") => super::AnchorKind::Handler,
                _ => return Err(wrong_kind("anchor")),
            };
            let name = object
                .member("name")
                .and_then(|value| value.as_str())
                .ok_or_else(|| missing_member("anchor"))?
                .to_owned();
            Some(DocAnchor { kind, name })
        }
        None => None,
    };
    let invocation = match object.member("invocation") {
        Some(value) => Some(read_invocation_labels(value)?),
        None => None,
    };
    let populations = read_populations(object, meter)?;
    let relationships = super::relationships::read_relationships(object, meter)?;
    let contexts = read_contexts(object, meter)?;
    Ok(SnapshotDocument {
        observation,
        anchor,
        invocation,
        model,
        populations,
        relationships,
        contexts,
    })
}

fn context_defect(cause: &'static str, member: &'static str) -> AdmissionRecord {
    admission_record(Code::InvalidRuntimeInput, cause).with("member", member)
}

/// Reads a snapshot's optional `contexts` member, charging one value per
/// entry and one per field value against `observation.values`.
///
/// # Errors
///
/// A limit refusal.
fn read_contexts(
    object: Object<'_>,
    meter: &mut ReadSteps,
) -> Result<RawContexts, AdmissionFailure> {
    let Some(member) = object.member("contexts") else {
        return Ok(RawContexts::Absent);
    };
    let Some(items) = member.as_array() else {
        return Ok(RawContexts::Malformed(context_defect(
            "wrong-value-kind",
            "contexts",
        )));
    };
    let mut entries = Vec::with_capacity(items.len());
    for item in items {
        meter.value()?;
        entries.push(read_context_entry(item, meter)?);
    }
    Ok(RawContexts::Entries(entries))
}

/// One `contexts` entry: its first shape defect in FR-106 check 6.10's order
/// (a wrong kind, then a missing member, then an unknown one), else its
/// machine and field values.
fn read_context_entry(
    item: Json<'_>,
    meter: &mut ReadSteps,
) -> Result<RawContextEntry, AdmissionFailure> {
    let Some(entry) = item.as_object() else {
        return Ok(RawContextEntry(Err(context_defect(
            "wrong-value-kind",
            "contexts",
        ))));
    };
    let machine = entry.member("machine");
    let fields = entry.member("fields");
    if machine.is_some_and(|value| value.as_str().is_none()) {
        return Ok(RawContextEntry(Err(context_defect(
            "wrong-value-kind",
            "machine",
        ))));
    }
    if fields.is_some_and(|value| value.as_object().is_none()) {
        return Ok(RawContextEntry(Err(context_defect(
            "wrong-value-kind",
            "fields",
        ))));
    }
    let (Some(machine), Some(fields)) = (machine, fields) else {
        let missing = if machine.is_none() {
            "machine"
        } else {
            "fields"
        };
        return Ok(RawContextEntry(Err(context_defect(
            "missing-member",
            missing,
        ))));
    };
    if let Some((unknown, _)) = entry
        .iter()
        .find(|(name, _)| ContextMember::read(name).is_none())
    {
        return Ok(RawContextEntry(Err(admission_record(
            Code::InvalidRuntimeInput,
            "unknown-member",
        )
        .with("member", unknown))));
    }
    let (Some(machine), Some(field_members)) = (machine.as_str(), fields.as_object()) else {
        return Err(fault("context-entry-members-after-check"));
    };
    let mut values = Vec::new();
    for (name, value) in field_members.iter() {
        match read_raw_value(value, &mut || meter.value())? {
            Some(raw) => values.push((name.to_owned(), raw)),
            None => {
                return Ok(RawContextEntry(Err(admission_record(
                    Code::InvalidRuntimeInput,
                    "wrong-value-kind",
                )
                .with("machine", machine.to_owned())
                .with("field", name.to_owned()))));
            }
        }
    }
    Ok(RawContextEntry(Ok(RawContext {
        machine: machine.to_owned(),
        fields: values,
    })))
}

/// Reads the invocation's authority and identity from a snapshot's `invocation` member.
fn read_invocation_labels(value: Json<'_>) -> Result<InvocationLabels, AdmissionFailure> {
    let object = value.as_object().ok_or_else(|| wrong_kind("invocation"))?;
    let label = |name: &'static str| {
        object
            .member(name)
            .and_then(|value| value.as_str())
            .map(str::to_owned)
            .ok_or_else(|| missing_member("invocation"))
    };
    Ok(InvocationLabels {
        authority: label("authority")?,
        identity: label("identity")?,
    })
}

fn read_populations(
    object: Object<'_>,
    meter: &mut ReadSteps,
) -> Result<Vec<RawPopulation>, AdmissionFailure> {
    let items = object
        .member("populations")
        .and_then(|value| value.as_array())
        .ok_or_else(|| wrong_kind("populations"))?;
    let mut populations = Vec::with_capacity(items.len());
    for (population_index, item) in items.enumerate() {
        let entry = item.as_object().ok_or_else(|| wrong_kind("populations"))?;
        let population = entry
            .member("population")
            .and_then(|value| value.as_str())
            .ok_or_else(|| missing_member("population"))?
            .to_owned();
        let complete = entry
            .member("complete")
            .and_then(|value| value.as_bool())
            .ok_or_else(|| missing_member("complete"))?;
        let object_items = entry
            .member("objects")
            .and_then(|value| value.as_array())
            .ok_or_else(|| wrong_kind("objects"))?;
        let mut objects = Vec::with_capacity(object_items.len());
        for (object_index, object_item) in object_items.enumerate() {
            meter.object()?;
            let object_entry = object_item
                .as_object()
                .ok_or_else(|| wrong_kind("objects"))?;
            let key = object_entry
                .member("key")
                .and_then(|value| value.as_str())
                .ok_or_else(|| missing_member("key"))?
                .to_owned();
            let type_identity = RawTypeIdentity(
                object_entry
                    .member("type")
                    .and_then(|value| value.as_str())
                    .ok_or_else(|| missing_member("type"))?
                    .to_owned(),
            );
            let field_items = object_entry
                .member("fields")
                .and_then(|value| value.as_object())
                .ok_or_else(|| wrong_kind("fields"))?;
            let mut fields = Vec::new();
            for (name, value) in field_items.iter() {
                let Some(raw) = read_raw_value(value, &mut || meter.value())? else {
                    return Err(refuse(
                        admission_record(Code::InvalidRuntimeInput, "wrong-value-kind")
                            .with("field", name.to_owned())
                            .with("object", key.clone())
                            .with("population", population.clone())
                            .with(
                                "path",
                                snapshot_field_path(population_index, object_index, name),
                            )
                            .at(snapshot_field_steps(population_index, object_index, name)),
                    ));
                };
                fields.push((name.to_owned(), raw));
            }
            objects.push(RawObject {
                key,
                type_identity,
                fields,
            });
        }
        populations.push(RawPopulation {
            population,
            complete,
            objects,
        });
    }
    Ok(populations)
}

/// Reads an invocation's call half: `context`, `operation`, `self`, `pre`
/// and `parameters`, and nothing of its post side.
fn read_invocation_call(
    object: Object<'_>,
    model: ModelHeader,
    read_parameters: bool,
    meter: &mut ReadSteps,
) -> Result<InvocationCall, AdmissionFailure> {
    let context = object
        .member("context")
        .and_then(|value| value.as_str())
        .ok_or_else(|| missing_member("context"))?
        .to_owned();
    let operation = object
        .member("operation")
        .and_then(|value| value.as_str())
        .ok_or_else(|| missing_member("operation"))?
        .to_owned();
    let self_member = object
        .member("self")
        .ok_or_else(|| missing_member("self"))?;
    let self_object = if self_member.is_null() {
        None
    } else {
        Some(read_object_ref(self_member, "self")?)
    };
    let pre = object
        .member("pre")
        .ok_or_else(|| missing_member("pre"))
        .and_then(|value| read_document_ref(value, "pre"))?;
    let mut parameters = Vec::new();
    if read_parameters {
        let parameter_items = object
            .member("parameters")
            .and_then(|value| value.as_object())
            .ok_or_else(|| wrong_kind("parameters"))?;
        for (name, value) in parameter_items.iter() {
            let raw =
                read_raw_value(value, &mut || meter.value())?.ok_or_else(|| wrong_kind(name))?;
            parameters.push((name.to_owned(), raw));
        }
    }
    Ok(InvocationCall {
        model,
        context,
        operation,
        self_object,
        pre,
        parameters,
    })
}

/// Reads a whole invocation: its call half, then `post`, `result`,
/// `created` and `deleted`.
fn read_invocation_body(
    object: Object<'_>,
    model: ModelHeader,
    meter: &mut ReadSteps,
) -> Result<InvocationDocument, AdmissionFailure> {
    let call = read_invocation_call(object, model, true, meter)?;
    let post = object
        .member("post")
        .ok_or_else(|| missing_member("post"))
        .and_then(|value| read_document_ref(value, "post"))?;
    let result = match object.member("result") {
        Some(value) if value.is_null() => ResultValue::Null,
        Some(value) => ResultValue::Value(
            read_raw_value(value, &mut || meter.value())?.ok_or_else(|| wrong_kind("result"))?,
        ),
        None => return Err(missing_member("result")),
    };
    let created = object
        .member("created")
        .and_then(|value| value.as_array())
        .ok_or_else(|| wrong_kind("created"))?
        .map(|item| read_object_ref(item, "created"))
        .collect::<Result<Vec<_>, _>>()?;
    let deleted = object
        .member("deleted")
        .and_then(|value| value.as_array())
        .ok_or_else(|| wrong_kind("deleted"))?
        .map(|item| read_object_ref(item, "deleted"))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(InvocationDocument {
        call,
        post,
        result,
        created,
        deleted,
    })
}

// ---------------------------------------------------------------------------
// Model-view lookups
// ---------------------------------------------------------------------------

/// The re-derived view whose domain package declares an object type or
/// population named `identity` (a raw producer identity string), with that
/// declaration's key.
pub(super) fn find_declaration<'v>(
    views: &'v [ModelView],
    identity: &str,
) -> Option<(&'v ModelView, DeclarationKey)> {
    views.iter().find_map(|view| {
        view.view
            .type_identities()
            .keys()
            .find(|key| key.node == identity)
            .cloned()
            .map(|key| (view, key))
    })
}

struct PopulationInfo {
    key: DeclarationKey,
    member_types: Vec<DeclarationKey>,
}

pub(super) fn has_population(views: &[ModelView], identity: &str) -> bool {
    find_population(views, identity).is_some()
}

fn find_population<'v>(
    views: &'v [ModelView],
    identity: &str,
) -> Option<(&'v ModelView, PopulationInfo)> {
    for view in views {
        for record in &view.view.domain_package().records {
            if let crate::model::domain_package::DomainPackageRecord::Population(population) =
                record
            {
                if population.key.node == identity {
                    return Some((
                        view,
                        PopulationInfo {
                            key: population.key.clone(),
                            member_types: population.member_types.clone(),
                        },
                    ));
                }
            }
        }
    }
    None
}

/// A malformed node key of an already-compiled declaration is the internal
/// fault `invariant`; any other kernel stop is the caller's stop.
fn node_key_fault(stop: Stop, invariant: &'static str) -> AdmissionFailure {
    match stop {
        Stop::Semantic(SemanticStop::NodeKey(_)) => fault(invariant),
        stop => AdmissionFailure::Stopped(stop),
    }
}

// ---------------------------------------------------------------------------
// Checks 6 to 8: populations and values, completeness, closure
// ---------------------------------------------------------------------------

pub(super) struct AdmittedEnvironment {
    pub(super) environment: ObjectEnvironment,
    pub(super) completeness: BTreeMap<String, bool>,
    /// Each integer admitted outside its declared range, in walk order
    /// (always empty for a document admitted under
    /// [`PostStateRange::Refuse`]).
    pub(super) out_of_range: Vec<OutOfRange>,
}

/// A model object-type field's raw kind test, keyed off `value_type` alone
/// (used for operation parameters and results, whose `(String, ValueType)`
/// signature carries no separate presence: an optional operation parameter
/// or result is itself typed `ValueType::Option(_)`).
/// The first value named `name` in `fields` (document order, first
/// occurrence for a duplicate key), or `None`.
pub(super) fn raw_field<'a>(
    fields: &'a [(String, SnapshotValue)],
    name: &str,
) -> Option<&'a SnapshotValue> {
    fields
        .iter()
        .find(|(field, _)| field == name)
        .map(|(_, value)| value)
}

fn field_kind_matches(raw: &SnapshotValue, value_type: &filament_exact::ValueType) -> bool {
    if matches!(value_type, filament_exact::ValueType::Collection(_)) {
        return true;
    }
    matches!(
        (raw.form(), value_type),
        (RawForm::Boolean(_), filament_exact::ValueType::Boolean)
            | (
                RawForm::Integer(_),
                filament_exact::ValueType::Integer | filament_exact::ValueType::Int(_)
            )
            | (
                RawForm::Reference(_),
                filament_exact::ValueType::Reference(_) | filament_exact::ValueType::ClockReference
            )
            | (
                RawForm::Absent | RawForm::Present(_),
                filament_exact::ValueType::Option(_)
            )
            | (
                RawForm::Collection(..),
                filament_exact::ValueType::Collection(_)
            )
            | (
                RawForm::Record(_) | RawForm::Tuple(_) | RawForm::Variant(_),
                filament_exact::ValueType::Composite(_)
            )
            | (RawForm::Variant(_), filament_exact::ValueType::Enum(_))
    ) || matches!(raw.form(), RawForm::Native(_))
}

/// An object type's own field's raw kind test: presence
/// (`Presence::Required`/`Presence::Optional`) is a declaration-level
/// property distinct from its `value_type()` (`FieldDeclaration` keeps them
/// as two fields, not one wrapping the other): an optional `Reference<T>`
/// field's `value_type()` is the bare `ValueType::Reference(_)`, not
/// `ValueType::Option(_)` -- `ValueType::Option` names a genuinely
/// `Option`-typed *value* (a function's own parameter or result type, see
/// [`field_kind_matches`]), never model field presence. FR-106's
/// `absent`/`present` object-field forms key off `presence`, not off
/// matching `value_type` against `ValueType::Option`.
fn object_field_kind_matches(
    raw: RawForm<'_>,
    value_type: &filament_exact::ValueType,
    presence: filament_exact::Presence,
) -> bool {
    if presence == filament_exact::Presence::Required
        && matches!(value_type, filament_exact::ValueType::Collection(_))
    {
        return true;
    }
    // A native payload object is judged by `admit_native`, whose order puts
    // its own envelope defects before declared-type fit.
    if matches!(raw, RawForm::Native(_)) {
        return true;
    }
    if presence == filament_exact::Presence::Optional {
        return matches!(raw, RawForm::Absent | RawForm::Present(_));
    }
    matches!(
        (raw, value_type),
        (RawForm::Boolean(_), filament_exact::ValueType::Boolean)
            | (
                RawForm::Integer(_),
                filament_exact::ValueType::Integer | filament_exact::ValueType::Int(_)
            )
            | (
                RawForm::Reference(_),
                filament_exact::ValueType::Reference(_) | filament_exact::ValueType::ClockReference
            )
            | (
                RawForm::Collection(..),
                filament_exact::ValueType::Collection(_)
            )
            | (
                RawForm::Record(_) | RawForm::Tuple(_) | RawForm::Variant(_),
                filament_exact::ValueType::Composite(_)
            )
            | (RawForm::Variant(_), filament_exact::ValueType::Enum(_))
            | (
                RawForm::Absent | RawForm::Present(_),
                filament_exact::ValueType::Option(_)
            )
    )
}

/// Resolves each `{population, key}` reference value against the objects
/// one snapshot's populations actually hold, and records the ones that name
/// no admitted object. Built once per snapshot, before check 6 walks it, so
/// a reference resolves whatever the walk order of its target.
macro_rules! references_type {
    ($type_visibility:vis, $field_visibility:vis) => {
        /// Snapshot reference index and provenance accumulated during admission.
        $type_visibility struct References<'a> {
            /// Diagnostic provenance for Clock values read from this snapshot.
            $field_visibility document: Option<String>,
            /// Model views used to resolve this snapshot's population declarations.
            $field_visibility views: &'a [ModelView],
            /// The checked package's type environment, whose closed supertypes
            /// graph decides whether an admitted object conforms to a reference's
            /// declared type ([`TypeEnvironment::conforms`]).
            $field_visibility types: &'a TypeEnvironment,
            /// The caller's value limits and cancellation for every kernel value
            /// this snapshot's admission constructs.
            $field_visibility bounds: &'a Bounds,
            /// The storage owner every constructed value is charged to.
            $field_visibility storage: &'a StorageBudget,
            /// Every object of the snapshot whose type and key resolve, by its wire
            /// `(population, key)`.
            $field_visibility admitted: BTreeMap<(&'a str, &'a str), ObjectReference>,
            /// Each listed population's `complete` flag, as check 7 reads it (the
            /// same last-entry-wins insert [`admit_population_values`] makes).
            $field_visibility completeness: BTreeMap<&'a str, bool>,
            /// Each reference that named no object of the snapshot, with the wire
            /// population it named, in walk order.
            $field_visibility unresolved: Vec<(String, ObjectReference)>,
            /// Validated data references to declared clock places, never objects.
            $field_visibility clock_references: Vec<(String, ObjectReference)>,
            /// Declared population node identities indexed by wire population name.
            $field_visibility population_nodes: BTreeMap<String, filament_exact::NodeKey>,
            /// Declared population keys indexed by wire population name.
            $field_visibility population_keys: BTreeMap<String, DeclarationKey>,
            /// Each declared population's member types, by wire population.
            $field_visibility population_members: BTreeMap<String, Vec<DeclarationKey>>,
            /// Reference provenance accumulated while admitting retained values.
            $field_visibility origins: ReferenceOriginBuilder,
            /// Reference provenance retained for each admitted operation parameter.
            $field_visibility parameter_origins: BTreeMap<String, ReferenceOrigins>,
            /// Reference provenance retained for the admitted operation result.
            $field_visibility result_origins: ReferenceOrigins,
            /// The declaration key of each selected record value type by its IR
            /// node identity, built on first use.
            $field_visibility record_keys: Option<BTreeMap<String, filament_exact::NodeKey>>,
            /// Each selected variant type by its IR node identity, built on first
            /// use from the same declarations the type environment holds.
            $field_visibility variant_keys:
                Option<BTreeMap<String, crate::model::variant_declaration::VariantTypeDeclaration>>,
        }
    };
}

#[cfg(feature = "test-support")]
references_type!(pub, pub);
#[cfg(not(feature = "test-support"))]
references_type!(pub(super), pub(super));

impl<'a> References<'a> {
    /// Indexes `populations`' objects. An object whose type or key does not
    /// resolve is left out: check 6 refuses it in walk order before any
    /// reference to it is used.
    pub(super) fn over(
        views: &'a [ModelView],
        types: &'a TypeEnvironment,
        populations: &'a [RawPopulation],
        bounds: &'a Bounds,
        storage: &'a StorageBudget,
    ) -> Result<Self, AdmissionFailure> {
        let mut population_nodes = BTreeMap::new();
        let mut population_keys = BTreeMap::new();
        let mut population_members = BTreeMap::new();
        for view in views {
            for record in &view.view.domain_package().records {
                if let crate::model::domain_package::DomainPackageRecord::Population(population) =
                    record
                {
                    let node =
                        crate::model::key::population_node_key(&population.key, bounds, storage)
                            .map_err(|stop| {
                                node_key_fault(stop, "population-declaration-node-key")
                            })?;
                    // Preserve the same explicit declaration-URI precedence
                    // as find_population; no reference membership is searched.
                    population_nodes
                        .entry(population.key.node.clone())
                        .or_insert(node);
                    population_keys
                        .entry(population.key.node.clone())
                        .or_insert_with(|| population.key.clone());
                    population_members
                        .entry(population.key.node.clone())
                        .or_insert_with(|| population.member_types.clone());
                }
            }
        }
        let mut admitted = BTreeMap::new();
        let mut completeness = BTreeMap::new();
        for population in populations {
            completeness.insert(population.population.as_str(), population.complete);
            for object in &population.objects {
                let Some((view, key)) = find_declaration(views, object.type_identity.as_str())
                else {
                    continue;
                };
                let Some(effective) = view.view.type_identities().get(&key) else {
                    continue;
                };
                let reference = match object_reference(
                    views,
                    effective.clone(),
                    &object.key,
                    bounds,
                    storage,
                ) {
                    Ok(reference) => reference,
                    Err(AdmissionFailure::Stopped(stop)) => return Err(stop.into()),
                    Err(_) => continue,
                };
                admitted
                    .entry((population.population.as_str(), object.key.as_str()))
                    .or_insert(reference);
            }
        }
        Ok(Self {
            document: None,
            views,
            types,
            bounds,
            storage,
            admitted,
            completeness,
            unresolved: Vec::new(),
            clock_references: Vec::new(),
            population_nodes,
            population_keys,
            population_members,
            origins: ReferenceOriginBuilder::default(),
            parameter_origins: BTreeMap::new(),
            result_origins: ReferenceOrigins::default(),
            record_keys: None,
            variant_keys: None,
        })
    }

    /// Test-support constructor for the check crate's document-admission regressions.
    #[cfg(feature = "test-support")]
    pub fn over_for_test(
        views: &'a [ModelView],
        types: &'a TypeEnvironment,
        populations: &'a [RawPopulation],
        bounds: &'a Bounds,
        storage: &'a StorageBudget,
    ) -> Result<Self, ObservationFixtureRefusal> {
        Self::over(views, types, populations, bounds, storage)
            .map_err(|_| ObservationFixtureRefusal)
    }

    fn take_origins(&mut self) -> ReferenceOrigins {
        std::mem::take(&mut self.origins).finish()
    }

    fn retain_origin(
        &mut self,
        reference: &SelectedObject,
        prefix: ReferenceOriginPrefix,
        boundary: Option<(ReferenceOriginPrefix, CollectionKind)>,
    ) {
        if let Some((subtree, collection)) = boundary {
            self.origins.unavailable(subtree, collection);
        } else if let Some(population) = self.population_nodes.get(reference.population.as_str()) {
            self.origins.reference(prefix, population.clone());
        }
    }

    /// The variant type the IR node identity `identity` names, or `None`
    /// when no selected package declares a variant type by that identity
    /// (another meaning or no declaration at all). It is the declaration the
    /// type environment holds, so a value admitted here equals the same case
    /// a unit's literal builds (FR-360 item 11).
    fn variant_type(
        &mut self,
        identity: &str,
    ) -> Result<Option<&crate::model::variant_declaration::VariantTypeDeclaration>, Stop> {
        use crate::model::variant_declaration::{variant_type_declarations, VariantTypeFault};
        if self.variant_keys.is_none() {
            let mut found = BTreeMap::new();
            for view in self.views {
                let declared =
                    match variant_type_declarations(&view.view, "", self.bounds, self.storage) {
                        Ok(declared) => declared,
                        Err(VariantTypeFault::Broken(_)) => continue,
                        Err(VariantTypeFault::Stopped(stop)) => return Err(stop),
                    };
                for (key, declaration) in declared {
                    found.entry(key.node).or_insert(declaration);
                }
            }
            self.variant_keys = Some(found);
        }
        Ok(self
            .variant_keys
            .as_ref()
            .and_then(|found| found.get(identity)))
    }

    /// The declaration key the record value type named by the IR node
    /// identity `identity` is declared under in the type environment, or
    /// `None` when no selected package declares a record value type by that
    /// identity (an object type, an event type or no declaration at all).
    /// It is the record's model node key (FR-359 item 9), a function of the
    /// declaring package and node alone. The keys of every selected record
    /// are computed once, on the first record value ([`record_keys`]).
    fn record_type(&mut self, identity: &str) -> Result<Option<filament_exact::NodeKey>, Stop> {
        if self.record_keys.is_none() {
            self.record_keys = Some(record_keys(self.views, self.bounds, self.storage)?);
        }
        Ok(self
            .record_keys
            .as_ref()
            .and_then(|keys| keys.get(identity))
            .cloned())
    }

    /// FR-106 check 8 over one check-10 value (a parameter or the result):
    /// every reference inside `raw` must name an object of this snapshot,
    /// unless the snapshot lists its population as incomplete (check 7
    /// skips the dangling check there). A population the snapshot does not
    /// list is not tolerated, the same rule [`finish_populations`] applies
    /// to object fields (SR-750 FND-019). Object fields get this check from
    /// [`check_population_closure`]; this is the same rule for the values
    /// check 10 admits (SR-771 FND-001).
    #[cfg(all(test, not(feature = "test-heavy")))]
    fn check_closure(&self, raw: &SnapshotValue) -> Result<(), AdmissionRecord> {
        let mut refs = Vec::new();
        collect_references(raw, &mut refs);
        self.check_named_closure(refs)
    }

    fn check_typed_closure(
        &mut self,
        raw: &SnapshotValue,
        value_type: &filament_exact::ValueType,
    ) -> Result<(), RecordFailure> {
        let mut refs = Vec::new();
        collect_object_references(
            raw,
            value_type,
            self.views,
            self.types,
            &mut self.record_keys,
            &mut refs,
            self.bounds,
            self.storage,
        )?;
        Ok(self.check_named_closure(refs)?)
    }

    fn check_named_closure(&self, refs: Vec<(String, String)>) -> Result<(), AdmissionRecord> {
        for (population, key) in refs {
            if self
                .admitted
                .contains_key(&(population.as_str(), key.as_str()))
                || self.completeness.get(population.as_str()).copied() == Some(false)
            {
                continue;
            }
            return Err(admission_record(
                Code::DanglingReference,
                "absent-target-in-complete-population",
            )
            .with("population", population)
            .with("object", key));
        }
        Ok(())
    }

    /// The typed reference `reference` names, for a value of declared type
    /// `Reference<declared>`. A reference to an admitted object resolves to
    /// that object, whose most-specific type must conform to `declared`
    /// (FSpec FR-151, [`TypeEnvironment::conforms`]: the same type, or a
    /// chain of declared supertypes leads from it to `declared`), else
    /// `wrong-value-kind` (check 6.5). A reference to no
    /// admitted object -- a dangling target, which check 8 refuses in a
    /// complete population and skips in an incomplete one -- is typed by
    /// `declared` and recorded.
    fn resolve(
        &mut self,
        reference: &super::SelectedObject,
        declared: filament_exact::EffectiveId,
    ) -> Result<ObjectReference, RecordFailure> {
        if crate::model::clock_reference::is_clock_type(&declared) {
            return self
                .resolve_clock(reference)
                .map_err(|record| match &self.document {
                    Some(document) => record
                        .with("document", document.clone())
                        .with("target", reference.key.clone()),
                    None => record,
                });
        }
        let wire = (reference.population.as_str(), reference.key.as_str());
        if let Some(target) = self.admitted.get(&wire) {
            let conforms =
                self.types
                    .conforms(target.object_type(), &declared, self.bounds, self.storage)?;
            return if conforms {
                Ok(target.clone())
            } else {
                Err(admission_record(Code::InvalidRuntimeInput, "wrong-value-kind").into())
            };
        }
        let target = object_reference(
            self.views,
            declared,
            &reference.key,
            self.bounds,
            self.storage,
        )
        .map_err(|failure| match failure {
            AdmissionFailure::Stopped(stop) => RecordFailure::Stopped(stop),
            _ => admission_record(Code::InvalidRuntimeInput, "wrong-value-kind").into(),
        })?;
        self.unresolved
            .push((reference.population.as_str().to_owned(), target.clone()));
        Ok(target)
    }

    /// Admit transported Clock DATA (FR-106 AC-72, AC-73, AC-76): a `place/v2`
    /// identity names a declared clock place of an object of the snapshot's own
    /// population. It is validated against the authenticated declaration table
    /// and the actual owner; no allocation ordinal or map key is consulted.
    #[implements("FR-106-AC-72", "FR-106-AC-90")]
    fn resolve_clock(
        &mut self,
        reference: &SelectedObject,
    ) -> Result<ObjectReference, RecordFailure> {
        use crate::model::clock_reference::identity::IdentityError;
        use crate::model::clock_reference::{
            encode_identity, has_valid_selectors, is_declared_owner_scope, is_declared_template,
        };
        let (bounds, storage) = (self.bounds, self.storage);
        let missing_representation = || {
            admission_record(Code::UnknownRequiredFeature, "unsupported-feature")
                .with("reason", "missing-type-representation")
        };
        let invalid = || admission_record(Code::InvalidRuntimeInput, "invalid-value");
        let Some(table) = self
            .views
            .iter()
            .find_map(|view| view.clock_declarations.as_ref())
        else {
            return refused(
                admission_record(Code::UnknownRequiredFeature, "unsupported-feature")
                    .with("reason", "missing-route-neutral-place-identity"),
            );
        };
        let limits = filament_semantic_value::identity_limits::IdentityLimits::default();
        let identity = super::decode_clock_identity(&reference.key, limits)?;
        let (Some(node), Some(declaration)) = (
            self.population_nodes.get(reference.population.as_str()),
            self.population_keys.get(reference.population.as_str()),
        ) else {
            return refused(invalid());
        };
        let source = table.source_declarations();
        let scope = match source
            .declaration_scope_for_node(node)
            .or_else(|| source.catalog_scope(declaration))
        {
            Some(scope) => scope.clone(),
            // A declaration with no retained provenance is an original model
            // declaration named by its own package and node.
            None => source
                .scope(declaration)
                .map_err(|_| missing_representation())?,
        };
        let scope = &scope;
        let dangling = || {
            admission_record(
                Code::DanglingReference,
                "absent-target-in-complete-population",
            )
        };
        let wire = (reference.population.as_str(), identity.owner.as_str());
        let owner = match self.admitted.get(&wire).cloned() {
            Some(owner) => owner,
            // An incomplete population need not list the owner (check 7): the
            // owner is named by the identity and typed by the population's own
            // member types, and every scope and template check below still
            // applies.
            None if self
                .completeness
                .get(reference.population.as_str())
                .copied()
                == Some(false) =>
            {
                let members = self
                    .population_members
                    .get(reference.population.as_str())
                    .map(Vec::as_slice)
                    .unwrap_or_default();
                let mut typed = None;
                for member in members {
                    let Some(effective) = self
                        .views
                        .iter()
                        .find_map(|view| view.view.type_identities().get(member))
                    else {
                        continue;
                    };
                    match object_reference(
                        self.views,
                        effective.clone(),
                        &identity.owner,
                        bounds,
                        storage,
                    ) {
                        Ok(owner) => {
                            typed = Some(owner);
                            break;
                        }
                        Err(AdmissionFailure::Stopped(stop)) => {
                            return Err(RecordFailure::Stopped(stop))
                        }
                        Err(_) => {}
                    }
                }
                typed.ok_or_else(invalid)?
            }
            None => return refused(dangling()),
        };
        if &identity.population != scope
            || !is_declared_owner_scope(
                &identity.template.scope,
                &owner,
                table,
                self.types,
                bounds,
                storage,
            )?
        {
            return refused(invalid());
        }
        if !is_declared_template(&identity, scope, &owner, table, self.types, bounds, storage)? {
            return refused(dangling());
        }
        // FR-106-AC-80: a selector the declared template does not admit is an
        // invalid value, not a dangling place.
        if !has_valid_selectors(&identity) {
            return refused(invalid());
        }
        let admitted = encode_identity(
            &owner,
            &identity,
            filament_canonical::Limits::new(limits.input_bytes),
            bounds,
            storage,
        )
        .map_err(|error| match error {
            IdentityError::Stopped(stop) => RecordFailure::Stopped(stop),
            _ => invalid().into(),
        })?;
        self.clock_references
            .push((reference.population.as_str().to_owned(), admitted.clone()));
        Ok(admitted)
    }
}

/// An in-document integer outside its declared `Int[lower, upper]`, kept
/// exactly: the range it broke, the value, and its position when it is a
/// sequence element.
struct RangeBreach {
    range: filament_exact::StorageBox<filament_exact::IntegerInterval>,
    observed: filament_exact::StorageBox<Integer>,
    index: Option<usize>,
    /// The record field names from the checked field or element down to the
    /// integer, outermost first (FR-106 check 6.5's nested-record steps).
    steps: Vec<PathStep>,
}

/// An object type's own field's admission: `presence`, not `value_type`,
/// decides whether `absent`/`present` is admitted (see
/// [`object_field_kind_matches`]'s doc). Parameters and results have no
/// `FieldValue` slot to fill (they admit straight to a [`Value`] via
/// [`admit_form`] plus [`field_kind_matches`]'s `ValueType::Option`
/// reading), so this is the one caller [`admit_populations`] needs.
fn admit_object_field(
    references: &mut References<'_>,
    raw: &SnapshotValue,
    value_type: &filament_exact::ValueType,
    presence: filament_exact::Presence,
    witness: Option<&mut Vec<RangeBreach>>,
) -> Result<FieldValue, RecordFailure> {
    admit_field_form(references, raw.form(), value_type, presence, witness)
}

/// [`admit_object_field`] over a value's form.
fn admit_field_form(
    references: &mut References<'_>,
    raw: RawForm<'_>,
    value_type: &filament_exact::ValueType,
    presence: filament_exact::Presence,
    witness: Option<&mut Vec<RangeBreach>>,
) -> Result<FieldValue, RecordFailure> {
    admit_value(references, raw, value_type, presence, witness, &mut [])
}

/// A form admitted as a value of `value_type`: a boolean, an integer in its
/// declared interval, a reference to an object of a conforming type, a
/// sequence, or a record whose type conforms to the declared record type; any
/// other pairing is `wrong-value-kind`.
fn admit_form(
    references: &mut References<'_>,
    form: RawForm<'_>,
    value_type: &filament_exact::ValueType,
    witness: Option<&mut Vec<RangeBreach>>,
) -> Result<Value, RecordFailure> {
    match admit_value(
        references,
        form,
        value_type,
        filament_exact::Presence::Required,
        witness,
        &mut [],
    )? {
        FieldValue::Present(value) => Ok(value),
        FieldValue::Absent | FieldValue::Null => {
            Err(admission_record(Code::InvalidRuntimeInput, "wrong-value-kind").into())
        }
    }
}

/// Read a canonical Integer spelling under the caller's bounds: a
/// noncanonical spelling is `invalid-value`, any other kernel stop is the
/// caller's stop.
fn native_integer(
    spelling: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Integer, RecordFailure> {
    Integer::parse_canonical(spelling, bounds, storage).map_err(|stop| match stop {
        Stop::Semantic(SemanticStop::IntegerSpelling) => {
            admission_record(Code::InvalidRuntimeInput, "invalid-value").into()
        }
        stop => RecordFailure::Stopped(stop),
    })
}

/// Whether `value` lies in `interval`, compared under the caller's bounds.
fn interval_contains(
    interval: &filament_exact::IntegerInterval,
    value: &Integer,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, Stop> {
    use filament_exact::{order_numbers, OrderedOperands, OrderingOperator};
    let above = completed(order_numbers(
        OrderingOperator::GreaterOrEqual,
        OrderedOperands::Integers(value, interval.lower()),
        bounds,
        storage,
    ))?;
    if !above {
        return Ok(false);
    }
    completed(order_numbers(
        OrderingOperator::LessOrEqual,
        OrderedOperands::Integers(value, interval.upper()),
        bounds,
        storage,
    ))
}

/// A scalar form admitted as a value of `value_type`: a boolean, an integer
/// in its declared interval, or a reference to an object of a conforming
/// type; any other pairing is `wrong-value-kind`. `witness` is `Some` for a
/// post-state field (FR-106 check 6.5's post-state rule): an integer outside
/// its declared range is admitted exactly and recorded there instead of
/// refused. `None` refuses it.
#[implements("FR-1040-AC-13", "FR-106-AC-12")]
fn admit_leaf(
    references: &mut References<'_>,
    form: RawForm<'_>,
    value_type: &filament_exact::ValueType,
    witness: Option<&mut Vec<RangeBreach>>,
) -> Result<Value, RecordFailure> {
    let (bounds, storage) = (references.bounds, references.storage);
    match (form, value_type) {
        (RawForm::Boolean(value), filament_exact::ValueType::Boolean) => Ok(Value::Boolean(value)),
        (RawForm::Integer(spelling), filament_exact::ValueType::Integer) => {
            native_integer(spelling, bounds, storage).map(Value::Integer)
        }
        (RawForm::Integer(spelling), filament_exact::ValueType::Int(interval)) => {
            let value = native_integer(spelling, bounds, storage)?;
            if interval_contains(interval, &value, bounds, storage)? {
                return Ok(Value::Integer(value));
            }
            match witness {
                Some(found) => {
                    found.push(RangeBreach {
                        range: filament_exact::StorageBox::admitted(
                            interval.checked_copy(bounds, storage)?,
                            bounds,
                            storage,
                        )?,
                        observed: filament_exact::StorageBox::admitted(
                            value.checked_copy(bounds, storage)?,
                            bounds,
                            storage,
                        )?,
                        index: None,
                        steps: Vec::new(),
                    });
                    Ok(Value::Integer(value))
                }
                None => Err(admission_record(Code::InvalidRuntimeInput, "invalid-value").into()),
            }
        }
        (RawForm::Reference(reference), filament_exact::ValueType::Reference(type_identity)) => {
            references
                .resolve(reference, type_identity.clone())
                .map(Value::Reference)
        }
        // FR-106-AC-72/73: a raw Clock-place value is admitted only when the
        // selected route supplies the authenticated declaration table that
        // resolves its population, owner and template.
        (RawForm::Reference(reference), filament_exact::ValueType::ClockReference) => {
            let admitted =
                references.resolve_clock(reference).map_err(|failure| {
                    match &references.document {
                        Some(document) => failure
                            .with("document", document.clone())
                            .with("target", reference.key.clone()),
                        None => failure,
                    }
                })?;
            let place = filament_exact::ClockPlaceReference::new(
                admitted.universe().clone(),
                admitted.object().as_str(),
                bounds,
                storage,
            )
            .map_err(|stop| match stop {
                Stop::Semantic(SemanticStop::Construction(_)) => {
                    admission_record(Code::InvalidRuntimeInput, "invalid-value").into()
                }
                stop => RecordFailure::Stopped(stop),
            })?;
            Ok(Value::ClockReference(place))
        }
        (RawForm::Variant(variant), filament_exact::ValueType::Enum(slot)) => {
            admit_variant(references, variant, slot)
        }
        (RawForm::Variant(variant), filament_exact::ValueType::Composite(handle)) => {
            admit_union_case(references, variant, handle.clone())
        }
        (RawForm::Native(native), value_type) => {
            admit_native(native, value_type, references.types, bounds, storage)
        }
        _ => Err(admission_record(Code::InvalidRuntimeInput, "wrong-value-kind").into()),
    }
}

/// Test-support entry point for the scalar leaf admission contract.
#[cfg(feature = "test-support")]
pub fn admit_leaf_for_test(
    references: &mut References<'_>,
    form: RawForm<'_>,
    value_type: &filament_exact::ValueType,
) -> Result<Value, RecordFailure> {
    admit_leaf(references, form, value_type, None)
}

/// A native payload object's kind once its envelope is sound (FR-106 checks
/// 1 to 5). The first defect refuses, in FR-106's native order: a `kind`
/// that is not text (`wrong-value-kind`), a `kind` that names no native kind
/// (`invalid-value`, the members unexamined), a missing payload member
/// (`missing-member`, the first missing in the kind's order), an unknown
/// member (`unknown-member`, the first in document order), and a payload
/// member that is not text, or, for a Quantity's `magnitude`, not an object
/// (`wrong-value-kind`). Each names the member.
#[ix_trace_rs::string_edge]
fn native_payload(native: RawNative<'_>) -> Result<NativeKind, AdmissionRecord> {
    let refuse = |cause: &'static str, member: &str| {
        admission_record(Code::InvalidRuntimeInput, cause).with("member", member.to_owned())
    };
    let kind = match native.kind() {
        RawNativeKind::NotText => return Err(refuse("wrong-value-kind", "kind")),
        RawNativeKind::Unknown => return Err(refuse("invalid-value", "kind")),
        RawNativeKind::Known(kind) => kind,
    };
    let payload: &[&str] = match kind {
        NativeKind::String
        | NativeKind::Uuid
        | NativeKind::Bytes
        | NativeKind::JsonObject
        | NativeKind::Text => &["text"],
        NativeKind::Timestamp => &["nanoseconds"],
        NativeKind::Rational => &["numerator", "denominator"],
        NativeKind::Decimal => &["coefficient", "scale"],
        NativeKind::Float32 | NativeKind::Float64 => &["bits"],
        NativeKind::Quantity => &["unit", "magnitude"],
    };
    if let Some(missing) = payload
        .iter()
        .find(|member| !native.members().any(|(name, _)| name == **member))
    {
        return Err(refuse("missing-member", missing));
    }
    if let Some((unknown, _)) = native.members().find(|(name, _)| !payload.contains(name)) {
        return Err(refuse("unknown-member", unknown));
    }
    for (name, text) in native.members() {
        let object = kind == NativeKind::Quantity && name == "magnitude";
        if object != text.is_none() || (object && native.object(name).is_none()) {
            return Err(refuse("wrong-value-kind", name));
        }
    }
    Ok(kind)
}

/// The text of `native`'s member `name`, which [`native_payload`] found.
#[ix_trace_rs::string_edge]
fn payload_text<'v>(native: RawNative<'v>, name: &str) -> &'v str {
    native
        .members()
        .find_map(|(held, text)| (held == name).then_some(text).flatten())
        .unwrap_or_default()
}

/// A Rational object's normalized value (FR-106 "A Rational value"):
/// `invalid-value` naming a member not in FR-038's integer spelling, or a
/// zero `denominator`.
pub(super) fn rational_payload(
    native: RawNative<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<filament_exact::Rational, RecordFailure> {
    let integer = |member: &'static str| {
        native_integer(payload_text(native, member), bounds, storage)
            .map_err(|failure| failure.with("member", member))
    };
    let numerator = integer("numerator")?;
    let denominator = integer("denominator")?;
    filament_exact::Rational::from_parts(&numerator, &denominator, bounds, storage).map_err(
        |stop| match stop {
            Stop::Semantic(SemanticStop::Undefined(filament_exact::Undefined::DivisionByZero)) => {
                admission_record(Code::InvalidRuntimeInput, "invalid-value")
                    .with("member", "denominator")
                    .into()
            }
            stop => RecordFailure::Stopped(stop),
        },
    )
}

/// A Decimal object's retained representation: `invalid-value` naming a `coefficient`
/// not in FR-038's integer spelling, or a `scale` that is not a
/// nonnegative integer at most `4294967295`.
pub(super) fn decimal_representation(
    native: RawNative<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<filament_exact::DecimalRepresentation, RecordFailure> {
    let coefficient = native_integer(payload_text(native, "coefficient"), bounds, storage)
        .map_err(|failure| failure.with("member", "coefficient"))?;
    let scale = native_integer(payload_text(native, "scale"), bounds, storage)
        .map_err(|failure| failure.with("member", "scale"))?;
    let scale = scale
        .to_u64()
        .and_then(|scale| u32::try_from(scale).ok())
        .ok_or_else(|| {
            admission_record(Code::InvalidRuntimeInput, "invalid-value").with("member", "scale")
        })?;
    Ok(filament_exact::DecimalRepresentation::new(
        coefficient,
        scale,
    ))
}
/// FR-106's native counterpart of FR-144-AC-16, before any element is read.
fn collection_envelope_refusal(form: RawForm<'_>, kind: CollectionKind) -> Option<AdmissionRecord> {
    let refuse = |cause| admission_record(Code::InvalidRuntimeInput, cause);
    let tag = collection_tag(kind);
    match form {
        RawForm::NonObject => Some(refuse("wrong-value-kind")),
        RawForm::Collection(actual, _) => (actual != kind).then(|| refuse("wrong-value-kind")),
        RawForm::ObjectMembers(names) => {
            if !names.iter().any(|name| name == tag) {
                if matches!(names, [name] if super::collection_kind_of_tag(name).is_some()) {
                    return Some(refuse("wrong-value-kind"));
                }
                return Some(refuse("missing-member").with("member", tag));
            }
            if let Some(extra) = names.iter().find(|name| name.as_str() != tag) {
                return Some(refuse("unknown-member").with("member", extra.clone()));
            }
            Some(refuse("wrong-value-kind").with("member", tag))
        }
        // A payload object (one with `kind`) holding the declared tag is
        // judged as an envelope with an unknown member: the first member in
        // document order other than the tag (FR-106-AC-68).
        RawForm::Native(native) => {
            if native.member_names().any(|name| name == tag) {
                let extra = native
                    .member_names()
                    .find(|name| *name != tag)
                    .unwrap_or("kind");
                return Some(refuse("unknown-member").with("member", extra));
            }
            Some(refuse("missing-member").with("member", tag))
        }
        // These are JSON objects too, with no member of the declared kind.
        RawForm::Boolean(_)
        | RawForm::Integer(_)
        | RawForm::Absent
        | RawForm::Present(_)
        | RawForm::Reference(_)
        | RawForm::Record(_)
        | RawForm::Tuple(_)
        | RawForm::Variant(_) => Some(refuse("missing-member").with("member", tag)),
    }
}

/// A Quantity's `magnitude` object read as its exact rational (FR-106 "A
/// Quantity value"): a Rational or a Decimal object, each by its own rules,
/// with no declared bound. A refusal names the member inside the magnitude,
/// at the path `magnitude`.
pub(super) fn quantity_magnitude(
    magnitude: RawNative<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<filament_exact::Rational, RecordFailure> {
    let at = |failure: RecordFailure| failure.at(vec![PathStep::Field("magnitude".to_owned())]);
    match native_payload(magnitude).map_err(|record| at(record.into()))? {
        NativeKind::Rational => rational_payload(magnitude, bounds, storage).map_err(at),
        NativeKind::Decimal => {
            let representation = decimal_representation(magnitude, bounds, storage).map_err(at)?;
            Ok(representation.to_rational(bounds, storage)?)
        }
        NativeKind::String
        | NativeKind::Uuid
        | NativeKind::Timestamp
        | NativeKind::Bytes
        | NativeKind::JsonObject
        | NativeKind::Text
        | NativeKind::Float32
        | NativeKind::Float64
        | NativeKind::Quantity => Err(admission_record(
            Code::InvalidRuntimeInput,
            "wrong-value-kind",
        )
        .with("member", "magnitude")
        .into()),
    }
}

/// The qualified name of the declared unit `unit` in `types`, segments
/// joined by `::`, or `None` for a unit with no declared name.
pub(crate) fn unit_name(types: &TypeEnvironment, unit: filament_exact::UnitId) -> Option<String> {
    unit.declared_key()
        .and_then(|key| types.units().nominal_node(key))
        .map(|node| node.declaration.qualified_declaration.join("::"))
}

/// A native payload object admitted as a value of `value_type` (FR-106's
/// native order): the envelope ([`native_payload`]), then the slot's fit
/// (`wrong-value-kind`), then, for a UUID or a Timestamp, the kernel's
/// canonical constructor (`invalid-value` naming the payload member, with
/// the kernel's class), for a Text, its profile length ([`admit_text`]),
/// for a Rational, its normalized value in the declared domain, and for a
/// Quantity, its unit (the qualified name of the slot's unit, else
/// `wrong-value-kind` naming `unit`) and its magnitude
/// ([`quantity_magnitude`]). A String has every Unicode scalar sequence as a
/// value, so it has no payload refusal.
#[ix_trace_rs::string_edge]
#[implements("FR-106-AC-18")]
#[implements("FR-106-AC-19")]
#[implements("FR-106-AC-20")]
#[implements("FR-106-AC-21")]
#[implements("FR-106-AC-29")]
#[implements("FR-106-AC-30")]
#[implements("FR-106-AC-35")]
fn admit_native(
    native: RawNative<'_>,
    value_type: &filament_exact::ValueType,
    types: &TypeEnvironment,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Value, RecordFailure> {
    let float_diagnostic = matches!(
        native.kind(),
        RawNativeKind::Known(NativeKind::Float32 | NativeKind::Float64)
    ) || matches!(value_type, filament_exact::ValueType::Float(_));
    let kind = native_payload(native).map_err(|record| {
        if float_diagnostic {
            match record.fields.get("member").cloned() {
                Some(member) => record.at(vec![PathStep::Field(member)]),
                None => record,
            }
        } else {
            record
        }
    })?;
    let invalid = |cause: filament_exact::ConstructionCause, member: &'static str| {
        let record = admission_record(Code::InvalidRuntimeInput, "invalid-value")
            .with("member", member)
            .kernel_class(cause);
        if float_diagnostic {
            record.at(vec![PathStep::Field(member.to_owned())])
        } else {
            record
        }
    };
    let wrong = |member: &'static str| {
        let record =
            admission_record(Code::InvalidRuntimeInput, "wrong-value-kind").with("member", member);
        if float_diagnostic {
            record.at(vec![PathStep::Field(member.to_owned())])
        } else {
            record
        }
    };
    let quantity_in = |unit: &filament_exact::UnitId| -> Result<Value, RecordFailure> {
        if unit_name(types, unit.clone()).as_deref() != Some(payload_text(native, "unit")) {
            return Err(wrong("unit").into());
        }
        let magnitude = native
            .object("magnitude")
            .ok_or_else(|| wrong("magnitude"))?;
        Ok(Value::Quantity(filament_exact::Quantity::new(
            quantity_magnitude(magnitude, bounds, storage)?,
            unit.clone(),
        )))
    };
    match (kind, value_type) {
        (NativeKind::String, filament_exact::ValueType::String) => Ok(Value::string(
            payload_text(native, "text"),
            bounds,
            storage,
        )?),
        (NativeKind::Uuid, filament_exact::ValueType::Uuid) => {
            filament_exact::Uuid::from_canonical_text(payload_text(native, "text"))
                .map(Value::Uuid)
                .map_err(|refusal| invalid(refusal.cause, "text").into())
        }
        (NativeKind::Timestamp, filament_exact::ValueType::Timestamp) => {
            filament_exact::Timestamp::from_canonical_text(
                payload_text(native, "nanoseconds"),
                bounds,
                storage,
            )
            .map(Value::Timestamp)
            .map_err(|stop| match stop {
                Stop::Semantic(SemanticStop::Construction(refusal)) => {
                    invalid(refusal.cause, "nanoseconds").into()
                }
                stop => RecordFailure::Stopped(stop),
            })
        }
        (NativeKind::Bytes, filament_exact::ValueType::Bytes) => {
            let text = payload_text(native, "text");
            if !text.len().is_multiple_of(2)
                || !text
                    .bytes()
                    .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
            {
                return Err(admission_record(Code::InvalidRuntimeInput, "invalid-value")
                    .with("member", "text")
                    .into());
            }
            let bytes: Vec<u8> = text
                .as_bytes()
                .as_chunks::<2>()
                .0
                .iter()
                .map(|pair| {
                    let digit = |byte: u8| match byte {
                        b'0'..=b'9' => byte - b'0',
                        _ => byte - b'a' + 10,
                    };
                    digit(pair[0]) * 16 + digit(pair[1])
                })
                .collect();
            Ok(Value::bytes(&bytes, bounds, storage)?)
        }
        (NativeKind::JsonObject, filament_exact::ValueType::JsonObject) => {
            let text = payload_text(native, "text");
            let value = filament_exact::JsonObject::from_json_text(text, bounds, storage).map_err(
                |stop| match stop {
                    Stop::Semantic(SemanticStop::JsonObject(_)) => {
                        admission_record(Code::InvalidRuntimeInput, "invalid-value")
                            .with("member", "text")
                            .into()
                    }
                    stop => RecordFailure::Stopped(stop),
                },
            )?;
            if value.canonical_text() != text {
                return Err(admission_record(Code::InvalidRuntimeInput, "invalid-value")
                    .with("member", "text")
                    .into());
            }
            Ok(Value::JsonObject(value))
        }
        (NativeKind::Text, filament_exact::ValueType::Text(declared)) => {
            admit_text(payload_text(native, "text"), declared, bounds, storage)
        }
        (NativeKind::Float32, filament_exact::ValueType::Float(declared))
            if declared.width() == filament_exact::IeeeWidth::Binary32 =>
        {
            float_payload(native)
                .map(Value::Float)
                .ok_or_else(|| invalid_float_bits().into())
        }
        (NativeKind::Float64, filament_exact::ValueType::Float(declared))
            if declared.width() == filament_exact::IeeeWidth::Binary64 =>
        {
            float_payload(native)
                .map(Value::Float)
                .ok_or_else(|| invalid_float_bits().into())
        }
        (NativeKind::Rational, filament_exact::ValueType::Rational(domain)) => {
            let value = rational_payload(native, bounds, storage)?;
            rational_in_domain(domain, value, bounds, storage).map(Value::Rational)
        }
        (NativeKind::Decimal, filament_exact::ValueType::Decimal(domain)) => {
            let representation = decimal_representation(native, bounds, storage)?;
            decimal_in_domain(domain, representation, bounds, storage).map(Value::Decimal)
        }
        // Match the carried unit and the magnitude's declared numeric domain.
        (NativeKind::Quantity, filament_exact::ValueType::CarriedQuantity(carried)) => {
            use filament_exact::QuantityCarrier;

            if matches!(carried.carrier(), QuantityCarrier::Integer { .. }) {
                return Err(wrong("magnitude").into());
            }
            if unit_name(types, carried.unit().clone()).as_deref()
                != Some(payload_text(native, "unit"))
            {
                return Err(wrong("unit").into());
            }
            let magnitude = native
                .object("magnitude")
                .ok_or_else(|| wrong("magnitude"))?;
            let at =
                |failure: RecordFailure| failure.at(vec![PathStep::Field("magnitude".to_owned())]);
            let kind = native_payload(magnitude).map_err(|record| at(record.into()))?;
            let magnitude = match (carried.carrier(), kind) {
                (QuantityCarrier::Rational(domain), NativeKind::Rational) => {
                    let value = rational_payload(magnitude, bounds, storage).map_err(at)?;
                    rational_in_domain(domain, value, bounds, storage)?
                }
                (QuantityCarrier::Decimal(domain), NativeKind::Decimal) => {
                    let representation =
                        decimal_representation(magnitude, bounds, storage).map_err(at)?;
                    let value =
                        decimal_in_domain(domain, representation, bounds, storage).map_err(at)?;
                    value.representation().to_rational(bounds, storage)?
                }
                _ => return Err(wrong("magnitude").into()),
            };
            Ok(Value::Quantity(filament_exact::Quantity::new(
                magnitude,
                carried.unit().clone(),
            )))
        }
        (NativeKind::Quantity, filament_exact::ValueType::Quantity(unit)) => quantity_in(unit),
        (NativeKind::Quantity, filament_exact::ValueType::BoundedQuantity(declared)) => {
            let value = quantity_in(declared.unit())?;
            if value_type.admits(&value, bounds, storage)? {
                Ok(value)
            } else {
                Err(admission_record(Code::InvalidRuntimeInput, "invalid-value")
                    .with("member", "magnitude")
                    .at(vec![PathStep::Field("magnitude".to_owned())])
                    .into())
            }
        }
        // Type fit (check 6) refuses every other pairing before any length,
        // naming no member (FR-106-AC-35).
        (
            NativeKind::String
            | NativeKind::Uuid
            | NativeKind::Timestamp
            | NativeKind::Bytes
            | NativeKind::JsonObject
            | NativeKind::Text
            | NativeKind::Quantity
            | NativeKind::Rational
            | NativeKind::Decimal,
            filament_exact::ValueType::Boolean
            | filament_exact::ValueType::Integer
            | filament_exact::ValueType::Int(_)
            | filament_exact::ValueType::Rational(_)
            | filament_exact::ValueType::Decimal(_)
            | filament_exact::ValueType::Float(_)
            | filament_exact::ValueType::Quantity(_)
            | filament_exact::ValueType::BoundedQuantity(_)
            | filament_exact::ValueType::CarriedQuantity(_)
            | filament_exact::ValueType::Text(_)
            | filament_exact::ValueType::String
            | filament_exact::ValueType::Uuid
            | filament_exact::ValueType::Timestamp
            | filament_exact::ValueType::Bytes
            | filament_exact::ValueType::JsonObject
            | filament_exact::ValueType::Enum(_)
            | filament_exact::ValueType::Option(_)
            | filament_exact::ValueType::Composite(_)
            | filament_exact::ValueType::Collection(_)
            | filament_exact::ValueType::Map(_)
            | filament_exact::ValueType::Reference(_)
            | filament_exact::ValueType::ClockReference
            | filament_exact::ValueType::Population(_),
        ) => Err(admission_record(Code::InvalidRuntimeInput, "wrong-value-kind").into()),
        (NativeKind::Float32 | NativeKind::Float64, _) => Err(wrong("kind").into()),
    }
}

/// A Float native payload's exact IEEE bits, if its spelling is valid
/// (FR-106's Float value). Every bit pattern is retained, including NaNs and
/// signed zero.
pub(super) fn float_payload(native: RawNative<'_>) -> Option<filament_exact::IeeeValue> {
    let bits = payload_text(native, "bits");
    if !bits
        .bytes()
        .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
    {
        return None;
    }
    match native.kind() {
        RawNativeKind::Known(NativeKind::Float32) if bits.len() == 8 => {
            u32::from_str_radix(bits, 16)
                .ok()
                .map(filament_exact::IeeeValue::binary32)
        }
        RawNativeKind::Known(NativeKind::Float64) if bits.len() == 16 => {
            u64::from_str_radix(bits, 16)
                .ok()
                .map(filament_exact::IeeeValue::binary64)
        }
        _ => None,
    }
}

fn invalid_float_bits() -> AdmissionRecord {
    admission_record(Code::InvalidRuntimeInput, "invalid-value")
        .with("member", "bits")
        .at(vec![PathStep::Field("bits".to_owned())])
}

/// A Text payload admitted into `declared` (FR-106 check 7): the kernel
/// retains the sequence under the declared profile, and a profile length
/// outside `[min, max]`, measured on the retained sequence, refuses
/// `invalid-value` naming `text`, the declared type (`expected`) and the
/// measured length (`actual`). Nothing is trimmed, truncated or repaired.
#[ix_trace_rs::string_edge]
fn admit_text(
    payload: &str,
    declared: &filament_exact::TextType,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Value, RecordFailure> {
    use filament_exact::{Outcome, Refusal};
    let payload = filament_exact::TextPayload::construct(payload, None, bounds, storage)?;
    match filament_exact::admit_text(&payload, declared, bounds, storage) {
        Outcome::Completed(text) => Ok(Value::Text(text)),
        Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            Refusal::TextLengthOutOfDomain { .. },
        ))) => {
            let profile = declared.profile();
            let measured = text_profile_length(&payload, profile, bounds, storage)?;
            Err(admission_record(Code::InvalidRuntimeInput, "invalid-value")
                .with("member", "text")
                .with(
                    "expected",
                    format!(
                        "Text[{}, {}; {}]",
                        declared.min(),
                        declared.max(),
                        profile.as_str()
                    ),
                )
                .with("actual", measured.to_string())
                .into())
        }
        Outcome::Stopped(stop) => Err(stop.into()),
    }
}

/// The profile length of `payload` once retained under `profile`: bytes for
/// `binary-utf8`, Unicode scalars of the retained sequence otherwise. The
/// kernel retains it under an unbounded length domain of the same profile.
fn text_profile_length(
    payload: &filament_exact::TextPayload,
    profile: filament_exact::TextProfile,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<u64, Stop> {
    let Ok(unbounded) = filament_exact::TextType::new(0, u64::MAX, profile) else {
        unreachable!("the bounds [0, u64::MAX] are never empty");
    };
    let retained = completed(filament_exact::admit_text(
        payload, &unbounded, bounds, storage,
    ))?;
    let count = match profile {
        filament_exact::TextProfile::BinaryUtf8 => retained.retained().len(),
        _ => retained.retained().chars().count(),
    };
    Ok(u64::try_from(count).unwrap_or(u64::MAX))
}

/// A `variant` form admitted as a value of the enum type `slot` (FR-360
/// item 9). The first defect found refuses, in this order: a missing `type`
/// or `case` (`type` reported first), an extra payload member, a `type` that
/// names any declaration other than the slot's variant type, and a `case`
/// that is not a declared case of it, compared byte for byte.
fn admit_variant(
    references: &mut References<'_>,
    variant: super::RawVariant<'_>,
    slot: &filament_exact::EnumShape,
) -> Result<Value, RecordFailure> {
    let refuse = |cause: &'static str| admission_record(Code::InvalidRuntimeInput, cause);
    let (Some(type_identity), Some(case)) = (variant.type_identity(), variant.case()) else {
        let member = if variant.type_identity().is_none() {
            "type"
        } else {
            "case"
        };
        return Err(refuse("missing-member").with("member", member).into());
    };
    if variant.has_extra_member() {
        return Err(refuse("unknown-member").into());
    }
    let (bounds, storage) = (references.bounds, references.storage);
    let Some(declared) = references
        .variant_type(type_identity)?
        .filter(|declared| &declared.shape() == slot)
    else {
        return Err(refuse("wrong-value-kind").into());
    };
    let Some((rank, declared_case)) = declared
        .cases()
        .iter()
        .enumerate()
        .find(|(_, declared_case)| declared_case.name() == case)
    else {
        return Err(refuse("invalid-value").into());
    };
    let Ok(rank) = u32::try_from(rank) else {
        return Err(refuse("invalid-value").into());
    };
    Ok(Value::Enum(filament_exact::EnumMember::construct(
        declared_case.variant(),
        rank,
        bounds,
        storage,
    )?))
}

/// A `variant` form admitted as a value of the union type `handle` (FR-360
/// item 9's form): a case with no data payload, such as a case whose
/// payload is `Clock`, which FR-230 makes a clock place and no data. The
/// first defect refuses in [`admit_variant`]'s order: a missing `type` or
/// `case`, an extra payload member, a `type` naming any declaration other
/// than the slot's variant type (`wrong-value-kind`), and a `case` that is
/// no case of it without a data payload (`invalid-value`).
///
/// No spec text yet gives FR-106's form for a union slot; this reading is
/// pending the ruling on STD-493 (comment 747158c5), which also covers a
/// case with a data payload, unadmitted here.
fn admit_union_case(
    references: &References<'_>,
    variant: super::RawVariant<'_>,
    handle: filament_exact::NodeKey,
) -> Result<Value, RecordFailure> {
    let refuse = |cause: &'static str| admission_record(Code::InvalidRuntimeInput, cause);
    let (Some(type_identity), Some(case)) = (variant.type_identity(), variant.case()) else {
        let member = if variant.type_identity().is_none() {
            "type"
        } else {
            "case"
        };
        return Err(refuse("missing-member").with("member", member).into());
    };
    if variant.has_extra_member() {
        return Err(refuse("unknown-member").into());
    }
    let (bounds, storage) = (references.bounds, references.storage);
    let declared = if names_union(references.views, type_identity, &handle, bounds, storage)? {
        references.types.composite(&handle, bounds, storage)?
    } else {
        None
    };
    let Some(CompositeShape::Union(members)) = declared.map(|declared| declared.shape()) else {
        return Err(refuse("wrong-value-kind").into());
    };
    let Some(member) = members
        .iter()
        .find(|member| member.identifier() == case && member.positions().is_empty())
        .and_then(|member| member.member())
    else {
        return Err(refuse("invalid-value").into());
    };
    Ok(completed(filament_exact::UnionValue::construct_admitted(
        member.clone(),
        Vec::new(),
        bounds,
        storage,
    ))?)
}

/// Whether a selected package declares the enum named by the IR node
/// identity `type_identity` as the union type `handle`.
fn names_union(
    views: &[ModelView],
    type_identity: &str,
    handle: &filament_exact::NodeKey,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, Stop> {
    for view in views {
        for record in &view.view.domain_package().records {
            if matches!(
                record,
                crate::model::domain_package::DomainPackageRecord::Enum(_)
            ) && record.key().node == type_identity
                && crate::model::key::record_node_key(record, bounds, storage)?.as_ref()
                    == Some(handle)
            {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// `none` of `Option<payload>`.
fn none_of(payload: &ValueType, bounds: &Bounds, storage: &StorageBudget) -> Result<Value, Stop> {
    completed(filament_exact::OptionValue::construct_admitted(
        payload.checked_copy(bounds, storage)?,
        None,
        bounds,
        storage,
    ))
}

/// A refusal of the value being admitted, with its record.
fn refused<T>(record: AdmissionRecord) -> Result<T, RecordFailure> {
    Err(RecordFailure::Record(record))
}

/// One unit of the explicit work stack [`admit_value`] drains.
enum Admit<'w, 'v> {
    /// Admit `form` as a value of `value_type`. `field` is set for a record
    /// field, whose kind is judged first (FR-106 check 6.5).
    Value {
        form: RawForm<'v>,
        value_type: &'w filament_exact::ValueType,
        presence: filament_exact::Presence,
        field: bool,
        origin_boundary: Option<(ReferenceOriginPrefix, CollectionKind)>,
    },
    /// Descend one step of the value path.
    Enter(PathStep),
    /// Leave the step last entered, moving the post-state range breaches it
    /// recorded under it.
    Leave,
    /// Build the record of declaration `own` from its `count` admitted
    /// fields.
    Record {
        own: filament_exact::NodeKey,
        count: usize,
    },
    /// Build the tuple declaration `own` from its admitted data positions.
    Tuple {
        own: filament_exact::NodeKey,
        count: usize,
    },
    /// Build the selected union member from its admitted data payload.
    Union {
        member: filament_exact::UnionMember,
        count: usize,
    },
    /// Wrap the admitted payload as a present value of the option type
    /// whose payload type is `payload`.
    SomeOf {
        payload: &'w filament_exact::ValueType,
    },
    /// Build the collection of type `collection` from its `count` admitted
    /// elements: refuse a duplicate of a set or ordered set, and write a set
    /// or bag in canonical order.
    Collection {
        collection: &'w filament_exact::CollectionType,
        count: usize,
    },
}

/// FR-106 check 6.5 value validation, on an explicit work stack and result
/// stack, so a value of any nesting depth admits in constant native stack
/// and is bounded only by the document's byte and value limits (FR-106
/// Behavior; FR-261): a form is admitted as a value of `value_type`, with
/// `presence` deciding whether `absent`/`present` is expected. A record is
/// resolved to the record value type its `type` names, which must conform
/// to the declared record type; its fields are admitted in effective field
/// order, a sequence's elements by ascending index. A refusal names the
/// typed path of steps (record field, option value, sequence index) from the
/// checked field down to the value.
#[implements("FR-106-AC-84")]
fn admit_value<'a: 'w, 'w>(
    references: &mut References<'a>,
    form: RawForm<'_>,
    value_type: &'w filament_exact::ValueType,
    presence: filament_exact::Presence,
    mut witness: Option<&mut Vec<RangeBreach>>,
    clock_shapes: &mut [clock_size::Capture<'_>],
) -> Result<FieldValue, RecordFailure> {
    let types: &'w TypeEnvironment = references.types;
    let (bounds, storage): (&'a Bounds, &'a StorageBudget) =
        (references.bounds, references.storage);
    let mut work = vec![Admit::Value {
        form,
        value_type,
        presence,
        field: false,
        origin_boundary: None,
    }];
    let mut done: Vec<FieldValue> = Vec::new();
    let mut path: Vec<PathStep> = Vec::new();
    let mut prefix = references.origins.root();
    let mut prefixes = Vec::new();
    // The breach count when each entered step was entered.
    let mut marks: Vec<usize> = Vec::new();
    while let Some(next) = work.pop() {
        let refuse_at = |cause: &'static str, path: &[PathStep]| {
            admission_record(Code::InvalidRuntimeInput, cause).at(path.to_vec())
        };
        match next {
            Admit::Enter(step) => {
                prefixes.push(prefix);
                prefix = references.origins.enter(prefix, step.clone());
                path.push(step);
                marks.push(witness.as_deref().map_or(0, Vec::len));
            }
            Admit::Leave => {
                prefix = prefixes
                    .pop()
                    .ok_or_else(|| refuse_at("wrong-value-kind", &path))?;
                let (Some(step), Some(first)) = (path.pop(), marks.pop()) else {
                    return refused(refuse_at("wrong-value-kind", &path));
                };
                if let Some(found) = witness.as_deref_mut() {
                    for breach in &mut found[first..] {
                        match &step {
                            // The element of the checked sequence field.
                            PathStep::Index(index) if path.is_empty() => {
                                breach.index = Some(*index);
                            }
                            _ => breach.steps.insert(0, step.clone()),
                        }
                    }
                }
            }
            Admit::Record { own, count } => {
                let Some(start) = done.len().checked_sub(count) else {
                    return refused(refuse_at("wrong-value-kind", &path));
                };
                let slots: Vec<FieldValue> = done.split_off(start);
                done.push(FieldValue::Present(completed(
                    filament_exact::from_admitted_slots(
                        own,
                        slots.into_boxed_slice(),
                        bounds,
                        storage,
                    ),
                )?));
            }
            Admit::Tuple { own, count } => {
                let Some(start) = done.len().checked_sub(count) else {
                    return refused(refuse_at("wrong-value-kind", &path));
                };
                let slots = done.split_off(start);
                done.push(FieldValue::Present(completed(
                    filament_exact::from_admitted_slots(
                        own,
                        slots.into_boxed_slice(),
                        bounds,
                        storage,
                    ),
                )?));
            }
            Admit::Union { member, count } => {
                let Some(start) = done.len().checked_sub(count) else {
                    return refused(refuse_at("wrong-value-kind", &path));
                };
                let values = done
                    .split_off(start)
                    .into_iter()
                    .filter_map(|slot| match slot {
                        FieldValue::Present(value) => Some(value),
                        FieldValue::Absent | FieldValue::Null => None,
                    })
                    .collect();
                done.push(FieldValue::Present(completed(
                    filament_exact::UnionValue::construct_admitted(member, values, bounds, storage),
                )?));
            }
            Admit::SomeOf { payload } => {
                let Some(FieldValue::Present(value)) = done.pop() else {
                    return refused(refuse_at("wrong-value-kind", &path));
                };
                done.push(FieldValue::Present(completed(
                    filament_exact::OptionValue::construct_admitted(
                        payload.checked_copy(bounds, storage)?,
                        Some(value),
                        bounds,
                        storage,
                    ),
                )?));
            }
            Admit::Collection { collection, count } => {
                let Some(start) = done.len().checked_sub(count) else {
                    return refused(refuse_at("wrong-value-kind", &path));
                };
                let elements: Vec<Value> = done
                    .split_off(start)
                    .into_iter()
                    .filter_map(|element| match element {
                        FieldValue::Present(value) => Some(value),
                        FieldValue::Absent | FieldValue::Null => None,
                    })
                    .collect();
                let positional_capture = !clock_shapes.is_empty()
                    && !collection.kind().is_ordered()
                    && matches!(path.as_slice(), [] | [PathStep::OptionValue]);
                let original = if positional_capture {
                    let mut copies = Vec::with_capacity(elements.len());
                    for element in &elements {
                        copies.push(element.checked_copy(bounds, storage)?);
                    }
                    Some(copies)
                } else {
                    None
                };
                let value = form_collection_value(collection, elements, &path, bounds, storage)?;
                if let (Some(original), Value::Collection(formed)) = (&original, &value) {
                    let permutation = formed
                        .elements()
                        .iter()
                        .map(|record| clock_size::occurrence_index(record, original))
                        .collect::<Option<Vec<_>>>()
                        .ok_or_else(|| refuse_at("invalid-value", &path))?;
                    for capture in &mut *clock_shapes {
                        capture.align(&permutation, bounds, storage)?;
                    }
                }
                done.push(FieldValue::Present(value));
            }
            Admit::Value {
                form,
                value_type,
                presence,
                field,
                origin_boundary,
            } => {
                if presence == filament_exact::Presence::Required {
                    if let filament_exact::ValueType::Collection(collection) = value_type {
                        if let Some(refusal) = collection_envelope_refusal(form, collection.kind())
                        {
                            return refused(refusal.at(path.clone()));
                        }
                    }
                }
                if field && !object_field_kind_matches(form, value_type, presence) {
                    return refused(refuse_at("wrong-value-kind", &path));
                }
                if presence == filament_exact::Presence::Optional {
                    match form {
                        RawForm::Absent => done.push(FieldValue::Absent),
                        // A present value is admitted as a required one of
                        // the same type, one option-value step down.
                        RawForm::Present(inner) => {
                            work.push(Admit::Leave);
                            work.push(Admit::Value {
                                form: inner.form(),
                                value_type,
                                presence: filament_exact::Presence::Required,
                                field: false,
                                origin_boundary,
                            });
                            work.push(Admit::Enter(PathStep::OptionValue));
                        }
                        // The native order refuses an envelope defect before
                        // the slot's fit.
                        RawForm::Native(native) => {
                            return refused(match native_payload(native) {
                                Err(record) => record.at(path.clone()),
                                Ok(_) => refuse_at("wrong-value-kind", &path),
                            });
                        }
                        _ => return refused(refuse_at("wrong-value-kind", &path)),
                    }
                    continue;
                }
                match (form, value_type) {
                    // A genuinely `Option`-typed value (an operation
                    // parameter or result).
                    (RawForm::Absent, filament_exact::ValueType::Option(payload)) => {
                        done.push(FieldValue::Present(none_of(payload, bounds, storage)?));
                    }
                    (RawForm::Present(inner), filament_exact::ValueType::Option(payload)) => {
                        let payload: &'w filament_exact::ValueType = payload;
                        work.push(Admit::SomeOf { payload });
                        work.push(Admit::Leave);
                        work.push(Admit::Value {
                            form: inner.form(),
                            value_type: payload,
                            presence: filament_exact::Presence::Required,
                            field: false,
                            origin_boundary,
                        });
                        work.push(Admit::Enter(PathStep::OptionValue));
                    }
                    (
                        RawForm::Collection(tag, items),
                        filament_exact::ValueType::Collection(collection),
                    ) => {
                        let collection: &'w filament_exact::CollectionType = collection;
                        let count = items.iter().len();
                        // The collection is read first: the tag names the
                        // declared kind (FR-106 "Set, bag and ordered-set
                        // values" step 1), then the count against the bound,
                        // and only then any element.
                        if tag != collection.kind() {
                            return refused(refuse_at("wrong-value-kind", &path));
                        }
                        if let Some(feature) = unsupported_collection_element(value_type) {
                            return refused(
                                admission_record(
                                    Code::UnknownRequiredFeature,
                                    "unsupported-feature",
                                )
                                .with("feature", feature)
                                .at(path.clone()),
                            );
                        }
                        if let Some(refusal) = bound_refusal(collection, count) {
                            return refused(refusal.at(path.clone()));
                        }
                        work.push(Admit::Collection { collection, count });
                        for (index, item) in items.iter().enumerate().rev() {
                            work.push(Admit::Leave);
                            work.push(Admit::Value {
                                form: item.form(),
                                value_type: collection.element(),
                                presence: filament_exact::Presence::Required,
                                field: false,
                                origin_boundary: origin_boundary.or_else(|| {
                                    matches!(
                                        collection.kind(),
                                        CollectionKind::Set | CollectionKind::Bag
                                    )
                                    .then_some((prefix, collection.kind()))
                                }),
                            });
                            work.push(Admit::Enter(PathStep::Index(index)));
                        }
                    }
                    (RawForm::Variant(variant), filament_exact::ValueType::Composite(handle)) => {
                        let refuse = |cause| refuse_at(cause, &path);
                        if variant.type_identity().is_none() && !variant.has_invalid_type() {
                            return refused(
                                admission_record(Code::InvalidRuntimeInput, "missing-member")
                                    .with("member", "type")
                                    .at(path.clone()),
                            );
                        }
                        if variant.case().is_none() && !variant.has_invalid_case() {
                            return refused(
                                admission_record(Code::InvalidRuntimeInput, "missing-member")
                                    .with("member", "case")
                                    .at(path.clone()),
                            );
                        }
                        if variant.has_extra_member() {
                            return refused(refuse("unknown-member"));
                        }
                        if variant.has_invalid_identity() {
                            return refused(refuse("wrong-value-kind"));
                        }
                        let (Some(type_identity), Some(case)) =
                            (variant.type_identity(), variant.case())
                        else {
                            return refused(refuse("wrong-value-kind"));
                        };
                        let declared = if names_union(
                            references.views,
                            type_identity,
                            handle,
                            bounds,
                            storage,
                        )? {
                            types.composite(handle, bounds, storage)?
                        } else {
                            None
                        };
                        let Some(CompositeShape::Union(members)) =
                            declared.map(|declared| declared.shape())
                        else {
                            return refused(refuse("wrong-value-kind"));
                        };
                        let Some(member) =
                            members.iter().find(|member| member.identifier() == case)
                        else {
                            return refused(refuse("invalid-value"));
                        };
                        let data_positions =
                            data_positions(member.positions(), types, bounds, storage)?;
                        let components = variant.components();
                        if data_positions.is_empty() {
                            if components.is_some() || variant.has_invalid_components() {
                                return refused(refuse("unknown-member"));
                            }
                        } else if components.is_none() && !variant.has_invalid_components() {
                            return refused(
                                admission_record(Code::InvalidRuntimeInput, "missing-member")
                                    .with("member", "components")
                                    .at(path.clone()),
                            );
                        }
                        if variant.has_invalid_components() {
                            return refused(refuse("wrong-value-kind"));
                        }
                        let items: Vec<_> =
                            components.map_or_else(Vec::new, |items| items.iter().collect());
                        if items.len() != data_positions.len() {
                            return refused(refuse("invalid-value"));
                        }
                        let binding = match member.member() {
                            Some(binding) => binding.clone(),
                            None => {
                                let identity = types
                                    .union_key(handle.clone())
                                    .unwrap_or_else(|| handle.clone());
                                match filament_exact::UnionMember::construct(
                                    identity,
                                    member.identifier().to_owned(),
                                    bounds,
                                    storage,
                                ) {
                                    Ok(binding) => binding,
                                    Err(Stop::Semantic(_)) => {
                                        return refused(refuse("wrong-value-kind"));
                                    }
                                    Err(stop) => return Err(stop.into()),
                                }
                            }
                        };
                        work.push(Admit::Union {
                            member: binding,
                            count: items.len(),
                        });
                        for (index, (item, value_type)) in
                            items.into_iter().zip(data_positions).enumerate().rev()
                        {
                            work.push(Admit::Leave);
                            work.push(Admit::Value {
                                form: item.form(),
                                value_type,
                                presence: filament_exact::Presence::Required,
                                field: false,
                                origin_boundary,
                            });
                            work.push(Admit::Enter(PathStep::Index(index)));
                        }
                    }
                    (RawForm::Tuple(tuple), filament_exact::ValueType::Composite(slot)) => {
                        if tuple.type_identity().is_none() && !tuple.has_invalid_type() {
                            return refused(
                                admission_record(Code::InvalidRuntimeInput, "missing-member")
                                    .with("member", "type")
                                    .at(path.clone()),
                            );
                        }
                        if tuple.type_identity().is_some()
                            && tuple.components().is_none()
                            && !tuple.has_invalid_components()
                        {
                            return refused(
                                admission_record(Code::InvalidRuntimeInput, "missing-member")
                                    .with("member", "components")
                                    .at(path.clone()),
                            );
                        }
                        if tuple.has_extra_member() {
                            return refused(refuse_at("unknown-member", &path));
                        }
                        if tuple.has_invalid_type() {
                            return refused(refuse_at("wrong-value-kind", &path));
                        }
                        let Some(type_identity) = tuple.type_identity() else {
                            return refused(refuse_at("wrong-value-kind", &path));
                        };
                        let Some(own) = references.record_type(type_identity)? else {
                            return refused(refuse_at("wrong-value-kind", &path));
                        };
                        if !types.composite_conforms(&own, slot, bounds, storage)? {
                            return refused(refuse_at("wrong-value-kind", &path));
                        }
                        let Some(CompositeShape::Tuple(positions)) = types
                            .composite(&own, bounds, storage)?
                            .map(|declaration| declaration.shape())
                        else {
                            return refused(refuse_at("wrong-value-kind", &path));
                        };
                        let Some(components) = tuple.components() else {
                            return refused(refuse_at("wrong-value-kind", &path));
                        };
                        if tuple.has_invalid_components() {
                            return refused(refuse_at("wrong-value-kind", &path));
                        }
                        let data_positions = data_positions(positions, types, bounds, storage)?;
                        let items: Vec<_> = components.iter().collect();
                        if items.len() != data_positions.len() {
                            return refused(refuse_at("invalid-value", &path));
                        }
                        work.push(Admit::Tuple {
                            own,
                            count: items.len(),
                        });
                        for (index, (item, value_type)) in
                            items.into_iter().zip(data_positions).enumerate().rev()
                        {
                            work.push(Admit::Leave);
                            work.push(Admit::Value {
                                form: item.form(),
                                value_type,
                                presence: filament_exact::Presence::Required,
                                field: false,
                                origin_boundary,
                            });
                            work.push(Admit::Enter(PathStep::Index(index)));
                        }
                    }
                    (RawForm::Record(record), filament_exact::ValueType::Composite(slot)) => {
                        if record.has_extra_member() {
                            return refused(refuse_at("unknown-member", &path));
                        }
                        let Some(own) = references.record_type(record.type_identity())? else {
                            return refused(refuse_at("wrong-value-kind", &path));
                        };
                        if !types.composite_conforms(&own, slot, bounds, storage)? {
                            return refused(refuse_at("wrong-value-kind", &path));
                        }
                        let Some(CompositeShape::Record(declared)) = types
                            .composite(&own, bounds, storage)?
                            .map(|declaration| declaration.shape())
                        else {
                            return refused(refuse_at("wrong-value-kind", &path));
                        };
                        let nested = |name: &str| {
                            let mut nested = path.clone();
                            nested.push(PathStep::Field(name.to_owned()));
                            nested
                        };
                        if let Some(missing) = declared
                            .iter()
                            .find(|field| !record.fields().any(|(name, _)| name == field.name()))
                        {
                            return refused(
                                admission_record(Code::InvalidRuntimeInput, "missing-member")
                                    .at(nested(missing.name())),
                            );
                        }
                        for capture in &mut *clock_shapes {
                            capture.record(&path, record, bounds, storage)?;
                        }
                        if let Some((extra, _)) = record.fields().find(|(name, _)| {
                            !declared.iter().any(|field| field.name() == *name)
                                && !clock_shapes
                                    .iter()
                                    .any(|capture| capture.member_at(&path) == Some(*name))
                        }) {
                            return refused(
                                admission_record(Code::InvalidRuntimeInput, "unknown-member")
                                    .at(nested(extra)),
                            );
                        }
                        work.push(Admit::Record {
                            own,
                            count: declared.len(),
                        });
                        for field in declared.iter().rev() {
                            let Some((_, raw)) =
                                record.fields().find(|(name, _)| *name == field.name())
                            else {
                                return refused(refuse_at(
                                    "wrong-value-kind",
                                    &nested(field.name()),
                                ));
                            };
                            work.push(Admit::Leave);
                            work.push(Admit::Value {
                                form: raw.form(),
                                value_type: field.value_type(),
                                presence: field.presence(),
                                field: true,
                                origin_boundary,
                            });
                            work.push(Admit::Enter(PathStep::Field(field.name().to_owned())));
                        }
                    }
                    (form, value_type) => {
                        let raw_reference = match &form {
                            RawForm::Reference(reference) => Some(*reference),
                            _ => None,
                        };
                        let value =
                            admit_leaf(references, form, value_type, witness.as_deref_mut())
                                .map_err(|failure| {
                                    let RecordFailure::Record(record) = failure else {
                                        return failure;
                                    };
                                    // For a malformed native member inside a
                                    // collection element, the typed path ends
                                    // at the element; `fields.member` names
                                    // the payload key. Keep any parent path
                                    // below the element (for example
                                    // Quantity's `magnitude`) and let
                                    // `refusal_steps` add the member to the
                                    // document pointer.
                                    let mut nested = record.path.clone();
                                    let collection_element =
                                        path.iter().any(|step| matches!(step, PathStep::Index(_)));
                                    let names_member =
                                        record.fields.get("member").is_some_and(|member| {
                                            nested.last() == Some(&PathStep::Field(member.clone()))
                                        });
                                    if collection_element && names_member {
                                        nested.pop();
                                    }
                                    let mut full = path.clone();
                                    full.extend(nested);
                                    RecordFailure::Record(record.at(full))
                                })?;
                        if let Some(reference) = raw_reference {
                            references.retain_origin(reference, prefix, origin_boundary);
                        }
                        done.push(FieldValue::Present(value));
                    }
                }
            }
        }
    }
    done.pop().ok_or_else(|| {
        RecordFailure::Record(admission_record(
            Code::InvalidRuntimeInput,
            "wrong-value-kind",
        ))
    })
}

/// FR-641: admit one record sample of a record trace subject. `sample` is a
/// closed JSON object with one member per field of the record value type
/// `record`, each value in the snapshot document's field-value encoding
/// (FR-106). A refusal names the typed path of the field at fault.
///
/// # Errors
///
/// `invalid_runtime_input` with `wrong-value-kind`, `missing-member` or
/// `unknown-member` where the sample does not conform to the record type.
pub fn admit_record_sample(
    types: &TypeEnvironment,
    record: &filament_exact::NodeKey,
    sample: &[u8],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Value, RecordFailure> {
    let wrong = || admission_record(Code::InvalidRuntimeInput, "wrong-value-kind");
    let document = filament_canonical::read(sample, u64::MAX).map_err(|_| wrong())?;
    let object = Json::of(document.root()).as_object().ok_or_else(wrong)?;
    let mut fields = Vec::new();
    for (name, member) in object.iter() {
        let raw = read_raw_value(member, &mut || bounds.poll())?
            .ok_or_else(|| wrong().at(vec![PathStep::Field(name.to_owned())]))?;
        fields.push((name.to_owned(), raw));
    }
    let raw = SnapshotValue::record(RECORD_SAMPLE, fields);
    let mut references = References {
        document: None,
        views: &[],
        types,
        admitted: BTreeMap::new(),
        completeness: BTreeMap::new(),
        unresolved: Vec::new(),
        clock_references: Vec::new(),
        population_nodes: BTreeMap::new(),
        population_keys: BTreeMap::new(),
        population_members: BTreeMap::new(),
        origins: ReferenceOriginBuilder::default(),
        parameter_origins: BTreeMap::new(),
        result_origins: ReferenceOrigins::default(),
        record_keys: Some(BTreeMap::from([(RECORD_SAMPLE.to_owned(), record.clone())])),
        variant_keys: None,
        bounds,
        storage,
    };
    admit_form(
        &mut references,
        raw.form(),
        &filament_exact::ValueType::Composite(record.clone()),
        None,
    )
}

/// The node identity a record sample's synthetic record form names; its only
/// resolution is the record type the caller supplies.
const RECORD_SAMPLE: &str = "record-sample";

/// Where a member with no checked type is written.
#[derive(Clone, Copy)]
pub(super) enum UntypedSlot<'a> {
    /// A field.
    Field,
    /// A parameter of an operation, by name.
    Parameter(&'a str),
    /// The result of an operation.
    Result,
}

/// Whether a value type reference is a bare native `Text`, `Rational` or
/// `Decimal`, which has no checked type (FR-056-AC-43).
fn bare_native(value_type: &crate::model::domain_package::ValueTypeRef) -> bool {
    use crate::model::domain_package::{NativeValueType, ValueTypeRef};
    matches!(
        value_type,
        ValueTypeRef::Native(
            NativeValueType::Text | NativeValueType::Rational | NativeValueType::Decimal
        )
    )
}

/// The `ill_typed`/`operator-ineligible` record of a use of the member `name`
/// of `owner` when `package` declares it with no checked type: naming the
/// owning type and the locus of its type reference. `None` when the member is
/// typed or not declared.
pub(super) fn untyped_member_record(
    package: &crate::model::domain_package::DomainPackage,
    owner: &DeclarationKey,
    name: &str,
    slot: UntypedSlot<'_>,
) -> Option<AdmissionRecord> {
    use crate::model::domain_package::DomainPackageRecord;
    use crate::model::intake::member_identity_name;
    let owner_name = owner.node.rsplit('/').next().unwrap_or(&owner.node);
    let located = |locus: String, member: &str| {
        admission_record(Code::IllTyped, "operator-ineligible")
            .with("type", owner_name.to_owned())
            .with("member", member.to_owned())
            .with("locus", locus)
    };
    package
        .records
        .iter()
        .find_map(|record| match (record, slot) {
            (DomainPackageRecord::FieldMember(field), UntypedSlot::Field)
                if field.owner == *owner
                    && member_identity_name(&owner.node, &field.key.node) == Some(name)
                    && bare_native(&field.value_type) =>
            {
                Some(located("Field.typeRef".to_owned(), name))
            }
            (DomainPackageRecord::OperationMember(operation), slot)
                if operation.owner == *owner
                    && member_identity_name(&owner.node, &operation.key.node) == Some(name) =>
            {
                match slot {
                    UntypedSlot::Parameter(parameter) => operation
                        .parameters
                        .iter()
                        .enumerate()
                        .find(|(_, candidate)| {
                            member_identity_name(&operation.key.node, &candidate.key.node)
                                == Some(parameter)
                                && bare_native(&candidate.value_type)
                        })
                        .map(|(index, _)| {
                            located(format!("Operation.params[{index}].typeRef"), name)
                        }),
                    UntypedSlot::Result => operation
                        .result
                        .as_ref()
                        .filter(|result| bare_native(&result.value_type))
                        .map(|_| located("Operation.returns.typeRef".to_owned(), name)),
                    UntypedSlot::Field => None,
                }
            }
            _ => None,
        })
}

/// FR-056-AC-43 over an invocation's parameters: a parameter of `operation`
/// declared with no checked type refuses `ill_typed`/`operator-ineligible`
/// when supplied (its value unread) and `missing-member` when a `required`
/// one is omitted. An omitted `optional` one is absent, as FR-106 check 10
/// admits it, and nothing is bound for it.
#[implements("FR-056-AC-43")]
pub(super) fn check_untyped_parameters(
    views: &[ModelView],
    context_name: &str,
    operation: &str,
    parameters: &[(String, SnapshotValue)],
) -> Result<(), AdmissionFailure> {
    use crate::model::domain_package::DomainPackageRecord;
    use crate::model::intake::member_identity_name;
    let Some((view, owner)) = find_declaration(views, context_name) else {
        return Ok(());
    };
    let package = view.view.domain_package();
    for record in &package.records {
        let DomainPackageRecord::OperationMember(declared) = record else {
            continue;
        };
        if declared.owner != owner
            || member_identity_name(&owner.node, &declared.key.node) != Some(operation)
        {
            continue;
        }
        for parameter in &declared.parameters {
            let Some(name) = member_identity_name(&declared.key.node, &parameter.key.node) else {
                continue;
            };
            if !bare_native(&parameter.value_type) {
                continue;
            }
            if raw_field(parameters, name).is_none() {
                if parameter.presence == filament_exact::Presence::Optional {
                    continue;
                }
                return Err(refuse(
                    admission_record(Code::InvalidRuntimeInput, "missing-member")
                        .with("member", name.to_owned())
                        .with("field", name.to_owned())
                        .with("path", parameter_path(name)),
                ));
            }
            if let Some(record) =
                untyped_member_record(package, &owner, operation, UntypedSlot::Parameter(name))
            {
                return Err(refuse(
                    record
                        .with("field", name.to_owned())
                        .with("path", parameter_path(name)),
                ));
            }
        }
    }
    Ok(())
}

/// FR-056-AC-43 over an invocation's result: a non-null `result` of an
/// operation whose result has no checked type refuses `ill_typed`/
/// `operator-ineligible`, its value unread.
#[implements("FR-056-AC-43")]
pub(super) fn check_untyped_result(
    views: &[ModelView],
    context_name: &str,
    operation: &str,
    result: &ResultValue,
) -> Result<(), AdmissionFailure> {
    if matches!(result, ResultValue::Null) {
        return Ok(());
    }
    let Some((view, owner)) = find_declaration(views, context_name) else {
        return Ok(());
    };
    match untyped_member_record(
        view.view.domain_package(),
        &owner,
        operation,
        UntypedSlot::Result,
    ) {
        Some(record) => Err(refuse_result(record, "")),
        None => Ok(()),
    }
}

/// `value` when `domain` contains it, else the FR-106-AC-56 refusal naming the
/// declared type and the normalized pair.
fn rational_in_domain(
    domain: &filament_exact::RationalDomain,
    value: filament_exact::Rational,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<filament_exact::Rational, RecordFailure> {
    let declared = ValueType::Rational(domain.checked_copy(bounds, storage)?);
    let value = Value::Rational(value);
    if declared.admits(&value, bounds, storage)? {
        let Value::Rational(value) = value else {
            unreachable!("the value was built as a Rational above");
        };
        return Ok(value);
    }
    let Value::Rational(value) = value else {
        unreachable!("the value was built as a Rational above");
    };
    let text = |integer: &Integer| integer.to_decimal_text(bounds, storage);
    Err(admission_record(Code::InvalidRuntimeInput, "invalid-value")
        .with(
            "expected",
            format!(
                "Rational[{}, {}; {}, {}]",
                text(domain.numerator().lower())?,
                text(domain.numerator().upper())?,
                text(domain.denominator().lower())?,
                text(domain.denominator().upper())?
            ),
        )
        .with(
            "actual",
            format!(
                "{}/{}",
                text(value.numerator())?,
                text(value.denominator())?
            ),
        )
        .into())
}

fn decimal_in_domain(
    domain: &filament_exact::DecimalType,
    representation: filament_exact::DecimalRepresentation,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<filament_exact::Decimal, RecordFailure> {
    let scale = representation.scale();
    let value = Value::Decimal(filament_exact::Decimal::from_coefficient(
        representation.coefficient().checked_copy(bounds, storage)?,
        scale,
        bounds,
        storage,
    )?);
    let declared = ValueType::Decimal(domain.checked_copy(bounds, storage)?);
    if declared.admits(&value, bounds, storage)? {
        let Value::Decimal(value) = value else {
            unreachable!("the value was built as a Decimal above");
        };
        return Ok(value);
    }
    let text = |integer: &Integer| integer.to_decimal_text(bounds, storage);
    Err(admission_record(Code::InvalidRuntimeInput, "invalid-value")
        .with(
            "expected",
            format!(
                "Decimal[{}, {}; {}, {}; {}]",
                text(domain.lower())?,
                text(domain.upper())?,
                domain.min_scale(),
                domain.max_scale(),
                domain.rounding().as_str()
            ),
        )
        .with(
            "coefficient",
            text(representation.coefficient())?.to_string(),
        )
        .with("scale", scale.to_string())
        .into())
}

/// The name of the first element type inside `value_type` (through `Option`
/// and collections) that has no value form in FR-106's snapshot grammar, or
/// `None` when every type has one. A set, bag or ordered set of such a type is
/// refused `unsupported-feature` naming it, not read element by element.
fn missing_wire_form(value_type: &filament_exact::ValueType) -> Option<&'static str> {
    let mut pending = vec![value_type];
    while let Some(next) = pending.pop() {
        match next {
            filament_exact::ValueType::BoundedQuantity(_) => return Some("BoundedQuantity"),
            filament_exact::ValueType::Map(_) => return Some("Map"),
            filament_exact::ValueType::Population(_) => return Some("Population"),
            filament_exact::ValueType::Option(payload) => pending.push(payload),
            filament_exact::ValueType::Collection(collection) => pending.push(collection.element()),
            filament_exact::ValueType::Boolean
            | filament_exact::ValueType::Rational(_)
            | filament_exact::ValueType::Decimal(_)
            | filament_exact::ValueType::Float(_)
            | filament_exact::ValueType::Quantity(_)
            | filament_exact::ValueType::CarriedQuantity(_)
            | filament_exact::ValueType::Integer
            | filament_exact::ValueType::Int(_)
            | filament_exact::ValueType::Text(_)
            | filament_exact::ValueType::String
            | filament_exact::ValueType::Uuid
            | filament_exact::ValueType::Timestamp
            | filament_exact::ValueType::Bytes
            | filament_exact::ValueType::JsonObject
            | filament_exact::ValueType::Enum(_)
            | filament_exact::ValueType::Composite(_)
            | filament_exact::ValueType::Reference(_)
            | filament_exact::ValueType::ClockReference => {}
        }
    }
    None
}

/// The name of the first element type with no value form here inside the set,
/// bag or ordered set `value_type` is or holds (through `Option` and
/// collections), or `None`. A sequence's own element type is not judged: its
/// elements refuse by kind fit, as before.
fn unsupported_collection_element(value_type: &filament_exact::ValueType) -> Option<&'static str> {
    let mut pending = vec![value_type];
    while let Some(next) = pending.pop() {
        match next {
            filament_exact::ValueType::Collection(collection) => {
                if collection.kind() != CollectionKind::Sequence {
                    if let Some(feature) = missing_wire_form(collection.element()) {
                        return Some(feature);
                    }
                }
                pending.push(collection.element());
            }
            filament_exact::ValueType::Option(payload) => pending.push(payload),
            filament_exact::ValueType::Map(map) => pending.push(map.values()),
            filament_exact::ValueType::Boolean
            | filament_exact::ValueType::Integer
            | filament_exact::ValueType::Int(_)
            | filament_exact::ValueType::Rational(_)
            | filament_exact::ValueType::Decimal(_)
            | filament_exact::ValueType::Float(_)
            | filament_exact::ValueType::Quantity(_)
            | filament_exact::ValueType::BoundedQuantity(_)
            | filament_exact::ValueType::CarriedQuantity(_)
            | filament_exact::ValueType::Text(_)
            | filament_exact::ValueType::String
            | filament_exact::ValueType::Uuid
            | filament_exact::ValueType::Timestamp
            | filament_exact::ValueType::Bytes
            | filament_exact::ValueType::JsonObject
            | filament_exact::ValueType::Enum(_)
            | filament_exact::ValueType::Composite(_)
            | filament_exact::ValueType::Reference(_)
            | filament_exact::ValueType::ClockReference
            | filament_exact::ValueType::Population(_) => {}
        }
    }
    None
}

/// The name of the first declared field that is a set, bag or ordered set
/// whose element type is, or contains at any depth, a population (not a
/// value, so a type with no FSpec FR-181 form), or `None` (FR-106 checks 6.2
/// and 6.12).
fn population_collection_field(
    declared: filament_semantic_value::declaration::AttributeSet<'_>,
) -> Option<String> {
    declared.iter().find_map(|attribute| {
        is_population_collection(attribute.field().value_type())
            .then(|| attribute.field().name().to_owned())
    })
}

/// Whether `value_type` is a set, bag or ordered set whose element type is, or
/// contains at any depth, a population.
fn is_population_collection(value_type: &filament_exact::ValueType) -> bool {
    matches!(
        value_type,
        filament_exact::ValueType::Collection(collection)
            if collection.kind() != CollectionKind::Sequence
                && contains_population(collection.element())
    )
}

/// Whether `value_type` is, or holds through `Option` and collections, a
/// population.
fn contains_population(value_type: &filament_exact::ValueType) -> bool {
    let mut pending = vec![value_type];
    while let Some(next) = pending.pop() {
        match next {
            filament_exact::ValueType::Population(_) => return true,
            filament_exact::ValueType::Option(payload) => pending.push(payload),
            filament_exact::ValueType::Collection(collection) => pending.push(collection.element()),
            filament_exact::ValueType::Map(map) => pending.push(map.values()),
            _ => {}
        }
    }
    false
}

/// The `cardinality_out_of_bound` refusal for
/// `count` supplied entries against the bound `collection` declares, or
/// `None` when it declares none or the count is inside it. A bag counts
/// occurrences and a set or ordered set counts supplied entries, so the
/// count is the array length for every kind.
fn bound_refusal(
    collection: &filament_exact::CollectionType,
    count: usize,
) -> Option<AdmissionRecord> {
    let bound = collection.bound()?;
    let violation = bound.violation(filament_exact::length_amount(count))?;
    Some(
        admission_record(Code::CardinalityOutOfBound, violation.as_str())
            .with("collection", collection_tag(collection.kind()))
            .with("count", count.to_string())
            .with("minimum", bound.minimum().to_string())
            .with("maximum", bound.maximum().to_string()),
    )
}

/// The collection of type `collection` an array of already admitted
/// `elements` forms, at the value path `path`. A set or ordered set holding
/// an element equal to an earlier one under collection membership refuses
/// `invalid_runtime_input`/`duplicate-member` at the later element, naming
/// the earlier element's index, and is never deduplicated. A set and a bag
/// are written in membership-key order whatever their array order; a
/// sequence and an ordered set keep it.
fn form_collection_value(
    collection: &filament_exact::CollectionType,
    elements: Vec<Value>,
    path: &[PathStep],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Value, RecordFailure> {
    let kind = collection.kind();
    let refuse =
        |cause: &'static str| admission_record(Code::InvalidRuntimeInput, cause).at(path.to_vec());
    if kind.is_unique() {
        match duplicate_member_indices(&elements, bounds, storage)? {
            Some(Duplicate::At { earlier, later }) => {
                let mut at = path.to_vec();
                at.push(PathStep::Index(later));
                return refused(
                    admission_record(Code::InvalidRuntimeInput, "duplicate-member")
                        .with("earlier-index", earlier.to_string())
                        .at(at),
                );
            }
            Some(Duplicate::Undecided) => return refused(refuse("invalid-value")),
            None => {}
        }
    }
    // The elements are already grouped: no duplicate in a unique kind. An
    // unordered kind is written in membership-key order, an ordered one as
    // given.
    let formed = filament_exact::form_grouped(collection, elements, bounds, storage);
    match completed(formed) {
        Ok(value) => Ok(value),
        Err(Stop::Semantic(_)) => refused(refuse("invalid-value")),
        Err(stop) => Err(stop.into()),
    }
}

/// A duplicate member [`duplicate_member_indices`] found.
enum Duplicate {
    /// The element at `later` equals the one at `earlier`.
    At { earlier: usize, later: usize },
    /// Membership between two elements has no defined value.
    Undecided,
}

/// Find the first duplicate in input order. Float membership uses its exact
/// width and bit pattern as a hash key; other value families keep the shared
/// kernel's membership relation.
fn duplicate_member_indices(
    elements: &[Value],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Duplicate>, Stop> {
    if elements
        .iter()
        .all(|value| matches!(value, Value::Float(_)))
    {
        let mut first_indices = HashMap::with_capacity(elements.len());
        for (index, value) in elements.iter().enumerate() {
            let Value::Float(float) = value else {
                return Ok(Some(Duplicate::Undecided));
            };
            let width = match float.width() {
                filament_exact::IeeeWidth::Binary32 => 32,
                filament_exact::IeeeWidth::Binary64 => 64,
            };
            let key = (width, float.bits());
            if let Some(earlier) = first_indices.get(&key) {
                return Ok(Some(Duplicate::At {
                    earlier: *earlier,
                    later: index,
                }));
            }
            first_indices.insert(key, index);
        }
        return Ok(None);
    }

    for later in 0..elements.len() {
        for earlier in 0..later {
            match completed(filament_exact::member_equal(
                &elements[later],
                &elements[earlier],
                bounds,
                storage,
            )) {
                Ok(true) => return Ok(Some(Duplicate::At { earlier, later })),
                Ok(false) => {}
                Err(Stop::Semantic(_)) => return Ok(Some(Duplicate::Undecided)),
                Err(stop) => return Err(stop),
            }
        }
    }
    Ok(None)
}

/// The declaration key of each selected record value type by its IR node
/// identity (FR-359 item 9). A record whose key does not build is left out,
/// as one no form can name; any other kernel stop is returned.
pub(super) fn record_keys(
    views: &[ModelView],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<BTreeMap<String, filament_exact::NodeKey>, Stop> {
    let mut keys = BTreeMap::new();
    for view in views {
        for record in &view.view.domain_package().records {
            let identity = match record {
                crate::model::domain_package::DomainPackageRecord::RecordValueType(declared) => {
                    declared.key.node.clone()
                }
                crate::model::domain_package::DomainPackageRecord::TupleValueType(declared) => {
                    declared.key.node.clone()
                }
                _ => continue,
            };
            match crate::model::key::record_node_key(record, bounds, storage) {
                Ok(Some(key)) => {
                    keys.entry(identity).or_insert(key);
                }
                Ok(None) | Err(Stop::Semantic(SemanticStop::NodeKey(_))) => {}
                Err(stop) => return Err(stop),
            }
        }
    }
    Ok(keys)
}

/// The composite declaration of each selected record value type by its IR
/// node identity ([`record_keys`]), for [`record_field_type`].
pub(super) type RecordDeclarations<'t> = BTreeMap<String, &'t CompositeDeclaration>;

/// [`RecordDeclarations`] over `views`, resolved in `types`.
pub(super) fn record_declarations<'t>(
    views: &[ModelView],
    types: &'t TypeEnvironment,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<RecordDeclarations<'t>, Stop> {
    let mut declarations = BTreeMap::new();
    for (identity, key) in record_keys(views, bounds, storage)? {
        if let Some(declared) = types.composite(&key, bounds, storage)? {
            declarations.insert(identity, declared);
        }
    }
    Ok(declarations)
}

/// The declared value type of field `field` of the record value type the IR
/// node identity `identity` names, or `None` when `records` holds no such
/// record or it declares no such field.
pub(super) fn record_field_type<'t>(
    records: &RecordDeclarations<'t>,
    identity: &str,
    field: &str,
) -> Option<&'t filament_exact::ValueType> {
    let CompositeShape::Record(declared) = records.get(identity)?.shape() else {
        return None;
    };
    declared
        .iter()
        .find(|declared| declared.name() == field)
        .map(|declared| declared.value_type())
}

/// Every `(population, key)` a reference value inside `raw` names (a
/// reference can sit under `present` or inside a `sequence`), appended to
/// `into` in the value's own walk order. The walk keeps its own heap stack,
/// so a value of any depth walks in constant native stack.
fn collect_references(raw: &SnapshotValue, into: &mut Vec<(String, String)>) {
    let mut pending = vec![raw.form()];
    while let Some(form) = pending.pop() {
        match form {
            RawForm::Reference(reference) => {
                into.push((
                    reference.population.as_str().to_owned(),
                    reference.key.clone(),
                ));
            }
            RawForm::Present(inner) => pending.push(inner.form()),
            // Pushed last-first, so the first item walks first.
            RawForm::Collection(_, items) => {
                pending.extend(items.iter().rev().map(RawValue::form));
            }
            RawForm::Tuple(tuple) => {
                if let Some(items) = tuple.components() {
                    pending.extend(items.iter().rev().map(RawValue::form));
                }
            }
            RawForm::Record(record) => {
                pending.extend(record.fields().rev().map(|(_, value)| value.form()));
            }
            RawForm::NonObject
            | RawForm::ObjectMembers(_)
            | RawForm::Boolean(_)
            | RawForm::Integer(_)
            | RawForm::Native(_)
            | RawForm::Absent => {}
            RawForm::Variant(variant) => {
                if let Some(items) = variant.components() {
                    pending.extend(items.iter().rev().map(RawValue::form));
                }
            }
        }
    }
}

/// Object references required by a statically typed value. Clock-place
/// references are authenticated as data and never require a population member.
fn collect_object_references<'a>(
    raw: &SnapshotValue,
    value_type: &'a filament_exact::ValueType,
    views: &[ModelView],
    types: &'a TypeEnvironment,
    records: &mut Option<BTreeMap<String, filament_exact::NodeKey>>,
    into: &mut Vec<(String, String)>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), Stop> {
    use filament_exact::ValueType;
    let mut pending: Vec<(RawForm<'_>, &'a ValueType)> = vec![(raw.form(), value_type)];
    while let Some((form, value_type)) = pending.pop() {
        bounds.poll()?;
        match (form, value_type) {
            (RawForm::Reference(reference), ValueType::Reference(target)) => {
                if !crate::model::clock_reference::is_clock_type(target) {
                    into.push((
                        reference.population.as_str().to_owned(),
                        reference.key.clone(),
                    ));
                }
            }
            (RawForm::Present(inner), ValueType::Option(payload)) => {
                pending.push((inner.form(), payload));
            }
            (RawForm::Present(inner), value_type) => {
                pending.push((inner.form(), value_type));
            }
            (RawForm::Collection(_, items), ValueType::Collection(collection)) => {
                pending.extend(
                    items
                        .iter()
                        .rev()
                        .map(|item| (item.form(), collection.element())),
                );
            }
            (RawForm::Record(record), ValueType::Composite(_)) => {
                if records.is_none() {
                    *records = Some(record_keys(views, bounds, storage)?);
                }
                let Some(key) = records
                    .as_ref()
                    .and_then(|keys| keys.get(record.type_identity()))
                else {
                    continue;
                };
                let Some(declared) = types.composite(key, bounds, storage)? else {
                    continue;
                };
                let CompositeShape::Record(fields) = declared.shape() else {
                    continue;
                };
                for (name, value) in record.fields().rev() {
                    if let Some(field) = fields.iter().find(|field| field.name() == name) {
                        pending.push((value.form(), field.value_type()));
                    }
                }
            }
            (RawForm::Tuple(tuple), ValueType::Composite(_)) => {
                let Some(identity) = tuple.type_identity() else {
                    continue;
                };
                if records.is_none() {
                    *records = Some(record_keys(views, bounds, storage)?);
                }
                let Some(key) = records.as_ref().and_then(|keys| keys.get(identity)) else {
                    continue;
                };
                let Some(declared) = types.composite(key, bounds, storage)? else {
                    continue;
                };
                let CompositeShape::Tuple(positions) = declared.shape() else {
                    continue;
                };
                let Some(items) = tuple.components() else {
                    continue;
                };
                let data = data_positions(positions, types, bounds, storage)?;
                pending.extend(
                    items
                        .iter()
                        .zip(data)
                        .rev()
                        .map(|(item, ty)| (item.form(), ty)),
                );
            }
            (RawForm::Variant(variant), ValueType::Composite(handle)) => {
                let (Some(case), Some(items)) = (variant.case(), variant.components()) else {
                    continue;
                };
                let Some(declared) = types.composite(handle, bounds, storage)? else {
                    continue;
                };
                let CompositeShape::Union(members) = declared.shape() else {
                    continue;
                };
                let Some(member) = members.iter().find(|member| member.identifier() == case) else {
                    continue;
                };
                let data = data_positions(member.positions(), types, bounds, storage)?;
                pending.extend(
                    items
                        .iter()
                        .zip(data)
                        .rev()
                        .map(|(item, ty)| (item.form(), ty)),
                );
            }
            _ => {}
        }
    }
    Ok(())
}

/// Compute the exact FR-106 check-7 closure rooted at every declared
/// population. The wire reference's population label is retained at the
/// occurrence that named it; equal object references do not merge labels.
fn population_reference_closures(
    snapshot: &SnapshotDocument,
    facts: &super::relationships::ModelFacts,
    extents: &[super::relationships::CheckedExtent],
) -> BTreeMap<PopulationKey, Vec<PopulationKey>> {
    let mut closures = BTreeMap::new();
    for seed in facts.population_identities() {
        let seed_key = PopulationKey::decode(seed.to_owned());
        let mut closure = vec![seed_key.clone()];
        let mut next = 0;
        while next < closure.len() {
            let population = closure[next].clone();
            if let Some(entry) = snapshot
                .populations
                .iter()
                .find(|entry| entry.population == population.as_str())
            {
                for object in &entry.objects {
                    for (_, raw) in &object.fields {
                        let mut references = Vec::new();
                        collect_references(raw, &mut references);
                        for (target, _) in references {
                            let target = PopulationKey::decode(target);
                            if !closure.contains(&target) {
                                closure.push(target);
                            }
                        }
                    }
                }
            }
            for target in super::relationships::related_population_ids(extents, population.as_str())
            {
                let target = PopulationKey::decode(target);
                if !closure.contains(&target) {
                    closure.push(target);
                }
            }
            next += 1;
        }
        closures.insert(seed_key, closure);
    }
    closures
}

/// Check 6's own admitted output, carried between checks 6, 7 and 8: an
/// invocation's pre and post snapshots each get their own [`PopulationValues`]
/// from [`admit_population_values`], so a caller can run check 6 on both,
/// then check 7 on both, then check 8 on both -- FR-106's own numbered-check
/// order, across two documents, never fully finishing one document's checks
/// 6 to 8 before starting the other's check 6 (SR-750 FND-005).
pub(super) struct PopulationValues<'t> {
    objects: Vec<(ObjectReference, Vec<(&'t str, FieldValue)>)>,
    clock_sizes: BTreeMap<usize, Vec<(DeclarationKey, Value)>>,
    /// The wire population that lists each object of `objects`, in step.
    holders: Vec<String>,
    field_origins: Vec<(filament_exact::NodeKey, String, FieldRef, ReferenceOrigins)>,
    context_origins: Vec<(ObjectReference, FieldRef, ReferenceOrigins)>,
    pub(super) completeness: BTreeMap<String, bool>,
    pub(super) keys_by_population: BTreeMap<String, BTreeSet<String>>,
    /// The entries of the snapshot's `relationships` member that passed
    /// checks 6.6 to 6.9 (FR-364).
    pub(super) extents: Vec<super::relationships::CheckedExtent>,
    /// The package facts the extent store is built from.
    facts: super::relationships::ModelFacts,
    /// The check-7 closure rooted at every declared population.
    population_reference_closures: BTreeMap<PopulationKey, Vec<PopulationKey>>,
    /// Each reference that named no object of this snapshot, with the wire
    /// population it named ([`References`]).
    unresolved: Vec<(String, ObjectReference)>,
    pub(super) clock_references: Vec<(String, ObjectReference)>,
    /// Each post-state integer admitted outside its declared range, in
    /// walk order.
    out_of_range: Vec<OutOfRange>,
    /// The FR-082 ceiling the package's type environment was admitted
    /// under, which a closure over widened declarations is admitted under
    /// too.
    ancestor_steps: u64,
    /// The contexts of the snapshot the clause reads (FR-106 "Behavior",
    /// "read contexts"), in document order: empty for a clause whose
    /// receiver is an object.
    read_contexts: Vec<ReadContext<'t>>,
}

/// One reference value in a field of a read context.
#[derive(Clone, Debug)]
struct ContextReference {
    field: String,
    population: String,
    key: String,
}

/// One context entry the clause reads, admitted by checks 6.10 to 6.12.
pub(super) struct ReadContext<'t> {
    /// The `machine` member as written.
    machine: String,
    /// Its position among the snapshot's `contexts` entries.
    entry: usize,
    /// The most-specific machine's effective identity.
    pub(super) effective: filament_exact::EffectiveId,
    attributes: Vec<(&'t str, FieldValue)>,
    field_origins: Vec<(FieldRef, ReferenceOrigins)>,
    /// The reference values of its fields, in effective field order.
    references: Vec<ContextReference>,
    /// Each post-state integer admitted outside its declared range.
    breaches: Vec<(FieldRef, RangeBreach)>,
}

impl<'t> PopulationValues<'t> {
    /// The populations a reference in a read context names, in field order:
    /// required by check 7, as a reference in an object field is.
    pub(super) fn read_context_populations(&self) -> Vec<String> {
        self.read_contexts
            .iter()
            .flat_map(|context| &context.references)
            .map(|reference| reference.population.clone())
            .collect()
    }

    /// FR-106 check 9's context rule: the snapshot holds exactly one read
    /// context. Gives it the observation-scoped reference an evaluator looks
    /// its fields up by (a context has no object identity, FSpec FR-208) and
    /// adds it to the objects of the observation.
    ///
    /// # Errors
    ///
    /// `invalid_model_binding`/`wrong-context` when the snapshot holds none,
    /// `invalid_runtime_input`/`duplicate-member` at a second.
    pub(super) fn attach_read_context(
        &mut self,
        machine: &str,
        snapshot: &DocumentRef,
        receiver: &DocumentRef,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ObjectReference, AdmissionFailure> {
        let mut read = std::mem::take(&mut self.read_contexts).into_iter();
        let Some(context) = read.next() else {
            return Err(refuse(
                admission_record(Code::InvalidModelBinding, "wrong-context")
                    .with("machine", machine.to_owned())
                    .with("document", snapshot.identity.clone()),
            ));
        };
        if let Some(second) = read.next() {
            return Err(refuse(
                admission_record(Code::InvalidRuntimeInput, "duplicate-member")
                    .with("machine", second.machine)
                    .with("document", snapshot.identity.clone())
                    .with("entry", second.entry.to_string()),
            ));
        }
        let object =
            ObjectId::construct(receiver.identity.clone(), bounds, storage).map_err(|stop| {
                match stop {
                    Stop::Semantic(_) => refuse(
                        admission_record(Code::InvalidRuntimeInput, "invalid-value")
                            .with("field", "identity"),
                    ),
                    stop => AdmissionFailure::Stopped(stop),
                }
            })?;
        // FSpec FR-208 "Context universe key": the universe of a
        // state-machine context is the model declaration node of the
        // most-specific machine; no node is added for it.
        let universe = UniverseId::construct(
            context_universe_key(&context.effective, bounds, storage)?,
            bounds,
            storage,
        )?;
        let reference =
            ObjectReference::construct(universe, context.effective, object, bounds, storage)?;
        self.context_origins.extend(
            context
                .field_origins
                .into_iter()
                .map(|(field, origins)| (reference.clone(), field, origins)),
        );
        self.out_of_range.extend(
            context
                .breaches
                .into_iter()
                .map(|(field, breach)| OutOfRange {
                    object: reference.clone(),
                    field,
                    index: breach.index,
                    range: breach.range,
                    observed: breach.observed,
                    steps: breach.steps,
                }),
        );
        self.objects.push((reference.clone(), context.attributes));
        Ok(reference)
    }
}

impl PopulationValues<'_> {
    /// The populations that list an object equal to one of `references`
    /// (FR-098 step 3: the populations an argument's reference key names),
    /// in the document's population order.
    pub(super) fn populations_holding(&self, references: &[ObjectReference]) -> Vec<String> {
        let mut held: Vec<String> = Vec::new();
        for ((object, _), population) in self.objects.iter().zip(&self.holders) {
            if references.contains(object) && !held.contains(population) {
                held.push(population.clone());
            }
        }
        held
    }
}

/// FR-106 check 6: admit every population's every object's every field, in
/// document order. `types` is the checked package's own effective attribute
/// set (`CheckedGraph::scope().types()`); `views` are the re-derived domain
/// package views (population declarations and identity strings, `EffectiveId`
/// conformance). The object and value ceilings (FR-106 Inputs) are not
/// charged here: the read charged them as it walked the document
/// (FR-261 B4).
/// The `invalid_runtime_input`/`invalid-value` record of the first of
/// `unit_bounds` on the member `member` that the supplied `value` violates (FSpec
/// FR-154 "Unit bounds"): naming the constraint, its keyword and bound, at
/// the path to the violating quantity.
pub(super) fn unit_bound_refusal(
    unit_bounds: &[crate::model::state::MemberBound],
    member: &DeclarationKey,
    value: &Value,
    types: &TypeEnvironment,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<AdmissionRecord>, Stop> {
    for bound in unit_bounds.iter().filter(|bound| &bound.member == member) {
        let Some(path) = bound.violation(value, types, bounds, storage)? else {
            continue;
        };
        let mut record = admission_record(Code::InvalidRuntimeInput, "invalid-value")
            .with("constraint", bound.constraint.node.clone())
            .with("keyword", bound.keyword())
            .with("bound", bound.canonical_bound(bounds, storage)?);
        record.path = path;
        return Ok(Some(record));
    }
    Ok(None)
}

/// Escape one JSON Pointer segment.
fn json_pointer_segment(segment: &str) -> String {
    segment.replace('~', "~0").replace('/', "~1")
}

/// The typed steps below a field value, each written the way the document
/// spells it, so a pointer folded from them resolves to the failing member
/// (FR-663; FR-106 nested path): a collection tag before an element index,
/// `present` for an option's value, and `record` then `fields` before a
/// record's field name. Steps below a leaf (a magnitude, a payload member)
/// are already document members and stay as they are.
fn document_spelling(mut form: RawForm<'_>, steps: &[PathStep]) -> Vec<PathStep> {
    let mut spelled = Vec::with_capacity(steps.len() * 2);
    for step in steps {
        match (form, step) {
            (RawForm::Present(inner), PathStep::OptionValue) => {
                spelled.push(PathStep::Field("present".to_owned()));
                form = inner.form();
            }
            (RawForm::Collection(kind, items), PathStep::Index(index)) => {
                spelled.push(PathStep::Field(collection_tag(kind).to_owned()));
                spelled.push(PathStep::Index(*index));
                form = items
                    .iter()
                    .nth(*index)
                    .map_or(RawForm::NonObject, RawValue::form);
            }
            (RawForm::Tuple(tuple), PathStep::Index(index)) => {
                spelled.push(PathStep::Field("tuple".to_owned()));
                spelled.push(PathStep::Field("components".to_owned()));
                spelled.push(PathStep::Index(*index));
                form = tuple
                    .components()
                    .and_then(|items| items.iter().nth(*index))
                    .map_or(RawForm::NonObject, RawValue::form);
            }
            (RawForm::Variant(variant), PathStep::Index(index)) => {
                spelled.push(PathStep::Field("variant".to_owned()));
                spelled.push(PathStep::Field("components".to_owned()));
                spelled.push(PathStep::Index(*index));
                form = variant
                    .components()
                    .and_then(|items| items.iter().nth(*index))
                    .map_or(RawForm::NonObject, RawValue::form);
            }
            (RawForm::Record(record), PathStep::Field(name)) => {
                spelled.push(PathStep::Field("record".to_owned()));
                spelled.push(PathStep::Field("fields".to_owned()));
                // A missing member keeps its name; FR-663 locates it at
                // the `fields` object (the replay pointer drops it).
                spelled.push(step.clone());
                form = record
                    .fields()
                    .find(|(own, _)| own == name)
                    .map_or(RawForm::NonObject, |(_, value)| value.form());
            }
            _ => {
                spelled.push(step.clone());
                form = RawForm::NonObject;
            }
        }
    }
    spelled
}

/// The steps below a snapshot field of a refusal raised inside its value, as
/// the document spells them and ending at the failing member (FR-663). A
/// missing member is absent from the document, so its pointer stays at the
/// containing object.
#[ix_trace_rs::string_edge]
fn refusal_steps(form: RawForm<'_>, record: &AdmissionRecord) -> Vec<PathStep> {
    let mut steps = document_spelling(form, &record.path);
    let missing = record.catalog.cause() == "missing-member";
    if missing
        && record
            .fields
            .get("member")
            .is_some_and(|member| steps.last() == Some(&PathStep::Field(member.clone())))
    {
        // The typed path can name an absent member; the document pointer
        // must stop at the object containing it.
        steps.pop();
    }
    match record.fields.get("member") {
        Some(member) => {
            let named = PathStep::Field(member.clone());
            if !missing && steps.last() != Some(&named) {
                steps.push(named);
            }
        }
        // A record's missing field is named by the last typed step.
        None if missing => {
            steps.pop();
        }
        None => {}
    }
    steps
}

/// The RFC 6901 pointer suffix of document-spelled steps.
fn pointer_of(steps: &[PathStep]) -> String {
    steps.iter().fold(String::new(), |mut pointer, step| {
        match step {
            PathStep::Field(name) => {
                pointer.push('/');
                pointer.push_str(&json_pointer_segment(name));
            }
            PathStep::Index(index) => pointer.push_str(&format!("/{index}")),
            PathStep::OptionValue => {}
        }
        pointer
    })
}

/// The JSON pointer to an object's member in its source snapshot.
fn snapshot_member_path(population: usize, object: usize, member: &str) -> String {
    format!(
        "/populations/{population}/objects/{object}/{}",
        json_pointer_segment(member)
    )
}

/// The JSON pointer to an object's field value in its source snapshot.
/// The typed document steps to an object's field value in its snapshot.
fn snapshot_field_steps(population: usize, object: usize, field: &str) -> Vec<PathStep> {
    vec![
        PathStep::Field("populations".to_owned()),
        PathStep::Index(population),
        PathStep::Field("objects".to_owned()),
        PathStep::Index(object),
        PathStep::Field("fields".to_owned()),
        PathStep::Field(field.to_owned()),
    ]
}

fn snapshot_field_path(population: usize, object: usize, field: &str) -> String {
    format!(
        "/populations/{population}/objects/{object}/fields/{}",
        json_pointer_segment(field)
    )
}

#[implements("FR-125-AC-13")]
fn object_field_values_match(
    types: &TypeEnvironment,
    records: &RecordDeclarations<'_>,
    effective_type: &filament_exact::EffectiveId,
    left: &RawObject,
    right: &RawObject,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, Stop> {
    let Some(attributes) = types.attributes(effective_type.clone()) else {
        return Ok(false);
    };
    for attribute in attributes {
        let name = attribute.field().name();
        let (Some(left), Some(right)) = (
            raw_field(&left.fields, name),
            raw_field(&right.fields, name),
        ) else {
            return Ok(false);
        };
        if !left.equals_by(
            right,
            Some(attribute.field().value_type()),
            &|identity, field| record_field_type(records, identity, field),
            bounds,
            storage,
        )? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The positions a composite declaration's shape holds: a record's field
/// types, a tuple's positions, every union member's positions.
fn composite_positions(shape: &CompositeShape) -> Vec<&ValueType> {
    match shape {
        CompositeShape::Record(fields) => fields.iter().map(FieldDeclaration::value_type).collect(),
        CompositeShape::Tuple(positions) => positions.iter().collect(),
        CompositeShape::Union(members) => members
            .iter()
            .flat_map(|member| member.positions())
            .collect(),
    }
}

/// Whether an admitted value type contains a Clock reference, including a
/// reference nested in a composite, option, collection, or map value.
fn value_type_contains_clock(
    value_type: &ValueType,
    types: &TypeEnvironment,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, Stop> {
    let mut pending = vec![value_type];
    let mut visited_composites = BTreeSet::new();
    while let Some(value_type) = pending.pop() {
        bounds.poll()?;
        match value_type {
            ValueType::ClockReference => return Ok(true),
            ValueType::Option(inner) => pending.push(inner),
            ValueType::Collection(collection) => pending.push(collection.element()),
            ValueType::Map(map) => {
                pending.push(map.key());
                pending.push(map.values());
            }
            ValueType::Composite(key) if visited_composites.insert(key.clone()) => {
                if let Some(composite) = types.composite(key, bounds, storage)? {
                    pending.extend(composite_positions(composite.shape()));
                }
            }
            ValueType::Reference(target)
                if crate::model::clock_reference::is_clock_type(target) =>
            {
                return Ok(true);
            }
            ValueType::Boolean
            | ValueType::Integer
            | ValueType::Int(_)
            | ValueType::Rational(_)
            | ValueType::Decimal(_)
            | ValueType::Float(_)
            | ValueType::Quantity(_)
            | ValueType::CarriedQuantity(_)
            | ValueType::Text(_)
            | ValueType::String
            | ValueType::Bytes
            | ValueType::JsonObject
            | ValueType::Uuid
            | ValueType::Timestamp
            | ValueType::Enum(_)
            | ValueType::BoundedQuantity(_)
            | ValueType::Reference(_)
            | ValueType::Population(_)
            | ValueType::Composite(_) => {}
        }
    }
    Ok(false)
}

/// Whether a value type contributes data to tuple/union `components`.
/// Clock places and wrappers containing only clock places have no wire value;
/// a composite with any data position does.
fn value_type_has_data(
    value_type: &ValueType,
    types: &TypeEnvironment,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, Stop> {
    let mut pending = vec![value_type];
    let mut visited = BTreeSet::new();
    while let Some(value_type) = pending.pop() {
        bounds.poll()?;
        match value_type {
            ValueType::ClockReference => {}
            ValueType::Reference(target)
                if crate::model::clock_reference::is_clock_type(target) => {}
            ValueType::Option(inner) => pending.push(inner),
            ValueType::Collection(collection) => pending.push(collection.element()),
            ValueType::Map(map) => {
                pending.push(map.key());
                pending.push(map.values());
            }
            ValueType::Composite(key) if visited.insert(key.clone()) => {
                let Some(composite) = types.composite(key, bounds, storage)? else {
                    continue;
                };
                match composite.shape() {
                    // The active case name is data even when it has no payload.
                    CompositeShape::Union(_) => return Ok(true),
                    shape => pending.extend(composite_positions(shape)),
                }
            }
            _ => return Ok(true),
        }
    }
    Ok(false)
}

/// The positions of `positions` that carry wire data
/// ([`value_type_has_data`]), in order.
fn data_positions<'p>(
    positions: &'p [ValueType],
    types: &TypeEnvironment,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<&'p ValueType>, Stop> {
    let mut data = Vec::with_capacity(positions.len());
    for position in positions {
        if value_type_has_data(position, types, bounds, storage)? {
            data.push(position);
        }
    }
    Ok(data)
}

/// A type owns a Clock when it has a declared clock place or one of its
/// effective fields can carry a Clock reference.
fn object_type_owns_clock(
    views: &[ModelView],
    types: &TypeEnvironment,
    effective_type: &filament_exact::EffectiveId,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, Stop> {
    for view in views {
        let Some(declarations) = view.clock_declarations.as_ref() else {
            continue;
        };
        for (_, place) in declarations.run_places() {
            if types.conforms(effective_type, &place.owner, bounds, storage)? {
                return Ok(true);
            }
        }
    }
    let Some(attributes) = types.attributes(effective_type.clone()) else {
        return Ok(false);
    };
    for attribute in attributes {
        if value_type_contains_clock(attribute.field().value_type(), types, bounds, storage)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn population_qualified_identity_refusal(
    population: &str,
    other_population: &str,
    object: &str,
    population_index: usize,
) -> AdmissionFailure {
    refuse(
        admission_record(Code::UnknownRequiredFeature, "unsupported-feature")
            .with("reason", "population-qualified-object-identity")
            .with("population", population.to_owned())
            .with("other_population", other_population.to_owned())
            .with("object", object.to_owned())
            .with("path", format!("/populations/{population_index}"))
            .at(vec![
                filament_semantic_value::admission::PathStep::Field("populations".to_owned()),
                filament_semantic_value::admission::PathStep::Index(population_index),
            ]),
    )
}

#[implements("FR-663-AC-5")]
#[implements("FR-106-AC-3")]
pub(super) fn admit_population_values<'t>(
    views: &[ModelView],
    types: &'t TypeEnvironment,
    snapshot: &SnapshotDocument,
    document: &DocumentRef,
    read_machine: Option<filament_exact::EffectiveId>,
    range: PostStateRange,
    ancestor_steps: u64,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<PopulationValues<'t>, AdmissionFailure> {
    admit_population_values_with_clock_shapes(
        views,
        types,
        snapshot,
        document,
        read_machine,
        range,
        ancestor_steps,
        &[],
        None,
        bounds,
        storage,
    )
}

/// [`admit_population_values`] for a clause whose body reads only the members
/// in `read_members`: an object that lacks a declared member the clause never
/// reads is still admitted, without that member. `None` reads every member.
#[implements("FR-106-AC-3")]
pub(super) fn admit_population_values_reading<'t>(
    views: &[ModelView],
    types: &'t TypeEnvironment,
    snapshot: &SnapshotDocument,
    document: &DocumentRef,
    read_machine: Option<filament_exact::EffectiveId>,
    range: PostStateRange,
    ancestor_steps: u64,
    read_members: Option<&BTreeSet<String>>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<PopulationValues<'t>, AdmissionFailure> {
    admit_population_values_with_clock_shapes(
        views,
        types,
        snapshot,
        document,
        read_machine,
        range,
        ancestor_steps,
        &[],
        read_members,
        bounds,
        storage,
    )
}

#[implements("FR-106-AC-84", "FR-230-AC-67")]
fn admit_population_values_with_clock_shapes<'t>(
    views: &[ModelView],
    types: &'t TypeEnvironment,
    snapshot: &SnapshotDocument,
    document: &DocumentRef,
    read_machine: Option<filament_exact::EffectiveId>,
    range: PostStateRange,
    ancestor_steps: u64,
    clock_shapes: &[super::ClockSnapshotShape<'_>],
    read_members: Option<&BTreeSet<String>>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<PopulationValues<'t>, AdmissionFailure> {
    let populations = &snapshot.populations[..];
    let mut objects: Vec<(ObjectReference, Vec<(&str, FieldValue)>)> = Vec::new();
    let mut clock_sizes = BTreeMap::new();
    let mut holders: Vec<String> = Vec::new();
    let mut field_origins = Vec::new();
    let mut listed = super::relationships::Listed::new();
    let mut completeness = BTreeMap::new();
    let mut keys_by_population: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut object_owners: BTreeMap<(filament_exact::EffectiveId, String), (String, usize, usize)> =
        BTreeMap::new();
    let records = record_declarations(views, types, bounds, storage)?;
    let mut references = References::over(views, types, populations, bounds, storage)?;
    references.document = Some(document.identity.clone());
    let mut out_of_range: Vec<OutOfRange> = Vec::new();
    // FSpec FR-154 "Unit bounds": a supplied value that violates a bound
    // refuses; a post-state one is the successor's, which records it.
    let unit_bounds = match range {
        PostStateRange::Refuse => crate::model::state::member_bounds(views),
        PostStateRange::Witness => Vec::new(),
    };

    for (population_index, entry) in populations.iter().enumerate() {
        completeness.insert(entry.population.clone(), entry.complete);
        let Some((population_view, population_info)) = find_population(views, &entry.population)
        else {
            return Err(refuse(
                admission_record(Code::InvalidRuntimeInput, "wrong-role-mapping")
                    .with("population", entry.population.clone()),
            ));
        };
        let holder_population = references
            .population_nodes
            .get(&entry.population)
            .cloned()
            .ok_or_else(|| fault("listed-population-has-declared-origin"))?;
        let seen = keys_by_population
            .entry(entry.population.clone())
            .or_default();
        for (object_index, object) in entry.objects.iter().enumerate() {
            // 6.1: type/population membership, before anything else in this
            // check (SR-750 FND-005 round 2's own numbered order).
            let Some((_, object_key)) = find_declaration(views, object.type_identity.as_str())
            else {
                return Err(refuse(
                    admission_record(Code::InvalidRuntimeInput, "wrong-role-mapping")
                        .with("object", object.key.clone()),
                ));
            };
            // A reached `ancestor_steps` ceiling is the stage's limit
            // outcome, never a "does not conform" verdict.
            let mut covered = false;
            for member in &population_info.member_types {
                match population_view.view.model_index().conforms(
                    &object_key,
                    member,
                    ancestor_steps,
                    fsl_foundation::Setting::ModelAncestorSteps,
                ) {
                    Ok(true) => {
                        covered = true;
                        break;
                    }
                    Ok(false) => {}
                    Err(refusal) => {
                        return Err(match refusal.cause.stop_record() {
                            Some(denial) => super::caller_budget_refusal(&denial),
                            None => fault("conformance-walk-refused"),
                        });
                    }
                }
            }
            if !covered {
                return Err(refuse(
                    admission_record(Code::InvalidRuntimeInput, "wrong-role-mapping")
                        .with("object", object.key.clone()),
                ));
            }
            // D05: an object whose type is abstract is no direct instance.
            if population_view.view.model_index().is_abstract(&object_key) {
                return Err(refuse(
                    admission_record(Code::InvalidRuntimeInput, "abstract-instance")
                        .with("object", object.key.clone()),
                ));
            }
            let effective_type = population_view
                .view
                .type_identities()
                .get(&object_key)
                .ok_or_else(|| fault("object-type-has-no-effective-id"))?
                .clone();

            // FR-533 "Observation admission": an environment that declares
            // no attributes for this type (the bare route's, when the
            // package's declaration projection omitted it) is an unmet
            // type representation, not a fault.
            let Some(declared) = types.attributes(effective_type.clone()) else {
                return Err(refuse(
                    admission_record(Code::UnknownRequiredFeature, "unsupported-feature")
                        .with("reason", "missing-type-representation"),
                ));
            };
            // 6.2: a set/bag/ordered-set field of a population (not a value).
            if let Some(field) = population_collection_field(declared) {
                return Err(refuse(
                    admission_record(Code::UnknownRequiredFeature, "unsupported-feature")
                        .with("feature", "Population")
                        .with("field", field),
                ));
            }
            // 6.3: every repeated object identity has the standard's
            // duplicate-object refusal, independent of the later object's
            // type or field contents. Check 6.1 has already admitted its
            // population/type mapping.
            let is_duplicate = !seen.insert(object.key.clone());
            if is_duplicate {
                return Err(refuse(
                    admission_record(Code::DuplicateObject, "duplicate-identity")
                        .with("object", object.key.clone())
                        .with("population", entry.population.clone())
                        .with("field", "key")
                        .with(
                            "path",
                            snapshot_member_path(population_index, object_index, "key"),
                        ),
                ));
            }
            // The shared object closure is keyed by declared type and local
            // key. Retain the first row's position so a same-key occurrence
            // can be compared after its field values have been admitted.
            let mut duplicate_owner = None;
            if !object.key.is_empty() {
                let owner_identity = (effective_type.clone(), object.key.clone());
                if let Some((other_population, owner_population_index, owner_object_index)) =
                    object_owners.get(&owner_identity)
                {
                    if other_population != &entry.population {
                        if object_type_owns_clock(views, types, &effective_type, bounds, storage)? {
                            return Err(population_qualified_identity_refusal(
                                &entry.population,
                                other_population,
                                &object.key,
                                population_index,
                            ));
                        }
                        duplicate_owner = Some((*owner_population_index, *owner_object_index));
                    }
                } else {
                    object_owners.insert(
                        owner_identity,
                        (entry.population.clone(), population_index, object_index),
                    );
                }
            }
            // 6.4: a declared field missing (`missing-member`), then an
            // undeclared field present (`unknown-member`), in the order
            // FR-106 lists them -- both before any 6.5 value check.
            let mut selected_maps = Vec::new();
            for shape in clock_shapes {
                use filament_checked::model::timed::ClockPlaceStep;
                let [ClockPlaceStep::Field(name), ClockPlaceStep::Slot(slot)] = shape.path else {
                    continue;
                };
                if slot.is_map() && types.conforms(&effective_type, shape.owner, bounds, storage)? {
                    selected_maps.push(name.as_str());
                }
            }
            // An optional member the clause never reads may be left out: the
            // object is admitted with it absent.
            let may_be_left_out = |name: &str| {
                read_members.is_some_and(|read| !read.contains(name))
                    && declared.iter().any(|attribute| {
                        attribute.field().name() == name
                            && attribute.field().presence() == filament_exact::Presence::Optional
                    })
            };
            let missing: Vec<&str> = declared
                .iter()
                .map(|attribute| attribute.field().name())
                .chain(selected_maps)
                .filter(|name| raw_field(&object.fields, name).is_none())
                .filter(|name| !may_be_left_out(name))
                .collect();
            if let Some(&name) = missing.first() {
                return Err(refuse(
                    admission_record(Code::InvalidRuntimeInput, "missing-member")
                        .with("object", object.key.clone())
                        .with("population", entry.population.clone())
                        .with("member", name.to_owned())
                        .with("field", name.to_owned())
                        .with("missing", missing.join(", "))
                        .with(
                            "path",
                            snapshot_field_path(population_index, object_index, name),
                        )
                        .at(vec![
                            filament_semantic_value::admission::PathStep::Field(
                                "populations".to_owned(),
                            ),
                            filament_semantic_value::admission::PathStep::Index(population_index),
                            filament_semantic_value::admission::PathStep::Field(
                                "objects".to_owned(),
                            ),
                            filament_semantic_value::admission::PathStep::Index(object_index),
                            filament_semantic_value::admission::PathStep::Field(
                                "fields".to_owned(),
                            ),
                            filament_semantic_value::admission::PathStep::Field(name.to_owned()),
                        ]),
                ));
            }
            for (name, _) in &object.fields {
                if !declared
                    .iter()
                    .any(|attribute| attribute.field().name() == name)
                {
                    // FR-056-AC-43: a value for a field declared with no
                    // checked type is refused unread, not as unknown.
                    if let Some(record) = untyped_member_record(
                        population_view.view.domain_package(),
                        &object_key,
                        name,
                        UntypedSlot::Field,
                    ) {
                        return Err(refuse(
                            record
                                .with("object", object.key.clone())
                                .with("population", entry.population.clone())
                                .with("field", name.clone())
                                .with(
                                    "path",
                                    snapshot_field_path(population_index, object_index, name),
                                ),
                        ));
                    }
                    return Err(refuse(
                        admission_record(Code::InvalidRuntimeInput, "unknown-member")
                            .with("object", object.key.clone())
                            .with("population", entry.population.clone())
                            .with("member", name.clone())
                            .with("field", name.clone())
                            .with(
                                "path",
                                snapshot_field_path(population_index, object_index, name),
                            )
                            .at(vec![
                                filament_semantic_value::admission::PathStep::Field(
                                    "populations".to_owned(),
                                ),
                                filament_semantic_value::admission::PathStep::Index(
                                    population_index,
                                ),
                                filament_semantic_value::admission::PathStep::Field(
                                    "objects".to_owned(),
                                ),
                                filament_semantic_value::admission::PathStep::Index(object_index),
                                filament_semantic_value::admission::PathStep::Field(
                                    "fields".to_owned(),
                                ),
                                filament_semantic_value::admission::PathStep::Field(name.clone()),
                            ]),
                    ));
                }
            }
            // 6.5: value checks, per declared field, in declared order.
            let mut attributes: Vec<(&str, FieldValue)> = Vec::with_capacity(declared.len());
            let mut breaches: Vec<(FieldRef, RangeBreach)> = Vec::new();
            for attribute in declared {
                let name = attribute.field().name();
                let value_type = attribute.field().value_type();
                let presence = attribute.field().presence();
                // 6.4 above already confirmed every declared field has a
                // raw value here.
                let Some(raw) = raw_field(&object.fields, name) else {
                    // Check 6.4 let this optional member go: the clause never
                    // reads it.
                    if may_be_left_out(name) {
                        attributes.push((name, FieldValue::Absent));
                        continue;
                    }
                    return Err(fault("declared-field-missing-after-check-6-4"));
                };
                if !object_field_kind_matches(raw.form(), value_type, presence) {
                    return Err(refuse(
                        admission_record(Code::InvalidRuntimeInput, "wrong-value-kind")
                            .with("object", object.key.clone())
                            .with("population", entry.population.clone())
                            .with("field", name.to_owned())
                            .with(
                                "path",
                                snapshot_field_path(population_index, object_index, name),
                            )
                            .at(snapshot_field_steps(population_index, object_index, name)),
                    ));
                }
                let mut found = Vec::new();
                let witness = match range {
                    PostStateRange::Witness => Some(&mut found),
                    PostStateRange::Refuse => None,
                };
                let mut captures = Vec::new();
                for selected in clock_shapes {
                    if types.conforms(&effective_type, selected.owner, bounds, storage)? {
                        captures.extend(clock_size::Capture::new(selected, name));
                    }
                }
                let field_value = admit_value(
                    &mut references,
                    raw.form(),
                    value_type,
                    presence,
                    witness,
                    &mut captures,
                )
                .map_err(|failure| {
                    failure.into_failure(|record| {
                        let field_path = snapshot_field_path(population_index, object_index, name);
                        // The typed steps are the snapshot field's steps followed by
                        // the kernel's steps within the value (FR-106: no rendering
                        // of the shared path); the document-spelled pointer is the
                        // `path` member.
                        let refusal_path = format!(
                            "{field_path}{}",
                            pointer_of(&refusal_steps(raw.form(), &record))
                        );
                        let mut steps = snapshot_field_steps(population_index, object_index, name);
                        steps.extend(record.path.iter().cloned());
                        let field = if captures.is_empty() {
                            name.to_owned()
                        } else {
                            record
                                .fields
                                .get("field")
                                .cloned()
                                .unwrap_or_else(|| name.to_owned())
                        };
                        refuse(
                            record
                                .with("object", object.key.clone())
                                .with("population", entry.population.clone())
                                .with("field", field)
                                .with("path", refusal_path)
                                .at(steps),
                        )
                    })
                })?;
                for capture in captures {
                    if let Some(shape) =
                        capture.finish(&field_value, references.bounds, references.storage)?
                    {
                        clock_sizes
                            .entry(objects.len())
                            .or_insert_with(Vec::new)
                            .push(shape);
                    }
                }
                let origins = references.take_origins();
                if !origins.is_empty() {
                    field_origins.push((
                        holder_population.clone(),
                        object.key.clone(),
                        attribute.identity(),
                        origins,
                    ));
                }
                if let (false, FieldValue::Present(value)) = (unit_bounds.is_empty(), &field_value)
                {
                    let key = super::initial::field_key(views, attribute)?;
                    if let Some(record) =
                        unit_bound_refusal(&unit_bounds, &key, value, types, bounds, storage)?
                    {
                        return Err(refuse(
                            record
                                .with("object", object.key.clone())
                                .with("population", entry.population.clone())
                                .with("field", name.to_owned())
                                .with(
                                    "path",
                                    snapshot_field_path(population_index, object_index, name),
                                )
                                .at(snapshot_field_steps(population_index, object_index, name)),
                        ));
                    }
                }
                breaches.extend(
                    found
                        .into_iter()
                        .map(|breach| (attribute.identity(), breach)),
                );
                attributes.push((name, field_value));
            }

            if let Some((owner_population_index, owner_object_index)) = duplicate_owner {
                let Some(owner_object) = populations
                    .get(owner_population_index)
                    .and_then(|population| population.objects.get(owner_object_index))
                else {
                    return Err(fault("population-identity-owner-already-admitted"));
                };
                if !object_field_values_match(
                    types,
                    &records,
                    &effective_type,
                    owner_object,
                    object,
                    bounds,
                    storage,
                )? {
                    let Some((other_population, _, _)) =
                        object_owners.get(&(effective_type.clone(), object.key.clone()))
                    else {
                        return Err(fault("population-identity-owner-retained"));
                    };
                    return Err(population_qualified_identity_refusal(
                        &entry.population,
                        other_population,
                        &object.key,
                        population_index,
                    ));
                }
            }

            // `object_reference` already refuses an empty key with FR-106's
            // own `invalid-value` (SR-750 FND-004 round 2): propagated
            // directly, never re-mapped to a `Fault`.
            let reference = object_reference(views, effective_type, &object.key, bounds, storage)?;
            // FR-125: one object reference may be a member of several
            // populations. Preserve each population's membership row; the
            // shared reference and key identify the same object in them.
            if !listed.contains_key(&entry.population) {
                listed.insert(entry.population.clone(), BTreeMap::new());
            }
            if let Some(objects) = listed.get_mut(&entry.population) {
                objects.insert(object.key.clone(), reference.clone());
            }
            out_of_range.extend(breaches.into_iter().map(|(field, breach)| OutOfRange {
                object: reference.clone(),
                field,
                index: breach.index,
                range: breach.range,
                observed: breach.observed,
                steps: breach.steps,
            }));
            holders.push(entry.population.clone());
            objects.push((reference, attributes));
        }
    }

    // 6.6 to 6.9: the `relationships` entries, after the last object.
    let facts = super::relationships::model_facts(views, types, bounds, storage)?;
    let extents = super::relationships::check_entries(
        types,
        &facts,
        &snapshot.relationships,
        &listed,
        bounds,
        storage,
    )?;

    // 6.10 to 6.12: the `contexts` entries, after the last relationship.
    let read_contexts = admit_contexts(
        views,
        types,
        snapshot,
        document,
        read_machine,
        range,
        &mut references,
        bounds,
        storage,
    )?;

    let population_reference_closures = population_reference_closures(snapshot, &facts, &extents);
    Ok(PopulationValues {
        objects,
        clock_sizes,
        holders,
        field_origins,
        context_origins: Vec::new(),
        completeness,
        keys_by_population,
        extents,
        facts,
        population_reference_closures,
        unresolved: references.unresolved,
        clock_references: references.clock_references,
        out_of_range,
        ancestor_steps,
        read_contexts,
    })
}

/// Whether the declaration `key` of `view` is a state machine (FR-208).
fn is_state_machine(view: &ModelView, key: &DeclarationKey) -> bool {
    view.view.domain_package().records.iter().any(|record| {
        matches!(
            record,
            crate::model::domain_package::DomainPackageRecord::StateMachine(machine)
                if machine.key == *key
        )
    })
}

/// FR-106 checks 6.10 to 6.12 over a snapshot's `contexts`, entry by entry in
/// document order. Every entry is validated, whichever machine it is of;
/// those whose machine is `read_machine` or specializes it are the read
/// contexts the clause evaluates over, and are returned.
#[implements("FR-106-AC-87")]
#[implements("FR-106-AC-44")]
#[implements("FR-663-AC-6")]
fn admit_contexts<'t>(
    views: &[ModelView],
    types: &'t TypeEnvironment,
    snapshot: &SnapshotDocument,
    document: &DocumentRef,
    read_machine: Option<filament_exact::EffectiveId>,
    range: PostStateRange,
    references: &mut References<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<ReadContext<'t>>, AdmissionFailure> {
    // Every refusal of checks 6.10 to 6.12 names the snapshot and the entry.
    let named = |record: AdmissionRecord, entry: usize| {
        refuse(
            record
                .with("document", document.identity.clone())
                .with("entry", entry.to_string()),
        )
    };
    let entries = match &snapshot.contexts {
        RawContexts::Absent => return Ok(Vec::new()),
        // A current observation names no invocation, so it holds no context.
        _ if snapshot.observation == ObservationRole::Current => {
            return Err(refuse(
                admission_record(Code::InvalidRuntimeInput, "unknown-member")
                    .with("document", document.identity.clone())
                    .with("field", "contexts")
                    .with("path", "/contexts"),
            ));
        }
        RawContexts::Malformed(record) => {
            return Err(refuse(
                record.clone().with("document", document.identity.clone()),
            ));
        }
        RawContexts::Entries(entries) => entries,
    };
    // A unit bound on a context field is checked as on an object field; a post
    // value under `PostStateRange::Witness` is the successor's.
    let unit_bounds = match range {
        PostStateRange::Refuse => crate::model::state::member_bounds(views),
        PostStateRange::Witness => Vec::new(),
    };
    let mut machines: Vec<&str> = Vec::new();
    let mut read = Vec::new();
    for (entry, raw) in entries.iter().enumerate() {
        // 6.10: the entry's shape.
        let context = raw
            .0
            .as_ref()
            .map_err(|record| named(record.clone(), entry))?;
        // 6.11: the machine, and one context per machine.
        let machine = context.machine.as_str();
        let Some((view, key)) =
            find_declaration(views, machine).filter(|(view, key)| is_state_machine(view, key))
        else {
            return Err(named(
                admission_record(Code::InvalidRuntimeInput, "wrong-role-mapping")
                    .with("machine", machine.to_owned()),
                entry,
            ));
        };
        if machines.contains(&machine) {
            return Err(named(
                admission_record(Code::InvalidRuntimeInput, "duplicate-member")
                    .with("machine", machine.to_owned()),
                entry,
            ));
        }
        machines.push(machine);
        let effective = view
            .view
            .type_identities()
            .get(&key)
            .ok_or_else(|| fault("context-machine-has-no-effective-id"))?
            .clone();
        let declared = types
            .attributes(effective.clone())
            .ok_or_else(|| fault("context-machine-has-no-checked-attributes"))?;
        // 6.12: the fields, in the machine's exposed effective order.
        if let Some(field) = population_collection_field(declared) {
            return Err(named(
                admission_record(Code::UnknownRequiredFeature, "unsupported-feature")
                    .with("feature", "Population")
                    .with("machine", machine.to_owned())
                    .with("field", field),
                entry,
            ));
        }
        let missing: Vec<&str> = declared
            .iter()
            .map(|attribute| attribute.field().name())
            .filter(|name| raw_field(&context.fields, name).is_none())
            .collect();
        if let Some(&name) = missing.first() {
            return Err(named(
                admission_record(Code::InvalidRuntimeInput, "missing-member")
                    .with("machine", machine.to_owned())
                    .with("member", name.to_owned())
                    .with("field", name.to_owned())
                    .with("missing", missing.join(", "))
                    .with("path", context_field_path(entry, name)),
                entry,
            ));
        }
        for (name, _) in &context.fields {
            if !declared
                .iter()
                .any(|attribute| attribute.field().name() == name)
            {
                return Err(named(
                    admission_record(Code::InvalidRuntimeInput, "unknown-member")
                        .with("machine", machine.to_owned())
                        .with("member", name.clone())
                        .with("field", name.clone())
                        .with("path", context_field_path(entry, name)),
                    entry,
                ));
            }
        }
        let mut attributes = Vec::with_capacity(declared.len());
        let mut field_origins = Vec::new();
        let mut breaches = Vec::new();
        let mut context_references = Vec::new();
        for attribute in declared {
            let name = attribute.field().name();
            let value_type = attribute.field().value_type();
            let presence = attribute.field().presence();
            let raw = raw_field(&context.fields, name)
                .ok_or_else(|| fault("context-field-missing-after-check"))?;
            if !object_field_kind_matches(raw.form(), value_type, presence) {
                return Err(named(
                    admission_record(Code::InvalidRuntimeInput, "wrong-value-kind")
                        .with("machine", machine.to_owned())
                        .with("field", name.to_owned())
                        .with("path", context_field_path(entry, name)),
                    entry,
                ));
            }
            let mut found = Vec::new();
            let witness = match range {
                PostStateRange::Witness => Some(&mut found),
                PostStateRange::Refuse => None,
            };
            let value = admit_object_field(references, raw, value_type, presence, witness)
                .map_err(|failure| {
                    failure.into_failure(|record| {
                        let path = format!(
                            "{}{}",
                            context_field_path(entry, name),
                            pointer_of(&refusal_steps(raw.form(), &record))
                        );
                        named(
                            record
                                .with("machine", machine.to_owned())
                                .with("field", name.to_owned())
                                .with("path", path),
                            entry,
                        )
                    })
                })?;
            if let (false, FieldValue::Present(value)) = (unit_bounds.is_empty(), &value) {
                let key = super::initial::field_key(views, attribute)?;
                if let Some(record) =
                    unit_bound_refusal(&unit_bounds, &key, value, types, bounds, storage)?
                {
                    return Err(named(
                        record
                            .with("machine", machine.to_owned())
                            .with("field", name.to_owned())
                            .with("path", context_field_path(entry, name)),
                        entry,
                    ));
                }
            }
            let origins = references.take_origins();
            if !origins.is_empty() {
                field_origins.push((attribute.identity(), origins));
            }
            breaches.extend(
                found
                    .into_iter()
                    .map(|breach| (attribute.identity(), breach)),
            );
            let mut found_references = Vec::new();
            collect_object_references(
                raw,
                value_type,
                references.views,
                types,
                &mut references.record_keys,
                &mut found_references,
                bounds,
                storage,
            )?;
            context_references.extend(found_references.into_iter().map(|(population, key)| {
                ContextReference {
                    field: name.to_owned(),
                    population,
                    key,
                }
            }));
            attributes.push((name, value));
        }
        let reads = match read_machine.as_ref() {
            Some(clause) => types.conforms(&effective, clause, bounds, storage)?,
            None => false,
        };
        if reads {
            read.push(ReadContext {
                machine: machine.to_owned(),
                entry,
                effective,
                attributes,
                field_origins,
                references: context_references,
                breaches,
            });
        }
    }
    Ok(read)
}

/// The RFC 6901 pointer to a context entry's field `field`, present or
/// absent (FR-663): the document spelling of the refusal's locus.
fn context_field_path(entry: usize, field: &str) -> String {
    format!("/contexts/{entry}/fields/{}", json_pointer_segment(field))
}

/// The RFC 6901 pointer to an invocation's parameter `name`, present or
/// absent: a parameter's nested typed steps hang below it exactly as a
/// snapshot field's do (FR-106-AC-15, FR-106-AC-21), and a missing one is
/// named as FR-106-AC-71 states.
#[implements("FR-106-AC-15")]
#[implements("FR-106-AC-21")]
#[implements("FR-106-AC-71")]
pub(super) fn parameter_path(name: &str) -> String {
    format!("/parameters/{}", json_pointer_segment(name))
}

/// The RFC 6901 pointer to an invocation's `result`.
pub(super) const RESULT_PATH: &str = "/result";

/// `record` as a refusal located at the invocation's `result`, or at
/// `below` it, a pointer within the result's value (FR-663).
fn refuse_result(record: AdmissionRecord, below: &str) -> AdmissionFailure {
    refuse(
        record
            .with("field", "result")
            .with("path", format!("{RESULT_PATH}{below}")),
    )
}

/// The read context of `snapshot` for a clause of the state machine `machine`
/// (FR-106 "Behavior": the entry whose `machine` is `machine` or specializes
/// it), with its most-specific machine. Decided from the entries' `machine`
/// member alone, so it is the context check 9 found once admission passed.
pub(super) fn read_context<'s>(
    views: &[ModelView],
    types: &TypeEnvironment,
    snapshot: &'s SnapshotDocument,
    machine: filament_exact::EffectiveId,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<(&'s RawContext, filament_exact::EffectiveId)>, Stop> {
    for (_, context) in snapshot.contexts.contexts() {
        let Some((view, key)) = find_declaration(views, &context.machine) else {
            continue;
        };
        let Some(effective) = view.view.type_identities().get(&key) else {
            continue;
        };
        if types.conforms(effective, &machine, bounds, storage)? {
            return Ok(Some((context, effective.clone())));
        }
    }
    Ok(None)
}

/// FR-106 check 8 over the reference values of the read contexts, in the
/// order given (`pre` before `post`): a reference naming a key absent from
/// its complete population refuses `dangling_reference`, naming the machine,
/// the field, the key and the population, in effective field order. The
/// population of a context reference that the snapshot does not list is left
/// to the object closure, as it is for an object field.
pub(super) fn check_context_closure(
    observations: &[&PopulationValues<'_>],
) -> Result<(), AdmissionFailure> {
    for values in observations {
        for context in &values.read_contexts {
            for reference in &context.references {
                if values.completeness.get(&reference.population).copied() != Some(true) {
                    continue;
                }
                let known = values
                    .keys_by_population
                    .get(&reference.population)
                    .is_some_and(|keys| keys.contains(&reference.key));
                if known {
                    continue;
                }
                return Err(refuse(
                    admission_record(
                        Code::DanglingReference,
                        "absent-target-in-complete-population",
                    )
                    .with("machine", context.machine.clone())
                    .with("field", reference.field.clone())
                    .with("population", reference.population.clone())
                    .with("object", reference.key.clone()),
                ));
            }
        }
    }
    Ok(())
}

/// FR-106's required populations from parameters: every population of the
/// package that a reference inside the raw value of one of `operation`'s
/// declared reference-valued parameters names, in declared parameter order
/// and then the value's walk order, once each. Read from the raw values
/// because check 7 runs before check 10 admits them. An undeclared or
/// non-reference parameter makes no population required: check 10 refuses
/// it. A reference naming no declared population is left out: check 10
/// refuses it `dangling_reference`.
pub(super) fn parameter_populations(
    views: &[ModelView],
    types: &TypeEnvironment,
    operation: &OperationDeclaration,
    parameters: &[(String, SnapshotValue)],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<String>, Stop> {
    let mut named = Vec::new();
    let mut records = None;
    for (name, value_type) in operation.parameters() {
        if !holds_references(value_type) {
            continue;
        }
        let Some(raw) = raw_field(parameters, name) else {
            continue;
        };
        let mut refs = Vec::new();
        collect_object_references(
            raw,
            value_type,
            views,
            types,
            &mut records,
            &mut refs,
            bounds,
            storage,
        )?;
        for (population, _) in refs {
            if !named.contains(&population) && find_population(views, &population).is_some() {
                named.push(population);
            }
        }
    }
    Ok(named)
}

/// Whether a value of `value_type` can hold an object reference: a
/// reference, or an option or collection of one.
fn holds_references(value_type: &filament_exact::ValueType) -> bool {
    // A loop down the option/collection chain: any depth, constant stack.
    let mut current = value_type;
    loop {
        match current {
            filament_exact::ValueType::Reference(_) => return true,
            filament_exact::ValueType::Option(inner) => current = inner,
            filament_exact::ValueType::Collection(collection) => current = collection.element(),
            filament_exact::ValueType::Map(map) => current = map.values(),
            filament_exact::ValueType::Boolean
            | filament_exact::ValueType::Integer
            | filament_exact::ValueType::Int(_)
            | filament_exact::ValueType::Rational(_)
            | filament_exact::ValueType::Decimal(_)
            | filament_exact::ValueType::Float(_)
            | filament_exact::ValueType::Quantity(_)
            | filament_exact::ValueType::BoundedQuantity(_)
            | filament_exact::ValueType::CarriedQuantity(_)
            | filament_exact::ValueType::Text(_)
            | filament_exact::ValueType::String
            | filament_exact::ValueType::Enum(_)
            | filament_exact::ValueType::Composite(_)
            // A clock-place reference names no object (FR-230-AC-71).
            | filament_exact::ValueType::ClockReference
            | filament_exact::ValueType::Population(_)
            | filament_exact::ValueType::Uuid
            | filament_exact::ValueType::Timestamp
            | filament_exact::ValueType::Bytes
            | filament_exact::ValueType::JsonObject => return false,
        }
    }
}

/// FR-106 check 7: a required population -- the population holding `self`,
/// and, repeatedly, every population a reference field of any object of a
/// required population names -- must be complete (FR-106's own recursive
/// definition). `self_population` is the population holding `self` for this
/// particular observation, when this observation must resolve `self` at all
/// (FR-106 check 9: always for the current snapshot and an invocation's pre
/// snapshot; only for a postcondition's post snapshot) -- `None` skips this
/// check's unconditional self-population requirement, never skipping it
/// entirely. `parameter_populations` are the declared populations a
/// reference-valued parameter names ([`parameter_populations`]): required
/// in the pre snapshot of an invocation or a `PreCall` selection, and
/// empty everywhere else.
pub(super) fn check_population_completeness(
    views: &[ModelView],
    types: &TypeEnvironment,
    populations: &[RawPopulation],
    completeness: &BTreeMap<String, bool>,
    self_population: Option<&str>,
    parameter_populations: &[String],
    extents: &[super::relationships::CheckedExtent],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), AdmissionFailure> {
    // Built from the wire-declared `reference.population` (SR-750 FND-001):
    // a dangling reference (whose target this call never admits into
    // `objects`) still makes its named population required, or check 8
    // below could never see it, and it still makes `self`'s own population
    // required even when `self` is never itself the target of any
    // reference (SR-750 FND-001, "self's population is never required at
    // all").
    let mut required: BTreeSet<String> = BTreeSet::new();
    if let Some(name) = self_population {
        required.insert(name.to_owned());
    }
    required.extend(parameter_populations.iter().cloned());
    let mut records = None;
    loop {
        let mut grew = false;
        for name in required.clone() {
            let Some(entry) = populations.iter().find(|entry| entry.population == name) else {
                continue;
            };
            for object in &entry.objects {
                let (view, key) = find_declaration(views, object.type_identity.as_str())
                    .ok_or_else(|| fault("admitted-object-declaration-missing"))?;
                let effective = view
                    .view
                    .type_identities()
                    .get(&key)
                    .ok_or_else(|| fault("admitted-object-type-missing"))?;
                let declared = types
                    .attributes(effective.clone())
                    .ok_or_else(|| fault("admitted-object-attributes-missing"))?;
                for (name, raw) in &object.fields {
                    let field = declared
                        .iter()
                        .find(|field| field.field().name() == name)
                        .ok_or_else(|| fault("admitted-object-field-missing"))?;
                    let mut refs = Vec::new();
                    collect_object_references(
                        raw,
                        field.field().value_type(),
                        views,
                        types,
                        &mut records,
                        &mut refs,
                        bounds,
                        storage,
                    )?;
                    for (population, _) in refs {
                        if required.insert(population) {
                            grew = true;
                        }
                    }
                }
            }
        }
        // An instance end makes the population of its other end required.
        grew |= super::relationships::extend_required(&mut required, extents);
        if !grew {
            break;
        }
    }
    // Report the first required-but-incomplete population, in the
    // document's own population order; `self`'s population and then each
    // parameter-named population, when the document never lists it, are
    // checked last (there is no document-order position for a population
    // the document never names).
    let mut walk_order: Vec<&str> = populations
        .iter()
        .map(|entry| entry.population.as_str())
        .collect();
    for name in self_population
        .into_iter()
        .chain(parameter_populations.iter().map(String::as_str))
    {
        if !walk_order.contains(&name) {
            walk_order.push(name);
        }
    }
    // A declared population only an instance end made required follows them
    // all (check 6.8 admitted only declared populations at instance ends).
    for name in super::relationships::end_populations(extents) {
        if required.contains(name) && !walk_order.contains(&name) {
            walk_order.push(name);
        }
    }
    // A declared population only a reference value made required, with no
    // row in the document, follows them all in identity order: it is a
    // missing row. A name no view declares is no population; check 8 settles
    // a reference into it.
    for name in &required {
        if !walk_order.contains(&name.as_str()) && find_population(views, name).is_some() {
            walk_order.push(name);
        }
    }
    // A required population with no row is a missing row
    // (`missing-required-artifact`, FSpec FR-153-AC-14); a listed row not
    // marked `complete` is an open extent (`incomplete-scope`). The first in
    // walk order is named, with the cause of its own kind.
    for name in walk_order
        .into_iter()
        .filter(|name| required.contains(*name))
    {
        let cause = match completeness.get(name) {
            Some(true) => continue,
            Some(false) => "incomplete-scope",
            None => "missing-required-artifact",
        };
        return Err(incomplete(
            admission_record(Code::IncompletePopulation, cause).with("population", name.to_owned()),
        ));
    }
    super::relationships::check_unlisted_ends(extents, completeness)
}

/// FR-106 check 8: closure, skipped over an incomplete population, over
/// every reference value of every object in document walk order (not gated
/// by "required": FR-106's own text names no such restriction for this
/// check, only for check 7's completeness requirement).
pub(super) fn check_population_closure(
    populations: &[RawPopulation],
    completeness: &BTreeMap<String, bool>,
    keys_by_population: &BTreeMap<String, BTreeSet<String>>,
    extents: &[super::relationships::CheckedExtent],
    clock_references: &[(String, ObjectReference)],
) -> Result<(), AdmissionFailure> {
    for entry in populations {
        for object in &entry.objects {
            for (_, raw) in &object.fields {
                let mut refs = Vec::new();
                collect_references(raw, &mut refs);
                for (population, key) in refs {
                    if clock_references
                        .iter()
                        .any(|(declared_population, reference)| {
                            declared_population == &population && reference.object().as_str() == key
                        })
                    {
                        continue;
                    }
                    if completeness.get(&population).copied() != Some(true) {
                        continue;
                    }
                    let known = keys_by_population
                        .get(&population)
                        .is_some_and(|keys| keys.contains(&key));
                    if known {
                        continue;
                    }
                    return Err(refuse(
                        admission_record(
                            Code::DanglingReference,
                            "absent-target-in-complete-population",
                        )
                        .with("population", population)
                        .with("object", key),
                    ));
                }
            }
        }
    }
    // After the `reference` values: the instance ends.
    super::relationships::check_dangling_ends(extents)
}

/// Builds the final [`AdmittedEnvironment`] from `values`, once checks 6, 7
/// and 8 have all passed for this observation.
pub(super) fn finish_populations(
    types: &TypeEnvironment,
    values: PopulationValues<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<AdmittedEnvironment, AdmissionFailure> {
    // The dangling targets check 8 tolerated: references naming no object
    // of this snapshot, into a population the snapshot lists as incomplete
    // (FR-106 check 7: "skip the dangling check over an incomplete
    // population"). A reference into a population the snapshot does not
    // list is not tolerated (SR-750 FND-019): every reference other than
    // the tolerated ones must name an admitted object, so the closure check
    // refuses it `dangling_reference`.
    let mut tolerated: Vec<ObjectReference> = values
        .unresolved
        .into_iter()
        .filter(|(population, _)| values.completeness.get(population).copied() == Some(false))
        .map(|(_, reference)| reference)
        .collect();
    tolerated.extend(
        values
            .clock_references
            .into_iter()
            .map(|(_, reference)| reference),
    );
    let out_of_range = values.out_of_range;
    // The closure admits each slot against its declared type, which an
    // out-of-range post-state integer breaks by definition. Such a closure
    // is built over the declarations with `Int[lo, hi]` widened to
    // `Integer`; evaluation still resolves fields through the checked
    // package's own `types`, and reads the exact slots.
    let widened;
    let closure_types = if out_of_range.is_empty() {
        types
    } else {
        widened = widen_ranges(types, values.ancestor_steps, bounds, storage)?;
        &widened
    };
    let population_provenance = values.facts.population_provenance(bounds, storage)?;
    let population_reference_closures = values.population_reference_closures.clone();
    let extents = super::relationships::build_extents(
        types,
        values.facts,
        &values.extents,
        &values.completeness,
        bounds,
        storage,
    )?;
    let population_sizes = values
        .keys_by_population
        .iter()
        .map(|(population, keys)| {
            (
                PopulationKey::decode(population.clone()),
                u64::try_from(keys.len()).unwrap_or(u64::MAX),
            )
        })
        .collect();
    let references: Vec<ObjectReference> = values
        .objects
        .iter()
        .map(|(reference, _)| reference.clone())
        .collect();
    // The objects each population lists, ascending, so a clause that names
    // a population can read it (FR-391 "Evaluation"). Every listed
    // population has an entry, so a complete population with no objects is
    // an empty domain.
    let mut members: BTreeMap<PopulationKey, Vec<ObjectReference>> = values
        .completeness
        .keys()
        .map(|population| (PopulationKey::decode(population.clone()), Vec::new()))
        .collect();
    for (holder, reference) in values.holders.iter().zip(&references) {
        members
            .entry(PopulationKey::decode(holder.clone()))
            .or_default()
            .push(reference.clone());
    }
    for listed in members.values_mut() {
        listed.sort();
    }
    // A native reference may be listed by several populations. Each
    // population retains its membership row below, while the object closure
    // stores the shared object once by (universe, type, key).
    let mut closure_objects = Vec::new();
    let mut closure_references = BTreeSet::new();
    for (reference, attributes) in values.objects {
        if closure_references.insert(reference.clone()) {
            // A widened environment declares widened collection and option
            // types, which a value of one carries.
            let attributes = if out_of_range.is_empty() {
                attributes
            } else {
                widen_attributes(attributes, bounds, storage)?
            };
            closure_objects.push((reference, attributes));
        }
    }
    let closure = ObjectClosure::new(closure_types, closure_objects, &tolerated, bounds, storage)
        .map_err(map_closure_error)?;
    let environment = ObjectEnvironment::new(closure)
        .with_references(references)
        .with_out_of_range(out_of_range.clone())
        .with_extents(extents)
        .with_population_sizes(population_sizes)
        .with_population_members(members)
        .with_population_completeness(
            values
                .completeness
                .iter()
                .map(|(key, value)| (PopulationKey::decode(key.clone()), *value))
                .collect(),
        )
        .with_population_provenance(population_provenance)
        .with_field_reference_origins(values.field_origins)
        .with_context_reference_origins(values.context_origins)
        .with_population_reference_closures(population_reference_closures);
    Ok(AdmittedEnvironment {
        environment,
        completeness: values.completeness,
        out_of_range,
    })
}

/// `types` with every object field declared `Int[lo, hi]` declared
/// `Integer` instead, everything else unchanged: the declaration order,
/// presence, redefinitions, supertypes, composites and units all carry
/// over, so a slot position means the same field in either environment.
/// The widened declarations are admitted under the package's own
/// `ancestor_steps`, which `types` was admitted under.
fn widen_ranges(
    types: &TypeEnvironment,
    ancestor_steps: u64,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<TypeEnvironment, AdmissionFailure> {
    let composites = types
        .composites()
        .map(|declaration| declaration.checked_copy(bounds, storage))
        .collect::<Result<Vec<_>, Stop>>()?;
    let mut object_types = Vec::new();
    for declaration in types.object_types() {
        let mut attributes = Vec::with_capacity(declaration.attributes().len());
        for field in declaration.attributes() {
            let value_type = widen_range(field.value_type(), bounds, storage)?;
            let widened = FieldDeclaration::new(field.name(), value_type, field.presence());
            attributes.push(match field.redefines() {
                Some(target) => widened.with_redefines(target.clone()),
                None => widened,
            });
        }
        object_types.push(
            ObjectTypeDeclaration::new(declaration.key(), declaration.name(), attributes)
                .with_supertypes(declaration.supertypes().to_vec()),
        );
    }
    let units = types.units().checked_copy(bounds, storage)?;
    match TypeEnvironment::bounded(
        composites,
        object_types,
        TypeEnvironmentLimits { ancestor_steps },
        bounds,
        storage,
    ) {
        Ok(widened) => Ok(widened.with_units(units)),
        Err(EnvironmentError::Stopped(stop)) => Err(stop.into()),
        Err(_) => Err(fault("widened-type-environment-refused")),
    }
}

/// The attributes of one object with every present value widened by
/// [`widen_value`].
fn widen_attributes<'t>(
    attributes: Vec<(&'t str, FieldValue)>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<(&'t str, FieldValue)>, AdmissionFailure> {
    attributes
        .into_iter()
        .map(|(name, slot)| match slot {
            FieldValue::Present(value) => Ok((
                name,
                FieldValue::Present(widen_value(&value, bounds, storage)?),
            )),
            other => Ok((name, other)),
        })
        .collect()
}

/// A node of a widening walk: entered before its children, left after.
enum Widening<'a, T> {
    Enter(&'a T),
    Leave(&'a T),
}

/// `value` with the declared type of every option, collection and map it
/// is, or holds as a payload, element or map value at any depth, widened by
/// [`widen_range`], so the type a value carries is the one a widened
/// environment declares. Elements, entries and their order are unchanged:
/// an integer's canonical key does not depend on its declared range. Every
/// other value is copied as it is. The walk keeps its own stack, so the
/// value's nesting is not the native stack's depth.
fn widen_value(
    value: &Value,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Value, AdmissionFailure> {
    let mut visits = vec![Widening::Enter(value)];
    let mut done: Vec<Value> = Vec::new();
    while let Some(visit) = visits.pop() {
        match visit {
            Widening::Enter(node) => match node {
                Value::Collection(collection) => {
                    visits.push(Widening::Leave(node));
                    visits.extend(collection.elements().iter().rev().map(Widening::Enter));
                }
                Value::Option(option) => {
                    visits.push(Widening::Leave(node));
                    visits.extend(option.payload().map(Widening::Enter));
                }
                Value::Map(map) => {
                    visits.push(Widening::Leave(node));
                    visits.extend(map.entries().iter().rev().map(|(_, v)| Widening::Enter(v)));
                }
                other => done.push(other.checked_copy(bounds, storage)?),
            },
            Widening::Leave(node) => {
                let widened = match node {
                    Value::Collection(collection) => {
                        let declared = collection.collection_type();
                        let elements = take_last(&mut done, collection.elements().len())?;
                        let widened = filament_exact::CollectionType::new(
                            declared.kind(),
                            widen_range(declared.element(), bounds, storage)?,
                            declared.bound(),
                        );
                        completed(filament_exact::form_grouped(
                            &widened, elements, bounds, storage,
                        ))?
                    }
                    Value::Option(option) => {
                        let payload = match option.payload() {
                            Some(_) => Some(take_last(&mut done, 1)?.remove(0)),
                            None => None,
                        };
                        completed(filament_exact::OptionValue::construct_admitted(
                            widen_range(option.payload_type(), bounds, storage)?,
                            payload,
                            bounds,
                            storage,
                        ))?
                    }
                    Value::Map(map) => {
                        let declared = map.map_type();
                        let values = take_last(&mut done, map.entries().len())?;
                        let mut entries = Vec::with_capacity(values.len());
                        for ((key, _), value) in map.entries().iter().zip(values) {
                            entries.push((key.checked_copy(bounds, storage)?, value));
                        }
                        filament_exact::from_admitted_map(
                            widened_map_type(declared, bounds, storage)?,
                            entries,
                            bounds,
                            storage,
                        )?
                    }
                    _ => return Err(fault("widening-left-a-leaf")),
                };
                done.push(widened);
            }
        }
    }
    match (done.pop(), done.is_empty()) {
        (Some(widened), true) => Ok(widened),
        _ => Err(fault("widening-left-no-single-value")),
    }
}

/// The last `count` results of a widening walk, in walk order.
fn take_last<T>(done: &mut Vec<T>, count: usize) -> Result<Vec<T>, AdmissionFailure> {
    let at = done
        .len()
        .checked_sub(count)
        .ok_or_else(|| fault("widening-lost-a-child"))?;
    Ok(done.split_off(at))
}

/// `Map<key, values>` of `map` with its value type widened by
/// [`widen_range`]; the key is a leaf and is copied as it is.
fn widened_map_type(
    map: &filament_exact::MapType,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<filament_exact::MapType, AdmissionFailure> {
    filament_exact::MapType::new(
        map.key().checked_copy(bounds, storage)?,
        widen_range(map.values(), bounds, storage)?,
        map.bound(),
    )
    .map_err(|_| fault("widened-map-key-not-a-leaf"))
}

/// `value_type` with every `Int[lo, hi]` it is, or holds as the payload of
/// an option, the element of a collection or the value type of a map at
/// any depth, widened to `Integer`. Every other node is copied as it is.
/// The walk keeps its own stack, so the type's nesting is not the native
/// stack's depth.
fn widen_range(
    value_type: &ValueType,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ValueType, AdmissionFailure> {
    let mut visits = vec![Widening::Enter(value_type)];
    let mut done: Vec<ValueType> = Vec::new();
    while let Some(visit) = visits.pop() {
        match visit {
            Widening::Enter(node) => match node {
                ValueType::Int(_) => done.push(ValueType::Integer),
                ValueType::Option(option) => {
                    visits.push(Widening::Leave(node));
                    visits.push(Widening::Enter(option.payload()));
                }
                ValueType::Collection(collection) => {
                    visits.push(Widening::Leave(node));
                    visits.push(Widening::Enter(collection.element()));
                }
                ValueType::Map(map) => {
                    visits.push(Widening::Leave(node));
                    visits.push(Widening::Enter(map.values()));
                }
                other => done.push(other.checked_copy(bounds, storage)?),
            },
            Widening::Leave(node) => {
                let inner = take_last(&mut done, 1)?.remove(0);
                let widened = match node {
                    ValueType::Option(_) => ValueType::option(inner, bounds, storage)?,
                    ValueType::Collection(collection) => ValueType::collection(
                        filament_exact::CollectionType::new(
                            collection.kind(),
                            inner,
                            collection.bound(),
                        ),
                        bounds,
                        storage,
                    )?,
                    ValueType::Map(map) => ValueType::map(
                        filament_exact::MapType::new(
                            map.key().checked_copy(bounds, storage)?,
                            inner,
                            map.bound(),
                        )
                        .map_err(|_| fault("widened-map-key-not-a-leaf"))?,
                        bounds,
                        storage,
                    )?,
                    _ => return Err(fault("widening-left-a-leaf")),
                };
                done.push(widened);
            }
        }
    }
    match (done.pop(), done.is_empty()) {
        (Some(widened), true) => Ok(widened),
        _ => Err(fault("widening-left-no-single-type")),
    }
}

/// FR-106 checks 6 to 8 over one observation (a single document, not a
/// pre/post pair): admits every population's every object's every field
/// (check 6), then completeness (7), then closure (8), in that order. An
/// invocation's pre and post snapshots instead call
/// [`admit_population_values`], [`check_population_completeness`] and
/// [`check_population_closure`] directly, so the two documents' checks
/// interleave by check number rather than one document finishing all of
/// 6-8 before the other starts check 6 (SR-750 FND-005).
#[implements("FR-106-AC-91")]
pub(super) fn admit_populations(
    views: &[ModelView],
    types: &TypeEnvironment,
    snapshot: &SnapshotDocument,
    document: &DocumentRef,
    self_population: Option<&str>,
    required: &[String],
    ancestor_steps: u64,
    read_members: Option<&BTreeSet<String>>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<AdmittedEnvironment, AdmissionFailure> {
    let values = admit_population_values_reading(
        views,
        types,
        snapshot,
        document,
        None,
        PostStateRange::Refuse,
        ancestor_steps,
        read_members,
        bounds,
        storage,
    )?;
    check_population_completeness(
        views,
        types,
        &snapshot.populations,
        &values.completeness,
        self_population,
        required,
        &values.extents,
        bounds,
        storage,
    )?;
    check_population_closure(
        &snapshot.populations,
        &values.completeness,
        &values.keys_by_population,
        &values.extents,
        &values.clock_references,
    )?;
    check_population_subsetting(
        views,
        types,
        snapshot,
        &values,
        &mut subsetting_meter(ancestor_steps),
        bounds,
        storage,
    )?;
    finish_populations(types, values, bounds, storage)
}

/// One population of an admitted initial state: its declaration key and
/// every object it lists, with each field's admitted slot.
pub(super) struct AdmittedPopulation {
    pub(super) key: DeclarationKey,
    pub(super) objects: Vec<AdmittedObject>,
}

/// An admitted initial state: its populations and the relationship extents
/// its snapshot listed.
pub(super) struct AdmittedInitial {
    pub(super) populations: Vec<AdmittedPopulation>,
    /// The SAME authenticated field/context origin indices produced by
    /// finish_populations; consumers move their original owner, not Values.
    pub(super) environment: ObjectEnvironment,
    pub(super) extents:
        Vec<filament_semantic_value::relationship_extent::RelationshipExtent<DeclarationKey>>,
}

/// One object of an admitted initial state.
pub(super) struct AdmittedObject {
    pub(super) reference: ObjectReference,
    pub(super) fields: Vec<(String, FieldValue)>,
    pub(super) clock_sizes: Vec<(DeclarationKey, Value)>,
}

/// Owned copies of an object's admitted fields, each value copied under the
/// caller's bounds.
fn copy_fields(
    fields: &[(&str, FieldValue)],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<(String, FieldValue)>, Stop> {
    let mut copies = Vec::with_capacity(fields.len());
    for (name, slot) in fields {
        let slot = match slot {
            FieldValue::Present(value) => FieldValue::Present(value.checked_copy(bounds, storage)?),
            FieldValue::Absent => FieldValue::Absent,
            FieldValue::Null => FieldValue::Null,
        };
        copies.push(((*name).to_owned(), slot));
    }
    Ok(copies)
}

/// FR-106 checks 6 to 8 over an initial state's one snapshot, where check 7
/// requires every population the snapshot lists: every population the
/// document lists, in the document's order, with its objects.
#[implements("FR-226-AC-9")]
#[implements("FR-106-AC-91")]
pub(super) fn admit_initial_populations(
    views: &[ModelView],
    types: &TypeEnvironment,
    snapshot: &SnapshotDocument,
    document: &DocumentRef,
    ancestor_steps: u64,
    clock_shapes: &[super::ClockSnapshotShape<'_>],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<AdmittedInitial, AdmissionFailure> {
    // An initialization snapshot is `current`: it holds no machine context.
    let populations = &snapshot.populations[..];
    let mut values = admit_population_values_with_clock_shapes(
        views,
        types,
        snapshot,
        document,
        None,
        PostStateRange::Refuse,
        ancestor_steps,
        clock_shapes,
        None,
        bounds,
        storage,
    )?;
    let required: Vec<String> = populations
        .iter()
        .map(|entry| entry.population.clone())
        .collect();
    check_population_completeness(
        views,
        types,
        populations,
        &values.completeness,
        None,
        &required,
        &values.extents,
        bounds,
        storage,
    )?;
    check_population_closure(
        populations,
        &values.completeness,
        &values.keys_by_population,
        &values.extents,
        &values.clock_references,
    )?;
    check_population_subsetting(
        views,
        types,
        snapshot,
        &values,
        &mut subsetting_meter(ancestor_steps),
        bounds,
        storage,
    )?;
    let mut admitted: Vec<(String, AdmittedPopulation)> = Vec::new();
    for entry in populations {
        if admitted.iter().any(|(name, _)| *name == entry.population) {
            continue;
        }
        let (_, info) = find_population(views, &entry.population)
            .ok_or_else(|| fault("listed-population-unresolved"))?;
        admitted.push((
            entry.population.clone(),
            AdmittedPopulation {
                key: info.key,
                objects: Vec::new(),
            },
        ));
    }
    for (index, ((reference, fields), holder)) in
        values.objects.iter().zip(&values.holders).enumerate()
    {
        let (_, population) = admitted
            .iter_mut()
            .find(|(name, _)| name == holder)
            .ok_or_else(|| fault("object-holder-unlisted"))?;
        population.objects.push(AdmittedObject {
            reference: reference.clone(),
            fields: copy_fields(fields, bounds, storage)?,
            clock_sizes: values.clock_sizes.remove(&index).unwrap_or_default(),
        });
    }
    let extents = super::relationships::supplied_extents(&values.extents)?;
    let environment = finish_populations(types, values, bounds, storage)?.environment;
    Ok(AdmittedInitial {
        environment,
        populations: admitted
            .into_iter()
            .map(|(_, population)| population)
            .collect(),
        extents,
    })
}

/// FR-098 step 3: FR-106 checks 6 to 8 over a function's one environment
/// document. The populations holding an object that equals one of the
/// converted `arguments` are required (check 7), and so is, repeatedly, what
/// their reference fields and relationship ends name.
pub(super) fn admit_argument_populations(
    views: &[ModelView],
    types: &TypeEnvironment,
    snapshot: &SnapshotDocument,
    document: &DocumentRef,
    arguments: &[ObjectReference],
    named: &[String],
    ancestor_steps: u64,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<AdmittedEnvironment, AdmissionFailure> {
    let values = admit_population_values(
        views,
        types,
        snapshot,
        document,
        None,
        PostStateRange::Refuse,
        ancestor_steps,
        bounds,
        storage,
    )?;
    let mut required = values.populations_holding(arguments);
    required.extend(named.iter().cloned());
    check_population_completeness(
        views,
        types,
        &snapshot.populations,
        &values.completeness,
        None,
        &required,
        &values.extents,
        bounds,
        storage,
    )?;
    check_population_closure(
        &snapshot.populations,
        &values.completeness,
        &values.keys_by_population,
        &values.extents,
        &values.clock_references,
    )?;
    finish_populations(types, values, bounds, storage)
}

/// The name of the slot that stands for the declared field `key` of `owner`
/// among an object's `declared` attributes.
fn slot_name(
    view: &ModelView,
    declared: filament_semantic_value::declaration::AttributeSet<'_>,
    key: &DeclarationKey,
    owner: &DeclarationKey,
) -> Option<String> {
    let owner_id = view.view.type_identities().get(owner)?;
    let name = key
        .node
        .strip_prefix(owner.node.as_str())
        .and_then(|rest| rest.strip_prefix('/'))?;
    let original = FieldRef::new(owner_id.clone(), name);
    declared
        .iter()
        .find(|attribute| attribute.stands_for(&original))
        .map(|attribute| attribute.field().name().to_owned())
}

/// The meter of one snapshot admission's subsetting check: the published
/// population admission limits with the caller's `ancestor_steps`. Clause and
/// initial-state routes take no population admission override, so this is
/// their limit source; the caller-metered binding route reaches
/// [`crate::model::population::check_subsetting`] through `admit_binding`
/// with its own meter.
#[implements("FR-106-AC-93")]
pub(super) fn subsetting_meter(ancestor_steps: u64) -> crate::model::population::AdmissionSteps {
    crate::model::population::AdmissionSteps::new(
        crate::model::population::PopulationAdmissionLimits {
            ancestor_steps,
            ..crate::model::population::PopulationAdmissionLimits::default()
        },
    )
}

/// FR-106 check 8's successor for FR-151: once every required population is
/// complete and every reference closed, the declared `subsets` are checked
/// over the admitted field values, population by population in document
/// order and object by object in document order, through the one metered
/// `binding.subset-value` check of binding admission
/// ([`crate::model::population::check_subsetting`]). The first refusal or
/// denied charge is the result. The meter's limits are the published
/// population admission defaults with the caller's `ancestor_steps`.
#[implements("FR-106-AC-91")]
pub(super) fn check_population_subsetting(
    views: &[ModelView],
    types: &TypeEnvironment,
    snapshot: &SnapshotDocument,
    values: &PopulationValues<'_>,
    meter: &mut crate::model::population::AdmissionSteps,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), AdmissionFailure> {
    use crate::model::domain_package::DomainPackageRecord;
    use crate::model::population::{check_subsetting, AdmissionOutcome, PopulationMember};

    // The caller's meter: one per admission, so a pre and a post snapshot
    // share one cumulative budget.
    let mut done = BTreeSet::new();
    for entry in &snapshot.populations {
        if !done.insert(entry.population.as_str()) {
            continue;
        }
        let Some((view, _)) = find_population(views, &entry.population) else {
            continue;
        };
        let records = &view.view.domain_package().records;
        let involved: Vec<&crate::model::domain_package::FieldMemberRecord> = records
            .iter()
            .filter_map(|record| match record {
                DomainPackageRecord::FieldMember(field) => Some(field),
                _ => None,
            })
            .filter(|field| {
                !field.subsets.is_empty()
                    || records.iter().any(|other| {
                        matches!(other, DomainPackageRecord::FieldMember(user)
                            if user.subsets.contains(&field.key))
                    })
            })
            .collect();
        if involved.is_empty() {
            continue;
        }
        let mut members = Vec::new();
        let mut elements = std::collections::HashMap::new();
        for ((reference, attributes), holder) in values.objects.iter().zip(&values.holders) {
            if *holder != entry.population {
                continue;
            }
            let type_identity = view
                .view
                .type_identities()
                .iter()
                .find(|(_, effective)| **effective == *reference.object_type())
                .map(|(key, _)| key.clone())
                .ok_or_else(|| fault("subset-object-type-unresolved"))?;
            let declared = types
                .attributes(reference.object_type().clone())
                .ok_or_else(|| fault("subset-object-attributes-unresolved"))?;
            let object = reference.object().as_str().to_owned();
            for field in &involved {
                let Some(slot) = slot_name(view, declared, &field.key, &field.owner) else {
                    continue;
                };
                let Some((_, held)) = attributes.iter().find(|(name, _)| *name == slot) else {
                    continue;
                };
                elements.insert(
                    (object.clone(), field.key.clone()),
                    super::population_document::subset_elements(held)?,
                );
            }
            members.push(PopulationMember {
                object,
                type_identity,
                field_values: Vec::new(),
            });
        }
        let ordered: Vec<&PopulationMember> = members.iter().collect();
        match check_subsetting(
            view.view.domain_package(),
            view.view.model_index(),
            &ordered,
            meter,
            |member, field| {
                elements
                    .get(&(member.object.clone(), field.clone()))
                    .map_or(&[][..], Vec::as_slice)
            },
            |left, right| {
                super::population_document::elements_equal(left, right, bounds, storage)
                    .map_err(AdmissionFailure::Stopped)
            },
            |value| {
                fsl_foundation::diagnostic::Spelling::new(bounds, storage)
                    .value(value)
                    .map_err(AdmissionFailure::Stopped)
            },
        )? {
            None => {}
            Some(AdmissionOutcome::Incomplete(incomplete)) => {
                return Err(super::caller_budget_refusal(&incomplete));
            }
            Some(AdmissionOutcome::Stopped(stop)) => return Err(AdmissionFailure::Stopped(stop)),
            Some(AdmissionOutcome::Refused(refusal)) => {
                return Err(match &refusal.cause {
                    crate::model::refusal::ModelRefusalCause::SubsettingViolation {
                        object,
                        subsetting,
                        subsetted,
                    } => refuse(
                        admission_record(Code::InvalidRuntimeInput, "subsetting-violation")
                            .with("object", object.clone())
                            .with("population", entry.population.clone())
                            .with("field", subsetting.node.clone())
                            .with("subsetted", subsetted.node.clone()),
                    ),
                    cause => match cause.stop_record() {
                        Some(denial) => super::caller_budget_refusal(&denial),
                        None => fault("subsetting-check-refused"),
                    },
                });
            }
            Some(_) => return Err(fault("subsetting-check-outcome")),
        }
    }
    Ok(())
}

pub(super) fn map_environment_refusal(error: ObjectClosureRefusal) -> AdmissionFailure {
    match error.cause {
        ObjectClosureCause::DanglingReference(target) => refuse(
            admission_record(
                Code::DanglingReference,
                "absent-target-in-complete-population",
            )
            .with("object", target.object().as_str().to_owned()),
        ),
        ObjectClosureCause::DuplicateObject
        | ObjectClosureCause::UnknownObjectType
        | ObjectClosureCause::Attribute(_) => {
            fault("object-environment-refused-after-admission-checks")
        }
    }
}

/// [`map_environment_refusal`] for a closure that refused, or the kernel
/// stop of one that stopped.
pub(super) fn map_closure_error(error: ObjectClosureError) -> AdmissionFailure {
    match error {
        ObjectClosureError::Invalid(refusal) => map_environment_refusal(refusal),
        ObjectClosureError::Stopped(stop) => AdmissionFailure::Stopped(stop),
    }
}

/// Resolves `self` by conformance (QSL-277's ruling): the admitted object's
/// *actual* type -- whatever the snapshot declared it, not necessarily
/// `context_name` itself -- must conform to the clause's context type
/// (itself or a subtype). The returned reference carries that actual type,
/// so a later frame check (check 11) sees the object as it was really
/// admitted, including a retype across an invocation's pre/post pair.
///
/// Resolving by conformance, not exact type, is FR-106 check 9's own rule,
/// not an approximation of it: `context_name`'s effective type only locates
/// the population's universe (every type in one population's hierarchy
/// shares a universe, `ObjectClosure::find`'s own doc comment), and
/// `self_object.key` alone -- not a caller-narrowed type -- names the
/// object within it, the same way FR-109's `Function`-selection object
/// argument does (`ObjectClosure::find`, `population_universe`).
pub(super) fn resolve_self(
    views: &[ModelView],
    types: &TypeEnvironment,
    context_view: &ModelView,
    context_name: &str,
    environment: &ObjectEnvironment,
    self_object: &SelectedObject,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ObjectReference, AdmissionFailure> {
    let context_effective = context_view
        .view
        .type_identities()
        .iter()
        .find(|(key, _)| key.node == context_name)
        .map(|(_, effective)| effective.clone())
        .ok_or_else(|| fault("context-type-unresolved"))?;
    let universe = population_universe(views, context_effective.clone(), bounds, storage)?;
    let wrong_role_mapping = || {
        refuse(admission_record(
            Code::InvalidRuntimeInput,
            "wrong-role-mapping",
        ))
    };
    let reference = environment
        .objects()
        .find(universe, &self_object.key)
        .ok_or_else(wrong_role_mapping)?;
    if types.conforms(reference.object_type(), &context_effective, bounds, storage)? {
        Ok(reference.clone())
    } else {
        Err(wrong_role_mapping())
    }
}

/// FR-106 check 10 over the parameters, with check 8's closure rule applied
/// to every reference value it admits ([`References::check_closure`]): the
/// operation's parameter bindings in declared order. A parameter resolves
/// against the pre snapshot (`references`): the operation reads its
/// arguments before it runs.
#[implements("FR-106-AC-71")]
pub(super) fn admit_parameters(
    references: &mut References<'_>,
    operation: &OperationDeclaration,
    parameters: &[(String, SnapshotValue)],
) -> Result<Vec<(String, Value)>, AdmissionFailure> {
    let mut admitted = Vec::with_capacity(operation.parameters().len());
    for (position, (name, value_type)) in operation.parameters().iter().enumerate() {
        let Some(raw) = raw_field(parameters, name) else {
            if operation.parameter_is_optional(position) {
                let filament_exact::ValueType::Option(payload) = value_type else {
                    return Err(fault("optional-operation-parameter-is-an-option"));
                };
                let bounds = references.bounds;
                admitted.push((name.clone(), none_of(payload, bounds, references.storage)?));
                continue;
            }
            return Err(refuse(
                admission_record(Code::InvalidRuntimeInput, "missing-member")
                    .with("member", name.clone())
                    .with("field", name.clone())
                    .with("path", parameter_path(name)),
            ));
        };
        if !field_kind_matches(raw, value_type) {
            return Err(refuse(
                admission_record(Code::InvalidRuntimeInput, "wrong-value-kind")
                    .with("field", name.clone())
                    .with("path", parameter_path(name)),
            ));
        }
        let value = admit_form(references, raw.form(), value_type, None).map_err(|failure| {
            failure.into_failure(|record| {
                let path = format!(
                    "{}{}",
                    parameter_path(name),
                    pointer_of(&refusal_steps(raw.form(), &record))
                );
                refuse(record.with("field", name.clone()).with("path", path))
            })
        })?;
        references
            .check_typed_closure(raw, value_type)
            .map_err(|failure| {
                failure
                    .with("field", name.clone())
                    .with("path", parameter_path(name))
                    .refused()
            })?;
        let origins = references
            .take_origins()
            .with_locus(ReferenceOriginLocus::Parameter(name.clone()));
        if !origins.is_empty() {
            references.parameter_origins.insert(name.clone(), origins);
        }
        admitted.push((name.clone(), value));
    }
    for (name, _) in parameters {
        if !operation
            .parameters()
            .iter()
            .any(|(declared, _)| declared == name)
        {
            return Err(refuse(
                admission_record(Code::InvalidRuntimeInput, "unknown-member")
                    .with("member", name.clone())
                    .with("field", name.clone())
                    .with("path", parameter_path(name)),
            ));
        }
    }
    Ok(admitted)
}

/// Test-support entry point for exercising operation-parameter admission
/// from the check crate, which owns checked-value construction.
#[cfg(feature = "test-support")]
pub fn admit_parameters_for_test(
    references: &mut References<'_>,
    operation: &OperationDeclaration,
    parameters: &[(String, SnapshotValue)],
) -> Result<Vec<(String, Value)>, ObservationFixtureRefusal> {
    admit_parameters(references, operation, parameters).map_err(|_| ObservationFixtureRefusal)
}

/// FR-106 check 10 over an invocation's result: `None` for an operation
/// with no declared result. The result resolves against the post snapshot
/// (`references`): it is observed after the operation, so it can name an
/// object the operation created.
pub(super) fn admit_result(
    references: &mut References<'_>,
    operation: &OperationDeclaration,
    result: &ResultValue,
) -> Result<Option<Value>, AdmissionFailure> {
    let member_refusal = |cause: &'static str| {
        refuse_result(
            admission_record(Code::InvalidRuntimeInput, cause).with("member", "result"),
            "",
        )
    };
    match (operation.result(), result) {
        (None, ResultValue::Null) => Ok(None),
        (None, ResultValue::Value(_)) => Err(member_refusal("unknown-member")),
        (Some(_), ResultValue::Null) => Err(member_refusal("missing-member")),
        (Some(value_type), ResultValue::Value(raw)) => {
            if !field_kind_matches(raw, value_type) {
                return Err(refuse_result(
                    admission_record(Code::InvalidRuntimeInput, "wrong-value-kind"),
                    "",
                ));
            }
            let value =
                admit_form(references, raw.form(), value_type, None).map_err(|failure| {
                    failure.into_failure(|record| {
                        let below = pointer_of(&refusal_steps(raw.form(), &record));
                        refuse_result(record, &below)
                    })
                })?;
            references
                .check_typed_closure(raw, value_type)
                .map_err(|failure| failure.into_failure(|record| refuse_result(record, "")))?;
            references.result_origins = references
                .take_origins()
                .with_locus(ReferenceOriginLocus::Result);
            Ok(Some(value))
        }
    }
}

/// The universe of a state-machine context object (FR-208-AC-20): the model
/// declaration node of the most-specific machine,
/// `{package, ["model", "state_machine", <machine identity>], 0}`.
fn context_universe_key(
    effective: &filament_exact::EffectiveId,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<filament_exact::NodeKey, AdmissionFailure> {
    let original = effective.original();
    crate::model::key::model_node_key(
        original.package(),
        "model",
        "state_machine",
        original.node(),
        bounds,
        storage,
    )
    .map_err(|stop| node_key_fault(stop, "context-universe-unkeyed"))
}

/// FR-650 "Unit names": the name of `unit` in `types`, one half of the
/// registry's public pair. A unit the unit's own source (`own_package`)
/// declares is its declared name; a unit a selected model declares is
/// `ix://<package>/unit/<name>`; a compound unit is FR-088's `u1^e1*u2^e2` in
/// the factor order of its `UnitId`, every exponent written and each factor
/// named by this rule.
pub fn unit_name_of(
    types: &TypeEnvironment,
    own_package: &str,
    unit: &filament_exact::UnitId,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<String>, Stop> {
    if let Some(key) = unit.declared_key() {
        return Ok(declared_unit_name(types, own_package, key));
    }
    let Some(filament_semantic_value::quantity::QuantityUnit::Compound(compound)) =
        types.units().get(unit.clone())
    else {
        return Ok(None);
    };
    let mut factors = Vec::new();
    for (key, exponent) in compound.terms() {
        let Some(name) = declared_unit_name(types, own_package, &key) else {
            return Ok(None);
        };
        factors.push(format!(
            "{name}^{}",
            exponent.to_decimal_text(bounds, storage)?
        ));
    }
    Ok(Some(factors.join("*")))
}

fn declared_unit_name(
    types: &TypeEnvironment,
    own_package: &str,
    key: &filament_exact::NodeKey,
) -> Option<String> {
    let node = types.units().nominal_node(key)?;
    let name = node.declaration.qualified_declaration.join("::");
    let package = key.view().package();
    Some(if package == own_package {
        name
    } else {
        format!("ix://{package}/unit/{name}")
    })
}

/// FR-650 "Unit names": the unit named `name`, the other half of the
/// registry's public pair; `None` for a name that reads to no unit.
pub fn unit_id_named(
    types: &TypeEnvironment,
    own_package: &str,
    name: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<filament_exact::UnitId>, Stop> {
    for unit in types.units().ids() {
        if unit_name_of(types, own_package, &unit, bounds, storage)?.as_deref() == Some(name) {
            return Ok(Some(unit));
        }
    }
    Ok(None)
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests;
