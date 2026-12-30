// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-267: the one declared type of the `native-run-result/2` clause-run
//! document (FSpec FR-352 `Members`, `Outcome axes` and the disposition
//! members), ADR-037's FSL wire module for this format.
//!
//! The production writer constructs these types and the strict reader
//! deserializes the same types, so a member added or retyped here changes both
//! at once. The byte-stage bounded admission, the budgets and the validators
//! stay in the parent module; this module holds the shape only.
//!
//! The temporal row (`disposition.temporal`), the progress ledger, the
//! separating witness and the correction members keep the owner modules that
//! write and read them; they are carried here as the JSON value those modules
//! produce and decode.

use std::collections::BTreeMap;

use crate::result::wire::fairness::DeclarationKeyWire;
use filament_checked::key::DeclarationKey;
use fsl_foundation::diagnostic::Code;
use fsl_foundation::LocatedSpan;
use fsl_semantics::model::observation::{
    FrameChange, FrameWitness, LinkDifference, SelectedObject,
};
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;

use super::NativeRunReadError;
use crate::proof_result::SettlementBasis;
use crate::result::wire::witness_record::RecordWire;

mod extraction;
mod locus;

pub(super) use extraction::validate_extraction;
pub use extraction::{
    ExtractionBinding, ExtractionBody, ExtractionMap, ExtractionOriginal, ExtractionOutcome,
    ExtractionPosition, ExtractionRecord, ExtractionRegion, ExtractionSegment, ExtractionSegments,
    ExtractionSpan,
};
pub(super) use locus::source_identity_uri;
pub use locus::{DocumentObject, Located, RefusalLocus, SourceRef};

pub(super) use fsl_foundation::serde_object::{omitted_not_null, present};

/// A member present as a closed JSON object (Serde's derived struct decoder
/// also accepts a positional array).
fn present_object<'de, D, T>(decoder: D) -> Result<Option<T>, D::Error>
where
    D: serde::Deserializer<'de>,
    T: Deserialize<'de>,
{
    fsl_foundation::serde_object::from_object::<D, T>(decoder).map(Some)
}

/// The one `format` member of the wire: it writes the catalog's label for
/// [`WireFormat::RunResult`] and reads nothing else.
#[doc(hidden)]
pub type RunResultFormat = super::label::Label<super::label::RunResultMarker>;

/// The disposition stage label.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Stage {
    Compile,
    Select,
    Admit,
    Evaluate,
}

impl Stage {
    pub(super) fn as_str(&self) -> &'static str {
        match self {
            Self::Compile => "compile",
            Self::Select => "select",
            Self::Admit => "admit",
            Self::Evaluate => "evaluate",
        }
    }

    fn of(stage: super::super::ClauseRunStage) -> Self {
        match stage {
            super::super::ClauseRunStage::Compile => Self::Compile,
            super::super::ClauseRunStage::Select => Self::Select,
            super::super::ClauseRunStage::Admit => Self::Admit,
            super::super::ClauseRunStage::Evaluate => Self::Evaluate,
        }
    }
}

/// The outcome category label (FSpec FR-352's catalog categories).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
#[doc(hidden)]
pub enum Category {
    Success,
    Violation,
    Undefined,
    Refusal,
    Unsupported,
    Incomplete,
    Inconclusive,
    InternalFailure,
    Pending,
    Indeterminate,
}

impl Category {
    pub(super) fn as_str(&self) -> &'static str {
        match self {
            Self::Pending => "pending",
            Self::Indeterminate => "indeterminate",
            Self::Success => "success",
            Self::Violation => "violation",
            Self::Undefined => "undefined",
            Self::Refusal => "refusal",
            Self::Unsupported => "unsupported",
            Self::Incomplete => "incomplete",
            Self::Inconclusive => "inconclusive",
            Self::InternalFailure => "internal-failure",
        }
    }

    #[doc(hidden)]
    pub fn of(category: filament_semantic_value::catalog::Category) -> Self {
        use filament_semantic_value::catalog::Category as Catalog;
        match category {
            Catalog::Success => Self::Success,
            Catalog::Violation => Self::Violation,
            Catalog::Undefined => Self::Undefined,
            Catalog::Refusal => Self::Refusal,
            Catalog::Unsupported => Self::Unsupported,
            Catalog::Incomplete => Self::Incomplete,
            Catalog::Pending => Self::Pending,
            Catalog::Indeterminate => Self::Indeterminate,
            Catalog::Inconclusive => Self::Inconclusive,
            Catalog::InternalFailure => Self::InternalFailure,
        }
    }
}

/// The admission bytes, objects and values consumed.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct AdmissionUsage {
    pub document_bytes: u64,
    pub objects: u64,
    pub values: u64,
}

/// FSpec FR-352's closed usage object: what admission consumed.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct Usage {
    pub admission: AdmissionUsage,
}

/// The tagged value of a completed outcome.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
#[doc(hidden)]
pub enum OutcomeValue {
    Boolean { value: bool },
    Integer { decimal: String },
}

/// The FR-100 outcome a disposition retains.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
#[doc(hidden)]
pub enum Outcome {
    Completed {
        value: OutcomeValue,
    },
    Refused {
        code: String,
        cause: String,
        #[serde(
            default,
            deserialize_with = "present",
            skip_serializing_if = "Option::is_none"
        )]
        fields: Option<serde_json::Value>,
        #[serde(
            default,
            deserialize_with = "present",
            skip_serializing_if = "Option::is_none"
        )]
        locus: Option<CallLocusRecord>,
        #[serde(
            default,
            deserialize_with = "present",
            skip_serializing_if = "Option::is_none"
        )]
        location: Option<Box<CallLocation>>,
    },
    Undefined {
        reason: String,
        #[serde(
            default,
            deserialize_with = "present",
            skip_serializing_if = "Option::is_none"
        )]
        detail: Option<fsl_replay_base::shared_wire::diagnostic::MalformedNumberDetail>,
    },
    /// FR-286's common stop, with its caller-owned occurrence projection.
    Stopped {
        stop: Box<serde_json::Value>,
    },
    /// A stage-local limit or typed relationship admission reason.
    Incomplete {
        limit: String,
        #[serde(
            default,
            deserialize_with = "present",
            skip_serializing_if = "Option::is_none"
        )]
        value: Option<String>,
        #[serde(
            default,
            deserialize_with = "present",
            skip_serializing_if = "Option::is_none"
        )]
        setting: Option<String>,
    },
    /// A semantic family result, distinct from a meter limit.
    FamilyIncomplete {
        /// The family catalog code.
        code: String,
        /// The catalog cause assigned to the code.
        cause: String,
        /// Catalog-defined cause fields.
        #[serde(
            default,
            deserialize_with = "present",
            skip_serializing_if = "Option::is_none"
        )]
        fields: Option<serde_json::Value>,
        /// The source occurrence index, when one is provided by the cause.
        #[serde(
            default,
            deserialize_with = "present",
            skip_serializing_if = "Option::is_none"
        )]
        occurrence_index: Option<usize>,
        #[serde(
            default,
            deserialize_with = "present",
            skip_serializing_if = "Option::is_none"
        )]
        value_path: Option<serde_json::Value>,
    },
}

/// The limit an `incomplete` outcome names for `record`: the last segment of
/// its setting, or its cause when it has none.
#[doc(hidden)]
#[must_use]
pub fn stop_limit_name(record: &fsl_foundation::stop_record::StopRecord) -> &'static str {
    record.setting.map_or_else(
        || record.cause.as_str(),
        |setting| setting.rsplit('.').next().unwrap_or(setting),
    )
}

impl Outcome {
    #[doc(hidden)]
    pub fn undefined(reason: &str) -> Self {
        Self::undefined_with_detail(reason, None)
    }

    #[doc(hidden)]
    pub fn undefined_with_detail(
        reason: &str,
        detail: Option<fsl_replay_base::shared_wire::diagnostic::MalformedNumberDetail>,
    ) -> Self {
        Self::Undefined {
            reason: reason.to_owned(),
            detail,
        }
    }

    /// A stop at a limit no setting raises.
    #[doc(hidden)]
    pub fn incomplete(limit: &str) -> Self {
        Self::Incomplete {
            limit: limit.to_owned(),
            value: None,
            setting: None,
        }
    }

    /// Write an execution stop with its original location and call stack.
    #[implements("FR-267-AC-43", "FSpec-FR-352-AC-30")]
    #[doc(hidden)]
    pub fn stopped(
        record: &fsl_foundation::stop_record::StopRecord,
        limits: &fsl_foundation::identity_text::WireLimits<'_>,
    ) -> Result<Self, super::NativeRunResultError> {
        super::stop_wire::write_clause_stop(record, limits)
            .map(|stop| Self::Stopped { stop: Box::new(stop) })
    }

    /// A refusal with no locus or location.
    #[doc(hidden)]
    pub fn refused(
        code: &str,
        cause: &str,
        fields: Option<&BTreeMap<&'static str, String>>,
    ) -> Self {
        Self::Refused {
            code: code.to_owned(),
            cause: cause.to_owned(),
            fields: fields.map(text_fields),
            locus: None,
            location: None,
        }
    }
}

/// A text-only field map, owned.
#[doc(hidden)]
pub fn text_fields(fields: &BTreeMap<&'static str, String>) -> serde_json::Value {
    serde_json::Value::Object(
        fields
            .iter()
            .map(|(name, text)| ((*name).to_owned(), serde_json::Value::String(text.clone())))
            .collect(),
    )
}

/// A decoded zero-based byte offset with its one-based line and column.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RunPosition {
    /// Zero-based byte offset.
    pub byte: usize,
    /// One-based line number.
    pub line: usize,
    /// One-based column number.
    pub column: usize,
}

/// A decoded source span.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RunSpan {
    /// First position in the source region.
    pub start: RunPosition,
    /// Position after the source region.
    pub end: RunPosition,
}

impl From<LocatedSpan> for RunSpan {
    fn from(span: LocatedSpan) -> Self {
        let position = |at: fsl_foundation::source::Position| RunPosition {
            byte: at.byte,
            line: at.line,
            column: at.column,
        };
        Self {
            start: position(span.start),
            end: position(span.end),
        }
    }
}

/// Source locus attached to an evaluation refusal.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CallLocusRecord {
    /// Authored path of the source that owns this span.
    pub file: String,
    /// The located source span.
    pub span: RunSpan,
}

pub use crate::result::wire::temporal::{CallLocation, CallOrigin, OperationClause};

/// The stable identifiers of an internal failure.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct InternalFault {
    pub stage: String,
    pub invariant: String,
}

impl InternalFault {
    #[doc(hidden)]
    pub fn new(stage: &str, invariant: &str) -> Self {
        Self {
            stage: stage.to_owned(),
            invariant: invariant.to_owned(),
        }
    }

    /// Projects an in-memory FSL fault to the unchanged wire identity.
    #[implements("FR-100-AC-26")]
    pub(super) fn from_envelope(fault: &fsl_foundation::diagnostic::FaultEnvelope) -> Self {
        Self {
            stage: fault.identity().stage().to_owned(),
            invariant: fault.identity().invariant().to_owned(),
        }
    }
}

#[cfg(test)]
mod fault_tests {
    use super::InternalFault;
    use filament_semantic_value::catalog::InternalFault as FaultIdentity;
    use fsl_foundation::diagnostic::FaultEnvelope;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-100-AC-26")]
    fn source_envelope_projects_to_the_existing_wire_object() {
        let fault = FaultEnvelope::with_source(
            FaultIdentity::new("S6a", "checked-program-invariant"),
            std::io::Error::other("diagnostic context"),
        );

        let wire = InternalFault::from_envelope(&fault);
        assert_eq!(
            serde_json::to_value(wire).expect("serialize wire fault"),
            serde_json::json!({
                "stage": "S6a",
                "invariant": "checked-program-invariant"
            })
        );
    }
}

/// One member of a refusal record's `fields`: text, or the list of FR-645's
/// `expected` trace kinds.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum FieldValue {
    /// A text member.
    Text(String),
    /// A list member, read as its kinds joined by commas.
    List(Vec<String>),
}

impl FieldValue {
    /// The member as one text, a list joined by commas.
    pub fn joined(&self) -> std::borrow::Cow<'_, str> {
        match self {
            Self::Text(text) => std::borrow::Cow::Borrowed(text),
            Self::List(kinds) => std::borrow::Cow::Owned(kinds.join(",")),
        }
    }

    /// The text of a text member.
    pub fn text(&self) -> Option<&str> {
        match self {
            Self::Text(text) => Some(text),
            Self::List(_) => None,
        }
    }
}

/// A refusal record of a pre-evaluation, frame or trace refusal.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct RefusalRecord {
    pub code: String,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub cause: Option<String>,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub fields: Option<BTreeMap<String, FieldValue>>,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub message: Option<String>,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub locus: Option<RefusalLocus>,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub frame_witness: Option<FrameWitnessRecord>,
}

impl RefusalRecord {
    #[doc(hidden)]
    pub fn new(code: &str, cause: Option<&str>) -> Self {
        Self {
            code: code.to_owned(),
            cause: cause.map(str::to_owned),
            fields: None,
            message: None,
            locus: None,
            frame_witness: None,
        }
    }

    /// The record with these text fields.
    #[doc(hidden)]
    pub fn fields(mut self, fields: impl IntoIterator<Item = (&'static str, String)>) -> Self {
        self.fields = Some(
            fields
                .into_iter()
                .map(|(name, text)| (name.to_owned(), FieldValue::Text(text)))
                .collect(),
        );
        self
    }
}

/// A refusal's or outcome's fields as one text each.
#[derive(Clone, Copy, Debug)]
pub enum FieldsView<'a> {
    /// The fields of a refusal record.
    Refusal(&'a BTreeMap<String, FieldValue>),
    /// The fields of a refused outcome.
    Outcome(&'a serde_json::Map<String, serde_json::Value>),
}

impl<'a> FieldsView<'a> {
    /// The member `name` as text; a list member reads as its kinds joined by
    /// commas.
    pub fn get(&self, name: &str) -> Option<std::borrow::Cow<'a, str>> {
        match *self {
            Self::Refusal(fields) => fields.get(name).map(FieldValue::joined),
            Self::Outcome(fields) => fields
                .get(name)
                .and_then(serde_json::Value::as_str)
                .map(std::borrow::Cow::Borrowed),
        }
    }

    /// The number of members.
    pub fn len(&self) -> usize {
        match *self {
            Self::Refusal(fields) => fields.len(),
            Self::Outcome(fields) => fields.len(),
        }
    }

    /// Whether there is no member.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The members in name order, each as text.
    pub fn iter(&self) -> impl Iterator<Item = (&'a str, std::borrow::Cow<'a, str>)> + 'a {
        let view = *self;
        let names: Vec<&'a str> = match view {
            Self::Refusal(fields) => fields.keys().map(String::as_str).collect(),
            Self::Outcome(fields) => fields.keys().map(String::as_str).collect(),
        };
        names
            .into_iter()
            .filter_map(move |name| view.get(name).map(|text| (name, text)))
    }
}

pub(crate) use crate::result::wire::temporal::DocumentRefWire;

/// A population and an object key.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct ObjectRefWire {
    pub population: String,
    pub key: String,
}

impl ObjectRefWire {
    fn typed(&self) -> SelectedObject {
        SelectedObject {
            population: fsl_semantics::model::key::PopulationKey::decode(self.population.clone()),
            key: self.key.clone(),
        }
    }
}

impl From<&SelectedObject> for ObjectRefWire {
    fn from(value: &SelectedObject) -> Self {
        Self {
            population: value.population.as_str().to_owned(),
            key: value.key.clone(),
        }
    }
}

/// Whether a link was added or removed.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum LinkDifferenceWire {
    Added,
    Removed,
}

/// FR-115's one change outside the frame.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub(super) enum FrameChangeWire {
    FieldWrite {
        object: String,
        field: String,
        modifies: Vec<DeclarationKeyWire>,
    },
    Created {
        object: String,
        type_name: DeclarationKeyWire,
        creates: Vec<DeclarationKeyWire>,
    },
    Deleted {
        object: String,
        type_name: DeclarationKeyWire,
        deletes: Vec<DeclarationKeyWire>,
    },
    Retyped {
        object: String,
        pre_type: DeclarationKeyWire,
        post_type: DeclarationKeyWire,
    },
    Link {
        relationship: DeclarationKeyWire,
        difference: LinkDifferenceWire,
        source: ObjectRefWire,
        target: ObjectRefWire,
        modifies: Vec<DeclarationKeyWire>,
    },
}

impl From<&FrameChange> for FrameChangeWire {
    fn from(value: &FrameChange) -> Self {
        let keys = |keys: &[DeclarationKey]| keys.iter().map(DeclarationKeyWire::from).collect();
        match value {
            FrameChange::FieldWrite {
                object,
                field,
                modifies,
            } => Self::FieldWrite {
                object: object.clone(),
                field: field.clone(),
                modifies: keys(modifies),
            },
            FrameChange::Created {
                object,
                type_name,
                creates,
            } => Self::Created {
                object: object.clone(),
                type_name: DeclarationKeyWire::from(type_name),
                creates: keys(creates),
            },
            FrameChange::Deleted {
                object,
                type_name,
                deletes,
            } => Self::Deleted {
                object: object.clone(),
                type_name: DeclarationKeyWire::from(type_name),
                deletes: keys(deletes),
            },
            FrameChange::Retyped {
                object,
                pre_type,
                post_type,
            } => Self::Retyped {
                object: object.clone(),
                pre_type: DeclarationKeyWire::from(pre_type),
                post_type: DeclarationKeyWire::from(post_type),
            },
            FrameChange::Link {
                relationship,
                difference,
                source,
                target,
                modifies,
            } => Self::Link {
                relationship: DeclarationKeyWire::from(relationship),
                difference: match difference {
                    LinkDifference::Added => LinkDifferenceWire::Added,
                    LinkDifference::Removed => LinkDifferenceWire::Removed,
                },
                source: ObjectRefWire::from(source),
                target: ObjectRefWire::from(target),
                modifies: keys(modifies),
            },
        }
    }
}

impl FrameChangeWire {
    fn typed(&self) -> FrameChange {
        let keys =
            |keys: &[DeclarationKeyWire]| keys.iter().map(DeclarationKeyWire::typed).collect();
        match self {
            Self::FieldWrite {
                object,
                field,
                modifies,
            } => FrameChange::FieldWrite {
                object: object.clone(),
                field: field.clone(),
                modifies: keys(modifies),
            },
            Self::Created {
                object,
                type_name,
                creates,
            } => FrameChange::Created {
                object: object.clone(),
                type_name: type_name.typed(),
                creates: keys(creates),
            },
            Self::Deleted {
                object,
                type_name,
                deletes,
            } => FrameChange::Deleted {
                object: object.clone(),
                type_name: type_name.typed(),
                deletes: keys(deletes),
            },
            Self::Retyped {
                object,
                pre_type,
                post_type,
            } => FrameChange::Retyped {
                object: object.clone(),
                pre_type: pre_type.typed(),
                post_type: post_type.typed(),
            },
            Self::Link {
                relationship,
                difference,
                source,
                target,
                modifies,
            } => FrameChange::Link {
                relationship: relationship.typed(),
                difference: match difference {
                    LinkDifferenceWire::Added => LinkDifference::Added,
                    LinkDifferenceWire::Removed => LinkDifference::Removed,
                },
                source: source.typed(),
                target: target.typed(),
                modifies: keys(modifies),
            },
        }
    }
}

/// FR-115's evaluated frame witness.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct FrameWitnessRecord {
    pub(super) code: String,
    pub(super) cause: String,
    invocation: DocumentRefWire,
    pre: DocumentRefWire,
    post: DocumentRefWire,
    population: String,
    change: FrameChangeWire,
}

impl From<&FrameWitness> for FrameWitnessRecord {
    fn from(value: &FrameWitness) -> Self {
        Self {
            code: value.code.as_str().to_owned(),
            cause: value.cause.to_owned(),
            invocation: DocumentRefWire::from(&value.invocation),
            pre: DocumentRefWire::from(&value.pre),
            post: DocumentRefWire::from(&value.post),
            population: value.population.as_str().to_owned(),
            change: FrameChangeWire::from(&value.change),
        }
    }
}

impl FrameWitnessRecord {
    #[ix_trace_rs::string_edge]
    pub(super) fn typed(&self) -> Result<FrameWitness, NativeRunReadError> {
        if self.code != "frame_violation" || self.cause != "unauthorized-change" {
            return Err(NativeRunReadError::invalid(
                "disposition.refusal.frame_witness",
                "frame witness code or cause disagrees with catalog",
            ));
        }
        if let FrameChangeWire::Link { source, .. } = &self.change {
            if source.population != self.population {
                return Err(NativeRunReadError::invalid(
                    "disposition.refusal.frame_witness.population",
                    "link witness population is not its source end's population",
                ));
            }
        }
        Ok(FrameWitness {
            code: Code::FrameViolation,
            cause: "unauthorized-change",
            invocation: self.invocation.typed(),
            pre: self.pre.typed(),
            post: self.post.typed(),
            population: fsl_semantics::model::key::PopulationKey::decode(self.population.clone()),
            change: self.change.typed(),
        })
    }
}

/// An operation contract violation's named clause.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct OperationContract {
    pub operation: DeclarationKeyWire,
    pub name: String,
    pub kind: OperationClause,
    pub position: usize,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub artifact: Option<String>,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub span: Option<fsl_foundation::SourceCoordinates>,
    pub location: CallLocation,
    pub member: String,
}

impl From<&crate::spine::run_vocabulary::OperationContractViolation> for OperationContract {
    #[implements("FR-702-AC-1", "FR-702-AC-2")]
    fn from(value: &crate::spine::run_vocabulary::OperationContractViolation) -> Self {
        Self {
            operation: DeclarationKeyWire::from(&value.operation),
            name: value.operation_name.clone(),
            kind: OperationClause::from(value.kind),
            position: value.position,
            artifact: value.artifact.clone(),
            span: value.span,
            location: CallLocation::from(
                &filament_semantic_value::location::ExpressionLocation::root(value.origin.clone()),
            ),
            member: value.member.to_string(),
        }
    }
}

/// FSpec FR-352's `disposition` member.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct Disposition {
    pub(super) stage: Stage,
    pub category: Category,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub truth: Option<bool>,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub outcome: Option<Outcome>,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub internal_fault: Option<InternalFault>,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub refusal: Option<RefusalRecord>,
    /// The temporal row, which `temporal` writes and decodes.
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub temporal: Option<serde_json::Value>,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub operation_contract: Option<OperationContract>,
}

impl Disposition {
    /// An empty disposition at `stage` with the catalog `category`.
    #[doc(hidden)]
    pub fn new(
        stage: super::super::ClauseRunStage,
        category: Category,
        fault: Option<&fsl_foundation::diagnostic::FaultEnvelope>,
    ) -> Self {
        Self {
            stage: Stage::of(stage),
            category,
            truth: None,
            outcome: None,
            internal_fault: fault.map(InternalFault::from_envelope),
            refusal: None,
            temporal: None,
            operation_contract: None,
        }
    }
}

/// The effective limits of a `model` trace (FR-641-AC-8).
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct ModelLimits {
    #[serde(rename = "expansion.max_candidates")]
    pub max_candidates: String,
}

/// One decision-support pair of a finite-window result (FR-501).
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct SupportWire {
    pub position: u64,
    pub atom: String,
}

/// One `late` entry of a finite-window result (FR-501).
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct LateWire {
    pub position: u64,
    pub observation: String,
    pub stamp: u64,
    pub arrival: u64,
    pub anchors: Vec<u64>,
}

/// One `admitted_late` entry of a superseding repair (FR-526).
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct AdmittedWire {
    pub position: u64,
    pub observation: String,
}

/// The clause-run form of `native-run-result/2` (FSpec FR-352 `Members`).
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct ClauseRunDocument {
    pub format: RunResultFormat,
    pub disposition: Disposition,
    pub usage: Usage,
    pub basis: SettlementBasis,
    /// FR-267 "Run identity wire": the compiled package's `{name, lock}`.
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub package_id: Option<filament_contract_model::ContractSourceV1>,
    /// FR-267 "Run identity wire": the driven claim's `{node, occurrence}`.
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub claim: Option<crate::outcome::WireLocus>,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub witness: Option<RecordWire<Box<RawValue>>>,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub extraction: Option<ExtractionRecord>,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub ledger: Option<serde_json::Value>,
    /// FR-641-AC-8, FSpec FR-352-AC-19: the effective limits a `model`
    /// trace ran under, defaults written out, so runs that differ only in a
    /// limit have different result identities. A sample trace writes none.
    #[serde(
        default,
        deserialize_with = "present_object",
        skip_serializing_if = "Option::is_none"
    )]
    pub limits: Option<ModelLimits>,
    pub axes: crate::OutcomeAxes,
    /// FR-501 "Result report": the decision support of a finite-window
    /// result, as `(position, atom)` pairs in canonical positions.
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub support: Option<Vec<SupportWire>>,
    /// FR-501 "Request-file spelling": the observations a late-data cutoff
    /// excluded, written whenever a cutoff is selected.
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub late: Option<Vec<LateWire>>,
    /// FR-526: the late observations a superseding repair admitted.
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub admitted_late: Option<Vec<AdmittedWire>>,
    /// FR-526: the result's identity, its input identity, its relation, its
    /// lineage and the updated evidence ledger.
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub result_identity: Option<String>,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub input_identity: Option<String>,
    #[serde(
        default,
        deserialize_with = "omitted_not_null",
        skip_serializing_if = "Option::is_none"
    )]
    pub relation: Option<serde_json::Value>,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub lineage: Option<u64>,
    #[serde(
        default,
        deserialize_with = "omitted_not_null",
        skip_serializing_if = "Option::is_none"
    )]
    pub evidence_ledger: Option<serde_json::Value>,
}
