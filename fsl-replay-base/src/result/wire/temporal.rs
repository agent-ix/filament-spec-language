// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-352 temporal wire vocabulary shared by replay rows and native results.

use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;
use serde_json::Value;

use crate::result::wire::fairness::fairness_wire;
use crate::result::CauseCodecError;
use crate::shared_wire::StateLocus;
use fsl_eval::temporal::{ObservedLocus, TemporalOutcome};
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::implements;

/// `requires` or `ensures`, the clause list of a model operation.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum OperationClause {
    /// A `requires` clause.
    Requires,
    /// An `ensures` clause.
    Ensures,
}

impl OperationClause {
    /// The wire spelling.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Requires => "requires",
            Self::Ensures => "ensures",
        }
    }
}

impl From<filament_semantic_value::location::OperationClauseKind> for OperationClause {
    fn from(kind: filament_semantic_value::location::OperationClauseKind) -> Self {
        match kind {
            filament_semantic_value::location::OperationClauseKind::Requires => Self::Requires,
            filament_semantic_value::location::OperationClauseKind::Ensures => Self::Ensures,
        }
    }
}

/// Declaration origin of an expression location.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub enum CallOrigin {
    /// Function body clause.
    Body {
        /// Function name.
        function: String,
        /// Body clause index.
        index: usize,
    },
    /// Function measure clause.
    Measure {
        /// Function name.
        function: String,
        /// Measure clause index.
        index: usize,
    },
    /// Standalone expression.
    Expression,
    /// Named type declaration.
    TypeDeclaration {
        /// Type name.
        name: String,
    },
    /// State clause declaration.
    StateClause {
        /// State clause name.
        clause: String,
        /// Clause index.
        index: usize,
    },
    /// Protocol attempt declaration.
    ProtocolAttempt {
        /// Protocol index.
        protocol: usize,
        /// Attempt index.
        attempt: usize,
    },
    /// One of a model operation's kept `requires` or `ensures` clauses.
    ModelOperationClause {
        /// Operation declaration node identity.
        operation: String,
        /// `requires` or `ensures`.
        clause: OperationClause,
        /// Zero-based position in that clause list.
        position: usize,
    },
}

/// Expression location within a declaration.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CallLocation {
    /// Declaration origin of the expression.
    pub origin: CallOrigin,
    /// Child-index path within the origin.
    pub path: Vec<usize>,
}

/// Internal operations on [`CallLocation`] used by higher replay layers.
#[doc(hidden)]
pub trait CallLocationExt: Sized {
    /// The typed location this record restores.
    fn typed(&self) -> filament_semantic_value::location::ExpressionLocation;
}

impl CallLocationExt for CallLocation {
    #[ix_trace_rs::string_edge]
    fn typed(&self) -> filament_semantic_value::location::ExpressionLocation {
        use filament_semantic_value::location::{
            ExpressionLocation as Location, ExpressionOwner as Origin, OperationClauseKind as Kind,
        };
        let origin = match &self.origin {
            CallOrigin::Body { function, index } => Origin::Body {
                function: function.clone(),
                index: *index,
            },
            CallOrigin::Measure { function, index } => Origin::Measure {
                function: function.clone(),
                index: *index,
            },
            CallOrigin::Expression => Origin::Expression,
            CallOrigin::TypeDeclaration { name } => Origin::TypeDeclaration { name: name.clone() },
            CallOrigin::StateClause { clause, index } => Origin::StateClause {
                clause: clause.clone(),
                index: *index,
            },
            CallOrigin::ProtocolAttempt { protocol, attempt } => Origin::ProtocolAttempt {
                protocol: *protocol,
                attempt: *attempt,
            },
            CallOrigin::ModelOperationClause {
                operation,
                clause,
                position,
            } => Origin::ModelOperationClause {
                operation: operation.clone(),
                kind: match clause {
                    OperationClause::Requires => Kind::Requires,
                    OperationClause::Ensures => Kind::Ensures,
                },
                position: *position,
            },
        };
        Location::at(origin, &self.path)
    }
}

impl From<&filament_semantic_value::location::ExpressionLocation> for CallLocation {
    fn from(location: &filament_semantic_value::location::ExpressionLocation) -> Self {
        use filament_semantic_value::location::ExpressionOwner as Origin;
        let origin = match &location.origin {
            Origin::Body { function, index } => CallOrigin::Body {
                function: function.clone(),
                index: *index,
            },
            Origin::Measure { function, index } => CallOrigin::Measure {
                function: function.clone(),
                index: *index,
            },
            Origin::Expression => CallOrigin::Expression,
            Origin::TypeDeclaration { name } => CallOrigin::TypeDeclaration { name: name.clone() },
            Origin::StateClause { clause, index } => CallOrigin::StateClause {
                clause: clause.clone(),
                index: *index,
            },
            Origin::ProtocolAttempt { protocol, attempt } => CallOrigin::ProtocolAttempt {
                protocol: *protocol,
                attempt: *attempt,
            },
            Origin::ModelOperationClause {
                operation,
                kind,
                position,
            } => CallOrigin::ModelOperationClause {
                operation: operation.clone(),
                clause: OperationClause::from(*kind),
                position: *position,
            },
        };
        Self {
            origin,
            path: location.path(),
        }
    }
}

/// A document identity, its two FR-001 labels.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct DocumentRefWire {
    pub authority: String,
    pub identity: String,
}

impl DocumentRefWire {
    #[ix_trace_rs::string_edge]
    #[doc(hidden)]
    pub fn typed(&self) -> DocumentRef {
        DocumentRef {
            authority: self.authority.clone(),
            identity: self.identity.clone(),
        }
    }
}

impl From<&DocumentRef> for DocumentRefWire {
    fn from(value: &DocumentRef) -> Self {
        Self {
            authority: value.authority.clone(),
            identity: value.identity.clone(),
        }
    }
}

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
#[doc(hidden)]
pub enum TemporalWire {
    Inactive,
    Holds,
    Violated {
        position: u64,
        #[serde(skip_serializing_if = "Option::is_none")]
        counterexample: Option<CounterexampleWire>,
    },
    Undefined {
        position: u64,
        #[serde(skip_serializing_if = "Option::is_none")]
        counterexample: Option<CounterexampleWire>,
    },
    InsufficientData {
        position: u64,
        count: u64,
        min_count: u64,
    },
    Pending,
    PendingWindow {
        position: u64,
        deadline: u64,
    },
    PendingNextEvent {
        position: u64,
    },
    Indeterminate {
        position: u64,
        reason: ReasonWire,
    },
    MissingFairnessPremise {
        constraint: Box<RawValue>,
    },
    Incomplete,
    /// A family semantic-incomplete cause, distinct from meter exhaustion.
    FamilyIncomplete {
        code: String,
        cause: String,
        #[serde(skip_serializing_if = "Option::is_none")]
        fields: Option<Value>,
        #[serde(skip_serializing_if = "Option::is_none")]
        occurrence_index: Option<usize>,
        #[serde(skip_serializing_if = "Option::is_none")]
        value_path: Option<Value>,
    },
    ActivationIncomplete {
        position: u64,
        guard: CallLocation,
    },
    WindowLimitReached {
        limit: &'static str,
        value: String,
        setting: &'static str,
    },
    ProgressLimitReached {
        limit: &'static str,
        value: String,
        setting: &'static str,
    },
    ProgressContradicted {
        dimension: &'static str,
        clock: String,
        retained: ProgressValueWire,
        asserted: ProgressValueWire,
    },
    /// A refused `holds` condition, located at its trace position.
    ConditionRefused {
        position: u64,
    },
    TraceRefused {
        variant: &'static str,
        #[serde(skip_serializing_if = "Option::is_none")]
        expected: Option<usize>,
        #[serde(skip_serializing_if = "Option::is_none")]
        found: Option<usize>,
        #[serde(skip_serializing_if = "Option::is_none")]
        profile: Option<&'static str>,
        #[serde(skip_serializing_if = "Option::is_none")]
        position: Option<u64>,
    },
}

/// FR-501's indeterminate reason as the result report spells it.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
#[doc(hidden)]
pub enum ReasonWire {
    MissingValuation {
        position: u64,
        atom: String,
        #[serde(skip_serializing_if = "Option::is_none")]
        instance: Option<String>,
        #[serde(skip_serializing_if = "Option::is_none")]
        also_held_by: Option<Vec<String>>,
    },
    ConflictingValuation {
        position: u64,
        atom: String,
    },
    IncompleteInput,
    MissingHistory,
    StraddlesBound,
}

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
#[doc(hidden)]
pub enum ProgressValueWire {
    Watermark {
        watermark: u64,
    },
    Complete {
        through: u64,
    },
    Incomplete,
    DecisionScope {
        closure: &'static str,
    },
    SurroundingExecution {
        closure: &'static str,
    },
    Position {
        identity: String,
        stamp: u64,
    },
    MonitorBoundary {
        package: String,
        occurrence: u64,
        profile: String,
        first_position: u64,
    },
}

#[derive(Serialize)]
#[serde(untagged)]
#[doc(hidden)]
pub enum CounterexampleWire {
    Observed(Box<ObservedCounterexampleWire>),
    Model(serde_json::Value),
}

#[derive(Serialize)]
#[doc(hidden)]
pub struct ObservedCounterexampleWire {
    #[doc(hidden)]
    pub trace: &'static str,
    #[doc(hidden)]
    pub kind: CounterexampleKindRead,
    #[doc(hidden)]
    pub initial_state: (),
    #[doc(hidden)]
    pub prefix: Vec<StepWire>,
    #[serde(skip_serializing_if = "Option::is_none")]
    #[doc(hidden)]
    pub omitted_prefix: Option<String>,
    #[serde(rename = "loop")]
    #[doc(hidden)]
    pub loop_steps: Vec<StepWire>,
    #[doc(hidden)]
    pub over_binding: (),
    #[doc(hidden)]
    pub fairness: Vec<Box<RawValue>>,
    #[doc(hidden)]
    pub interval: Option<IntervalWire>,
    #[doc(hidden)]
    pub trace_position: u64,
}

/// One counterexample step: a snapshot by its labels, or a record sample by
/// its index in the trace (FR-330-AC-18), with no value.
#[derive(Serialize)]
#[serde(untagged)]
#[doc(hidden)]
pub enum StepWire {
    Document { document: DocumentRefWire },
    Sample { sample: String },
}

impl StepWire {
    #[ix_trace_rs::string_edge]
    #[doc(hidden)]
    pub fn of(document: &fsl_semantics::model::observation::DocumentRef) -> Self {
        if document.authority == crate::shared_wire::SAMPLE_AUTHORITY {
            Self::Sample {
                sample: document.identity.clone(),
            }
        } else {
            Self::Document {
                document: DocumentRefWire::from(document),
            }
        }
    }
}

#[derive(Serialize)]
#[doc(hidden)]
pub struct IntervalWire {
    #[doc(hidden)]
    pub lower: String,
    #[doc(hidden)]
    pub upper: String,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(untagged)]
#[doc(hidden)]
pub enum CounterexampleKindRead {
    Formula(FormulaTag),
    Undefined(UndefinedEnvelope),
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(rename_all = "kebab-case")]
#[doc(hidden)]
pub enum FormulaTag {
    Formula,
}

/// FSpec FR-364's undefined-evaluation envelope, as written and as read.
#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct UndefinedEnvelope {
    #[serde(rename = "type")]
    #[doc(hidden)]
    pub envelope: EnvelopeTag,
    #[serde(rename = "where")]
    #[doc(hidden)]
    pub point: UndefinedPoint,
    #[doc(hidden)]
    pub cause: String,
    /// Required detail for the malformed-number cause.
    #[serde(
        default,
        deserialize_with = "fsl_foundation::serde_object::present",
        skip_serializing_if = "Option::is_none"
    )]
    pub detail: Option<crate::shared_wire::diagnostic::MalformedNumberDetail>,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(rename_all = "kebab-case")]
#[doc(hidden)]
pub enum EnvelopeTag {
    UndefinedEvaluation,
}

/// The envelope's `where`: a supplied position by its document, or a model
/// state by its key.
#[derive(Debug, Deserialize, Serialize)]
#[serde(untagged, deny_unknown_fields)]
#[doc(hidden)]
pub enum UndefinedPoint {
    Observed {
        position: u64,
        document: DocumentRefWire,
        locus: UndefinedLocusRead,
    },
    Model {
        position: u64,
        state_key: StateLocus,
        locus: UndefinedLocusRead,
    },
}

impl UndefinedPoint {
    #[doc(hidden)]
    pub fn locus(&self) -> &UndefinedLocusRead {
        match self {
            Self::Observed { locus, .. } | Self::Model { locus, .. } => locus,
        }
    }

    #[doc(hidden)]
    pub fn position(&self) -> u64 {
        match self {
            Self::Observed { position, .. } | Self::Model { position, .. } => *position,
        }
    }

    #[doc(hidden)]
    pub fn state(&self) -> Option<&StateLocus> {
        match self {
            Self::Model { state_key, .. } => Some(state_key),
            Self::Observed { .. } => None,
        }
    }
}

/// The undefined-evaluation envelope's `locus`, exactly one member: a `holds`
/// atom by its formula node, the `on each` activation guard, or a capture's
/// initializer by its name.
#[derive(Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(rename_all = "snake_case")]
pub enum UndefinedLocusRead {
    /// A `holds` atom, by the checked clause's formula node index.
    FormulaNode(usize),
    /// The `when` condition of the clause's `on each` activation.
    Guard(GuardRead),
    /// A capture's initializer, by the capture's name.
    Capture(String),
}

impl From<&ObservedLocus> for UndefinedLocusRead {
    fn from(locus: &ObservedLocus) -> Self {
        match locus {
            ObservedLocus::Atom(atom) => Self::FormulaNode(atom.index()),
            ObservedLocus::Activation => Self::Guard(GuardRead::OnEach),
            ObservedLocus::Capture(name) => Self::Capture(name.clone()),
        }
    }
}

/// The `guard` locus value.
#[derive(Debug, Deserialize, Serialize, Eq, PartialEq)]
pub enum GuardRead {
    /// The clause's one `on each` guard.
    #[serde(rename = "on-each")]
    OnEach,
}

/// The incomplete limit a window aggregate reports (FR-194).
#[doc(hidden)]
pub const MAX_WINDOW_VALUES: &str = "max_window_values";

#[doc(hidden)]
pub fn replay_outcome_wire(
    outcome: &TemporalOutcome,
    mut owner: Option<&mut fsl_foundation::budget::OutputAdmission>,
    w: fsl_foundation::identity_text::WireLimits<'_>,
) -> Result<Value, CauseCodecError> {
    let wire = match outcome {
        TemporalOutcome::Holds => TemporalWire::Holds,
        TemporalOutcome::Violated { at } => TemporalWire::Violated {
            position: at.index(),
            counterexample: None,
        },
        TemporalOutcome::Undefined(undefined) => TemporalWire::Undefined {
            position: undefined.at.index(),
            counterexample: None,
        },
        TemporalOutcome::InsufficientData(short) => TemporalWire::InsufficientData {
            position: short.at.index(),
            count: short.data.count,
            min_count: short.data.min_count,
        },
        TemporalOutcome::Pending => TemporalWire::Pending,
        TemporalOutcome::MissingFairnessPremise { constraint } => {
            TemporalWire::MissingFairnessPremise {
                constraint: fairness_wire(constraint)?,
            }
        }
        TemporalOutcome::Incomplete(_) => TemporalWire::Incomplete,
        TemporalOutcome::FamilyIncomplete(cause) => {
            retained_family_wire(cause, owner.as_deref_mut(), w)?
        }
        TemporalOutcome::FamilyIncompleteShared(cause) => retained_family_wire(cause, owner, w)?,
        TemporalOutcome::WindowLimitReached(reached) => TemporalWire::WindowLimitReached {
            limit: MAX_WINDOW_VALUES,
            value: reached.limit.to_string(),
            setting: reached.setting,
        },
    };
    let mut value = serde_json::to_value(wire)?;
    if let TemporalOutcome::Undefined(undefined) = outcome {
        value["reason"] =
            Value::String(crate::outcome::label::undefined_reason(&undefined.cause).to_owned());
        if let Some(detail) =
            crate::shared_wire::diagnostic::MalformedNumberDetail::from_cause(&undefined.cause)
        {
            value["detail"] = serde_json::to_value(detail)?;
        }
    }
    Ok(value)
}

#[implements("FR-090-AC-27")]
#[doc(hidden)]
pub fn retained_family_wire(
    cause: &fsl_foundation::semantic_incomplete::SemanticIncomplete,
    owner: Option<&mut fsl_foundation::budget::OutputAdmission>,
    w: fsl_foundation::identity_text::WireLimits<'_>,
) -> Result<TemporalWire, CauseCodecError> {
    let owner = owner.ok_or(CauseCodecError::OutputAdmissionUnavailable)?;
    w.bounds.poll()?;
    owner
        .admit_projected_nodes(1)
        .map_err(CauseCodecError::OutputAdmission)?;
    let bytes = cause.code.len().checked_add(cause.cause.len())
        .ok_or(CauseCodecError::PathAdmissionSizeOverflow)?;
    let _held = w.storage.reserve(filament_exact::length_amount(bytes))?;
    Ok(TemporalWire::FamilyIncomplete {
        code: cause.code.clone(),
        cause: cause.cause.clone(),
        fields: semantic_incomplete_fields(cause, Some(&mut *owner), w)?,
        occurrence_index: cause.occurrence_index,
        value_path: cause
            .source_value_path()
            .map(|path| crate::result::runtime_value_path_json(path, Some(owner), &w))
            .transpose()?,
    })
}

#[implements("FR-090-AC-27", "FSpec-FR-331-AC-87")]
#[doc(hidden)]
pub fn semantic_incomplete_fields(
    cause: &fsl_foundation::semantic_incomplete::SemanticIncomplete,
    owner: Option<&mut fsl_foundation::budget::OutputAdmission>,
    w: fsl_foundation::identity_text::WireLimits<'_>,
) -> Result<Option<Value>, CauseCodecError> {
    use fsl_foundation::semantic_incomplete::IncompleteProjectionState;
    match (cause.projected_fields(), owner) {
        (_, Some(owner)) => {
            crate::result::incomplete_fields_json(cause, owner, w.bounds, w.storage)
        }
        // Only an answer that writes nothing is available without an owner.
        (Ok(None), None) => Ok(None),
        (Err(state @ IncompleteProjectionState::Unavailable), None) => {
            Err(CauseCodecError::IncompleteProjection(state))
        }
        (_, None) => Err(CauseCodecError::OutputAdmissionUnavailable),
    }
}

/// The FR-352 spelling for a replay parity's observed-evaluation locus.
#[doc(hidden)]
pub fn replay_locus_wire(locus: &ObservedLocus) -> Result<Value, CauseCodecError> {
    let wire = UndefinedLocusRead::from(locus);
    Ok(serde_json::to_value(wire)?)
}

#[cfg(test)]
mod tests {
    use super::{replay_locus_wire, replay_outcome_wire};
    use fsl_eval::temporal::{ObservedLocus, TemporalOutcome};
    use ix_trace_rs::trace;

    #[trace("FSpec-TC-2010", "FSpec-FR-323-AC-40")]
    #[test]
    fn replay_locus_wire_bytes_are_unchanged() {
        let wire = replay_locus_wire(&ObservedLocus::Activation)
            .expect("the observed activation locus has a wire spelling");
        let bytes = serde_json::to_vec(&wire).expect("the locus wire value serializes");
        assert_eq!(bytes, br#"{"guard":"on-each"}"#);
    }

    #[trace("FSpec-TC-2010", "FSpec-FR-323-AC-40")]
    #[test]
    fn replay_outcome_wire_bytes_are_unchanged() {
        let wire = replay_outcome_wire(&TemporalOutcome::Holds, None, fsl_foundation::identity_text::WireLimits::new(crate::test_support::fixture_bounds(), crate::test_support::fixture_storage()))
            .expect("the holds outcome has a wire spelling");
        let bytes = serde_json::to_vec(&wire).expect("the outcome wire value serializes");
        assert_eq!(bytes, br#"{"kind":"holds"}"#);
    }
}
