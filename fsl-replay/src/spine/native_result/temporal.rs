// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-267 "Temporal disposition wire": the closed `disposition.temporal`
//! member of a `Temporal` selection's stage `evaluate` disposition, its
//! writer and its strict reader.

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;
use serde_json::Value;

use super::wire::{
    present, CallLocation, Category, DeclarationKeyWire, Disposition, DocumentRefWire, Outcome,
    Stage,
};
use super::{NativeRunReadError, NativeRunResultError};
use crate::limits::AccountingLimits;
use crate::model_check::counterexample::{
    CounterexampleKind, ObservedTemporalCounterexample, ObservedTemporalKind, UndefinedLocus,
};
use crate::model_check::limits::ModelCheckLimit;
use crate::proof_result::SettlementBasis;
use crate::result::CauseCodecError;
use crate::spine::{
    ProgressLimitReached, ProgressRefusal, TemporalIndeterminateReason, TemporalPositionRefusal,
    TemporalTraceRefusal, TemporalUndefinedCause, TemporalVerdict, TemporalWindowRefusal,
};
use fsl_foundation::progress::{
    ContradictedDimension, ObservedPosition, ProgressClosure, ProgressCompleteness,
    ProgressContradiction,
};
use fsl_eval::temporal::ObservedLocus;
use fsl_eval::temporal::TemporalOutcome;
use ix_trace_rs::implements;

mod model_read;
mod native_owned;
pub(crate) use crate::shared_wire::model_step::ModelStepRead;
pub(crate) use crate::shared_wire::model_step::ModelTransitionRead;
pub(crate) use crate::shared_wire::model_step::StepTag;
use crate::shared_wire::StateLocus;
pub use model_read::ModelBindingRead;
pub(super) use native_owned::decode_native;

/// The largest integer RFC 8785 serializes exactly (FSpec's `Count` bound).
const MAX_COUNT: u64 = 9_007_199_254_740_991;

/// The incomplete limit a window aggregate reports (FR-194).
pub(crate) const MAX_WINDOW_VALUES: &str = "max_window_values";

/// The undefined reason of a window aggregate short of data (FR-414).
const INSUFFICIENT_DATA: &str = "insufficient-data";

/// The setting that raises `max_window_values`.
const MAX_WINDOW_VALUES_SETTING: &str = "monitor.max_window_values";

/// FR-502's covered-position limit and its setting.
const COVERED_POSITIONS_LIMIT: &str = "node count";
const COVERED_POSITIONS_SETTING: &str = "progress.covered_positions";
/// FR-643's retained-position limit setting, which a monitor session names
/// in the same record.
const RETAINED_POSITIONS_SETTING: &str = "monitor.retained_positions";
const RETAINED_IDENTITIES_SETTING: &str = "monitor.retained_identities";

/// The undefined cause an FR-100 `reason` names: a kernel reason, or a
/// family reason with the empty payload (the outcome carries no `fields`).
pub(crate) fn undefined_cause(reason: &str) -> Option<TemporalUndefinedCause> {
    use filament_exact::Undefined;
    use filament_semantic_value::catalog::{UndefinedReason, UndefinedRecord};
    let kernel = [
        Undefined::DivisionByZero,
        Undefined::IeeeNotFinite,
        Undefined::EmptyReduction,
        Undefined::NoneValue,
        Undefined::NoElement,
        Undefined::SumOutOfDomain,
        Undefined::MalformedNumber,
    ]
    .into_iter()
    .find(|undefined| crate::spine::kernel_undefined_reason(undefined.clone()) == reason)
    .map(TemporalUndefinedCause::Kernel);
    kernel.or_else(|| {
        [
            UndefinedReason::PreconditionFalse,
            UndefinedReason::AbsentKey,
            UndefinedReason::IncompleteClosure,
            UndefinedReason::OnlyNotOne,
        ]
        .into_iter()
        .find(|family| family.as_str() == reason)
        .map(|reason| {
            TemporalUndefinedCause::Family(UndefinedRecord {
                reason,
                fields: BTreeMap::new(),
            })
        })
    })
}

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub(crate) enum TemporalWire {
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
pub(crate) enum ReasonWire {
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
pub(super) enum ProgressValueWire {
    Watermark { watermark: u64 },
    Complete { through: u64 },
    Incomplete,
    DecisionScope { closure: &'static str },
    SurroundingExecution { closure: &'static str },
    Position { identity: String, stamp: u64 },
}

#[derive(Serialize)]
#[serde(untagged)]
pub(super) enum CounterexampleWire {
    Observed(Box<ObservedCounterexampleWire>),
    Model(serde_json::Value),
}

#[derive(Serialize)]
pub(super) struct ObservedCounterexampleWire {
    trace: &'static str,
    kind: CounterexampleKindRead,
    initial_state: (),
    prefix: Vec<StepWire>,
    #[serde(rename = "loop")]
    loop_steps: Vec<StepWire>,
    over_binding: (),
    fairness: Vec<Box<RawValue>>,
    interval: Option<IntervalWire>,
    trace_position: u64,
}

/// One counterexample step: a snapshot by its labels, or a record sample by
/// its index in the trace (FR-330-AC-18), with no value.
#[derive(Serialize)]
#[serde(untagged)]
enum StepWire {
    Document { document: DocumentRefWire },
    Sample { sample: String },
}

impl StepWire {
    #[ix_trace_rs::string_edge]
    fn of(document: &fsl_semantics::model::observation::DocumentRef) -> Self {
        if document.authority == crate::spine::SAMPLE_AUTHORITY {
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
struct IntervalWire {
    lower: String,
    upper: String,
}

/// The canonical FR-364 fairness member `{kind, operation, granularity}`.
pub(crate) fn fairness_wire(
    constraint: &filament_semantic_value::fairness::FairnessConstraint,
) -> Result<Box<RawValue>, CauseCodecError> {
    let bytes = filament_canonical::to_vec(constraint, filament_canonical::Limits::new(u64::MAX))?;
    Ok(serde_json::from_slice(&bytes)?)
}

/// The FR-352 temporal outcome member on an FR-323 replay row, which omits
/// counterexample evidence because the replay row describes its outcome.
pub(crate) fn replay_outcome_wire(
    outcome: &TemporalOutcome,
    mut owner: Option<&mut fsl_foundation::budget::OutputAdmission>,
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
            retained_family_wire(cause, owner.as_deref_mut())?
        }
        TemporalOutcome::FamilyIncompleteShared(cause) => {
            retained_family_wire(cause, owner.as_deref_mut())?
        }
        TemporalOutcome::WindowLimitReached(reached) => TemporalWire::WindowLimitReached {
            limit: MAX_WINDOW_VALUES,
            value: reached.limit.to_string(),
            setting: reached.setting,
        },
    };
    let mut value = serde_json::to_value(wire)?;
    if let TemporalOutcome::Undefined(undefined) = outcome {
        value["reason"] = Value::String(crate::undefined_reason(&undefined.cause).to_owned());
    }
    Ok(value)
}

#[implements("FR-090-AC-27")]
fn retained_family_wire(
    cause: &fsl_foundation::semantic_incomplete::SemanticIncomplete,
    owner: Option<&mut fsl_foundation::budget::OutputAdmission>,
) -> Result<TemporalWire, CauseCodecError> {
    let owner = owner.ok_or(CauseCodecError::OutputAdmissionUnavailable)?;
    for text in [&cause.code, &cause.cause] {
        owner
            .admit_work(1)
            .map_err(CauseCodecError::OutputAdmission)?;
        owner
            .admit_output_materialization(text.len())
            .map_err(CauseCodecError::OutputAdmission)?;
    }
    Ok(TemporalWire::FamilyIncomplete {
        code: cause.code.clone(),
        cause: cause.cause.clone(),
        fields: semantic_incomplete_fields(cause, Some(&mut *owner))?,
        occurrence_index: cause.occurrence_index,
        value_path: cause
            .source_value_path()
            .map(|path| crate::runtime_value_path_json(path, Some(owner)))
            .transpose()?,
    })
}

#[implements("FR-090-AC-27", "FSpec-FR-331-AC-87")]
fn semantic_incomplete_fields(
    cause: &fsl_foundation::semantic_incomplete::SemanticIncomplete,
    owner: Option<&mut fsl_foundation::budget::OutputAdmission>,
) -> Result<Option<Value>, CauseCodecError> {
    use fsl_foundation::semantic_incomplete::IncompleteProjectionState;
    match (cause.projected_fields(), owner) {
        (_, Some(owner)) => crate::incomplete_fields_json(cause, owner),
        // Only an answer that writes nothing is available without an owner.
        (Ok(None), None) => Ok(None),
        (Err(state @ IncompleteProjectionState::Unavailable), None) => {
            Err(CauseCodecError::IncompleteProjection(state))
        }
        (_, None) => Err(CauseCodecError::OutputAdmissionUnavailable),
    }
}

/// The FR-352 spelling for a replay parity's observed-evaluation locus.
pub(crate) fn replay_locus_wire(locus: &ObservedLocus) -> Result<Value, CauseCodecError> {
    let wire = UndefinedLocusRead::from(locus);
    Ok(serde_json::to_value(wire)?)
}

/// The undefined value's FR-100 reason.
fn undefined_reason(cause: &TemporalUndefinedCause) -> &'static str {
    cause.reason()
}

fn counterexample_wire(
    counterexample: &ObservedTemporalCounterexample,
    reason: Option<&'static str>,
) -> Result<CounterexampleWire, NativeRunResultError> {
    let steps: Vec<StepWire> = counterexample
        .prefix
        .iter()
        .map(|step| StepWire::of(&step.document))
        .collect();
    let split = counterexample
        .loop_start
        .and_then(|start| usize::try_from(start).ok())
        .unwrap_or(steps.len())
        .min(steps.len());
    let mut prefix = steps;
    let loop_steps = prefix.split_off(split);
    let position = counterexample.trace_position.index();
    let kind = match (&counterexample.kind, reason) {
        (ObservedTemporalKind::Formula, None) => {
            CounterexampleKindRead::Formula(FormulaTag::Formula)
        }
        (ObservedTemporalKind::UndefinedEvaluation { locus, .. }, Some(cause)) => {
            let document = usize::try_from(position)
                .ok()
                .and_then(|index| counterexample.prefix.get(index))
                .ok_or(NativeRunResultError::Counterexample)?;
            CounterexampleKindRead::Undefined(UndefinedEnvelope {
                envelope: EnvelopeTag::UndefinedEvaluation,
                point: UndefinedPoint::Observed {
                    position,
                    document: DocumentRefWire::from(&document.document),
                    locus: locus.into(),
                },
                cause: cause.to_owned(),
            })
        }
        _ => return Err(NativeRunResultError::Counterexample),
    };
    Ok(CounterexampleWire::Observed(Box::new(
        ObservedCounterexampleWire {
            trace: "observed",
            kind,
            initial_state: (),
            prefix,
            loop_steps,
            over_binding: (),
            fairness: counterexample
                .fairness
                .iter()
                .map(fairness_wire)
                .collect::<Result<_, _>>()?,
            interval: counterexample.interval.map(|interval| IntervalWire {
                lower: interval.lower().to_string(),
                upper: match interval.upper() {
                    filament_semantic_value::bound::TemporalUpper::Finite(upper) => {
                        upper.to_string()
                    }
                    filament_semantic_value::bound::TemporalUpper::Open => "*".to_owned(),
                },
            }),
            trace_position: position,
        },
    )))
}

fn closure(value: ProgressClosure) -> &'static str {
    match value {
        ProgressClosure::Closed => "closed",
        ProgressClosure::Open => "open",
    }
}

fn progress_value_wire(value: &fsl_foundation::progress::ProgressValue) -> ProgressValueWire {
    match value {
        fsl_foundation::progress::ProgressValue::Watermark(watermark) => {
            ProgressValueWire::Watermark {
                watermark: *watermark,
            }
        }
        fsl_foundation::progress::ProgressValue::Completeness(ProgressCompleteness::Complete {
            through,
        }) => ProgressValueWire::Complete { through: *through },
        fsl_foundation::progress::ProgressValue::Completeness(ProgressCompleteness::Incomplete) => {
            ProgressValueWire::Incomplete
        }
        fsl_foundation::progress::ProgressValue::DecisionScope(value) => {
            ProgressValueWire::DecisionScope {
                closure: closure(*value),
            }
        }
        fsl_foundation::progress::ProgressValue::SurroundingExecution(value) => {
            ProgressValueWire::SurroundingExecution {
                closure: closure(*value),
            }
        }
        fsl_foundation::progress::ProgressValue::Position(position) => {
            ProgressValueWire::Position {
                identity: position.identity.clone(),
                stamp: position.stamp,
            }
        }
    }
}

fn dimension(value: ContradictedDimension) -> &'static str {
    match value {
        ContradictedDimension::Watermark => "watermark",
        ContradictedDimension::Completeness => "completeness",
        ContradictedDimension::Closure => "closure",
    }
}

/// The `variant` spelling and payload of a trace refusal other than `Fault`.
#[implements("FR-259-AC-6", "FR-259-AC-7")]
fn trace_variant(refusal: &TemporalTraceRefusal) -> Option<TemporalWire> {
    let wire = |variant| TemporalWire::TraceRefused {
        variant,
        expected: None,
        found: None,
        profile: None,
        position: None,
    };
    Some(match refusal {
        TemporalTraceRefusal::EmptyTrace => wire("empty-trace"),
        TemporalTraceRefusal::TupleArity { expected, found } => TemporalWire::TraceRefused {
            variant: "tuple-arity",
            expected: Some(*expected),
            found: Some(*found),
            profile: None,
            position: None,
        },
        TemporalTraceRefusal::AlignSkipNotLockstep => wire("align-skip-not-lockstep"),
        TemporalTraceRefusal::NotProjectionAligned => wire("not-projection-aligned"),
        TemporalTraceRefusal::EmptyLoop => wire("empty-loop"),
        TemporalTraceRefusal::TraceTooLong => wire("trace-too-long"),
        TemporalTraceRefusal::LassoUnderBoundedProfile { profile } => TemporalWire::TraceRefused {
            variant: "lasso-under-bounded-profile",
            expected: None,
            found: None,
            profile: Some(profile.identity()),
            position: None,
        },
        TemporalTraceRefusal::ProfileNotEvaluated { profile } => TemporalWire::TraceRefused {
            variant: "profile-not-evaluated",
            expected: None,
            found: None,
            profile: Some(profile.identity()),
            position: None,
        },
        TemporalTraceRefusal::Position(TemporalPositionRefusal::NotDecimal) => {
            wire("position-not-decimal")
        }
        TemporalTraceRefusal::Position(TemporalPositionRefusal::LeadingZero) => {
            wire("position-leading-zero")
        }
        TemporalTraceRefusal::Position(TemporalPositionRefusal::Overflow) => {
            wire("position-overflow")
        }
        TemporalTraceRefusal::Position(TemporalPositionRefusal::OutsideTrace { position }) => {
            positioned("position-outside-trace", *position)
        }
        TemporalTraceRefusal::Window(TemporalWindowRefusal::OutsideTrace { position }) => {
            positioned("window-outside-trace", *position)
        }
        TemporalTraceRefusal::Window(TemporalWindowRefusal::WindowKindMismatch) => {
            wire("window-kind-mismatch")
        }
        TemporalTraceRefusal::Window(TemporalWindowRefusal::TimestampsDecrease) => {
            wire("timestamps-decrease")
        }
        TemporalTraceRefusal::SameStampOrderUnavailable { position } => {
            positioned("same-stamp-order-unavailable", *position)
        }
        TemporalTraceRefusal::NativeConstruction(_)
        | TemporalTraceRefusal::Encoding(_)
        | TemporalTraceRefusal::Fault(_) => return None,
    })
}

fn positioned(variant: &'static str, position: u64) -> TemporalWire {
    TemporalWire::TraceRefused {
        variant,
        expected: None,
        found: None,
        profile: None,
        position: Some(position),
    }
}

impl From<&TemporalIndeterminateReason> for ReasonWire {
    fn from(reason: &TemporalIndeterminateReason) -> Self {
        match reason {
            TemporalIndeterminateReason::MissingValuation {
                position,
                atom,
                instance,
                also_held_by,
            } => Self::MissingValuation {
                position: *position,
                atom: atom.clone(),
                instance: instance.clone(),
                also_held_by: instance.as_ref().map(|_| also_held_by.clone()),
            },
            TemporalIndeterminateReason::ConflictingValuation { position, atom } => {
                Self::ConflictingValuation {
                    position: *position,
                    atom: atom.clone(),
                }
            }
            TemporalIndeterminateReason::IncompleteInput => Self::IncompleteInput,
            TemporalIndeterminateReason::MissingHistory => Self::MissingHistory,
            TemporalIndeterminateReason::StraddlesBound => Self::StraddlesBound,
        }
    }
}

/// The model arm of `counterexample`, whose kind is `formula` when `reason`
/// is `None` and else the undefined-evaluation envelope of that reason. The
/// model encoder spells the behaviour; an authored clause's envelope names
/// the clause expression, not an item claim, so it is spelled here.
#[implements("FR-330-AC-21")]
fn model_wire(
    counterexample: &crate::ModelClauseCounterexample,
    reason: Option<&'static str>,
) -> Result<serde_json::Value, NativeRunResultError> {
    let encode = |counterexample| {
        crate::outcome::model_clause_wire(counterexample)
            .map_err(|_| NativeRunResultError::Counterexample)
    };
    let evaluation = match (&counterexample.behaviour.kind, reason) {
        (CounterexampleKind::Formula, None) => return encode(counterexample),
        (CounterexampleKind::UndefinedEvaluation(evaluation), Some(reason))
            if crate::undefined_reason(&evaluation.cause) == reason =>
        {
            evaluation
        }
        _ => return Err(NativeRunResultError::Counterexample),
    };
    let locus = match &evaluation.site.locus {
        UndefinedLocus::Atom(atom) => UndefinedLocusRead::FormulaNode(atom.index()),
        UndefinedLocus::Activation => UndefinedLocusRead::Guard(GuardRead::OnEach),
        UndefinedLocus::Capture(name) => UndefinedLocusRead::Capture(name.clone()),
        _ => return Err(NativeRunResultError::Counterexample),
    };
    let mut behaviour = counterexample.clone();
    behaviour.behaviour.kind = CounterexampleKind::Formula;
    let mut wire = encode(&behaviour)?;
    wire["kind"] = serde_json::to_value(CounterexampleKindRead::Undefined(UndefinedEnvelope {
        envelope: EnvelopeTag::UndefinedEvaluation,
        point: UndefinedPoint::Model {
            position: evaluation.site.position,
            state_key: StateLocus::from(&evaluation.site.state_key),
            locus,
        },
        cause: crate::undefined_reason(&evaluation.cause).to_owned(),
    }))?;
    Ok(wire)
}

/// The counterexample at `at` the report holds, in its wire spelling.
fn checked_counterexample(
    counterexample: Option<&crate::ClauseRunCounterexample>,
    at: u64,
    reason: Option<&'static str>,
) -> Result<CounterexampleWire, NativeRunResultError> {
    let counterexample = counterexample.ok_or(NativeRunResultError::Counterexample)?;
    match counterexample {
        crate::ClauseRunCounterexample::Observed(counterexample) => {
            if counterexample.trace_position.index() != at {
                return Err(NativeRunResultError::Counterexample);
            }
            counterexample_wire(counterexample, reason)
        }
        crate::ClauseRunCounterexample::Model(counterexample) => {
            if counterexample.trace_position.index() != at {
                return Err(NativeRunResultError::Counterexample);
            }
            let mut wire = model_wire(counterexample, reason)?;
            wire["trace_position"] = serde_json::Value::from(at);
            wire["interval"] =
                serde_json::to_value(counterexample.interval.map(|interval| IntervalWire {
                    lower: interval.lower().to_string(),
                    upper: match interval.upper() {
                        filament_semantic_value::bound::TemporalUpper::Finite(upper) => {
                            upper.to_string()
                        }
                        filament_semantic_value::bound::TemporalUpper::Open => "*".to_owned(),
                    },
                }))?;
            Ok(CounterexampleWire::Model(wire))
        }
    }
}

/// FR-283's `counterexample` of a violation or an undefined evaluation, as
/// a JSON value in the one wire spelling; `None` for every other verdict.
pub(super) fn item_counterexample(
    verdict: &TemporalVerdict,
    counterexample: Option<&crate::ClauseRunCounterexample>,
) -> Result<Option<serde_json::Value>, NativeRunResultError> {
    let (at, reason) = match verdict {
        TemporalVerdict::Violated { at } => (*at, None),
        TemporalVerdict::Undefined {
            cause: TemporalUndefinedCause::InsufficientData { .. },
            ..
        } => return Ok(None),
        TemporalVerdict::Undefined { .. } if counterexample.is_none() => return Ok(None),
        TemporalVerdict::Undefined { at, cause } => (*at, Some(undefined_reason(cause))),
        TemporalVerdict::SharedWindowUndefined(evaluation) => {
            let fsl_eval::temporal::WindowVerdict::Undefined(undefined) =
                &evaluation.as_inner().verdict
            else {
                return Err(NativeRunResultError::Counterexample);
            };
            if counterexample.is_none() {
                return Ok(None);
            }
            (
                undefined.at.index(),
                Some(crate::undefined_reason(&undefined.cause)),
            )
        }
        TemporalVerdict::Inactive
        | TemporalVerdict::Holds
        | TemporalVerdict::Pending
        | TemporalVerdict::PendingWindow { .. }
        | TemporalVerdict::PendingNextEvent { .. }
        | TemporalVerdict::Indeterminate { .. }
        | TemporalVerdict::MissingFairnessPremise { .. }
        | TemporalVerdict::Incomplete(_)
        | TemporalVerdict::FamilyIncomplete(_)
        | TemporalVerdict::SharedFamilyIncomplete(_)
        | TemporalVerdict::SharedWindowFamilyIncomplete(_)
        | TemporalVerdict::Cancelled(_)
        | TemporalVerdict::ActivationIncomplete { .. }
        | TemporalVerdict::WindowLimitReached { .. }
        | TemporalVerdict::ProgressLimitReached(_)
        | TemporalVerdict::ExpansionLimitReached(_) => return Ok(None),
    };
    let wire = checked_counterexample(counterexample, at, reason)?;
    Ok(Some(serde_json::to_value(wire)?))
}

/// The `temporal` member and `outcome` of a verdict's table row.
#[implements("FR-090-AC-27")]
pub(super) fn verdict_wire(
    verdict: &TemporalVerdict,
    counterexample: Option<&crate::ClauseRunCounterexample>,
    mut output_owner: Option<&mut fsl_foundation::budget::OutputAdmission>,
) -> Result<(TemporalWire, Option<Outcome>), NativeRunResultError> {
    let checked = |at: u64, reason| checked_counterexample(counterexample, at, reason);
    Ok(match verdict {
        TemporalVerdict::Inactive => (TemporalWire::Inactive, None),
        TemporalVerdict::Holds => (TemporalWire::Holds, None),
        TemporalVerdict::Violated { at } => (
            TemporalWire::Violated {
                position: *at,
                counterexample: Some(checked(*at, None)?),
            },
            None,
        ),
        TemporalVerdict::Undefined {
            at,
            cause:
                TemporalUndefinedCause::InsufficientData {
                    count, min_count, ..
                },
        } => (
            TemporalWire::InsufficientData {
                position: *at,
                count: *count,
                min_count: *min_count,
            },
            Some(Outcome::undefined(INSUFFICIENT_DATA)),
        ),
        TemporalVerdict::Undefined { at, cause } => {
            let reason = undefined_reason(cause);
            (
                TemporalWire::Undefined {
                    position: *at,
                    counterexample: Some(checked(*at, Some(reason))?),
                },
                Some(Outcome::undefined(reason)),
            )
        }
        TemporalVerdict::Pending => (TemporalWire::Pending, None),
        TemporalVerdict::PendingWindow { at, deadline } => (
            TemporalWire::PendingWindow {
                position: *at,
                deadline: *deadline,
            },
            None,
        ),
        TemporalVerdict::PendingNextEvent { at } => {
            (TemporalWire::PendingNextEvent { position: *at }, None)
        }
        TemporalVerdict::Indeterminate { at, reason } => (
            TemporalWire::Indeterminate {
                position: *at,
                reason: ReasonWire::from(reason),
            },
            None,
        ),
        TemporalVerdict::MissingFairnessPremise { constraint } => (
            TemporalWire::MissingFairnessPremise {
                constraint: fairness_wire(constraint)?,
            },
            Some(Outcome::refused(
                "unsupported_projection",
                "missing-fairness-premise",
                None,
            )),
        ),
        TemporalVerdict::Incomplete(incomplete) => {
            (TemporalWire::Incomplete, Some(Outcome::metered(incomplete)))
        }
        TemporalVerdict::FamilyIncomplete(cause) => (
            TemporalWire::FamilyIncomplete {
                code: cause.code.clone(),
                cause: cause.cause.clone(),
                fields: semantic_incomplete_fields(cause, output_owner.as_deref_mut())?,
                occurrence_index: cause.occurrence_index,
                value_path: cause
                    .source_value_path()
                    .map(|path| crate::runtime_value_path_json(path, output_owner.as_deref_mut()))
                    .transpose()?,
            },
            None,
        ),
        TemporalVerdict::SharedFamilyIncomplete(cause) => (
            retained_family_wire(cause, output_owner.as_deref_mut())?,
            None,
        ),
        TemporalVerdict::SharedWindowFamilyIncomplete(evaluation) => {
            let fsl_eval::temporal::WindowVerdict::FamilyIncomplete(cause) =
                &evaluation.as_inner().verdict
            else {
                return Err(NativeRunResultError::Counterexample);
            };
            (
                retained_family_wire(cause, output_owner.as_deref_mut())?,
                None,
            )
        }
        TemporalVerdict::SharedWindowUndefined(evaluation) => {
            let fsl_eval::temporal::WindowVerdict::Undefined(undefined) =
                &evaluation.as_inner().verdict
            else {
                return Err(NativeRunResultError::Counterexample);
            };
            let reason = crate::undefined_reason(&undefined.cause);
            (
                TemporalWire::Undefined {
                    position: undefined.at.index(),
                    counterexample: Some(checked(undefined.at.index(), Some(reason))?),
                },
                Some(Outcome::undefined(reason)),
            )
        }
        // FR-853: a cancelled open clause is FSpec FR-352's `incomplete`
        // row; no limit ran out, so its outcome names none.
        TemporalVerdict::Cancelled(_) => (TemporalWire::Incomplete, None),
        TemporalVerdict::ActivationIncomplete { at, guard } => (
            TemporalWire::ActivationIncomplete {
                position: *at,
                guard: CallLocation::from(guard),
            },
            None,
        ),
        TemporalVerdict::WindowLimitReached {
            limit,
            value,
            setting,
        } => (
            TemporalWire::WindowLimitReached {
                limit,
                value: value.to_string(),
                setting,
            },
            Some(Outcome::incomplete(MAX_WINDOW_VALUES)),
        ),
        TemporalVerdict::ProgressLimitReached(reached) => (
            TemporalWire::ProgressLimitReached {
                limit: reached.limit,
                value: reached.value.to_string(),
                setting: reached.setting,
            },
            None,
        ),
        // FR-267 registers no kind of its own for a model run's stop: it is
        // the `incomplete` row, its outcome naming the limit (the candidate
        // bound `max_candidates`, or the `accounting.*` counter), its value
        // and its setting.
        TemporalVerdict::ExpansionLimitReached(reached) => {
            let limit = match reached.limit {
                ModelCheckLimit::EvaluationMeter { counter } => {
                    AccountingLimits::limit_field(counter)
                }
                other => other.as_str(),
            };
            (
                TemporalWire::Incomplete,
                Some(Outcome::reached(
                    limit,
                    reached.value,
                    reached.limit.setting(),
                )),
            )
        }
    })
}

/// The `temporal` member and `outcome` of a trace refusal, or `None` for a
/// fault or encoding failure, which the disposition writer handles directly.
pub(super) fn refusal_wire(refusal: &TemporalTraceRefusal) -> Option<(TemporalWire, Outcome)> {
    let wire = trace_variant(refusal)?;
    let code = refusal.catalog_code();
    Some((wire, Outcome::refused(code.code(), code.cause(), None)))
}

/// The `temporal` member and `outcome` of an FR-502 contradiction.
pub(super) fn contradiction_wire(refusal: &ProgressRefusal) -> (TemporalWire, Outcome) {
    let contradiction = &refusal.contradiction;
    (
        TemporalWire::ProgressContradicted {
            dimension: dimension(contradiction.dimension),
            clock: contradiction.clock.clone(),
            retained: progress_value_wire(&contradiction.retained),
            asserted: progress_value_wire(&contradiction.asserted),
        },
        Outcome::refused(
            refusal.record.catalog.code(),
            refusal.record.catalog.cause(),
            Some(&refusal.record.fields),
        ),
    )
}

// ---------------------------------------------------------------- reader

/// The strict reader's typed `disposition.temporal` member (FR-267). Its
/// wire form is a closed object tagged by `kind`; `decode` reads it with
/// every failing member's path.
#[derive(Debug, Deserialize)]
#[serde(rename_all = "kebab-case", deny_unknown_fields)]
pub enum TemporalRecord {
    /// A closed, complete scope with no activation and no truth.
    Inactive {},
    /// `Completed(true)`.
    Holds {},
    /// `Completed(false)` at `position`.
    Violated {
        /// The failing trace position.
        position: u64,
        /// The observed-arm counterexample.
        counterexample: CounterexampleRead,
    },
    /// An `Undefined` that is a violation.
    Undefined {
        /// The first undefined position.
        position: u64,
        /// The observed-arm or model-arm evidence.
        #[serde(deserialize_with = "fsl_foundation::serde_object::from_object")]
        counterexample: CounterexampleRead,
    },
    /// A window aggregate held fewer values than its `min_count`.
    InsufficientData {
        /// The activation position.
        position: u64,
        /// The values the window held.
        count: u64,
        /// The term's `min_count`.
        min_count: u64,
    },
    /// A finite prefix that can show no more.
    Pending {},
    /// A finite-window activation whose deadline is still ahead.
    PendingWindow {
        /// The activation position.
        position: u64,
        /// The first watermark tick that can establish the activation.
        deadline: u64,
    },
    /// An event-position activation that only a further event resolves.
    PendingNextEvent {
        /// The activation position.
        position: u64,
    },
    /// A closed finite window whose evidence leaves the truth unresolved.
    Indeterminate {
        /// The activation position.
        position: u64,
        /// Why the evidence is unresolved.
        reason: IndeterminateReasonRead,
    },
    /// The trace carries no enabledness for the clause's fairness set.
    MissingFairnessPremise {
        /// The first constraint of the fairness set.
        constraint: FairnessRead,
    },
    /// The work budget ran out.
    Incomplete {},
    /// A family semantic-incomplete result, separate from meter exhaustion.
    FamilyIncomplete {
        /// The family catalog code.
        code: String,
        /// The cause assigned to `code`.
        cause: String,
        /// Catalog-defined cause fields.
        #[serde(default, deserialize_with = "present")]
        fields: Option<Value>,
        /// The original source occurrence, when the cause identifies one.
        #[serde(default, deserialize_with = "present")]
        occurrence_index: Option<usize>,
        /// Exact typed FR-207 source path, when the original cause owns one.
        #[serde(
            default,
            deserialize_with = "present",
            skip_serializing_if = "Option::is_none"
        )]
        value_path: Option<Value>,
    },
    /// An `on each` guard could not be established.
    ActivationIncomplete {
        /// The guard's trace position.
        position: u64,
        /// The guard's checked location.
        guard: CallLocation,
    },
    /// A window aggregate outgrew `max_window_values`.
    WindowLimitReached {
        /// The limit's name.
        limit: String,
        /// The limit's value in the run.
        #[serde(deserialize_with = "limit_value")]
        value: u64,
        /// The setting that raises it.
        setting: String,
    },
    /// The progress ledger outgrew `progress.covered_positions`.
    ProgressLimitReached {
        /// The limit's name.
        limit: String,
        /// The capacity in the run.
        #[serde(deserialize_with = "limit_value")]
        value: u64,
        /// The setting that raises it.
        setting: String,
    },
    /// The supplied progress contradicts the retained ledger.
    ProgressContradicted {
        /// The contradicted dimension.
        dimension: DimensionRead,
        /// The binding's clock name.
        clock: String,
        /// The retained value.
        retained: ProgressValueRead,
        /// The asserted value.
        asserted: ProgressValueRead,
    },
    /// A refused `holds` condition at a trace position; the outcome carries
    /// its FR-100 refusal record.
    ConditionRefused {
        /// The condition's trace position.
        position: u64,
    },
    /// The evaluator refused the supplied trace.
    TraceRefused {
        /// The `TemporalRefusal` variant spelling.
        variant: String,
        /// `tuple-arity`: the clause's trace variables.
        #[serde(default, deserialize_with = "super::present")]
        expected: Option<usize>,
        /// `tuple-arity`: the components supplied.
        #[serde(default, deserialize_with = "super::present")]
        found: Option<usize>,
        /// The profile identity of a profile refusal.
        #[serde(default, deserialize_with = "super::present")]
        profile: Option<String>,
        /// The refused position of a position or window refusal.
        #[serde(default, deserialize_with = "super::present")]
        position: Option<u64>,
    },
}

/// FR-501's indeterminate reason as read.
#[derive(Debug, Deserialize, Eq, PartialEq)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub enum IndeterminateReasonRead {
    /// A required atom valuation is absent.
    MissingValuation {
        /// Position containing the absent valuation.
        position: u64,
        /// The atom's source text.
        atom: String,
        /// The assessed instance of an instance-bound atom.
        #[serde(default, deserialize_with = "super::present")]
        instance: Option<String>,
        /// The other instances holding a valuation, beside `instance`.
        #[serde(default, deserialize_with = "super::present")]
        also_held_by: Option<Vec<String>>,
    },
    /// Conflicting valuations at one position.
    ConflictingValuation {
        /// Position containing conflicting values.
        position: u64,
        /// The atom's source text.
        atom: String,
    },
    /// The completeness assertion does not cover the window.
    IncompleteInput {},
    /// A past operator reaches before a history cutoff.
    MissingHistory {},
    /// A counter cover straddles an interval boundary.
    StraddlesBound {},
}

impl IndeterminateReasonRead {
    /// The typed reason this record restores.
    pub fn typed(&self) -> TemporalIndeterminateReason {
        match self {
            Self::MissingValuation {
                position,
                atom,
                instance,
                also_held_by,
            } => TemporalIndeterminateReason::MissingValuation {
                position: *position,
                atom: atom.clone(),
                instance: instance.clone(),
                also_held_by: also_held_by.clone().unwrap_or_default(),
            },
            Self::ConflictingValuation { position, atom } => {
                TemporalIndeterminateReason::ConflictingValuation {
                    position: *position,
                    atom: atom.clone(),
                }
            }
            Self::IncompleteInput {} => TemporalIndeterminateReason::IncompleteInput,
            Self::MissingHistory {} => TemporalIndeterminateReason::MissingHistory,
            Self::StraddlesBound {} => TemporalIndeterminateReason::StraddlesBound,
        }
    }
}

/// FR-502's contradicted dimension as read.
#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum DimensionRead {
    /// A regressing watermark.
    Watermark,
    /// A retreating completeness assertion or an uncovered position.
    Completeness,
    /// A reopened closure.
    Closure,
}

/// One side of an FR-502 contradiction as read.
#[derive(Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub enum ProgressValueRead {
    /// A watermark.
    Watermark {
        /// The watermark tick.
        watermark: u64,
    },
    /// A completeness assertion through `through`.
    Complete {
        /// The last covered tick.
        through: u64,
    },
    /// No completeness asserted.
    Incomplete {},
    /// The decision scope's closure.
    DecisionScope {
        /// `closed` or `open`.
        closure: ClosureRead,
    },
    /// The surrounding execution's closure.
    SurroundingExecution {
        /// `closed` or `open`.
        closure: ClosureRead,
    },
    /// A position the retained assertion did not cover.
    Position {
        /// The position's identity.
        identity: String,
        /// The position's stamp.
        stamp: u64,
    },
}

/// A closure as read.
#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ClosureRead {
    /// Nothing more will be added.
    Closed,
    /// More may still be added.
    Open,
}

impl ClosureRead {
    fn typed(self) -> ProgressClosure {
        match self {
            Self::Closed => ProgressClosure::Closed,
            Self::Open => ProgressClosure::Open,
        }
    }
}

impl ProgressValueRead {
    fn typed(&self) -> fsl_foundation::progress::ProgressValue {
        match self {
            Self::Watermark { watermark } => {
                fsl_foundation::progress::ProgressValue::Watermark(*watermark)
            }
            Self::Complete { through } => fsl_foundation::progress::ProgressValue::Completeness(
                ProgressCompleteness::Complete { through: *through },
            ),
            Self::Incomplete {} => fsl_foundation::progress::ProgressValue::Completeness(
                ProgressCompleteness::Incomplete,
            ),
            Self::DecisionScope { closure } => {
                fsl_foundation::progress::ProgressValue::DecisionScope(closure.typed())
            }
            Self::SurroundingExecution { closure } => {
                fsl_foundation::progress::ProgressValue::SurroundingExecution(closure.typed())
            }
            Self::Position { identity, stamp } => {
                fsl_foundation::progress::ProgressValue::Position(Box::new(ObservedPosition {
                    identity: identity.clone(),
                    stamp: *stamp,
                    fingerprint: None,
                }))
            }
        }
    }
}

impl TemporalRecord {
    /// The typed FR-502 contradiction a `progress-contradicted` record
    /// restores.
    pub fn contradiction(&self) -> Option<ProgressContradiction> {
        let Self::ProgressContradicted {
            dimension,
            clock,
            retained,
            asserted,
        } = self
        else {
            return None;
        };
        Some(ProgressContradiction {
            dimension: match dimension {
                DimensionRead::Watermark => ContradictedDimension::Watermark,
                DimensionRead::Completeness => ContradictedDimension::Completeness,
                DimensionRead::Closure => ContradictedDimension::Closure,
            },
            clock: clock.clone(),
            retained: retained.typed(),
            asserted: asserted.typed(),
        })
    }

    /// The typed verdict a verdict row restores, equal to the one written.
    /// `None` for `progress-contradicted` and `trace-refused` (see
    /// [`Self::contradiction`] and [`Self::trace_refusal`]) and for
    /// `condition-refused`, whose outcome carries the refusal record, and
    /// incomplete rows, which preserve their details in the typed row and
    /// outcome members rather than a `TemporalVerdict`. A family undefined
    /// cause restores with empty `fields`: the outcome carries its reason only.
    #[implements("FR-090-AC-27")]
    #[ix_trace_rs::string_edge]
    pub fn verdict(&self) -> Option<TemporalVerdict> {
        Some(match self {
            Self::Inactive {} => TemporalVerdict::Inactive,
            Self::Holds {} => TemporalVerdict::Holds,
            Self::Violated { position, .. } => TemporalVerdict::Violated { at: *position },
            Self::Undefined {
                position,
                counterexample,
            } => TemporalVerdict::Undefined {
                at: *position,
                cause: undefined_cause(counterexample.undefined_reason()?)?,
            },
            Self::InsufficientData {
                position,
                count,
                min_count,
            } => TemporalVerdict::Undefined {
                at: *position,
                cause: TemporalUndefinedCause::InsufficientData {
                    atom: 0,
                    count: *count,
                    min_count: *min_count,
                },
            },
            Self::Pending {} => TemporalVerdict::Pending,
            Self::PendingWindow { position, deadline } => TemporalVerdict::PendingWindow {
                at: *position,
                deadline: *deadline,
            },
            Self::PendingNextEvent { position } => {
                TemporalVerdict::PendingNextEvent { at: *position }
            }
            Self::Indeterminate { position, reason } => TemporalVerdict::Indeterminate {
                at: *position,
                reason: reason.typed(),
            },
            Self::MissingFairnessPremise { constraint } => {
                TemporalVerdict::MissingFairnessPremise {
                    constraint: constraint.typed(),
                }
            }
            Self::FamilyIncomplete {
                code,
                cause,
                fields,
                occurrence_index,
                value_path,
            } => {
                if fields.is_some() || value_path.is_some() {
                    return None;
                }
                TemporalVerdict::FamilyIncomplete(Box::new(
                    fsl_foundation::semantic_incomplete::SemanticIncomplete {
                        code: code.clone(),
                        cause: cause.clone(),
                        fields: fsl_foundation::semantic_incomplete::IncompleteFields::Projected(
                            None,
                        ),
                        occurrence_index: *occurrence_index,
                        value_path: None,
                        source: None,
                    },
                ))
            }
            Self::ActivationIncomplete { position, guard } => {
                TemporalVerdict::ActivationIncomplete {
                    at: *position,
                    guard: guard.typed(),
                }
            }
            Self::WindowLimitReached { value, .. } => TemporalVerdict::WindowLimitReached {
                limit: MAX_WINDOW_VALUES,
                value: *value,
                setting: MAX_WINDOW_VALUES_SETTING,
            },
            Self::ProgressLimitReached { value, setting, .. } => {
                TemporalVerdict::ProgressLimitReached(ProgressLimitReached {
                    limit: COVERED_POSITIONS_LIMIT,
                    value: *value,
                    setting: if setting == RETAINED_POSITIONS_SETTING {
                        RETAINED_POSITIONS_SETTING
                    } else if setting == RETAINED_IDENTITIES_SETTING {
                        RETAINED_IDENTITIES_SETTING
                    } else {
                        COVERED_POSITIONS_SETTING
                    },
                })
            }
            Self::Incomplete {}
            | Self::ProgressContradicted { .. }
            | Self::ConditionRefused { .. }
            | Self::TraceRefused { .. } => {
                return None;
            }
        })
    }

    /// The typed trace refusal a `trace-refused` record restores, equal to
    /// the one written.
    pub fn trace_refusal(&self) -> Option<TemporalTraceRefusal> {
        let Self::TraceRefused {
            variant,
            expected,
            found,
            profile,
            position,
        } = self
        else {
            return None;
        };
        trace_refusal(variant, *expected, *found, profile.as_deref(), *position).ok()
    }

    /// The row's `kind` spelling.
    #[implements("FR-090-AC-27")]
    pub fn kind(&self) -> &'static str {
        match self {
            Self::Inactive {} => "inactive",
            Self::Holds {} => "holds",
            Self::Violated { .. } => "violated",
            Self::Undefined { .. } => "undefined",
            Self::InsufficientData { .. } => "insufficient-data",
            Self::Pending {} => "pending",
            Self::PendingWindow { .. } => "pending-window",
            Self::PendingNextEvent { .. } => "pending-next-event",
            Self::Indeterminate { .. } => "indeterminate",
            Self::MissingFairnessPremise { .. } => "missing-fairness-premise",
            Self::Incomplete {} => "incomplete",
            Self::FamilyIncomplete { .. } => "family-incomplete",
            Self::ActivationIncomplete { .. } => "activation-incomplete",
            Self::WindowLimitReached { .. } => "window-limit-reached",
            Self::ProgressLimitReached { .. } => "progress-limit-reached",
            Self::ProgressContradicted { .. } => "progress-contradicted",
            Self::ConditionRefused { .. } => "condition-refused",
            Self::TraceRefused { .. } => "trace-refused",
        }
    }
}

/// FSpec FR-364's fairness member as read.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
#[allow(
    dead_code,
    reason = "the closed read shape validates every field during deserialization"
)]
pub struct FairnessRead {
    /// `weak` or `strong`.
    pub kind: FairnessKindRead,
    /// `whole` or `each`.
    pub granularity: FairnessGranularityRead,
    /// The resolved operation.
    pub operation: FairnessOperationRead,
}

impl FairnessRead {
    /// The typed constraint this record restores.
    pub(crate) fn typed(&self) -> filament_semantic_value::fairness::FairnessConstraint {
        use filament_semantic_value::fairness::{
            FairnessConstraint, FairnessGranularity, FairnessKind, FairnessOperation,
        };
        FairnessConstraint::new(
            match self.kind {
                FairnessKindRead::Weak => FairnessKind::Weak,
                FairnessKindRead::Strong => FairnessKind::Strong,
            },
            FairnessOperation::new(
                self.operation.declaring_type.typed(),
                self.operation.name.clone(),
            ),
            match self.granularity {
                FairnessGranularityRead::Whole => FairnessGranularity::Whole,
                FairnessGranularityRead::Each => FairnessGranularity::Each,
            },
        )
    }
}

impl EffectiveIdRead {
    /// The typed identity, built from its root owner down without recursion.
    fn typed(&self) -> filament_exact::EffectiveId {
        let key = |original: &DeclarationKeyWire| {
            filament_exact::OriginalDeclarationKey::new(
                original.package.clone(),
                original.node.clone(),
            )
        };
        let mut members = Vec::new();
        let mut root = self;
        while let Some(owner) = root.owner_effective_type.as_deref() {
            members.push(&root.original);
            root = owner;
        }
        members.iter().rev().fold(
            filament_exact::EffectiveId::new(None, key(&root.original)),
            |owner, original| filament_exact::EffectiveId::new(Some(owner), key(original)),
        )
    }
}

/// A fairness kind as read.
#[derive(Debug, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum FairnessKindRead {
    /// Weak fairness.
    Weak,
    /// Strong fairness.
    Strong,
}

/// A fairness granularity as read.
#[derive(Debug, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum FairnessGranularityRead {
    /// Whole-operation fairness.
    Whole,
    /// Per-invocation fairness.
    Each,
}

/// A fairness operation as read.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
#[allow(
    dead_code,
    reason = "the closed read shape validates every field during deserialization"
)]
pub struct FairnessOperationRead {
    /// The declaring type's FR-201 effective identity.
    pub declaring_type: EffectiveIdRead,
    /// The resolved operation name.
    pub name: String,
}

/// FR-201's recursive effective identity as read.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
#[allow(
    dead_code,
    reason = "the closed read shape validates every field during deserialization"
)]
pub struct EffectiveIdRead {
    /// The owner's effective type, `null` at the root.
    #[serde(deserialize_with = "nullable")]
    owner_effective_type: Option<Box<EffectiveIdRead>>,
    /// The original declaration key.
    original: DeclarationKeyWire,
}

/// FSpec FR-364's counterexample as read, with its trace arm checked before use.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
#[allow(
    dead_code,
    reason = "the closed read shape validates every field during deserialization"
)]
pub struct CounterexampleRead {
    trace: TraceArm,
    kind: CounterexampleKindRead,
    #[serde(deserialize_with = "nullable")]
    initial_state: Option<u64>,
    prefix: Vec<StepRead>,
    #[serde(rename = "loop")]
    loop_steps: Vec<StepRead>,
    #[serde(deserialize_with = "nullable")]
    over_binding: Option<ModelBindingRead>,
    fairness: Vec<FairnessRead>,
    #[serde(deserialize_with = "nullable")]
    interval: Option<IntervalRead>,
    trace_position: u64,
}

impl CounterexampleRead {
    /// The prefix's document identities, in order.
    pub fn prefix(&self) -> impl Iterator<Item = (&str, &str)> {
        self.prefix.iter().filter_map(StepRead::parts)
    }

    /// The loop's document identities, in order.
    pub fn loop_documents(&self) -> impl Iterator<Item = (&str, &str)> {
        self.loop_steps.iter().filter_map(StepRead::parts)
    }

    /// Whether this counterexample describes model transitions.
    pub fn is_model(&self) -> bool {
        matches!(self.trace, TraceArm::Model)
    }

    /// The model arm's initial-state index, absent for observed traces.
    pub fn model_initial_state(&self) -> Option<u64> {
        self.initial_state
    }

    /// The model arm's actual typed reference binding.
    pub fn model_over_binding(&self) -> Option<&ModelBindingRead> {
        self.over_binding.as_ref()
    }

    /// The model arm's prefix steps in their recorded order.
    pub fn model_prefix(&self) -> impl Iterator<Item = &ModelStepRead> {
        self.prefix.iter().filter_map(StepRead::model)
    }

    /// The model arm's loop steps in their recorded order.
    pub fn model_loop(&self) -> impl Iterator<Item = &ModelStepRead> {
        self.loop_steps.iter().filter_map(StepRead::model)
    }

    /// The carried model undefined evaluation's state, when present.
    pub fn undefined_state(&self) -> Option<&StateLocus> {
        match &self.kind {
            CounterexampleKindRead::Undefined(envelope) => envelope.point.state(),
            CounterexampleKindRead::Formula(_) => None,
        }
    }

    /// The failing operator interval's `lower` and `upper` spellings.
    pub fn interval(&self) -> Option<(&str, &str)> {
        self.interval
            .as_ref()
            .map(|interval| (interval.lower.as_str(), interval.upper.as_str()))
    }

    /// The trace position.
    pub fn trace_position(&self) -> u64 {
        self.trace_position
    }

    /// The locus of an undefined evaluation's first undefined expression;
    /// `None` for a formula counterexample.
    pub fn undefined_locus(&self) -> Option<&UndefinedLocusRead> {
        match &self.kind {
            CounterexampleKindRead::Undefined(envelope) => Some(envelope.point.locus()),
            CounterexampleKindRead::Formula(_) => None,
        }
    }

    /// The undefined-evaluation envelope's `cause`; `None` for a formula
    /// counterexample.
    fn undefined_reason(&self) -> Option<&str> {
        match &self.kind {
            CounterexampleKindRead::Undefined(envelope) => Some(&envelope.cause),
            CounterexampleKindRead::Formula(_) => None,
        }
    }
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "kebab-case")]
enum TraceArm {
    Observed,
    Model,
}

/// The `counterexample.kind` member, as written and as read.
#[derive(Debug, Deserialize, Serialize)]
#[serde(untagged)]
enum CounterexampleKindRead {
    Formula(FormulaTag),
    Undefined(UndefinedEnvelope),
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(rename_all = "kebab-case")]
enum FormulaTag {
    Formula,
}

/// FSpec FR-364's undefined-evaluation envelope, as written and as read.
#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct UndefinedEnvelope {
    #[serde(rename = "type")]
    envelope: EnvelopeTag,
    #[serde(rename = "where")]
    point: UndefinedPoint,
    cause: String,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(rename_all = "kebab-case")]
enum EnvelopeTag {
    UndefinedEvaluation,
}

/// The envelope's `where`: a supplied position by its document, or a model
/// state by its key.
#[derive(Debug, Deserialize, Serialize)]
#[serde(untagged, deny_unknown_fields)]
enum UndefinedPoint {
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
    fn locus(&self) -> &UndefinedLocusRead {
        match self {
            Self::Observed { locus, .. } | Self::Model { locus, .. } => locus,
        }
    }

    fn position(&self) -> u64 {
        match self {
            Self::Observed { position, .. } | Self::Model { position, .. } => *position,
        }
    }

    fn state(&self) -> Option<&StateLocus> {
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

/// One counterexample step as read: a snapshot by its labels, or a record
/// sample by its index (FR-330-AC-18).
#[derive(Debug)]
enum StepRead {
    Document { document: DocumentRefWire },
    Sample { sample: String },
    Model(ModelStepRead),
}

impl<'de> Deserialize<'de> for StepRead {
    fn deserialize<D: serde::Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        let value = Value::deserialize(decoder)?;
        if value.get("document").is_some() {
            #[derive(Deserialize)]
            #[serde(deny_unknown_fields)]
            struct DocumentStep {
                document: DocumentRefWire,
            }
            let step: DocumentStep =
                serde_path_to_error::deserialize(value).map_err(serde::de::Error::custom)?;
            Ok(Self::Document {
                document: step.document,
            })
        } else if value.get("sample").is_some() {
            #[derive(Deserialize)]
            #[serde(deny_unknown_fields)]
            struct SampleStep {
                sample: String,
            }
            let step: SampleStep =
                serde_path_to_error::deserialize(value).map_err(serde::de::Error::custom)?;
            Ok(Self::Sample {
                sample: step.sample,
            })
        } else {
            let step: ModelStepRead =
                serde_path_to_error::deserialize(value).map_err(serde::de::Error::custom)?;
            // A temporal result step is a source transition or a terminal
            // stutter; graph steps and task transitions are not its arm.
            if step.kind.is_some()
                || step.delay.is_some()
                || matches!(step.transition, ModelTransitionRead::Task(_))
            {
                return Err(serde::de::Error::custom(
                    "a temporal model step has transition and post_state only",
                ));
            }
            Ok(Self::Model(step))
        }
    }
}

impl StepRead {
    /// The step's authority and identity: a sample's is its index.
    fn parts(&self) -> Option<(&str, &str)> {
        match self {
            Self::Document { document } => {
                Some((document.authority.as_str(), document.identity.as_str()))
            }
            Self::Sample { sample } => Some((crate::spine::SAMPLE_AUTHORITY, sample.as_str())),
            Self::Model(_) => None,
        }
    }

    fn typed(&self) -> Option<fsl_semantics::model::observation::DocumentRef> {
        let (authority, identity) = self.parts()?;
        Some(fsl_semantics::model::observation::DocumentRef {
            authority: authority.to_owned(),
            identity: identity.to_owned(),
        })
    }

    fn model(&self) -> Option<&ModelStepRead> {
        match self {
            Self::Model(step) => Some(step),
            Self::Document { .. } | Self::Sample { .. } => None,
        }
    }
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct IntervalRead {
    lower: String,
    upper: String,
}

/// A member that must be present and may be `null`.
fn nullable<'de, D, T>(decoder: D) -> Result<Option<T>, D::Error>
where
    D: serde::Deserializer<'de>,
    T: Deserialize<'de>,
{
    Option::<T>::deserialize(decoder)
}

/// A limit value is a canonical unsigned decimal string, not a JSON number.
fn limit_value<'de, D>(decoder: D) -> Result<u64, D::Error>
where
    D: serde::Deserializer<'de>,
{
    let value = String::deserialize(decoder)?;
    let parsed = value.parse::<u64>().map_err(serde::de::Error::custom)?;
    if parsed.to_string() != value {
        return Err(serde::de::Error::custom(
            "expected a canonical unsigned decimal",
        ));
    }
    Ok(parsed)
}

/// Read `disposition.temporal`: select the row by its `kind`, then read the
/// row's other members as one closed object, naming any failing member by
/// its path.
#[ix_trace_rs::string_edge]
pub(super) fn decode(value: &serde_json::Value) -> Result<TemporalRecord, NativeRunReadError> {
    let serde_json::Value::Object(members) = value else {
        return Err(invalid("disposition.temporal", "expected an object"));
    };
    let Some(serde_json::Value::String(kind)) = members.get("kind") else {
        return Err(invalid(
            "disposition.temporal.kind",
            "expected the row's kind",
        ));
    };
    let mut rest = members.clone();
    rest.remove("kind");
    let tagged = serde_json::Value::Object(serde_json::Map::from_iter([(
        kind.clone(),
        serde_json::Value::Object(rest),
    )]));
    serde_path_to_error::deserialize(tagged).map_err(|error| {
        let path = error.path().to_string();
        // The first segment is the row's kind, which selected the variant.
        let member = if path == "." {
            ".kind".to_owned()
        } else {
            path.split_once('.')
                .map_or_else(String::new, |(_, rest)| format!(".{rest}"))
        };
        NativeRunReadError::MalformedMember {
            member: format!("disposition.temporal{member}"),
            source: error.into_inner(),
        }
    })
}

fn invalid(member: &'static str, reason: &'static str) -> NativeRunReadError {
    NativeRunReadError::invalid(member, reason)
}

/// FSpec FR-364's checks before replay, and FR-267's `trace_position` rule.
fn validate_counterexample(
    counterexample: &CounterexampleRead,
    position: u64,
    reason: Option<&str>,
) -> Result<(), NativeRunReadError> {
    const MEMBER: &str = "disposition.temporal.counterexample";
    let model = counterexample.is_model();
    if model {
        if !counterexample
            .initial_state
            .is_some_and(|index| index <= MAX_COUNT)
        {
            return Err(invalid(
                "disposition.temporal.counterexample.initial_state",
                "a model counterexample needs an initial-state Count",
            ));
        }
        if counterexample.over_binding.is_none() {
            return Err(invalid(
                "disposition.temporal.counterexample.over_binding",
                "an authored model clause needs its typed reference binding",
            ));
        }
    } else if counterexample.initial_state.is_some() || counterexample.over_binding.is_some() {
        return Err(invalid(
            MEMBER,
            "an observed counterexample has no model binding or initial state",
        ));
    }
    for (steps, member) in [
        (
            &counterexample.prefix,
            "disposition.temporal.counterexample.prefix",
        ),
        (
            &counterexample.loop_steps,
            "disposition.temporal.counterexample.loop",
        ),
    ] {
        if steps.iter().any(|step| step.model().is_some() != model) {
            return Err(invalid(member, "step belongs to the other trace arm"));
        }
    }
    if counterexample.trace_position > MAX_COUNT {
        return Err(invalid(
            "disposition.temporal.counterexample.trace_position",
            "trace position exceeds the Count bound",
        ));
    }
    if counterexample.trace_position != position {
        return Err(invalid(
            "disposition.temporal.counterexample.trace_position",
            "trace position differs from position",
        ));
    }
    if !model && counterexample.prefix.is_empty() && counterexample.loop_steps.is_empty() {
        return Err(invalid(
            "disposition.temporal.counterexample.prefix",
            "an observed counterexample holds at least one document",
        ));
    }
    match (&counterexample.kind, reason) {
        (CounterexampleKindRead::Formula(FormulaTag::Formula), None) => Ok(()),
        (CounterexampleKindRead::Undefined(envelope), Some(reason)) => {
            let EnvelopeTag::UndefinedEvaluation = envelope.envelope;
            let last = u64::try_from(counterexample.prefix.len())
                .ok()
                .and_then(|len| if model { Some(len) } else { len.checked_sub(1) });
            if !counterexample.loop_steps.is_empty() || last != Some(position) {
                return Err(invalid(
                    "disposition.temporal.counterexample.loop",
                    "an undefined evaluation is a finite prefix ending at its position",
                ));
            }
            if counterexample.interval.is_some() {
                return Err(invalid(
                    "disposition.temporal.counterexample.interval",
                    "an undefined evaluation carries no interval",
                ));
            }
            let point_matches = match &envelope.point {
                UndefinedPoint::Observed { document, .. } if !model => counterexample
                    .prefix
                    .last()
                    .and_then(StepRead::typed)
                    .is_some_and(|found| found == document.typed()),
                UndefinedPoint::Model { state_key, .. } if model => counterexample
                    .prefix
                    .last()
                    .and_then(StepRead::model)
                    .is_none_or(|step| &step.post_state == state_key),
                UndefinedPoint::Observed { .. } | UndefinedPoint::Model { .. } => false,
            };
            if envelope.point.position() != position || !point_matches {
                return Err(invalid(
                    "disposition.temporal.counterexample.kind.where",
                    "the evaluation point is not the prefix's last position",
                ));
            }
            if envelope.cause != reason {
                return Err(invalid(
                    "disposition.temporal.counterexample.kind.cause",
                    "the envelope cause differs from the outcome reason",
                ));
            }
            Ok(())
        }
        _ => Err(invalid(
            MEMBER,
            "counterexample kind disagrees with the row",
        )),
    }
}

/// The trace refusal a `trace-refused` record names, checking that exactly
/// the variant's payload members are present.
#[ix_trace_rs::string_edge]
fn trace_refusal(
    variant: &str,
    expected: Option<usize>,
    found: Option<usize>,
    profile: Option<&str>,
    position: Option<u64>,
) -> Result<TemporalTraceRefusal, NativeRunReadError> {
    let member = "disposition.temporal";
    let none = |refusal| {
        if expected.is_some() || found.is_some() || profile.is_some() || position.is_some() {
            Err(invalid(member, "trace refusal variant carries no payload"))
        } else {
            Ok(refusal)
        }
    };
    let positioned =
        |refusal: fn(u64) -> TemporalTraceRefusal| match (expected, found, profile, position) {
            (None, None, None, Some(position)) => Ok(refusal(position)),
            _ => Err(invalid(
                "disposition.temporal.position",
                "trace refusal variant needs exactly its position",
            )),
        };
    let profiled = |refusal: fn(
        filament_checked::model::temporal::TemporalProfile,
    ) -> TemporalTraceRefusal| match (expected, found, profile, position) {
        (None, None, Some(identity), None) => {
            fsl_semantics::check::temporal_profile_from_identity(identity)
                .map(refusal)
                .ok_or_else(|| {
                    invalid(
                        "disposition.temporal.profile",
                        "unknown temporal profile identity",
                    )
                })
        }
        _ => Err(invalid(
            "disposition.temporal.profile",
            "trace refusal variant needs exactly its profile",
        )),
    };
    match variant {
        "empty-trace" => none(TemporalTraceRefusal::EmptyTrace),
        "tuple-arity" => match (expected, found, profile, position) {
            (Some(expected), Some(found), None, None) => {
                Ok(TemporalTraceRefusal::TupleArity { expected, found })
            }
            _ => Err(invalid(
                "disposition.temporal.expected",
                "tuple-arity needs exactly expected and found",
            )),
        },
        "align-skip-not-lockstep" => none(TemporalTraceRefusal::AlignSkipNotLockstep),
        "not-projection-aligned" => none(TemporalTraceRefusal::NotProjectionAligned),
        "empty-loop" => none(TemporalTraceRefusal::EmptyLoop),
        "trace-too-long" => none(TemporalTraceRefusal::TraceTooLong),
        "lasso-under-bounded-profile" => {
            profiled(|profile| TemporalTraceRefusal::LassoUnderBoundedProfile { profile })
        }
        "profile-not-evaluated" => {
            profiled(|profile| TemporalTraceRefusal::ProfileNotEvaluated { profile })
        }
        "position-not-decimal" => none(TemporalTraceRefusal::Position(
            TemporalPositionRefusal::NotDecimal,
        )),
        "position-leading-zero" => none(TemporalTraceRefusal::Position(
            TemporalPositionRefusal::LeadingZero,
        )),
        "position-overflow" => none(TemporalTraceRefusal::Position(
            TemporalPositionRefusal::Overflow,
        )),
        "position-outside-trace" => positioned(|position| {
            TemporalTraceRefusal::Position(TemporalPositionRefusal::OutsideTrace { position })
        }),
        "window-outside-trace" => positioned(|position| {
            TemporalTraceRefusal::Window(TemporalWindowRefusal::OutsideTrace { position })
        }),
        "window-kind-mismatch" => none(TemporalTraceRefusal::Window(
            TemporalWindowRefusal::WindowKindMismatch,
        )),
        "timestamps-decrease" => none(TemporalTraceRefusal::Window(
            TemporalWindowRefusal::TimestampsDecrease,
        )),
        "same-stamp-order-unavailable" => {
            positioned(|position| TemporalTraceRefusal::SameStampOrderUnavailable { position })
        }
        _ => Err(invalid(
            "disposition.temporal.variant",
            "unknown trace refusal variant",
        )),
    }
}

/// What a row fixes beside its members.
struct Row {
    category: Category,
    truth: Option<bool>,
    basis: SettlementBasis,
}

/// Check a disposition carrying `temporal` against its FR-267 row, and the
/// document's basis and witness presence.
#[implements("FR-090-AC-27")]
pub(super) fn validate_temporal(
    value: &Disposition,
    temporal: &TemporalRecord,
    basis: &SettlementBasis,
    has_witness: bool,
) -> Result<(), NativeRunReadError> {
    if !matches!(value.stage, Stage::Evaluate) {
        return Err(invalid(
            "disposition.temporal",
            "a temporal disposition is written at stage evaluate only",
        ));
    }
    if has_witness {
        return Err(invalid(
            "witness",
            "a temporal disposition carries no separating witness",
        ));
    }
    if value.refusal.is_some() {
        return Err(invalid(
            "disposition.refusal",
            "a temporal disposition carries no refusal",
        ));
    }
    if value.internal_fault.is_some() {
        return Err(invalid(
            "disposition.internal_fault",
            "a temporal disposition carries no internal fault",
        ));
    }
    let outcome = value.outcome.as_ref();
    let no_outcome = || match outcome {
        None => Ok(()),
        Some(_) => Err(invalid(
            "disposition.outcome",
            "this temporal row carries no outcome",
        )),
    };
    let undefined = |expected: Option<&str>| match outcome {
        Some(Outcome::Undefined { reason })
            if expected.map_or(!is_insufficient_data(reason), |expected| reason == expected) =>
        {
            Ok(reason.as_str())
        }
        _ => Err(invalid(
            "disposition.outcome",
            "outcome disagrees with the temporal row",
        )),
    };
    let incomplete = |window: bool| match outcome {
        Some(Outcome::Incomplete { limit, .. }) if is_window_limit(limit) == window => Ok(()),
        _ => Err(invalid(
            "disposition.outcome",
            "outcome disagrees with the temporal row",
        )),
    };
    let refused = |code: &str, cause: &str, fields: Option<&BTreeMap<String, String>>| match outcome
    {
        Some(Outcome::Refused {
            code: read_code,
            cause: read_cause,
            fields: read_fields,
            locus: None,
            location: None,
        }) if read_code == code
            && read_cause == cause
            && match (read_fields.as_ref(), fields) {
                (None, None) => true,
                (Some(Value::Object(read)), Some(expected)) => {
                    read.len() == expected.len()
                        && expected.iter().all(|(name, text)| {
                            read.get(name).and_then(Value::as_str) == Some(text.as_str())
                        })
                }
                _ => false,
            } =>
        {
            Ok(())
        }
        _ => Err(invalid(
            "disposition.outcome",
            "outcome disagrees with the temporal row",
        )),
    };
    let unsettled = Row {
        category: Category::Pending,
        truth: None,
        basis: SettlementBasis::Unsettled,
    };
    let unavailable = |category| Row {
        category,
        truth: None,
        basis: SettlementBasis::Unavailable,
    };
    let row = match temporal {
        TemporalRecord::Inactive {} => {
            no_outcome()?;
            Row {
                category: Category::Success,
                truth: None,
                basis: SettlementBasis::ClosedScope,
            }
        }
        TemporalRecord::Holds {} => {
            no_outcome()?;
            Row {
                category: Category::Success,
                truth: Some(true),
                basis: SettlementBasis::ClosedScope,
            }
        }
        TemporalRecord::Violated {
            position,
            counterexample,
        } => {
            no_outcome()?;
            validate_counterexample(counterexample, *position, None)?;
            Row {
                category: Category::Violation,
                truth: Some(false),
                basis: SettlementBasis::ClosedScope,
            }
        }
        TemporalRecord::Undefined {
            position,
            counterexample,
        } => {
            let reason = undefined(None)?;
            if undefined_cause(reason).is_none() {
                return Err(invalid(
                    "disposition.outcome.reason",
                    "unknown undefined reason",
                ));
            }
            validate_counterexample(counterexample, *position, Some(reason))?;
            Row {
                category: Category::Violation,
                truth: Some(false),
                basis: SettlementBasis::ClosedScope,
            }
        }
        TemporalRecord::InsufficientData { .. } => {
            undefined(Some(INSUFFICIENT_DATA))?;
            unavailable(Category::Undefined)
        }
        TemporalRecord::Pending {}
        | TemporalRecord::PendingWindow { .. }
        | TemporalRecord::PendingNextEvent { .. } => {
            no_outcome()?;
            unsettled
        }
        TemporalRecord::Indeterminate { reason, .. } => {
            no_outcome()?;
            if let IndeterminateReasonRead::MissingValuation {
                instance,
                also_held_by,
                ..
            } = reason
            {
                if instance.is_some() != also_held_by.is_some() {
                    return Err(invalid(
                        "disposition.temporal.reason.also_held_by",
                        "instance and also_held_by are present together",
                    ));
                }
            }
            unavailable(Category::Indeterminate)
        }
        TemporalRecord::MissingFairnessPremise { .. } => {
            refused("unsupported_projection", "missing-fairness-premise", None)?;
            unavailable(Category::Unsupported)
        }
        TemporalRecord::Incomplete {} => {
            incomplete(false)?;
            unavailable(Category::Incomplete)
        }
        TemporalRecord::FamilyIncomplete { code, .. } => {
            if super::catalog_category(code) != Some(Category::Incomplete.as_str()) {
                return Err(invalid(
                    "disposition.temporal.code",
                    "family-incomplete code must have the incomplete category",
                ));
            }
            no_outcome()?;
            unavailable(Category::Incomplete)
        }
        TemporalRecord::ActivationIncomplete { .. } => {
            no_outcome()?;
            unavailable(Category::Incomplete)
        }
        TemporalRecord::ProgressLimitReached { limit, setting, .. } => {
            if !is_progress_limit(limit, setting) {
                return Err(invalid(
                    "disposition.temporal.limit",
                    "progress limit names node count and progress.covered_positions",
                ));
            }
            no_outcome()?;
            unavailable(Category::Incomplete)
        }
        TemporalRecord::WindowLimitReached { limit, setting, .. } => {
            if !is_window_limit_setting(limit, setting) {
                return Err(invalid(
                    "disposition.temporal.limit",
                    "window limit names max_window_values and its setting",
                ));
            }
            incomplete(true)?;
            unavailable(Category::Incomplete)
        }
        TemporalRecord::ProgressContradicted { .. } => {
            let contradiction = temporal
                .contradiction()
                .ok_or_else(|| invalid("disposition.temporal", "contradiction restores"))?;
            let record = ProgressRefusal::from(contradiction).record;
            let fields: BTreeMap<String, String> = record
                .fields
                .iter()
                .map(|(name, value)| ((*name).to_owned(), value.clone()))
                .collect();
            refused(record.catalog.code(), record.catalog.cause(), Some(&fields))?;
            unavailable(Category::Refusal)
        }
        TemporalRecord::ConditionRefused { .. } => {
            let Some(Outcome::Refused { code, .. }) = outcome else {
                return Err(invalid(
                    "disposition.outcome",
                    "condition refusal needs its FR-100 record",
                ));
            };
            let category = match super::catalog_category(code) {
                Some("refusal") => Category::Refusal,
                Some("unsupported") => Category::Unsupported,
                Some("incomplete") => Category::Incomplete,
                _ => {
                    return Err(invalid(
                        "disposition.outcome.code",
                        "expected a refusal catalog code",
                    ));
                }
            };
            if value.category != category {
                return Err(invalid(
                    "disposition.category",
                    "category disagrees with outcome catalog code",
                ));
            }
            if value.truth.is_some() {
                return Err(invalid(
                    "disposition.truth",
                    "a condition refusal carries no truth",
                ));
            }
            super::validate_disposition(value)?;
            unavailable(category)
        }
        TemporalRecord::TraceRefused {
            variant,
            expected,
            found,
            profile,
            position,
        } => {
            let refusal = trace_refusal(variant, *expected, *found, profile.as_deref(), *position)?;
            let code = refusal.catalog_code();
            refused(code.code(), code.cause(), None)?;
            let category = match fsl_foundation::diagnostic::Code::from_code(code.code())
                .map(fsl_foundation::diagnostic::Code::category)
            {
                Some(filament_semantic_value::catalog::Category::Unsupported) => {
                    Category::Unsupported
                }
                _ => Category::Refusal,
            };
            unavailable(category)
        }
    };
    if value.category != row.category {
        return Err(invalid(
            "disposition.category",
            "category disagrees with the temporal row",
        ));
    }
    if value.truth != row.truth {
        return Err(invalid(
            "disposition.truth",
            "truth disagrees with the temporal row",
        ));
    }
    if *basis != row.basis {
        return Err(invalid("basis", "basis disagrees with the temporal row"));
    }
    Ok(())
}

/// Whether an undefined outcome's `reason` is `insufficient-data`.
#[ix_trace_rs::string_edge]
fn is_insufficient_data(reason: &str) -> bool {
    reason == INSUFFICIENT_DATA
}

/// Whether an incomplete outcome's `limit` is `max_window_values`.
#[ix_trace_rs::string_edge]
fn is_window_limit(limit: &str) -> bool {
    limit == MAX_WINDOW_VALUES
}

/// Whether a progress-limit row names the covered-positions limit and its
/// setting.
#[ix_trace_rs::string_edge]
fn is_progress_limit(limit: &str, setting: &str) -> bool {
    limit == COVERED_POSITIONS_LIMIT
        && (setting == COVERED_POSITIONS_SETTING
            || setting == RETAINED_POSITIONS_SETTING
            || setting == RETAINED_IDENTITIES_SETTING)
}

/// Whether a window-limit row names `max_window_values` and its setting.
#[ix_trace_rs::string_edge]
fn is_window_limit_setting(limit: &str, setting: &str) -> bool {
    limit == MAX_WINDOW_VALUES && setting == MAX_WINDOW_VALUES_SETTING
}

/// FR-267-AC-16: the undefined reason `insufficient-data` and the incomplete
/// limit `max_window_values` belong to their temporal rows only.
pub(super) fn refuse_temporal_only_outcome(
    outcome: Option<&Outcome>,
) -> Result<(), NativeRunReadError> {
    match outcome {
        Some(Outcome::Undefined { reason }) if is_insufficient_data(reason) => Err(invalid(
            "disposition.outcome.reason",
            "insufficient-data is read in the insufficient-data row only",
        )),
        Some(Outcome::Incomplete { limit, .. }) if is_window_limit(limit) => Err(invalid(
            "disposition.outcome.limit",
            "max_window_values is read in the window-limit-reached row only",
        )),
        _ => Ok(()),
    }
}

#[cfg(test)]
mod family_incomplete_reader_tests {
    use super::decode;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-090-AC-27")]
    fn temporal_reader_preserves_family_incomplete_snapshot() {
        let cause = fsl_foundation::semantic_incomplete::SemanticIncomplete {
            code: "unavailable_observation".to_owned(),
            cause: "missing-required-valuation".to_owned(),
            fields: fsl_foundation::semantic_incomplete::IncompleteFields::Projected(None),
            occurrence_index: Some(2),
            value_path: None,
            source: None,
        };
        let verdict = crate::spine::TemporalVerdict::FamilyIncomplete(Box::new(cause));
        let (wire, outcome) = super::verdict_wire(&verdict, None, None)
            .expect("the temporal writer emits the family-incomplete row");
        assert!(outcome.is_none(), "family incomplete has no meter outcome");
        let decoded = decode(&serde_json::to_value(wire).expect("serializes the wire row"))
            .expect("the strict temporal reader accepts its family-incomplete writer row");

        assert!(matches!(
            &decoded,
            super::TemporalRecord::FamilyIncomplete {
                code,
                cause,
                fields: None,
                occurrence_index: Some(2),
                value_path: None,
            } if code == "unavailable_observation"
                && cause == "missing-required-valuation"
        ));
        assert_eq!(decoded.kind(), "family-incomplete");
        assert!(matches!(
            decoded.verdict(),
            Some(crate::spine::TemporalVerdict::FamilyIncomplete(actual))
            if actual.code == "unavailable_observation"
                    && actual.cause == "missing-required-valuation"
                    && actual.projected_fields().is_ok_and(|fields| fields.is_none())
                    && actual.occurrence_index == Some(2)
        ));
        let disposition = super::super::wire::Disposition::new(
            crate::ClauseRunStage::Evaluate,
            super::Category::Incomplete,
            None,
        );
        super::validate_temporal(
            &disposition,
            &decoded,
            &crate::proof_result::SettlementBasis::Unavailable,
            false,
        )
        .expect("the native reader validates family incomplete as unavailable");
    }
}

#[cfg(test)]
mod shared_family_projection_tests {
    use super::*;
    use filament_semantic_value::catalog::projection::{
        FieldFormatter, ProjectionFailure, ProjectionUnavailable,
    };
    use filament_semantic_value::catalog::CatalogCode;
    use filament_semantic_value::incomplete::IncompleteCoded;
    use filament_semantic_value::value_path::{
        ObservationIdentity, RuntimeValuePath, ValuePathStep, ValuePathSubject,
    };
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits};
    use fsl_foundation::semantic_incomplete::{IncompleteFields, IncompleteProjectionState};
    use ix_trace_rs::trace;
    use std::sync::{
        atomic::{AtomicUsize, Ordering},
        Arc,
    };

    #[derive(Debug)]
    struct NativeCause {
        path: RuntimeValuePath,
        visits: Arc<AtomicUsize>,
        capable: bool,
    }
    impl IncompleteCoded for NativeCause {
        fn catalog_code(&self) -> CatalogCode {
            CatalogCode::new("incomplete_population", "unclosed-subtypes")
        }
        fn occurrence_index(&self) -> Option<usize> {
            Some(3)
        }
        fn value_path(&self) -> Option<&RuntimeValuePath> {
            Some(&self.path)
        }
        fn project_incomplete_fields(
            &self,
            output: &mut FieldFormatter<'_>,
        ) -> Result<Option<()>, ProjectionFailure> {
            self.visits.fetch_add(1, Ordering::SeqCst);
            if !self.capable {
                return Err(ProjectionUnavailable.into());
            }
            output.text("type", "Vehicle")?;
            Ok(Some(()))
        }
    }
    fn source(
        visits: &Arc<AtomicUsize>,
        capable: bool,
    ) -> fsl_foundation::semantic_incomplete::SemanticIncomplete {
        fsl_eval::semantic_incomplete::snapshot(Box::new(NativeCause {
            path: RuntimeValuePath {
                observation: ObservationIdentity {
                    authority: "test".into(),
                    identity: "original".into(),
                },
                subject: ValuePathSubject::Object(filament_exact::ObjectReference::new(
                    crate::fixture_universe(1),
                    crate::fixture_effective(2),
                    filament_exact::ObjectId::new("vehicle").unwrap(),
                )),
                steps: vec![
                    ValuePathStep::Member("values".into()),
                    ValuePathStep::MapKey(filament_exact::Value::Integer(
                        filament_exact::Integer::from(7_i64),
                    )),
                ],
            },
            visits: Arc::clone(visits),
            capable,
        }))
    }
    fn owner(work_units: u64) -> OutputAdmission {
        OutputAdmission::new(OutputAdmissionLimits {
            work_units,
            output_bytes: 1_000_000,
        })
    }

    #[test]
    #[trace("FR-090-AC-27", "FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    fn shared_family_projection_preserves_original_wire_and_owner_denial() {
        let owned_visits = Arc::new(AtomicUsize::new(0));
        let mut owned = source(&owned_visits, true);
        let mut owned_owner = owner(1_000_000);
        owned
            .project_fields(&mut |request| owned_owner.admit_value_funding(request))
            .unwrap();
        let (owned_wire, _) = verdict_wire(
            &TemporalVerdict::FamilyIncomplete(Box::new(owned)),
            None,
            Some(&mut owned_owner),
        )
        .unwrap();
        let shared_visits = Arc::new(AtomicUsize::new(0));
        let original = Arc::new(source(&shared_visits, true));
        let original_pointer = original.source.as_deref().unwrap() as *const dyn IncompleteCoded;
        let original_path = original.source_value_path().unwrap() as *const RuntimeValuePath;
        let mut shared_owner = owner(1_000_000);
        let verdict = TemporalVerdict::SharedFamilyIncomplete(Arc::clone(&original));
        let (shared_wire, outcome) = verdict_wire(&verdict, None, Some(&mut shared_owner)).unwrap();
        assert!(outcome.is_none());
        let shared_wire = serde_json::to_value(shared_wire).unwrap();
        assert_eq!(shared_wire, serde_json::to_value(owned_wire).unwrap());
        assert_eq!(shared_wire["code"], "incomplete_population");
        assert_eq!(shared_wire["cause"], "unclosed-subtypes");
        assert_eq!(shared_wire["fields"]["type"], "Vehicle");
        assert_eq!(shared_wire["occurrence_index"], 3);
        assert!(shared_wire["value_path"].is_object());
        assert!(matches!(original.fields, IncompleteFields::Unprojected));
        assert_eq!(shared_visits.load(Ordering::SeqCst), 1);
        assert!(std::ptr::eq(
            original_pointer,
            original.source.as_deref().unwrap()
        ));
        assert_eq!(
            original_path,
            original.source_value_path().unwrap() as *const _
        );
        assert_eq!(Arc::strong_count(&original), 2);
        let mut denied = owner(2);
        assert!(matches!(
            retained_family_wire(&original, Some(&mut denied)),
            Err(CauseCodecError::IncompleteProjectionAdmission(
                OutputAdmissionFailure::Work {
                    limit: 2,
                    consumed: 2,
                    ..
                }
            ))
        ));
        assert_eq!(denied.work_units(), 2);
        assert!(matches!(original.fields, IncompleteFields::Unprojected));
        let cached_visits = Arc::new(AtomicUsize::new(0));
        let mut cached = source(&cached_visits, true);
        cached.fields = IncompleteFields::Unavailable;
        assert!(matches!(
            retained_family_wire(&cached, Some(&mut owner(1_000_000))),
            Err(CauseCodecError::IncompleteProjection(
                IncompleteProjectionState::Unavailable
            ))
        ));
        assert_eq!(cached_visits.load(Ordering::SeqCst), 0);
        let mut pending = source(&Arc::new(AtomicUsize::new(0)), true);
        pending.source = None;
        assert!(matches!(
            retained_family_wire(&pending, Some(&mut owner(1_000_000))),
            Err(CauseCodecError::IncompleteProjection(
                IncompleteProjectionState::Pending
            ))
        ));
        let unavailable_visits = Arc::new(AtomicUsize::new(0));
        let unavailable = source(&unavailable_visits, false);
        assert!(matches!(
            retained_family_wire(&unavailable, Some(&mut owner(1_000_000))),
            Err(CauseCodecError::IncompleteProjection(
                IncompleteProjectionState::Unavailable
            ))
        ));
    }

    #[test]
    #[trace(
        "FR-941-AC-8",
        "FR-090-AC-27",
        "FSpec-FR-331-AC-87",
        "FSpec-FR-145-AC-15"
    )]
    fn owned_temporal_disposition_moves_the_shared_source_and_preserves_denial() {
        let owned = source(&Arc::new(AtomicUsize::new(0)), true);
        let owned = crate::spine::temporal_disposition_json(
            Ok(TemporalOutcome::FamilyIncomplete(Box::new(owned))),
            None,
            &mut owner(1_000_000),
        )
        .expect("the existing owned entry emits the original family row");
        let visits = Arc::new(AtomicUsize::new(0));
        let original = Arc::new(source(&visits, true));
        let pointer = original.source.as_deref().unwrap() as *const dyn IncompleteCoded;
        let actual = crate::spine::temporal_disposition_json(
            Ok(TemporalOutcome::FamilyIncompleteShared(Arc::clone(
                &original,
            ))),
            None,
            &mut owner(1_000_000),
        )
        .expect("the same owned entry accepts a retained original cause");
        assert_eq!(actual, owned);
        assert_eq!(visits.load(Ordering::SeqCst), 1);
        assert_eq!(Arc::strong_count(&original), 1);
        assert!(matches!(original.fields, IncompleteFields::Unprojected));
        assert!(std::ptr::eq(pointer, original.source.as_deref().unwrap()));
        let replay = replay_outcome_wire(
            &TemporalOutcome::FamilyIncompleteShared(Arc::clone(&original)),
            Some(&mut owner(1_000_000)),
        )
        .unwrap();
        assert_eq!(replay, actual["temporal"]);
        let mut denied = owner(2);
        assert!(matches!(
            crate::spine::temporal_disposition_json(
                Ok(TemporalOutcome::FamilyIncompleteShared(Arc::clone(
                    &original
                ))),
                None,
                &mut denied,
            ),
            Err(NativeRunResultError::Witness(
                CauseCodecError::IncompleteProjectionAdmission(OutputAdmissionFailure::Work {
                    limit: 2,
                    consumed: 2,
                    ..
                })
            ))
        ));
        assert_eq!(denied.work_units(), 2);
        assert!(matches!(original.fields, IncompleteFields::Unprojected));
        assert_eq!(Arc::strong_count(&original), 1);
        let mut pending = source(&Arc::new(AtomicUsize::new(0)), true);
        pending.source = None;
        assert!(matches!(
            crate::spine::temporal_disposition_json(
                Ok(TemporalOutcome::FamilyIncompleteShared(Arc::new(pending))),
                None,
                &mut owner(1_000_000),
            ),
            Err(NativeRunResultError::Witness(
                CauseCodecError::IncompleteProjection(IncompleteProjectionState::Pending)
            ))
        ));
        let unavailable = source(&Arc::new(AtomicUsize::new(0)), false);
        assert!(matches!(
            crate::spine::temporal_disposition_json(
                Ok(TemporalOutcome::FamilyIncompleteShared(Arc::new(
                    unavailable
                ))),
                None,
                &mut owner(1_000_000),
            ),
            Err(NativeRunResultError::Witness(
                CauseCodecError::IncompleteProjection(IncompleteProjectionState::Unavailable)
            ))
        ));
    }
}
