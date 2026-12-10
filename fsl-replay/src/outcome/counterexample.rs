// SPDX-License-Identifier: AGPL-3.0-or-later
//! The wire spelling of an `analyze` or `prove` item's counterexample
//! (FR-286 "Analyze items and their counterexamples"): FSpec FR-364's
//! `TemporalCounterexample` over a model subject, and canonical assignments.

use crate::written_operation::OperationIdentities;
use crate::{TaskProductTransition, TaskTransitionIdentity};
use filament_exact::{ObjectReference, Rational, Value};
use filament_semantic_value::fairness::FairnessConstraint;
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::protocol::{
    blocked_json, fairness_json, location_json, ProtocolFairness, ProtocolTransition,
};
use fsl_eval::simulation::SubjectTransition;
use fsl_foundation::node_wire::node_key_to_json;
use ix_trace_rs::implements;
use serde_json::{json, Value as Json};
use std::any::{Any, TypeId};

use super::undefined_reason;
use crate::model_check::counterexample::{
    ClosureStutter, CounterexampleKind, ModelStep, Race, StepSite, TemporalCounterexample,
    UndefinedEvaluation, UndefinedLocus,
};
use crate::refinement::{RefinementFailure, StepRejection};
use crate::shared_wire::graph_evidence::{
    GraphArm, GraphBinding, GraphEvidenceDocument, GraphEvidenceTag, GraphInstanceDocument,
    GraphUndefinedDocument, GraphWhereDocument, GraphWitnessDocument, ModelPathDocument,
    ModelPathTag, PredicateLetter, UndefinedEvaluationTag,
};
use crate::shared_wire::{
    protocol_send_record_wire, protocol_transition_wire, write_reference_identities,
    ProbabilisticBound, StateLocus, TransitionIdentity, WireDefect, WireDefectKind,
};
use crate::spine::{ModelStepRead, ModelTransitionRead, StepTag};

/// Why a counterexample has no wire spelling here.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum CounterexampleWireError {
    /// The counterexample's member has no FR-286 spelling yet.
    #[error("the counterexample's {0} has no wire spelling")]
    Unspelled(&'static str),
    /// The item reads the populations of another model, which the record does
    /// not carry (FSpec FR-485-AC-20).
    #[error("the counterexample's item reads the models {models:?}")]
    CrossModelState {
        /// The context model's name, then each other model's the item reads,
        /// in ascending declaration key.
        models: Vec<String>,
    },
}

/// The checked type and enum declarations used to spell probabilistic values.
/// This keeps one coherent value schema together at the counterexample wire
/// boundary.
pub struct ProbabilisticValueSchema<'a> {
    types: &'a filament_semantic_value::declaration::TypeEnvironment,
    variants: &'a [filament_checked::model::scope::CheckedVariantType],
    enums: &'a [filament_checked::model::scope::CheckedEnumBinding],
    enum_members: Option<&'a filament_semantic_value::enumeration::EnumMemberIndex>,
}

impl<'a> ProbabilisticValueSchema<'a> {
    /// Build the schema from the checked type, variant and source enum
    /// declarations.
    pub fn new(
        types: &'a filament_semantic_value::declaration::TypeEnvironment,
        variants: &'a [filament_checked::model::scope::CheckedVariantType],
        enums: &'a [filament_checked::model::scope::CheckedEnumBinding],
    ) -> Self {
        Self {
            types,
            variants,
            enums,
            enum_members: None,
        }
    }

    /// Add the authenticated enum-member index for values that use enums.
    #[must_use]
    pub fn with_enum_members(
        mut self,
        enum_members: &'a filament_semantic_value::enumeration::EnumMemberIndex,
    ) -> Self {
        self.enum_members = Some(enum_members);
        self
    }

    fn encode(&self, value: &Value) -> Option<Json> {
        match self.enum_members {
            Some(enum_members) => fsl_eval::simulation::model::typed_value_json_with_enum_members(
                value,
                self.types,
                self.variants,
                enum_members,
            ),
            None => fsl_eval::simulation::model::typed_value_json(
                value,
                self.types,
                self.variants,
                self.enums,
            ),
        }
    }
}

/// Why a temporal counterexample document failed its typed FR-364 readback.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum TemporalCounterexampleReadRefusal {
    /// The supplied JSON does not have the canonical typed counterexample's
    /// shape or value at this pointer.
    #[error("malformed temporal counterexample ({cause}) at {pointer}")]
    MalformedWire {
        /// The FR-364 wire cause.
        cause: &'static str,
        /// The JSON pointer of the first disagreement.
        pointer: String,
    },
    /// A well-shaped transition belongs to another subject alphabet.
    #[error("temporal counterexample uses another trace alphabet at {pointer}")]
    TraceAlphabet {
        /// The transition type that selected the other alphabet.
        pointer: String,
    },
    /// A well-shaped task identity disagrees with the recomputed product.
    #[error("invalid task trace value at {pointer}: supplied {supplied}, recomputed {recomputed}")]
    InvalidRuntimeInput {
        /// The JSON pointer of the changed value.
        pointer: String,
        /// The supplied value.
        supplied: String,
        /// The value recomputed from the checked product.
        recomputed: String,
    },
}

/// Why a typed task-product counterexample could not be replayed against its
/// rebuilt product.
#[derive(Clone, Debug, thiserror::Error)]
pub enum TaskProductTraceReplayRefusal {
    /// The native claim does not select one release-backed task set in the
    /// checked source package.
    #[error("task-product replay cannot resolve the checked schedulability claim")]
    Claim,
    /// Initial subject admission refused before task execution.
    #[error("task-product replay subject admission refused: {0}")]
    Admission(#[from] fsl_semantics::model::observation::AdmissionFailure),
    /// The selected release model has no admitted timed reading.
    #[error("task-product replay timed subject refused: {0}")]
    Timed(#[from] fsl_eval::simulation::model::TimedSubjectRefusal),
    /// The checked declarations cannot form the selected task product.
    #[error("task-product replay plan refused: {0}")]
    Plan(#[from] fsl_eval::simulation::model::TaskProductPlanRefusal),
    /// Checker-owned task lowering refused before sequence execution.
    #[error("task-product replay lowering refused: {0}")]
    Lowering(fsl_eval::simulation::model::TaskAutomatonRefusal),
    /// A native finite task identity could not be represented.
    #[error("task-product replay task key refused: {0}")]
    TaskKey(crate::TaskProductKeyRefusal),
    /// Original caller accounting, cancellation or identity admission stopped.
    #[error("task-product replay resources stopped: {0}")]
    Resources(crate::TaskReplayResourceRefusal),
    /// The supplied typed counterexample uses the model transition alphabet.
    #[error("task-product replay received another trace alphabet at {pointer}")]
    TraceAlphabet {
        /// The first transition pointer.
        pointer: String,
    },
    /// A task trace step does not carry the required exact delay.
    #[error("task-product replay is missing a delay at {pointer}")]
    MissingDelay {
        /// The missing delay pointer.
        pointer: String,
    },
    /// The rebuilt product could not replay the typed transition sequence.
    #[error("task-product replay refused the transition sequence: {0}")]
    Product(#[from] fsl_eval::simulation::model::TaskProductReplayRefusal),
    /// The rebuilt product could not form a key for a replayed state.
    #[error("task-product replay could not key a replayed state: {0}")]
    StateKey(#[from] fsl_eval::simulation::model::TaskProductStateKeyRefusal),
    /// A recorded post-state differs from the state's recomputed key.
    #[error("task-product replay found a post-state mismatch at {pointer}")]
    InvalidRuntimeInput {
        /// The first differing JSON pointer.
        pointer: String,
        /// The supplied state key, in canonical hexadecimal form.
        supplied: String,
        /// The recomputed state key, in canonical hexadecimal form.
        recomputed: String,
    },
}

/// A losslessly read task-product FR-364 model trace and its optional
/// inductive queue-growth continuation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskProductCounterexampleDocument {
    /// The typed source-plus-scheduler trace.
    pub counterexample: TemporalCounterexample<TaskProductTransition>,
    /// FSpec FR-364's queue-growth continuation, retained in its wire shape.
    pub queue_growth: Option<Json>,
}

/// Replay a typed temporal trace against a rebuilt task product.
///
/// The transition alphabet is checked before product expansion. Every delay,
/// enabled transition, post-state key and positive-time lasso closure is then
/// checked by the product's FR-237 replay path.
#[allow(private_bounds)] // Only FR-364 subject transitions with canonical spelling are accepted.
#[implements("FR-1051-AC-4", "FR-237-AC-11", "FR-237-AC-12")]
pub fn replay_task_product_trace<T: Spelling + Clone + 'static>(
    subject: &crate::certificate::subject::CheckedSubject<'_>,
    claim: &OccurrenceKey,
    max_clocks: std::num::NonZeroU64,
    counterexample: &TemporalCounterexample<T>,
) -> Result<(), TaskProductTraceReplayRefusal> {
    if TypeId::of::<T>() != TypeId::of::<TaskProductTransition>() {
        return Err(TaskProductTraceReplayRefusal::TraceAlphabet {
            pointer: "/prefix/0/transition/type".to_owned(),
        });
    }
    // The task alphabet has no `closure-stutter` step (FSpec FR-364): a
    // listed one is refused at its `/transition/type`, before the product
    // expands.
    if let Some(step) = counterexample.closure_stutters.first() {
        return Err(TaskProductTraceReplayRefusal::TraceAlphabet {
            pointer: format!("{}/transition/type", step.site.pointer()),
        });
    }
    let crate::certificate::subject::SubjectPackage::Source { package, .. } = subject.package
    else {
        return Err(TaskProductTraceReplayRefusal::Claim);
    };
    let tasks = package.checked().task_sets();
    let checked_claim = tasks
        .claims()
        .iter()
        .find(|selected| {
            fsl_semantics::source::schedule_claim_occurrence(selected).as_ref() == Some(claim)
                && matches!(
                    selected.claim(),
                    filament_checked::model::task::ScheduleClaim::Schedulable(_)
                )
        })
        .ok_or(TaskProductTraceReplayRefusal::Claim)?;
    let task_set = tasks
        .task_set_of(checked_claim)
        .ok_or(TaskProductTraceReplayRefusal::Claim)?;
    let mut releases = tasks
        .releases()
        .iter()
        .filter(|release| release.task_set() == task_set.name());
    let first = releases
        .next()
        .ok_or(TaskProductTraceReplayRefusal::Claim)?;
    let model = first.operation().model();
    let package_identity = &first.operation().key().package;
    if releases.any(|release| {
        release.operation().model() != model
            || &release.operation().key().package != package_identity
    }) {
        return Err(TaskProductTraceReplayRefusal::Claim);
    }
    let system = fsl_eval::simulation::model::ModelSystem::new(subject.simulation())?
        .with_proof_bounds(&subject.proof_bounds);
    let timed = fsl_eval::simulation::model::TimedSystem::in_package_with_max_clocks(
        &system,
        model,
        package_identity,
        max_clocks,
    )?;
    let product =
        fsl_eval::simulation::model::TaskProductSystem::new(timed, &checked_claim.name())?;
    let mut steps = Vec::with_capacity(counterexample.prefix.len());
    for (index, step) in counterexample.prefix.iter().enumerate() {
        let Some(delay) = step.delay.clone() else {
            return Err(TaskProductTraceReplayRefusal::MissingDelay {
                pointer: format!("/prefix/{index}/delay"),
            });
        };
        let Some(transition) = (&step.transition as &dyn Any)
            .downcast_ref::<TaskProductTransition>()
            .cloned()
        else {
            return Err(TaskProductTraceReplayRefusal::TraceAlphabet {
                pointer: format!("/prefix/{index}/transition/type"),
            });
        };
        steps.push(fsl_eval::simulation::model::TaskProductTraceStep {
            delay,
            transition: transition.into(),
        });
    }
    if counterexample
        .lasso
        .as_ref()
        .is_some_and(|lasso| lasso.terminal_stutter)
    {
        let Some(delay) = counterexample
            .lasso
            .as_ref()
            .and_then(|lasso| lasso.terminal_stutter_delay.clone())
        else {
            return Err(TaskProductTraceReplayRefusal::MissingDelay {
                pointer: "/loop/0/delay".to_owned(),
            });
        };
        steps.push(fsl_eval::simulation::model::TaskProductTraceStep {
            delay,
            transition: fsl_eval::simulation::model::TaskProductTransition::TerminalStutter,
        });
    }
    let trace = fsl_eval::simulation::model::TaskProductTrace {
        initial_state: counterexample.initial_state,
        steps,
        lasso_entry: counterexample.lasso.as_ref().map(|lasso| lasso.entry),
    };
    let entry = counterexample.lasso.as_ref().map(|lasso| lasso.entry);
    // A refusal names the step on the wire: steps from the lasso entry are
    // the `loop`, the rest are the `prefix` (FSpec FR-364).
    let step_pointer = |index: usize| match entry {
        Some(entry) if index >= entry => format!("/loop/{}", index - entry),
        _ => format!("/prefix/{index}"),
    };
    let mut key_refusal = None;
    let replayed = product.replay_trace_observed(&trace, |index, state| {
        let Some(step) = counterexample.prefix.get(index) else {
            return Ok(());
        };
        match product.state_key(state) {
            Ok(bytes) => {
                let recomputed = fsl_eval::simulation::StateKey::from_canonical_bytes(bytes);
                if step.post_state == recomputed {
                    return Ok(());
                }
                Err(
                    fsl_eval::simulation::model::TaskProductReplayRefusal::Member {
                        step: Some(index),
                        member: "/post_state".to_owned(),
                        supplied: step.post_state.hex(),
                        recomputed: recomputed.hex(),
                    },
                )
            }
            Err(error) => {
                key_refusal = Some(error);
                Err(fsl_eval::simulation::model::TaskProductReplayRefusal::Transition)
            }
        }
    });
    if let Some(error) = key_refusal {
        return Err(error.into());
    }
    match replayed {
        Ok(_) => Ok(()),
        Err(fsl_eval::simulation::model::TaskProductReplayRefusal::Member {
            step,
            member,
            supplied,
            recomputed,
        }) => Err(TaskProductTraceReplayRefusal::InvalidRuntimeInput {
            pointer: match step {
                Some(index) => format!("{}{member}", step_pointer(index)),
                None => member,
            },
            supplied,
            recomputed,
        }),
        Err(other) => Err(other.into()),
    }
}

/// Read an FSpec FR-364 model-arm counterexample document with step alphabet
/// `T`, `ModelTransition` or `TaskProductTransition` (FR-237 "Reading the
/// wire"). The reader takes no expected value: it reads exactly the FR-331
/// schema members, checks the whole payload's shape first, and returns a step
/// outside `T`'s alphabet as an alphabet refusal only for a payload with no
/// shape fault.
///
/// The model alphabet reads the formula, deadlock and time-lock kinds with their
/// fairness members and `final_delay`; undefined-evaluation, race and loop-proof
/// kinds are refused at `/kind`; [`read_task_temporal_document`] reads the same
/// members over the task-product alphabet.
#[allow(private_bounds)] // The reader accepts only subject types with sealed FR-364 spellings.
#[implements("FSpec-FR-190-AC-33")]
pub fn read_temporal_counterexample<T: Spelling + Clone + 'static>(
    document: &Json,
) -> Result<TemporalCounterexample<T>, TemporalCounterexampleReadRefusal> {
    read_temporal_counterexample_in(document, &OperationIdentities::default())
}

/// [`read_temporal_counterexample`] for the checked package whose source
/// operations are `operations`: a model step whose `operation` is the
/// qualified-name URI of one of them is restored to that operation's
/// declaration identity text (FR-120), which replay compares against. Any
/// other `operation` is read as [`read_temporal_counterexample`] reads it.
///
/// # Errors
/// As [`read_temporal_counterexample`].
#[allow(private_bounds)] // The reader accepts only subject types with sealed FR-364 spellings.
#[implements("FR-120-AC-40")]
#[implements("FR-237-AC-14")]
pub fn read_temporal_counterexample_in<T: Spelling + Clone + 'static>(
    document: &Json,
    operations: &OperationIdentities,
) -> Result<TemporalCounterexample<T>, TemporalCounterexampleReadRefusal> {
    let model_alphabet = TypeId::of::<T>() == TypeId::of::<ModelTransition>();
    let read = read_document(document, model_alphabet)?;
    let task = read.counterexample;
    if TypeId::of::<T>() == TypeId::of::<TaskProductTransition>() {
        return (&task as &dyn Any)
            .downcast_ref::<TemporalCounterexample<T>>()
            .cloned()
            .ok_or_else(unsupported_alphabet);
    }
    if TypeId::of::<T>() != TypeId::of::<ModelTransition>() {
        return Err(unsupported_alphabet());
    }
    let model = restore_model(task, operations)?;
    (&model as &dyn Any)
        .downcast_ref::<TemporalCounterexample<T>>()
        .cloned()
        .ok_or_else(unsupported_alphabet)
}

/// A task-product reading of a model-alphabet document, restored to the
/// model alphabet: every step must be a source step, and each operation is
/// restored to its declaration identity text.
fn restore_model(
    task: TemporalCounterexample<TaskProductTransition>,
    operations: &OperationIdentities,
) -> Result<TemporalCounterexample<ModelTransition>, TemporalCounterexampleReadRefusal> {
    let entry = task.lasso.as_ref().map(|lasso| lasso.entry);
    let mut prefix = Vec::with_capacity(task.prefix.len());
    for (index, step) in task.prefix.iter().enumerate() {
        let TaskProductTransition::Source(transition) = &step.transition else {
            return Err(TemporalCounterexampleReadRefusal::TraceAlphabet {
                pointer: match entry {
                    Some(entry) if index >= entry => {
                        format!("/loop/{}/transition/type", index - entry)
                    }
                    _ => format!("/prefix/{index}/transition/type"),
                },
            });
        };
        let transition = operations.restore(transition.clone()).map_err(|_| {
            TemporalCounterexampleReadRefusal::MalformedWire {
                cause: "invalid-value",
                pointer: format!("/prefix/{index}/transition/operation"),
            }
        })?;
        prefix.push(ModelStep {
            transition,
            post_state: step.post_state.clone(),
            delay: step.delay.clone(),
        });
    }
    Ok(TemporalCounterexample::<ModelTransition> {
        initial_state: task.initial_state,
        prefix,
        over_binding: task.over_binding,
        fairness: task.fairness,
        kind: task.kind,
        lasso: task.lasso,
        blocked: task.blocked,
        refinement: task.refinement,
        final_delay: task.final_delay,
        closure_stutters: task.closure_stutters,
    })
}

fn unsupported_alphabet() -> TemporalCounterexampleReadRefusal {
    TemporalCounterexampleReadRefusal::MalformedWire {
        cause: "unsupported-alphabet",
        pointer: "/".to_owned(),
    }
}

/// Read the task-product subset of an FR-364 model counterexample without an
/// independently supplied typed expectation. The rebuilt product remains
/// responsible for validating enabledness, derived identity and post-state.
pub fn read_task_temporal_document(
    document: &Json,
) -> Result<TaskProductCounterexampleDocument, TemporalCounterexampleReadRefusal> {
    read_document(document, false)
}

use filament_exact::Integer;

fn malformed(cause: &'static str, pointer: impl Into<String>) -> TemporalCounterexampleReadRefusal {
    TemporalCounterexampleReadRefusal::MalformedWire {
        cause,
        pointer: pointer.into(),
    }
}
fn object<'a>(
    value: &'a Json,
    pointer: &str,
) -> Result<&'a serde_json::Map<String, Json>, TemporalCounterexampleReadRefusal> {
    value
        .as_object()
        .ok_or_else(|| malformed("wrong-value-kind", pointer))
}
fn required<'a>(
    value: &'a Json,
    key: &str,
    pointer: &str,
) -> Result<&'a Json, TemporalCounterexampleReadRefusal> {
    value
        .get(key)
        .ok_or_else(|| malformed("missing-member", format!("{pointer}/{key}")))
}
fn exact_members(
    value: &Json,
    required_names: &[&str],
    optional_names: &[&str],
    pointer: &str,
) -> Result<(), TemporalCounterexampleReadRefusal> {
    let found = object(value, pointer)?;
    for name in required_names {
        if !found.contains_key(*name) {
            return Err(malformed("missing-member", format!("{pointer}/{name}")));
        }
    }
    if let Some(name) = found.keys().find(|name| {
        !required_names.contains(&name.as_str()) && !optional_names.contains(&name.as_str())
    }) {
        return Err(malformed("unknown-member", format!("{pointer}/{name}")));
    }
    Ok(())
}
fn read_rational(
    value: &Json,
    pointer: &str,
) -> Result<Rational, TemporalCounterexampleReadRefusal> {
    exact_members(value, &["numerator", "denominator"], &[], pointer)?;
    let integer = |member: &str| -> Result<Integer, TemporalCounterexampleReadRefusal> {
        required(value, member, pointer)?
            .as_str()
            .ok_or_else(|| malformed("wrong-value-kind", format!("{pointer}/{member}")))?
            .parse()
            .map_err(|_| malformed("invalid-value", format!("{pointer}/{member}")))
    };
    Rational::new(integer("numerator")?, integer("denominator")?)
        .map_err(|_| malformed("invalid-value", pointer))
}
fn shared_defect(pointer: &str, defect: WireDefect) -> TemporalCounterexampleReadRefusal {
    let at = format!("{pointer}{}", defect.pointer);
    match defect.kind {
        WireDefectKind::Missing => malformed("missing-member", at),
        WireDefectKind::UnknownMember => malformed("unknown-member", at),
        WireDefectKind::WrongKind => malformed("wrong-value-kind", at),
        WireDefectKind::Invalid => malformed("invalid-value", at),
        WireDefectKind::UnknownVariant => {
            TemporalCounterexampleReadRefusal::TraceAlphabet { pointer: at }
        }
    }
}
fn source_transition(
    value: &Json,
    pointer: &str,
) -> Result<ModelTransition, TemporalCounterexampleReadRefusal> {
    TransitionIdentity::read(value)
        .map(TransitionIdentity::into_model)
        .map_err(|defect| shared_defect(pointer, defect))
}
/// The `post_state` of the step at `pointer`.
fn post_state_key(
    value: &Json,
    pointer: &str,
) -> Result<fsl_eval::simulation::StateKey, TemporalCounterexampleReadRefusal> {
    StateLocus::read(required(value, "post_state", pointer)?)
        .map(StateLocus::into_key)
        .map_err(|defect| shared_defect(&format!("{pointer}/post_state"), defect))
}

/// [`read_task_temporal_document`], also reading FSpec FR-364's
/// `closure-stutter` step into [`TemporalCounterexample::closure_stutters`]
/// when `closure_alphabet`, which only the model alphabet has. Where the
/// alphabet has none the step is the alphabet refusal of any foreign step.
fn read_document(
    document: &Json,
    closure_alphabet: bool,
) -> Result<TaskProductCounterexampleDocument, TemporalCounterexampleReadRefusal> {
    read_document_with(document, closure_alphabet, false).map(|(read, _)| read)
}

/// What a document read for native replay holds beside its typed members.
struct NativeParts {
    /// The claim locus of an `undefined-evaluation` kind, whose typed locus
    /// the wire does not carry.
    undefined_claim: Option<OccurrenceKey>,
    /// The typed reference an `over_binding` names; its instance is the
    /// native subject's to find.
    over_binding: Option<Json>,
}

/// [`read_document`]; in `native` mode it also reads an `undefined-evaluation`
/// kind and a bound `over_binding` as their wire shapes, for the native
/// subject to resolve.
#[ix_trace_rs::string_edge]
fn read_document_with(
    document: &Json,
    closure_alphabet: bool,
    native: bool,
) -> Result<(TaskProductCounterexampleDocument, NativeParts), TemporalCounterexampleReadRefusal> {
    use crate::{TaskTransitionAction as Action, TaskTransitionIdentity};

    #[ix_trace_rs::string_edge]
    fn task_transition(
        value: &Json,
        pointer: &str,
    ) -> Result<TaskTransitionIdentity, TemporalCounterexampleReadRefusal> {
        let action_text = required(value, "action", pointer)?
            .as_str()
            .ok_or_else(|| malformed("wrong-value-kind", format!("{pointer}/action")))?;
        let action = match action_text {
            "activate" => Action::Activate,
            "release" => Action::Release,
            "dispatch" => Action::Dispatch,
            "preempt" => Action::Preempt,
            "resume" => Action::Resume,
            "complete" => Action::Complete,
            "budget-change" => Action::BudgetChange,
            "deadline-miss" => Action::DeadlineMiss,
            _ => return Err(malformed("unknown-variant", format!("{pointer}/action"))),
        };
        let budget_present = value.get("budget_delta").is_some();
        if budget_present != (action == Action::BudgetChange) {
            return Err(malformed(
                "budget-delta-presence",
                format!("{pointer}/budget_delta"),
            ));
        }
        let required_names = [
            "type",
            "action",
            "taskset",
            "task",
            "job",
            "slot",
            "generation",
            "release",
            "source_transition",
            "demand",
            "jitter",
            "deadline",
        ];
        let optional_names = ["priority", "budget_delta"];
        exact_members(value, &required_names, &optional_names, pointer)?;
        if required(value, "type", pointer)?.as_str() != Some("task-transition") {
            return Err(TemporalCounterexampleReadRefusal::TraceAlphabet {
                pointer: format!("{pointer}/type"),
            });
        }
        let string = |member: &str| -> Result<String, TemporalCounterexampleReadRefusal> {
            required(value, member, pointer)?
                .as_str()
                .map(str::to_owned)
                .ok_or_else(|| malformed("wrong-value-kind", format!("{pointer}/{member}")))
        };
        let integer = |member: &str| -> Result<u64, TemporalCounterexampleReadRefusal> {
            required(value, member, pointer)?
                .as_u64()
                .ok_or_else(|| malformed("wrong-value-kind", format!("{pointer}/{member}")))
        };
        let optional_integer = match value.get("priority") {
            None => None,
            Some(value) => Some(
                value
                    .as_u64()
                    .ok_or_else(|| malformed("wrong-value-kind", format!("{pointer}/priority")))?,
            ),
        };
        let source_optional = match required(value, "source_transition", pointer)? {
            Json::Null => None,
            source => Some(source_transition(
                source,
                &format!("{pointer}/source_transition"),
            )?),
        };
        Ok(TaskTransitionIdentity {
            action,
            task_set: string("taskset")?,
            task: string("task")?,
            job: integer("job")?,
            slot: integer("slot")?,
            generation: integer("generation")?,
            release: source_transition(
                required(value, "release", pointer)?,
                &format!("{pointer}/release"),
            )?,
            source_transition: source_optional,
            demand: read_rational(
                required(value, "demand", pointer)?,
                &format!("{pointer}/demand"),
            )?,
            jitter: read_rational(
                required(value, "jitter", pointer)?,
                &format!("{pointer}/jitter"),
            )?,
            deadline: read_rational(
                required(value, "deadline", pointer)?,
                &format!("{pointer}/deadline"),
            )?,
            priority: optional_integer,
            budget_delta: value
                .get("budget_delta")
                .map(|value| read_rational(value, &format!("{pointer}/budget_delta")))
                .transpose()?,
        })
    }
    #[ix_trace_rs::string_edge]
    fn check_step_shape(
        value: &Json,
        pointer: &str,
        model_alphabet: bool,
    ) -> Result<(), TemporalCounterexampleReadRefusal> {
        exact_members(value, &["transition", "post_state"], &["delay"], pointer)?;
        let transition_pointer = format!("{pointer}/transition");
        let transition = required(value, "transition", pointer)?;
        let kind = required(transition, "type", &transition_pointer)?
            .as_str()
            .ok_or_else(|| malformed("wrong-value-kind", format!("{transition_pointer}/type")))?;
        match kind {
            "transition" => exact_members(
                transition,
                &["type", "operation", "receiver", "arguments"],
                &[],
                &transition_pointer,
            ),
            "task-transition" => exact_members(
                transition,
                &[
                    "type",
                    "action",
                    "taskset",
                    "task",
                    "job",
                    "slot",
                    "generation",
                    "release",
                    "source_transition",
                    "demand",
                    "jitter",
                    "deadline",
                ],
                &["priority", "budget_delta"],
                &transition_pointer,
            ),
            "terminal-stutter" | "closure-stutter" => {
                exact_members(transition, &["type"], &[], &transition_pointer)
            }
            _ => {
                // Validate the remainder before returning the alphabet refusal.
                exact_members(transition, &["type"], &[], &transition_pointer)
            }
        }?;
        // The spelling of the key is read with the step; only its shape here.
        let state = required(value, "post_state", pointer)?;
        match StateLocus::read(state) {
            Err(defect) if defect.kind != WireDefectKind::Invalid => {
                return Err(shared_defect(&format!("{pointer}/post_state"), defect));
            }
            _ => {}
        }
        // A source step may omit its delay, and a task step carries its own
        // (FR-237 "Reading the wire"). The terminal stutter carries a delay
        // over a task product and none over the model alphabet. A closure
        // stutter carries none, and a `delay` member is read so that replay can
        // refuse it at its own pointer.
        let delay_optional = matches!(kind, "transition" | "closure-stutter")
            || (model_alphabet && kind == "terminal-stutter");
        if delay_optional && value.get("delay").is_none() {
            return Ok(());
        }
        let _ = read_rational(
            required(value, "delay", pointer)?,
            &format!("{pointer}/delay"),
        )?;
        Ok(())
    }
    #[ix_trace_rs::string_edge]
    fn parse_step(
        value: &Json,
        pointer: &str,
    ) -> Result<ModelStep<TaskProductTransition>, TemporalCounterexampleReadRefusal> {
        let transition = required(value, "transition", pointer)?;
        let transition_pointer = format!("{pointer}/transition");
        let kind = required(transition, "type", &transition_pointer)?
            .as_str()
            .unwrap_or_default();
        let transition = match kind {
            "transition" => {
                TaskProductTransition::Source(source_transition(transition, &transition_pointer)?)
            }
            "task-transition" => TaskProductTransition::Task(Box::new(task_transition(
                transition,
                &transition_pointer,
            )?)),
            "terminal-stutter" => TaskProductTransition::TerminalStutter,
            _ => {
                return Err(TemporalCounterexampleReadRefusal::TraceAlphabet {
                    pointer: format!("{transition_pointer}/type"),
                });
            }
        };
        Ok(ModelStep {
            transition,
            post_state: post_state_key(value, pointer)?,
            delay: value
                .get("delay")
                .map(|delay| read_rational(delay, &format!("{pointer}/delay")))
                .transpose()?,
        })
    }

    fn parse_closure(
        value: &Json,
        site: StepSite,
    ) -> Result<ClosureStutter, TemporalCounterexampleReadRefusal> {
        let pointer = site.pointer();
        let post_state = post_state_key(value, &pointer)?;
        Ok(ClosureStutter {
            site,
            post_state,
            delay: value
                .get("delay")
                .map(|delay| read_rational(delay, &format!("{pointer}/delay")))
                .transpose()?,
        })
    }

    exact_members(
        document,
        &[
            "trace",
            "kind",
            "initial_state",
            "prefix",
            "loop",
            "over_binding",
            "fairness",
            "interval",
            "trace_position",
        ],
        &["final_delay", "queue_growth"],
        "",
    )?;
    let kind_value = required(document, "kind", "")?;
    let mut undefined_claim = None;
    let kind = match kind_value.as_str() {
        Some("formula") => CounterexampleKind::Formula,
        Some("deadlock") => CounterexampleKind::Deadlock,
        Some("time-lock") => CounterexampleKind::TimeLock,
        _ if native
            && kind_value.get("type").and_then(Json::as_str) == Some("undefined-evaluation") =>
        {
            undefined_claim = Some(read_undefined_kind(kind_value)?);
            // The typed locus is the native subject's to find.
            CounterexampleKind::Formula
        }
        _ => return Err(malformed("invalid-value", "/kind")),
    };
    let over_binding = match required(document, "over_binding", "")? {
        Json::Null => None,
        bound if native => Some(read_reference_shape(bound, "/over_binding")?),
        _ => return Err(malformed("invalid-value", "/kind")),
    };
    if required(document, "trace", "")?.as_str() != Some("model")
        || required(document, "interval", "")? != &Json::Null
    {
        return Err(malformed("invalid-value", "/kind"));
    }
    let fairness = required(document, "fairness", "")?
        .as_array()
        .ok_or_else(|| malformed("wrong-value-kind", "/fairness"))?
        .iter()
        .enumerate()
        .map(|(index, member)| {
            serde_json::from_value::<crate::spine::FairnessRead>(member.clone())
                .map(|read| read.typed())
                .map_err(|_| malformed("invalid-value", format!("/fairness/{index}")))
        })
        .collect::<Result<Vec<_>, _>>()?;
    // FSpec FR-417: only a time-lock carries the delay that reaches its state.
    let final_delay = match document.get("final_delay") {
        None => None,
        Some(_) if !matches!(kind, CounterexampleKind::TimeLock) => {
            return Err(malformed("invalid-value", "/final_delay"));
        }
        Some(delay) => Some(read_rational(delay, "/final_delay")?),
    };
    let prefix = required(document, "prefix", "")?
        .as_array()
        .ok_or_else(|| malformed("wrong-value-kind", "/prefix"))?;
    let looped = required(document, "loop", "")?
        .as_array()
        .ok_or_else(|| malformed("wrong-value-kind", "/loop"))?;
    let queue_growth = document.get("queue_growth").cloned();
    // FSpec FR-364 (FR-364-AC-17): a task counterexample whose prefix holds a
    // deadline miss carries exactly one continuation, a non-empty `loop` or a
    // `queue_growth` witness; a bare prefix is refused before replay. A trace
    // with no task miss is the plain finite model-arm shape.
    let holds_miss = prefix.iter().any(|step| {
        let identity = &step["transition"];
        identity["type"] == "task-transition" && identity["action"] == "deadline-miss"
    });
    if holds_miss && looped.is_empty() && queue_growth.is_none() {
        return Err(malformed("missing-member", "/loop"));
    }
    if !looped.is_empty() && queue_growth.is_some() {
        return Err(malformed("invalid-value", "/queue_growth"));
    }
    if queue_growth.is_some() && !holds_miss {
        return Err(malformed("invalid-value", "/queue_growth"));
    }
    if let Some(witness) = &queue_growth {
        if !valid_queue_growth_envelope(witness) {
            return Err(TemporalCounterexampleReadRefusal::InvalidRuntimeInput {
                pointer: "/queue_growth".to_owned(),
                supplied: witness.to_string(),
                recomputed: "a well-formed queue-growth continuation".to_owned(),
            });
        }
    }
    // Shape-check the entire payload before classifying a foreign transition
    // alphabet, so a later malformed member wins over an earlier type.
    for (index, step) in prefix.iter().enumerate() {
        check_step_shape(step, &format!("/prefix/{index}"), closure_alphabet)?;
    }
    for (index, step) in looped.iter().enumerate() {
        check_step_shape(step, &format!("/loop/{index}"), closure_alphabet)?;
    }
    let initial_state = required(document, "initial_state", "")?
        .as_u64()
        .and_then(|value| usize::try_from(value).ok())
        .ok_or_else(|| malformed("wrong-value-kind", "/initial_state"))?;
    let mut steps = Vec::with_capacity(prefix.len() + looped.len());
    let mut closure_stutters = Vec::new();
    let mut alphabet_refusal = None;
    let is_closure = |step: &Json| step["transition"]["type"].as_str() == Some("closure-stutter");
    for (index, step) in prefix.iter().enumerate() {
        if is_closure(step) {
            if closure_alphabet {
                closure_stutters.push(parse_closure(step, StepSite::Prefix(index))?);
            } else {
                alphabet_refusal.get_or_insert(TemporalCounterexampleReadRefusal::TraceAlphabet {
                    pointer: format!("/prefix/{index}/transition/type"),
                });
            }
            continue;
        }
        match parse_step(step, &format!("/prefix/{index}")) {
            Ok(step) => steps.push(step),
            Err(error @ TemporalCounterexampleReadRefusal::TraceAlphabet { .. }) => {
                alphabet_refusal.get_or_insert(error);
            }
            Err(error) => return Err(error),
        }
    }
    let entry = steps.len();
    let terminal_stutter =
        looped.len() == 1 && looped[0]["transition"]["type"].as_str() == Some("terminal-stutter");
    // The terminal-stutter step is never part of the read prefix: replay
    // appends it from `Lasso::terminal_stutter_delay` (FR-249-AC-11).
    let mut stutter_delay = None;
    for (index, step) in looped.iter().enumerate() {
        if is_closure(step) {
            if closure_alphabet {
                closure_stutters.push(parse_closure(step, StepSite::Loop(index))?);
            } else {
                alphabet_refusal.get_or_insert(TemporalCounterexampleReadRefusal::TraceAlphabet {
                    pointer: format!("/loop/{index}/transition/type"),
                });
            }
            continue;
        }
        match parse_step(step, &format!("/loop/{index}")) {
            Ok(step) if terminal_stutter => stutter_delay = step.delay,
            Ok(step) => steps.push(step),
            Err(error @ TemporalCounterexampleReadRefusal::TraceAlphabet { .. }) => {
                alphabet_refusal.get_or_insert(error);
            }
            Err(error) => return Err(error),
        }
    }
    if let Some(error) = alphabet_refusal {
        return Err(error);
    }
    if looped
        .iter()
        .any(|step| step["transition"]["type"] == "terminal-stutter")
        && !terminal_stutter
    {
        return Err(malformed("invalid-value", "/loop/0/transition/type"));
    }
    let lasso = (!looped.is_empty()).then(|| crate::Lasso {
        entry,
        terminal_stutter,
        terminal_stutter_delay: stutter_delay,
    });
    let counterexample = TemporalCounterexample {
        initial_state,
        prefix: steps,
        over_binding: None,
        fairness,
        kind,
        lasso,
        blocked: Vec::new(),
        refinement: None,
        final_delay,
        closure_stutters,
    };
    let position = required(document, "trace_position", "")?;
    let expected_position = if undefined_claim.is_some() {
        // FSpec FR-364: an undefined evaluation is decided at the prefix's end.
        u64::try_from(counterexample.prefix.len())
            .ok()
            .map(Json::from)
    } else if matches!(
        counterexample.kind,
        CounterexampleKind::Deadlock | CounterexampleKind::TimeLock
    ) {
        // FSpec FR-364: a deadlock and a time-lock have no trace position.
        Some(Json::Null)
    } else if queue_growth.is_some() {
        task_miss_position(&counterexample).map(Json::from)
    } else if closure_alphabet
        && counterexample.lasso.is_some()
        && !counterexample
            .prefix
            .iter()
            .any(|step| matches!(&step.transition, TaskProductTransition::Task(_)))
    {
        // A plain model formula lasso is decided at its origin. A payload
        // holding scheduler steps retains its task miss position even when
        // the caller requests the model alphabet, so a valid foreign step
        // reaches the alphabet refusal after the whole shape is checked.
        Some(Json::from(0))
    } else {
        counterexample.trace_position().map(Json::from)
    };
    if expected_position.as_ref() != Some(position) {
        return Err(malformed("invalid-value", "/trace_position"));
    }
    if queue_growth.is_some()
        && task_miss_position(&counterexample)
            != counterexample
                .prefix
                .len()
                .checked_sub(1)
                .and_then(|index| u64::try_from(index).ok())
    {
        return Err(TemporalCounterexampleReadRefusal::InvalidRuntimeInput {
            pointer: "/trace_position".to_owned(),
            supplied: position.to_string(),
            recomputed: "the final deadline-miss step".to_owned(),
        });
    }
    Ok((
        TaskProductCounterexampleDocument {
            counterexample,
            queue_growth,
        },
        NativeParts {
            undefined_claim,
            over_binding,
        },
    ))
}

/// Read the typed task trace when callers do not need to retain a queue-growth
/// continuation value.
pub fn read_task_temporal_counterexample(
    document: &Json,
) -> Result<TemporalCounterexample<TaskProductTransition>, TemporalCounterexampleReadRefusal> {
    read_task_temporal_document(document).map(|read| read.counterexample)
}

/// The claim locus an `undefined-evaluation` kind names: FSpec FR-364's
/// `where.locus` is the item's claim, and the member the typed locus is read
/// from is not on the wire.
fn read_undefined_kind(value: &Json) -> Result<OccurrenceKey, TemporalCounterexampleReadRefusal> {
    exact_members(value, &["type", "where", "cause"], &[], "/kind")?;
    match required(value, "cause", "/kind")?.as_str() {
        Some(cause) if !cause.is_empty() => {}
        Some(_) => return Err(malformed("invalid-value", "/kind/cause")),
        None => return Err(malformed("wrong-value-kind", "/kind/cause")),
    }
    let at = required(value, "where", "/kind")?;
    exact_members(
        at,
        &["position", "state_key", "locus"],
        &["transition", "row"],
        "/kind/where",
    )?;
    if required(at, "position", "/kind/where")?.as_u64().is_none() {
        return Err(malformed("wrong-value-kind", "/kind/where/position"));
    }
    StateLocus::read(required(at, "state_key", "/kind/where")?)
        .map_err(|defect| shared_defect("/kind/where/state_key", defect))?;
    if let Some(transition) = at.get("transition") {
        TransitionIdentity::read(transition)
            .map_err(|defect| shared_defect("/kind/where/transition", defect))?;
    }
    if at.get("row").is_some_and(|row| !row.is_string()) {
        return Err(malformed("wrong-value-kind", "/kind/where/row"));
    }
    let locus = required(at, "locus", "/kind/where")?;
    exact_members(locus, &["node", "occurrence"], &[], "/kind/where/locus")?;
    let node = fsl_foundation::node_wire::node_key_from_json(required(
        locus,
        "node",
        "/kind/where/locus",
    )?)
    .map_err(|_| malformed("invalid-value", "/kind/where/locus/node"))?;
    let occurrence = required(locus, "occurrence", "/kind/where/locus")?;
    exact_members(
        occurrence,
        &["role", "ordinal"],
        &[],
        "/kind/where/locus/occurrence",
    )?;
    let role = required(occurrence, "role", "/kind/where/locus/occurrence")?
        .as_str()
        .ok_or_else(|| malformed("wrong-value-kind", "/kind/where/locus/occurrence/role"))?;
    let ordinal = required(occurrence, "ordinal", "/kind/where/locus/occurrence")?
        .as_u64()
        .ok_or_else(|| malformed("wrong-value-kind", "/kind/where/locus/occurrence/ordinal"))?;
    Ok(OccurrenceKey::new(
        node,
        filament_exact::Origin::new(filament_exact::Role::new(role), ordinal),
    ))
}

/// The shape of a FR-181 typed `reference` value (`type`, `universe`,
/// `object_type`, `identity`): what the native subject writes for an object.
/// Its identity is the native subject's to resolve.
fn read_reference_shape(
    value: &Json,
    pointer: &str,
) -> Result<Json, TemporalCounterexampleReadRefusal> {
    exact_members(
        value,
        &["type", "universe", "object_type", "identity"],
        &[],
        pointer,
    )?;
    if required(value, "type", pointer)?.as_str() != Some("reference") {
        return Err(malformed("invalid-value", format!("{pointer}/type")));
    }
    if !required(value, "identity", pointer)?.is_string() {
        return Err(malformed("wrong-value-kind", format!("{pointer}/identity")));
    }
    Ok(value.clone())
}

/// A model-arm counterexample document read for replay over a native subject
/// (FSpec FR-364): the document is kept as written, and the typed members
/// the wire carries are read beside it. A member the wire does not carry in
/// typed form, the locus of an undefined evaluation and the instance an
/// `over_binding` names, is left to the native subject; replay writes the
/// trace it re-establishes and refuses at the first member that differs from
/// this document.
#[derive(Clone, Debug)]
pub struct ModelCounterexampleWire {
    document: Json,
    counterexample: TemporalCounterexample<ModelTransition>,
    undefined_claim: Option<OccurrenceKey>,
    over_binding: Option<Json>,
}

impl ModelCounterexampleWire {
    /// The document as written.
    pub fn document(&self) -> &Json {
        &self.document
    }

    /// For an `undefined-evaluation` kind, the claim its `where.locus` names.
    pub fn undefined_claim(&self) -> Option<&OccurrenceKey> {
        self.undefined_claim.as_ref()
    }

    pub(crate) fn counterexample(&self) -> &TemporalCounterexample<ModelTransition> {
        &self.counterexample
    }

    pub(crate) fn over_binding(&self) -> Option<&Json> {
        self.over_binding.as_ref()
    }
}

/// Read a model-arm FR-364 document for replay over a native subject: the
/// whole model arm [`read_temporal_counterexample_in`] reads, and in addition
/// an `undefined-evaluation` kind, returned with its claim locus separately,
/// and a bound `over_binding`.
///
/// # Errors
///
/// [`TemporalCounterexampleReadRefusal`] at the first member that is not the
/// model arm's shape.
#[implements("FR-237-AC-15")]
pub fn read_model_counterexample_wire(
    document: &Json,
    operations: &OperationIdentities,
) -> Result<ModelCounterexampleWire, TemporalCounterexampleReadRefusal> {
    let (read, native) = read_document_with(document, true, true)?;
    Ok(ModelCounterexampleWire {
        document: document.clone(),
        counterexample: restore_model(read.counterexample, operations)?,
        undefined_claim: native.undefined_claim,
        over_binding: native.over_binding,
    })
}

/// The protocol subject a counterexample document names (FSpec FR-433's
/// `subject` and `max_live_instances` members), as written: the caller checks
/// it against its own resolved subject.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProtocolSubjectRead {
    /// The protocol clause's qualified name.
    pub protocol: String,
    /// The typed `over` reference as written.
    pub over: Json,
    /// Each static role and the domain package that plays it.
    pub roles: Vec<(String, String)>,
    /// Each symbolic capacity and its bound; empty when the document has none.
    pub capacities: Vec<(String, u64)>,
    /// For an `on each` subject, the instance budget the run used.
    pub max_live_instances: Option<u64>,
}

/// One protocol step's raw wire shape, read by [`read_protocol_step`].
///
/// Its transition, optional send record and claimed post-state key have not
/// been matched against a native subject's successors. Reading this value
/// establishes no enabledness, lifecycle state or post-state authority.
#[derive(Clone, Debug)]
pub struct ProtocolWireStep {
    /// The step's pointer in the document.
    pub(crate) pointer: String,
    pub(crate) transition: Json,
    pub(crate) send_record: Option<Json>,
    pub(crate) post_state: fsl_eval::simulation::StateKey,
}

impl ProtocolWireStep {
    /// The caller-supplied JSON pointer identifying this wrapper.
    pub fn pointer(&self) -> &str {
        &self.pointer
    }

    /// The transition object as written, without decoding its native identity.
    pub fn transition(&self) -> &Json {
        &self.transition
    }

    /// The optional send record as written; a present null remains present.
    pub fn send_record(&self) -> Option<&Json> {
        self.send_record.as_ref()
    }

    /// The decoded claimed post-state key, for comparison by the native owner.
    pub fn post_state(&self) -> &fsl_eval::simulation::StateKey {
        &self.post_state
    }
}

/// What a protocol document refutes, among the kinds read here.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ProtocolWireKind {
    Formula,
    Deadlock,
}

/// A protocol FR-433 counterexample document read for replay over a native
/// protocol subject. Protocol transition identities are not decodable from
/// the wire, so the document is kept as written with its subject and its
/// steps' written members; replay re-establishes the trace by matching each
/// step against the native subject's successors.
#[derive(Clone, Debug)]
pub struct ProtocolCounterexampleWire {
    document: Json,
    subject: ProtocolSubjectRead,
    pub(crate) kind: ProtocolWireKind,
    pub(crate) initial_state: usize,
    /// The prefix's steps and then the loop's, the terminal stutter apart.
    pub(crate) steps: Vec<ProtocolWireStep>,
    /// How many of `steps` are the stem.
    pub(crate) stem: usize,
    pub(crate) looped: bool,
    pub(crate) terminal_stutter: bool,
    pub(crate) bound: bool,
}

impl ProtocolCounterexampleWire {
    /// The document as written.
    pub fn document(&self) -> &Json {
        &self.document
    }

    /// The subject the document names, for the caller to check.
    pub fn subject(&self) -> &ProtocolSubjectRead {
        &self.subject
    }
}

/// Read a protocol FR-433 document of the `formula` or `deadlock` kind for
/// replay over a native subject, checking every member's shape. Another kind
/// is refused at `/kind`; a `closure-stutter` or a `delay` is refused where it
/// stands.
///
/// # Errors
///
/// [`TemporalCounterexampleReadRefusal`] at the first member that is not the
/// protocol arm's shape.
#[implements("FR-217-AC-11")]
pub fn read_protocol_counterexample(
    document: &Json,
) -> Result<ProtocolCounterexampleWire, TemporalCounterexampleReadRefusal> {
    exact_members(
        document,
        &[
            "trace",
            "kind",
            "initial_state",
            "prefix",
            "loop",
            "over_binding",
            "fairness",
            "interval",
            "trace_position",
            "subject",
        ],
        &["max_live_instances", "blocked"],
        "",
    )?;
    if required(document, "trace", "")?.as_str() != Some("model")
        || required(document, "interval", "")? != &Json::Null
    {
        return Err(malformed("invalid-value", "/kind"));
    }
    let kind = match required(document, "kind", "")?.as_str() {
        Some("formula") => ProtocolWireKind::Formula,
        Some("deadlock") => ProtocolWireKind::Deadlock,
        _ => return Err(malformed("invalid-value", "/kind")),
    };
    let bound = match required(document, "over_binding", "")? {
        Json::Null => false,
        value => {
            read_reference_shape(value, "/over_binding")?;
            true
        }
    };
    let fairness = required(document, "fairness", "")?
        .as_array()
        .ok_or_else(|| malformed("wrong-value-kind", "/fairness"))?;
    if let Some(index) = fairness.iter().position(|member| !member.is_object()) {
        return Err(malformed("wrong-value-kind", format!("/fairness/{index}")));
    }
    if let Some(blocked) = document.get("blocked") {
        if !blocked.is_array() {
            return Err(malformed("wrong-value-kind", "/blocked"));
        }
    }
    let initial_state = required(document, "initial_state", "")?
        .as_u64()
        .and_then(|value| usize::try_from(value).ok())
        .ok_or_else(|| malformed("wrong-value-kind", "/initial_state"))?;
    required(document, "trace_position", "")?;
    let subject = read_protocol_subject(document)?;
    let read_steps = |member: &str| -> Result<&Vec<Json>, TemporalCounterexampleReadRefusal> {
        required(document, member, "")?
            .as_array()
            .ok_or_else(|| malformed("wrong-value-kind", format!("/{member}")))
    };
    let prefix = read_steps("prefix")?;
    let looped = read_steps("loop")?;
    let mut steps = Vec::with_capacity(prefix.len() + looped.len());
    for (index, step) in prefix.iter().enumerate() {
        steps.push(read_protocol_step(step, &format!("/prefix/{index}"))?);
    }
    let stem = steps.len();
    let terminal_stutter =
        looped.len() == 1 && looped[0]["transition"]["type"].as_str() == Some("terminal-stutter");
    for (index, step) in looped.iter().enumerate() {
        let pointer = format!("/loop/{index}");
        if terminal_stutter {
            exact_members(step, &["transition", "post_state"], &[], &pointer)?;
            exact_members(
                required(step, "transition", &pointer)?,
                &["type"],
                &[],
                &format!("{pointer}/transition"),
            )?;
            post_state_key(step, &pointer)?;
        } else {
            steps.push(read_protocol_step(step, &pointer)?);
        }
    }
    Ok(ProtocolCounterexampleWire {
        document: document.clone(),
        subject,
        kind,
        initial_state,
        steps,
        stem,
        looped: !looped.is_empty(),
        terminal_stutter,
        bound,
    })
}

/// Read one closed native protocol-step wrapper's shape.
///
/// The wrapper requires `transition` and `post_state` and permits only the
/// optional `send_record`. The transition must be an object of alphabet
/// `protocol-transition`; its remaining raw members are retained for the
/// native successor matcher. The post-state key uses the existing state-locus
/// reader. This function neither decodes a `ProtocolTransition` nor verifies
/// the claimed transition, send record or post-state against execution.
///
/// `pointer` is the caller's JSON pointer to the wrapper, such as `/prefix/0`
/// or `/lifecycle/prefix/0`, and prefixes every refusal and the returned step.
/// The enclosing document owner remains responsible for canonical JSON and
/// duplicate-member admission before supplying this parsed value.
///
/// # Errors
///
/// [`TemporalCounterexampleReadRefusal`] preserves the existing member cause
/// and pointer, or the foreign transition alphabet's `/transition/type` pointer.
#[implements("FR-217-AC-11")]
pub fn read_protocol_step(
    value: &Json,
    pointer: &str,
) -> Result<ProtocolWireStep, TemporalCounterexampleReadRefusal> {
    protocol_step_members(value, pointer)?;
    let post_state = post_state_key(value, pointer)?;
    Ok(ProtocolWireStep {
        pointer: pointer.to_owned(),
        transition: required(value, "transition", pointer)?.clone(),
        send_record: value.get("send_record").cloned(),
        post_state,
    })
}

/// Admit the existing wrapper shape and move its original JSON payloads.
/// Canonical/duplicate admission and allocation funding belong to the enclosing
/// original input owner, as for [`read_protocol_step`]. No native authority is
/// established by this structural read.
///
/// # Errors
/// Preserves the same structural cause and pointer as [`read_protocol_step`].
pub fn read_protocol_step_owned(
    mut value: Json,
    pointer: String,
) -> Result<ProtocolWireStep, TemporalCounterexampleReadRefusal> {
    protocol_step_members(&value, &pointer)?;
    let post_state = post_state_key(&value, &pointer)?;
    let map = value
        .as_object_mut()
        .ok_or_else(|| malformed("wrong-value-kind", pointer.clone()))?;
    let transition = map
        .remove("transition")
        .ok_or_else(|| malformed("missing-member", format!("{pointer}/transition")))?;
    let send_record = map.remove("send_record");
    Ok(ProtocolWireStep {
        pointer,
        transition,
        send_record,
        post_state,
    })
}

pub(crate) fn protocol_step_members<'a>(
    value: &'a Json,
    pointer: &str,
) -> Result<&'a Json, TemporalCounterexampleReadRefusal> {
    protocol_step_members_with(value, pointer, &mut |_| Ok(()), &mut |parts, token| {
        Ok(crate::shared_wire::join_pointer(parts, token))
    })
}

/// The same protocol wrapper validator with the original caller's admitted
/// work and diagnostic-pointer construction. No payload is cloned or decoded.
#[implements("FR-217-AC-11", "FR-895-AC-57")]
pub(crate) fn protocol_step_members_with<'a, E: From<TemporalCounterexampleReadRefusal>>(
    value: &'a Json,
    pointer: &str,
    work: &mut impl FnMut(usize) -> Result<(), E>,
    join: &mut impl FnMut(&[&str], Option<&str>) -> Result<String, E>,
) -> Result<&'a Json, E> {
    let map = crate::shared_wire::closed_object_with(
        value,
        &["transition", "post_state"],
        &["send_record"],
        work,
        &mut |name, kind| {
            let pointer = match name {
                Some(name) => join(&[pointer, "/"], Some(name))?,
                None => join(&[pointer], None)?,
            };
            Ok(E::from(malformed(
                match kind {
                    WireDefectKind::Missing => "missing-member",
                    WireDefectKind::UnknownMember => "unknown-member",
                    _ => "wrong-value-kind",
                },
                pointer,
            )))
        },
    )?;
    let transition_pointer = join(&[pointer, "/transition"], None)?;
    work(12usize.saturating_mul((usize::BITS - map.len().leading_zeros()) as usize * 2 + 1))?;
    let transition = &map["transition"];
    work(1)?;
    let Some(transition_map) = transition.as_object() else {
        return Err(E::from(malformed("wrong-value-kind", transition_pointer)));
    };
    work(
        5usize
            .saturating_mul((usize::BITS - transition_map.len().leading_zeros()) as usize * 2 + 1),
    )?;
    let Some(kind) = transition_map.get("type") else {
        return Err(E::from(malformed(
            "missing-member",
            join(&[&transition_pointer, "/type"], None)?,
        )));
    };
    work(kind.as_str().map_or(1, |text| {
        text.len()
            .min("protocol-transition".len())
            .saturating_add(1)
    }))?;
    match kind.as_str() {
        Some("protocol-transition") => {}
        Some(_) => {
            return Err(E::from(TemporalCounterexampleReadRefusal::TraceAlphabet {
                pointer: join(&[&transition_pointer, "/type"], None)?,
            }))
        }
        None => {
            return Err(E::from(malformed(
                "wrong-value-kind",
                join(&[&transition_pointer, "/type"], None)?,
            )))
        }
    }
    work(11usize.saturating_mul((usize::BITS - map.len().leading_zeros()) as usize * 2 + 1))?;
    Ok(&map["post_state"])
}

fn read_protocol_subject(
    document: &Json,
) -> Result<ProtocolSubjectRead, TemporalCounterexampleReadRefusal> {
    let subject = required(document, "subject", "")?;
    exact_members(
        subject,
        &["type", "protocol", "over", "roles"],
        &["capacities"],
        "/subject",
    )?;
    if required(subject, "type", "/subject")?.as_str() != Some("protocol-subject") {
        return Err(malformed("invalid-value", "/subject/type"));
    }
    let text = |member: &str| -> Result<String, TemporalCounterexampleReadRefusal> {
        required(subject, member, "/subject")?
            .as_str()
            .map(str::to_owned)
            .ok_or_else(|| malformed("wrong-value-kind", format!("/subject/{member}")))
    };
    let names = |member: &str| -> Result<Vec<(String, Json)>, TemporalCounterexampleReadRefusal> {
        let found = object(
            required(subject, member, "/subject")?,
            &format!("/subject/{member}"),
        )?;
        Ok(found
            .iter()
            .map(|(name, value)| (name.clone(), value.clone()))
            .collect())
    };
    let roles = names("roles")?
        .into_iter()
        .map(|(role, model)| {
            model
                .as_str()
                .map(|model| (role.clone(), model.to_owned()))
                .ok_or_else(|| malformed("wrong-value-kind", format!("/subject/roles/{role}")))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let capacities = if subject.get("capacities").is_some() {
        names("capacities")?
            .into_iter()
            .map(|(name, value)| {
                let pointer = format!("/subject/capacities/{name}");
                let text = value
                    .as_str()
                    .ok_or_else(|| malformed("wrong-value-kind", pointer.clone()))?;
                match text.parse::<u64>() {
                    Ok(bound) if bound.to_string() == text => Ok((name, bound)),
                    _ => Err(malformed("invalid-value", pointer)),
                }
            })
            .collect::<Result<Vec<_>, _>>()?
    } else {
        Vec::new()
    };
    let max_live_instances = document
        .get("max_live_instances")
        .map(|bound| {
            bound
                .as_u64()
                .ok_or_else(|| malformed("wrong-value-kind", "/max_live_instances"))
        })
        .transpose()?;
    Ok(ProtocolSubjectRead {
        protocol: text("protocol")?,
        over: read_reference_shape(required(subject, "over", "/subject")?, "/subject/over")?,
        roles,
        capacities,
        max_live_instances,
    })
}

fn rational(value: &Rational) -> Json {
    json!({
        "numerator": value.numerator().to_string(),
        "denominator": value.denominator().to_string(),
    })
}

fn state(key: &fsl_eval::simulation::StateKey) -> Result<Json, CounterexampleWireError> {
    serde_json::to_value(StateLocus::from(key))
        .map_err(|_| CounterexampleWireError::Unspelled("state key"))
}

fn model_transition(identity: &ModelTransition) -> Result<Json, CounterexampleWireError> {
    serde_json::to_value(TransitionIdentity::borrowed(identity))
        .map_err(|_| CounterexampleWireError::Unspelled("transition"))
}

fn canonical<T: filament_canonical::Encode + ?Sized>(
    value: &T,
    member: &'static str,
) -> Result<Json, CounterexampleWireError> {
    fsl_eval::simulation::model::canonical_json(value)
        .ok_or(CounterexampleWireError::Unspelled(member))
}

/// How a subject's steps, send records and fairness members are written.
trait Spelling: SubjectTransition {
    fn transition(&self) -> Result<Json, CounterexampleWireError>;
    fn send_record(&self) -> Result<Option<Json>, CounterexampleWireError>;
    fn fairness(member: &Self::Fairness) -> Result<Json, CounterexampleWireError>;

    fn terminal_stutter_delay_required() -> bool {
        false
    }
}

impl Spelling for ModelTransition {
    fn transition(&self) -> Result<Json, CounterexampleWireError> {
        task_source_transition_wire(self)
    }

    fn send_record(&self) -> Result<Option<Json>, CounterexampleWireError> {
        Ok(None)
    }

    fn fairness(member: &FairnessConstraint) -> Result<Json, CounterexampleWireError> {
        canonical(member, "fairness")
    }
}

impl Spelling for TaskTransitionIdentity {
    fn transition(&self) -> Result<Json, CounterexampleWireError> {
        task_transition_wire(self)
    }

    fn send_record(&self) -> Result<Option<Json>, CounterexampleWireError> {
        Ok(None)
    }

    fn fairness(member: &FairnessConstraint) -> Result<Json, CounterexampleWireError> {
        canonical(member, "fairness")
    }
}

impl Spelling for TaskProductTransition {
    fn transition(&self) -> Result<Json, CounterexampleWireError> {
        match self {
            Self::Source(transition) => task_source_transition_wire(transition),
            Self::Task(transition) => transition.transition(),
            Self::TerminalStutter => Ok(json!({"type": "terminal-stutter"})),
        }
    }

    fn send_record(&self) -> Result<Option<Json>, CounterexampleWireError> {
        Ok(None)
    }

    fn fairness(member: &FairnessConstraint) -> Result<Json, CounterexampleWireError> {
        canonical(member, "fairness")
    }

    fn terminal_stutter_delay_required() -> bool {
        true
    }
}

impl Spelling for ProtocolTransition {
    #[implements("FR-741-AC-7")]
    fn transition(&self) -> Result<Json, CounterexampleWireError> {
        let unspelled = || CounterexampleWireError::Unspelled("protocol transition");
        protocol_transition_wire(self).ok_or_else(unspelled)
    }

    #[implements("FR-741-AC-7")]
    fn send_record(&self) -> Result<Option<Json>, CounterexampleWireError> {
        ProtocolTransition::send_record(self)
            .map(|record| {
                let unspelled = || CounterexampleWireError::Unspelled("send record");
                protocol_send_record_wire(record).ok_or_else(unspelled)
            })
            .transpose()
    }

    fn fairness(member: &ProtocolFairness) -> Result<Json, CounterexampleWireError> {
        fairness_json(member).ok_or(CounterexampleWireError::Unspelled("protocol fairness"))
    }
}

fn step<T: Spelling>(step: &ModelStep<T>) -> Result<Json, CounterexampleWireError> {
    let mut written = json!({
        "transition": step.transition.transition()?,
        "post_state": state(&step.post_state)?,
    });
    if let Some(record) = step.transition.send_record()? {
        written["send_record"] = record;
    }
    if let Some(delay) = &step.delay {
        written["delay"] = rational(delay);
    }
    Ok(written)
}

/// `reference` as FSpec FR-181 typed canonical form, the `TypedValue`
/// reference every result writes (graph evidence, a counterexample or exact
/// entry binding, a protocol subject): its identity is the lowercase
/// hexadecimal of the key's UTF-8 bytes.
#[implements("FR-628-AC-4", "FR-741-AC-7")]
pub(super) fn typed_reference(
    reference_value: &ObjectReference,
) -> Result<Json, CounterexampleWireError> {
    let mut written = engine_reference(reference_value)?;
    write_reference_identities(&mut written, "")
        .map_err(|_| CounterexampleWireError::Unspelled("object reference"))?;
    Ok(written)
}

/// `reference` in the engine's own spelling, its identity the key text. A
/// transition identity holds its receiver in this spelling and its writer
/// respells it; every other written reference goes through
/// [`typed_reference`].
fn engine_reference(reference: &ObjectReference) -> Result<Json, CounterexampleWireError> {
    fsl_eval::simulation::model::value_json(&Value::Reference(reference.clone()))
        .ok_or(CounterexampleWireError::Unspelled("object reference"))
}

/// The `{node, occurrence}` of the item's claim. The engines keep an
/// undefined expression as a formula atom, capture, contract clause,
/// terminal predicate, constraint, protocol step or mapping row, none of which
/// holds a node of its own, so the claim that contains it is the locus.
fn locus(claim: Option<&OccurrenceKey>) -> Result<Json, CounterexampleWireError> {
    let claim = claim.ok_or(CounterexampleWireError::Unspelled("undefined locus"))?;
    Ok(json!({
        "node": node_key_to_json(claim.node())
            .map_err(|_| CounterexampleWireError::Unspelled("undefined locus"))?,
        "occurrence": {
            "role": claim.origin().role().to_string(),
            "ordinal": claim.origin().ordinal(),
        },
    }))
}

fn undefined(
    evaluation: &UndefinedEvaluation,
    claim: Option<&OccurrenceKey>,
) -> Result<Json, CounterexampleWireError> {
    // The place and clock valuation of a timed site follow from the prefix's
    // delays, and FR-364's `where` has no member for them.
    let site = &evaluation.site;
    let mut at = json!({
        "position": site.position,
        "state_key": state(&site.state_key)?,
        "locus": locus(claim)?,
    });
    if let Some(guard) = &site.transition {
        at["transition"] = model_transition(guard)?;
    }
    if let UndefinedLocus::Mapping(mapping) = &site.locus {
        at["row"] = json!(mapping_row(&mapping.row)?);
    }
    Ok(json!({
        "type": "undefined-evaluation",
        "where": at,
        "cause": undefined_reason(&evaluation.cause),
    }))
}

/// The FR-410 `where` of an undefined sample: its test, trace, position and
/// state. FR-364's `locus` is not here: the verdict does not hold the claim.
pub(super) fn sampled_undefined_wire(
    undefined: &crate::statistical::SampledUndefined,
) -> Result<Json, CounterexampleWireError> {
    let site = &undefined.evaluation.site;
    Ok(json!({
        "type": "undefined-evaluation",
        "where": {
            "position": site.position,
            "state_key": state(&site.state_key)?,
            "test": undefined.test,
            "trace_index": undefined.trace.to_string(),
        },
        "cause": undefined_reason(&undefined.evaluation.cause),
    }))
}

/// A `binding` member (FSpec FR-410): the typed reference, or `null`.
#[implements("FR-267-AC-32")]
pub(crate) fn binding_wire(
    binding: Option<&ObjectReference>,
) -> Result<Json, CounterexampleWireError> {
    binding.map_or(Ok(Json::Null), typed_reference)
}

/// The declarations of the sampled subject a witness is spelled with.
pub trait WitnessDeclarations {
    /// `value` in FSpec FR-181 typed canonical form; `None` when it has none.
    fn typed_value(&self, value: &filament_exact::Value) -> Option<Json>;

    /// `transition` as an FSpec FR-181 transition identity; `None` when a
    /// member of it has no spelling.
    fn transition(&self, transition: &ModelTransition) -> Option<Json>;

    /// `transition` without its random arguments (ADR-024 PM-2); `None` for
    /// an operation the subject does not apply.
    fn scheduled(&self, transition: &ModelTransition) -> Option<ModelTransition>;
}

/// [`WitnessDeclarations`] over a sampled model subject: the engine's typed
/// form of each value and transition, its object identities spelled by the
/// shared FSpec FR-181 writer.
pub struct SampledSpelling<'s, 'r> {
    system: &'s fsl_eval::simulation::model::ModelSystem<'r>,
}

impl<'s, 'r> SampledSpelling<'s, 'r> {
    /// Spell with the declarations of the subject that was sampled.
    pub fn new(system: &'s fsl_eval::simulation::model::ModelSystem<'r>) -> Self {
        Self { system }
    }
}

impl WitnessDeclarations for SampledSpelling<'_, '_> {
    fn typed_value(&self, value: &filament_exact::Value) -> Option<Json> {
        let mut written = self.system.typed_value(value)?;
        write_reference_identities(&mut written, "").ok()?;
        Some(written)
    }

    fn transition(&self, transition: &ModelTransition) -> Option<Json> {
        model_transition(transition).ok()
    }

    fn scheduled(&self, transition: &ModelTransition) -> Option<ModelTransition> {
        self.system.scheduled_transition(transition)
    }
}

/// The scheduled identity of `transition`, spelled.
fn scheduled_wire(
    transition: &ModelTransition,
    declarations: &dyn WitnessDeclarations,
) -> Option<Json> {
    declarations.transition(&declarations.scheduled(transition)?)
}

/// One sampled witness step (FSpec FR-410 "Sampled witness"): its transition
/// and post-state, its scheduled identity, its random values, its delay over
/// a timed subject, every draw it consumed in consumption order and its
/// rewards. A stutter step is the `stutter` arm with no draw and no reward.
///
/// The error is the pointer, rooted at the step, of the first member with no
/// spelling.
#[implements("FSpec-FR-410-AC-6")]
fn sampled_step_wire(
    step: &fsl_eval::simulation::SampledStep,
    declarations: &dyn WitnessDeclarations,
) -> Result<Json, super::UnspelledMember> {
    use fsl_eval::simulation::model::TransitionId;
    use fsl_eval::simulation::DrawValue;
    let post_state =
        state(&step.post_state).map_err(|_| super::UnspelledMember::new("/post_state"))?;
    let TransitionId::Operation(transition) = &step.transition else {
        return Ok(json!({
            "transition": {"type": "stutter"},
            "post_state": post_state,
            "scheduled": {"type": "stutter"},
            "random": [],
            "draws": [],
            "rewards": [],
        }));
    };
    let identity = declarations
        .transition(transition)
        .ok_or_else(|| super::UnspelledMember::new("/transition".to_owned()))?;
    let scheduled = scheduled_wire(transition, declarations)
        .ok_or_else(|| super::UnspelledMember::new("/scheduled".to_owned()))?;
    let mut random = Vec::with_capacity(step.random.len());
    for (index, value) in step.random.iter().enumerate() {
        random.push(
            declarations
                .typed_value(value)
                .ok_or_else(|| super::UnspelledMember::new(format!("/random/{index}")))?,
        );
    }
    let mut draws = Vec::with_capacity(step.draws.len());
    for (index, draw) in step.draws.iter().enumerate() {
        draws.push(match &draw.value {
            DrawValue::Delay { identity, delay } => json!({
                "choice": draw.choice,
                "delay": {
                    "identity": scheduled_wire(identity, declarations)
                        .ok_or_else(|| super::UnspelledMember::new(format!("/draws/{index}/delay/identity")))?,
                    "delay": rational(delay),
                },
            }),
            DrawValue::Item { selected } => json!({
                "choice": draw.choice.ok_or_else(|| super::UnspelledMember::new(format!("/draws/{index}/choice")))?,
                "item": selected,
            }),
        });
    }
    let mut rewards = Vec::with_capacity(step.rewards.len());
    for (index, (name, value)) in step.rewards.iter().enumerate() {
        rewards.push(json!({
            "name": name.as_str(),
            "value": declarations
                .typed_value(value)
                .ok_or_else(|| super::UnspelledMember::new(format!("/rewards/{index}/value")))?,
        }));
    }
    let mut written = json!({
        "transition": identity,
        "post_state": post_state,
        "scheduled": scheduled,
        "random": random,
        "draws": draws,
        "rewards": rewards,
    });
    if let Some(delay) = &step.delay {
        written["delay"] = rational(delay);
    }
    Ok(written)
}

/// A timed run's `end` (FSpec FR-410 "Sampled witness"): the crossing step,
/// a time-lock with its state and stamp, a dense idle tail or a window read
/// in full. The error is the pointer, rooted at `end`, of the first member
/// with no spelling.
fn sampled_end_wire(
    end: &fsl_eval::simulation::SampleEnd,
    declarations: &dyn WitnessDeclarations,
) -> Result<Json, super::UnspelledMember> {
    use fsl_eval::simulation::SampleEnd;
    Ok(match end {
        SampleEnd::Crossing(step) => json!({
            "type": "crossing",
            "step": sampled_step_wire(step, declarations).map_err(|member| member.under("/step"))?,
        }),
        SampleEnd::DenseIdleTail => json!({"type": "idle-tail"}),
        SampleEnd::Complete => json!({"type": "complete"}),
        SampleEnd::TimeLock { state: key, stamp } => json!({
            "type": "time-lock",
            "state": state(key).map_err(|_| super::UnspelledMember::new("/state"))?,
            "stamp": rational(stamp),
        }),
    })
}

/// One sampled witness (FSpec FR-410 "Sampled witness"), its values spelled
/// with the sampled subject's `declarations`: each step's scheduled identity,
/// random values, draws in consumption order and rewards, and over a timed
/// subject the run's `end`. A timed long-run walk's witness ends `complete`:
/// it draws no step from its last position and has no window.
///
/// # Errors
///
/// [`super::UnspelledMember`] naming the first member with no spelling; a
/// censored measure needs its finite horizon.
#[implements("FSpec-FR-410-AC-7")]
#[implements("FSpec-FR-410-AC-14")]
pub fn sampled_witness_wire(
    witness: &crate::statistical::SampledWitness,
    declarations: &dyn WitnessDeclarations,
) -> Result<Json, super::UnspelledMember> {
    use crate::statistical::{MeasureHorizon, MeasureValue, WitnessValue};
    let unspelled = |at: String| super::UnspelledMember { at };
    let value = match &witness.value {
        WitnessValue::Event(holds) => json!({"type": "event", "value": holds}),
        WitnessValue::Fraction(fraction) | WitnessValue::Measure(MeasureValue::Value(fraction)) => {
            json!({"type": "measure", "value": {"value": rational(fraction)}})
        }
        WitnessValue::Measure(MeasureValue::Censored { horizon }) => {
            let Some(horizon) = horizon else {
                return Err(unspelled("/value/horizon".to_owned()));
            };
            let horizon = match horizon {
                MeasureHorizon::Steps(value) => json!({
                    "value": {"numerator": value.to_string(), "denominator": "1"}
                }),
                MeasureHorizon::Time { value, unit } => json!({
                    "value": rational(value),
                    "unit": unit,
                }),
            };
            json!({"type": "censored", "horizon": horizon})
        }
        WitnessValue::Undefined(evaluation) => {
            sampled_undefined_wire(&crate::statistical::SampledUndefined {
                test: witness.test,
                trace: witness.trace,
                evaluation: evaluation.clone(),
            })
            .map_err(|_| unspelled("/value".to_owned()))?
        }
    };
    let mut steps = Vec::with_capacity(witness.steps.len());
    for (index, step) in witness.steps.iter().enumerate() {
        steps.push(
            sampled_step_wire(step, declarations)
                .map_err(|member| unspelled(format!("/steps/{index}{}", member.at)))?,
        );
    }
    let mut written = json!({
        "test": witness.test,
        "trace_index": witness.trace.to_string(),
        "steps": steps,
        "probability": rational(&witness.path_probability),
        "value": value,
    });
    if let Some(end) = &witness.end {
        written["end"] = sampled_end_wire(end, declarations)
            .map_err(|member| unspelled(format!("/end{}", member.at)))?;
    }
    Ok(written)
}

fn race(race: &Race) -> Result<Json, CounterexampleWireError> {
    Ok(json!({
        "location": location_json(&race.location)
            .ok_or(CounterexampleWireError::Unspelled("race location"))?,
        "earlier": race.earlier.to_string(),
        "later": race.later.to_string(),
    }))
}

/// The mapping row an `Undefined` failure names (FSpec FR-379): its kind and
/// the declarations that identify it, as one string.
fn mapping_row(row: &crate::refinement::MappingRowRef) -> Result<String, CounterexampleWireError> {
    use crate::refinement::{MappingRowRef, StepArgument};
    let key = |key: &filament_checked::key::DeclarationKey| {
        fsl_eval::simulation::model::declaration_identity_text(key)
            .ok_or(CounterexampleWireError::Unspelled("mapping row"))
    };
    Ok(match row {
        MappingRowRef::Field { object_type, field } => {
            format!("field {} {}", key(object_type)?, key(field)?)
        }
        MappingRowRef::Object { concrete_type } => format!("object {}", key(concrete_type)?),
        MappingRowRef::Argument {
            operation,
            argument,
        } => match argument {
            StepArgument::Receiver => format!("argument {} receiver", key(operation)?),
            StepArgument::Parameter(position) => {
                format!("argument {} parameter {position}", key(operation)?)
            }
        },
        MappingRowRef::History {
            object_type,
            field,
            operation,
        } => format!("history {} {field} {}", key(object_type)?, key(operation)?),
    })
}

/// FSpec FR-379's `refinement_failure` member; every `initial` and `position`
/// is a canonical unsigned 64-bit decimal string (FR-379-AC-14).
fn refinement(failure: &RefinementFailure) -> Result<Json, CounterexampleWireError> {
    Ok(match failure {
        RefinementFailure::InitialNotAbstract { initial } => {
            json!({"kind": "InitialNotAbstract", "initial": initial.to_string()})
        }
        RefinementFailure::StutterChanged { position } => {
            json!({"kind": "StutterChanged", "position": position.to_string()})
        }
        RefinementFailure::NoAbstractMatch { position } => {
            json!({"kind": "NoAbstractMatch", "position": position.to_string()})
        }
        RefinementFailure::AbstractClockGuard {
            position,
            operation,
        } => json!({
            "kind": "AbstractClockGuard",
            "position": position.to_string(),
            "operation": operation,
        }),
        RefinementFailure::AbstractTimeInvariant { position, model } => json!({
            "kind": "AbstractTimeInvariant",
            "position": position.to_string(),
            "model": model,
        }),
        RefinementFailure::AbstractStepRejected {
            position,
            transition,
            cause,
        } => json!({
            "kind": "AbstractStepRejected",
            "position": position.to_string(),
            "transition": model_transition(transition)?,
            "cause": match cause {
                StepRejection::Precondition { clause } => {
                    json!({"type": "Precondition", "clause": clause})
                }
                StepRejection::Frame { code } => json!({"type": "Frame", "code": code.code()}),
                StepRejection::Postcondition => json!({"type": "Postcondition"}),
            },
        }),
        RefinementFailure::Divergence { constraint, .. } => {
            let constraint = constraint
                .as_ref()
                .ok_or(CounterexampleWireError::Unspelled("divergence constraint"))?;
            json!({"kind": "Divergence", "constraint": canonical(constraint, "fairness")?})
        }
        RefinementFailure::AbstractUnfair { constraint } => {
            json!({"kind": "AbstractUnfair", "constraint": canonical(constraint, "fairness")?})
        }
        RefinementFailure::HiddenUnfair { constraint } => {
            json!({"kind": "HiddenUnfair", "constraint": canonical(constraint, "fairness")?})
        }
        RefinementFailure::RefusalNotPermitted { position, label } => json!({
            "kind": "RefusalNotPermitted",
            "position": position.to_string(),
            "label": serde_json::to_value(label)
                .map_err(|_| CounterexampleWireError::Unspelled("observation label"))?,
        }),
        RefinementFailure::TerminalSuccessMismatch {
            position,
            direction,
        } => json!({
            "kind": "TerminalSuccessMismatch",
            "position": position.to_string(),
            "direction": serde_json::to_value(direction)
                .map_err(|_| CounterexampleWireError::Unspelled("terminal success direction"))?,
        }),
        RefinementFailure::Undefined { position, row } => json!({
            "kind": "Undefined",
            "position": position.to_string(),
            "row": mapping_row(row)?,
        }),
        RefinementFailure::UndefinedContract { position, clause } => json!({
            "kind": "UndefinedContract",
            "position": position.to_string(),
            "clause": clause,
        }),
    })
}

/// The members of a FR-364 document that are derived, not copied from the
/// counterexample's fields. The producer derives them from its own
/// counterexample ([`Derived::of_producer`]); the checker derives them from
/// its own subject and passes them to the field writers
/// [`write_temporal`] and [`write_protocol_temporal`].
#[derive(Clone, Debug)]
pub(crate) struct Derived<'a> {
    /// The state a terminal-stutter step repeats.
    pub(crate) terminal_state: Option<&'a fsl_eval::simulation::StateKey>,
    /// The document's `trace_position`.
    pub(crate) trace_position: Option<u64>,
    /// The written `where.position` of an undefined evaluation, past any
    /// closure stutters the document drops.
    pub(crate) undefined_position: Option<u64>,
}

impl<'a> Derived<'a> {
    /// The producer's derivation from its own counterexample.
    pub(crate) fn of_producer<T: Spelling>(
        counterexample: &'a TemporalCounterexample<T>,
        terminal_state: Option<&'a fsl_eval::simulation::StateKey>,
    ) -> Self {
        Self {
            terminal_state: terminal_state
                .or_else(|| counterexample.prefix.last().map(|last| &last.post_state)),
            trace_position: counterexample.trace_position(),
            undefined_position: match &counterexample.kind {
                CounterexampleKind::UndefinedEvaluation(evaluation) => {
                    Some(counterexample.written_position(evaluation.site.position))
                }
                _ => None,
            },
        }
    }
}

fn temporal<T: Spelling>(
    counterexample: &TemporalCounterexample<T>,
    over: Option<&ObjectReference>,
    claim: Option<&OccurrenceKey>,
    terminal_state: Option<&fsl_eval::simulation::StateKey>,
) -> Result<Json, CounterexampleWireError> {
    write_temporal(
        counterexample,
        over,
        claim,
        &Derived::of_producer(counterexample, terminal_state),
    )
}

/// The field writer of a FR-364 model-arm document: each member is copied
/// from `counterexample`, except the `derived` ones, which the caller supplies.
pub(crate) fn write_temporal<T: Spelling>(
    counterexample: &TemporalCounterexample<T>,
    over: Option<&ObjectReference>,
    claim: Option<&OccurrenceKey>,
    derived: &Derived<'_>,
) -> Result<Json, CounterexampleWireError> {
    let mut race_member = None;
    let mut loop_proof_member = None;
    let kind = match &counterexample.kind {
        CounterexampleKind::Formula => json!("formula"),
        CounterexampleKind::Deadlock => json!("deadlock"),
        CounterexampleKind::TimeLock => json!("time-lock"),
        CounterexampleKind::UndefinedEvaluation(evaluation) => undefined(evaluation, claim)?,
        CounterexampleKind::Race(found) => {
            race_member = Some(race(found)?);
            json!("race")
        }
        CounterexampleKind::LoopProof(found) => {
            loop_proof_member = Some(json!({
                "repeat": found.repeat,
                "obligation": match found.obligation {
                    crate::LoopProofObligation::Invariant => "loop-invariant",
                    crate::LoopProofObligation::Termination => "loop-termination",
                },
                "failure": match found.failure {
                    crate::LoopProofFailure::InvariantFalse => "invariant-false",
                    crate::LoopProofFailure::Undefined => "undefined",
                    crate::LoopProofFailure::VariantDidNotDecrease => "variant-did-not-decrease",
                    crate::LoopProofFailure::VariantBelowFloor => "variant-below-floor",
                }
            }));
            json!("loop-proof")
        }
    };
    let steps = counterexample
        .prefix
        .iter()
        .map(step::<T>)
        .collect::<Result<Vec<_>, _>>()?;
    let (stem, mut looped) = match counterexample.lasso.as_ref() {
        Some(lasso) => {
            let split = lasso.entry.min(steps.len());
            let mut stem = steps;
            let looped = stem.split_off(split);
            (stem, looped)
        }
        None => (steps, Vec::new()),
    };
    if counterexample
        .lasso
        .as_ref()
        .is_some_and(|lasso| lasso.terminal_stutter)
    {
        let terminal = derived
            .terminal_state
            .ok_or(CounterexampleWireError::Unspelled(
                "initial terminal stutter",
            ))?;
        let mut stutter = json!({
            "transition": {"type": "terminal-stutter"},
            "post_state": state(terminal)?,
        });
        match counterexample
            .lasso
            .as_ref()
            .and_then(|lasso| lasso.terminal_stutter_delay.as_ref())
        {
            Some(delay) if delay > &zero_rational() => stutter["delay"] = rational(delay),
            Some(_) => {
                return Err(CounterexampleWireError::Unspelled(
                    "non-positive terminal stutter delay",
                ));
            }
            None if T::terminal_stutter_delay_required() => {
                return Err(CounterexampleWireError::Unspelled(
                    "missing terminal stutter delay",
                ));
            }
            None => {}
        }
        looped.push(stutter);
    }
    if let Some(closure) = counterexample.closure_loop() {
        // The sole closure loop is the one `closure-stutter` step at the
        // entry state's key; the entry may be the initial state, so no last
        // step is copied.
        let mut stutter = json!({
            "transition": {"type": "closure-stutter"},
            "post_state": state(&closure.post_state)?,
        });
        if let Some(delay) = &closure.delay {
            stutter["delay"] = rational(delay);
        }
        looped.push(stutter);
    }
    let over_binding = match (&counterexample.over_binding, over) {
        (None, _) => Json::Null,
        (Some(_), Some(found)) => typed_reference(found)?,
        (Some(ModelInstance { .. }), None) => {
            return Err(CounterexampleWireError::Unspelled("over binding"));
        }
    };
    let fairness = counterexample
        .fairness
        .iter()
        .map(T::fairness)
        .collect::<Result<Vec<Json>, _>>()?;
    let mut kind = kind;
    if matches!(
        counterexample.kind,
        CounterexampleKind::UndefinedEvaluation(_)
    ) {
        // A mixed engine lasso is written without its closure stutters, so
        // its positions are re-indexed past each dropped one.
        if let Some(position) = derived.undefined_position {
            kind["where"]["position"] = json!(position);
        }
    }
    let mut written = json!({
        "trace": "model",
        "kind": kind,
        "initial_state": counterexample.initial_state,
        "prefix": stem,
        "loop": looped,
        "over_binding": over_binding,
        "fairness": fairness,
        "interval": Json::Null,
        "trace_position": derived.trace_position,
    });
    if let Some(delay) = &counterexample.final_delay {
        written["final_delay"] = rational(delay);
    }
    if let Some(found) = race_member {
        written["race"] = found;
    }
    if let Some(found) = loop_proof_member {
        written["loop_proof"] = found;
    }
    if let Some(failure) = &counterexample.refinement {
        written["refinement_failure"] = refinement(failure)?;
    }
    Ok(written)
}

/// FSpec FR-364's wire form of a model-arm counterexample. `over` is the
/// reference the clause's `over` parameter is bound to, which only the
/// subject can name, and `claim` the item's claim, the locus of an undefined
/// evaluation.
///
/// # Errors
///
/// [`CounterexampleWireError`] for a member FR-364's table does not spell, a
/// terminal stutter at an initial state, an `over` binding given no
/// reference, or an undefined evaluation given no claim.
pub fn temporal_wire(
    counterexample: &TemporalCounterexample,
    over: Option<&ObjectReference>,
    claim: Option<&OccurrenceKey>,
) -> Result<Json, CounterexampleWireError> {
    temporal(counterexample, over, claim, None)
}

/// [`temporal_wire`] for a behaviour the engine kept without its states: `initial`
/// is the key of the behaviour's initial state, the terminal state a
/// terminal-stutter loop repeats when no step precedes it.
///
/// # Errors
///
/// [`CounterexampleWireError`] as for [`temporal_wire`].
pub fn temporal_wire_from_initial(
    counterexample: &TemporalCounterexample,
    over: Option<&ObjectReference>,
    claim: Option<&OccurrenceKey>,
    initial: &fsl_eval::simulation::StateKey,
) -> Result<Json, CounterexampleWireError> {
    temporal(counterexample, over, claim, Some(initial))
}

/// FSpec FR-190's test-trace counterexample as FR-364 writes it: the model
/// trace `steps` from the initial state `initial_state`, `kind` `formula`,
/// no fairness, and, for a trace that ended at a terminal state the clause is
/// false on, the one terminal-stutter loop. `over` is the typed reference the
/// clause's `over` parameter is bound to; the document names the binding by
/// that reference alone. `final_state` is the key of the trace's last state,
/// the terminal state a terminal-stutter loop repeats.
///
/// # Errors
///
/// [`CounterexampleWireError`] as for [`temporal_wire`].
pub fn test_trace_wire(
    initial_state: usize,
    steps: Vec<crate::ModelStep>,
    over: Option<&ObjectReference>,
    terminal_stutter: bool,
    final_state: &fsl_eval::simulation::StateKey,
) -> Result<Json, CounterexampleWireError> {
    let entry = steps.len();
    let behaviour = TemporalCounterexample {
        initial_state,
        prefix: steps,
        over_binding: over.map(|_| ModelInstance {
            population: filament_checked::key::DeclarationKey {
                package: String::new(),
                node: String::new(),
            },
            key: String::new(),
        }),
        fairness: Vec::new(),
        kind: CounterexampleKind::Formula,
        lasso: terminal_stutter.then_some(crate::Lasso {
            entry,
            terminal_stutter: true,
            terminal_stutter_delay: None,
        }),
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: Vec::new(),
    };
    temporal(&behaviour, over, None, Some(final_state))
}

/// Serialize a native authored-clause witness with the same model codec.
/// The supplied terminal key was retained from actual replay, including
/// when no transition precedes the terminal initial state.
pub(crate) fn model_clause_wire(
    counterexample: &crate::ModelClauseCounterexample,
) -> Result<Json, CounterexampleWireError> {
    temporal(
        &counterexample.behaviour,
        Some(&counterexample.over),
        None,
        Some(&counterexample.terminal_state),
    )
}

/// The FSpec FR-364 wire form for a task-product counterexample. Source
/// transitions and derived task transitions retain their existing tagged
/// wire arms.
pub fn task_temporal_wire(
    counterexample: &TemporalCounterexample<TaskProductTransition>,
    over: Option<&ObjectReference>,
    claim: Option<&OccurrenceKey>,
) -> Result<Json, CounterexampleWireError> {
    temporal(counterexample, over, claim, None)
}

/// The step alphabet a resolved item fixes for its counterexample document
/// (FR-237 "Document form"). It is never read from the payload.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TraceAlphabet {
    /// The plain model alphabet, [`ModelTransition`].
    Model,
    /// The task-derived alphabet of a release-backed schedulability item over
    /// an FR-249 task product, [`TaskProductTransition`].
    Task,
}

/// A counterexample document read with its item's alphabet.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ReadCounterexample {
    /// A model-alphabet counterexample.
    Model(TemporalCounterexample<ModelTransition>),
    /// A task-alphabet counterexample.
    Task(TemporalCounterexample<TaskProductTransition>),
}

/// Read a model-trace JSON document with the alphabet its resolved item
/// fixes, then run `replay` over the typed counterexample.
///
/// This is the analyze-side readback seam: a refutation settles only when the
/// JSON the engine wrote passes the reader an auditor uses and then replays.
///
/// # Errors
///
/// The reader's [`TemporalCounterexampleReadRefusal`] for a malformed or
/// foreign-alphabet document, and any refusal `replay` returns.
pub fn replay_model_trace_document(
    document: &Json,
    alphabet: TraceAlphabet,
    operations: &OperationIdentities,
    replay: impl FnOnce(&ReadCounterexample) -> Result<bool, TemporalCounterexampleReadRefusal>,
) -> Result<bool, TemporalCounterexampleReadRefusal> {
    let read = match alphabet {
        TraceAlphabet::Task => {
            let read = read_task_temporal_document(document)?;
            if read.queue_growth.is_some() {
                return Err(TemporalCounterexampleReadRefusal::InvalidRuntimeInput {
                    pointer: "/queue_growth".to_owned(),
                    supplied: "queue-growth continuation".to_owned(),
                    recomputed: "queue-growth replay support is required".to_owned(),
                });
            }
            let mut counterexample = read.counterexample;
            restore_task_operations(&mut counterexample, operations)?;
            ReadCounterexample::Task(counterexample)
        }
        TraceAlphabet::Model => {
            if document.get("queue_growth").is_some() {
                return Err(TemporalCounterexampleReadRefusal::MalformedWire {
                    cause: "unknown-member",
                    pointer: "/queue_growth".to_owned(),
                });
            }
            ReadCounterexample::Model(read_temporal_counterexample_in::<ModelTransition>(
                document, operations,
            )?)
        }
    };
    replay(&read)
}

/// Restore each source operation of a task-alphabet trace through `operations`:
/// a source step and the `release` and `source_transition` of a task step name
/// their operation by the `node` URI (FR-120), and replay compares the
/// declaration identity text.
#[implements("FR-120-AC-40")]
fn restore_task_operations(
    counterexample: &mut TemporalCounterexample<TaskProductTransition>,
    operations: &OperationIdentities,
) -> Result<(), TemporalCounterexampleReadRefusal> {
    let restore = |transition: &mut ModelTransition, pointer: String| {
        *transition = operations.restore(transition.clone()).map_err(|_| {
            TemporalCounterexampleReadRefusal::MalformedWire {
                cause: "invalid-value",
                pointer,
            }
        })?;
        Ok(())
    };
    for (index, step) in counterexample.prefix.iter_mut().enumerate() {
        let at = format!("/prefix/{index}/transition");
        match &mut step.transition {
            TaskProductTransition::Source(transition) => {
                restore(transition, format!("{at}/operation"))?;
            }
            TaskProductTransition::Task(identity) => {
                restore(&mut identity.release, format!("{at}/release/operation"))?;
                if let Some(source) = &mut identity.source_transition {
                    restore(source, format!("{at}/source_transition/operation"))?;
                }
            }
            TaskProductTransition::TerminalStutter => {}
        }
    }
    Ok(())
}

/// The FSpec FR-364 task-counterexample spelling with an inductive
/// `queue_growth` continuation. The finite model trace remains the existing
/// FR-364 arm; this helper only supplies its already-specified continuation
/// member and decisive miss position.
///
/// # Errors
///
/// [`CounterexampleWireError`] when the counterexample is not a non-empty
/// finite task miss prefix or the continuation has no JSON spelling.
pub fn task_temporal_wire_with_queue_growth(
    counterexample: &TemporalCounterexample<TaskProductTransition>,
    over: Option<&ObjectReference>,
    claim: Option<&OccurrenceKey>,
    queue_growth: Json,
    trace_position: u64,
) -> Result<Json, CounterexampleWireError> {
    if counterexample.lasso.is_some()
        || counterexample.prefix.is_empty()
        || !matches!(counterexample.kind, CounterexampleKind::Formula)
        || task_miss_position(counterexample) != Some(trace_position)
        || !valid_queue_growth_envelope(&queue_growth)
    {
        return Err(CounterexampleWireError::Unspelled(
            "task queue-growth counterexample shape",
        ));
    }
    let mut written = temporal(counterexample, over, claim, None)?;
    written["queue_growth"] = queue_growth;
    written["trace_position"] = json!(trace_position);
    Ok(written)
}

fn task_miss_position(
    counterexample: &TemporalCounterexample<TaskProductTransition>,
) -> Option<u64> {
    let mut misses = counterexample
        .prefix
        .iter()
        .enumerate()
        .filter(|(_, step)| {
            matches!(
                &step.transition,
                TaskProductTransition::Task(identity)
                    if identity.action == crate::TaskTransitionAction::DeadlineMiss
            )
        });
    let (position, _) = misses.next()?;
    if misses.next().is_some() || position + 1 != counterexample.prefix.len() {
        return None;
    }
    u64::try_from(position).ok()
}

fn valid_queue_growth_envelope(witness: &Json) -> bool {
    let Some(object) = witness.as_object() else {
        return false;
    };
    let required = [
        "version",
        "stem",
        "source_entry",
        "source_exit",
        "clock_order",
        "region_entry",
        "region_exit",
        "elapsed",
        "before",
        "after",
        "cycle",
        "iteration_shift",
        "identity_map",
        "fresh_releases",
        "backlog_growth",
    ];
    if object.len() != required.len()
        || required.iter().any(|member| !object.contains_key(*member))
        || object.get("version").and_then(Json::as_str) != Some("queue-growth/v1")
        || object.get("source_entry") != object.get("source_exit")
        || object.get("region_entry") != object.get("region_exit")
        || object.get("stem").and_then(Json::as_array).is_none()
        || object
            .get("clock_order")
            .and_then(Json::as_array)
            .is_none_or(Vec::is_empty)
        || object
            .get("cycle")
            .and_then(Json::as_array)
            .is_none_or(Vec::is_empty)
        || object
            .get("identity_map")
            .and_then(Json::as_array)
            .is_none()
        || object
            .get("fresh_releases")
            .and_then(Json::as_array)
            .is_none()
        || !valid_queue_growth_identity_map(&object["identity_map"])
    {
        return false;
    }

    let Some(before) = object.get("before").and_then(Json::as_object) else {
        return false;
    };
    let Some(after) = object.get("after").and_then(Json::as_object) else {
        return false;
    };
    let word_members = [
        "cycle_offset",
        "block_offset",
        "prefix",
        "growth_block",
        "suffix",
    ];
    if before.len() != word_members.len()
        || after.len() != word_members.len()
        || word_members
            .iter()
            .any(|member| !before.contains_key(*member) || !after.contains_key(*member))
    {
        return false;
    }
    let Some(shift) = object.get("iteration_shift").and_then(Json::as_u64) else {
        return false;
    };
    let Some(growth_block_len) = before
        .get("growth_block")
        .and_then(Json::as_array)
        .map(Vec::len)
        .and_then(|len| u64::try_from(len).ok())
    else {
        return false;
    };
    let Some(after_block_len) = after
        .get("growth_block")
        .and_then(Json::as_array)
        .map(Vec::len)
    else {
        return false;
    };
    let Some(before_offset) = before.get("block_offset").and_then(Json::as_u64) else {
        return false;
    };
    let Some(after_offset) = after.get("block_offset").and_then(Json::as_u64) else {
        return false;
    };
    if shift == 0
        || growth_block_len == 0
        || after_block_len == 0
        || before.get("cycle_offset").and_then(Json::as_u64) != Some(0)
        || after.get("cycle_offset").and_then(Json::as_u64) != Some(shift)
        || before_offset.checked_add(shift) != Some(after_offset)
        || object.get("backlog_growth").and_then(Json::as_u64)
            != shift.checked_mul(growth_block_len)
    {
        return false;
    }

    let Some(elapsed) = object.get("elapsed").and_then(rational_from_wire) else {
        return false;
    };
    if elapsed <= zero_rational() {
        return false;
    }
    let mut cycle_elapsed = zero_rational();
    for step in object
        .get("cycle")
        .and_then(Json::as_array)
        .into_iter()
        .flatten()
    {
        let Some(delay) = step.get("delay").and_then(rational_from_wire) else {
            return false;
        };
        cycle_elapsed = cycle_elapsed.add(&delay);
    }
    cycle_elapsed == elapsed
}

#[ix_trace_rs::string_edge]
fn valid_queue_growth_identity_map(value: &Json) -> bool {
    let Some(mappings) = value.as_array() else {
        return false;
    };
    let mut destinations = std::collections::BTreeSet::new();
    mappings.iter().all(|mapping| {
        let Some(mapping) = mapping.as_object() else {
            return false;
        };
        let required = [
            "from_ref",
            "from_index_start",
            "from_index_end",
            "to_ref",
            "to_index_start",
            "to_index_stride",
            "cycle_shift",
        ];
        if mapping.len() != required.len()
            || required.iter().any(|field| !mapping.contains_key(*field))
            || mapping
                .get("from_ref")
                .and_then(Json::as_str)
                .is_none_or(str::is_empty)
            || mapping
                .get("to_ref")
                .and_then(Json::as_str)
                .is_none_or(str::is_empty)
        {
            return false;
        }
        let Some(from_start) = mapping.get("from_index_start").and_then(Json::as_u64) else {
            return false;
        };
        let from_end = match mapping.get("from_index_end") {
            Some(Json::Null) => true,
            Some(Json::String(end)) => end == "word-end",
            Some(Json::Number(end)) => end.as_u64().is_some_and(|end| end >= from_start),
            _ => false,
        };
        let Some(to_start) = mapping.get("to_index_start").and_then(Json::as_u64) else {
            return false;
        };
        if !from_end
            || mapping
                .get("to_index_stride")
                .and_then(Json::as_u64)
                .is_none_or(|stride| stride == 0)
            || mapping
                .get("cycle_shift")
                .and_then(Json::as_u64)
                .is_none_or(|shift| shift == 0)
        {
            return false;
        }
        let destination = (mapping["to_ref"].as_str().unwrap_or_default(), to_start);
        destinations.insert(destination)
    })
}

fn rational_from_wire(value: &Json) -> Option<Rational> {
    let numerator = value.get("numerator")?.as_str()?.parse().ok()?;
    let denominator = value.get("denominator")?.as_str()?.parse().ok()?;
    Rational::new(numerator, denominator).ok()
}

fn zero_rational() -> Rational {
    Rational::from_integer(filament_exact::Integer::zero())
}

/// The written form of a source or model transition: FSpec FR-181's
/// `{type, operation, receiver, arguments}`, with `operation` spelled by
/// FR-120's one writer rule.
///
/// # Errors
///
/// [`CounterexampleWireError::Unspelled`] when the receiver or an argument
/// text cannot be read as JSON.
#[implements("FR-120-AC-40")]
pub fn task_source_transition_wire(
    identity: &ModelTransition,
) -> Result<Json, CounterexampleWireError> {
    serde_json::to_value(TransitionIdentity::borrowed(identity))
        .map_err(|_| CounterexampleWireError::Unspelled("source transition"))
}

/// FSpec FR-181's finite task-transition identity spelling.
pub fn task_transition_wire(
    identity: &TaskTransitionIdentity,
) -> Result<Json, CounterexampleWireError> {
    serde_json::to_value(super::TaskTransitionWire::from(identity))
        .map_err(|_| CounterexampleWireError::Unspelled("task transition"))
}

/// Spell a replayed hyper trace tuple using FSpec FR-400's wire form.
///
/// # Errors
///
/// Returns an error for a malformed key, transition or undefined source locus.
pub fn hyper_counterexample_wire(
    counterexample: &crate::HyperCounterexample,
    claim: Option<&OccurrenceKey>,
) -> Result<Json, CounterexampleWireError> {
    use crate::{HyperCounterexampleKind, HyperStep, StepMark};
    let mut traces = Vec::with_capacity(counterexample.traces.len());
    for trace in &counterexample.traces {
        let mut steps = Vec::with_capacity(trace.steps.len());
        for (index, found) in trace.steps.iter().enumerate() {
            let mut written = match found {
                HyperStep::Model(found) => {
                    let mut written = step(found)?;
                    written["type"] = json!("step");
                    written["post_state"] = state(&found.post_state)?;
                    written
                }
                HyperStep::TerminalStutter => json!({"type": "terminal-stutter"}),
            };
            if let Some(mark) = trace.marks.get(index) {
                written["mark"] = json!(match mark {
                    StepMark::Skipped => "skipped",
                    StepMark::Visible => "visible",
                });
            }
            steps.push(written);
        }
        traces.push(json!({"type": "hyper-trace", "variable": trace.variable,
            "alias": trace.alias, "initial": trace.initial.to_string(), "steps": steps}));
    }
    let instance: Vec<Json> = counterexample
        .instance
        .iter()
        .map(|(parameter, key)| json!({"parameter": parameter, "key": {"type": "string", "value": key}}))
        .collect();
    let mut written = json!({"type": "hyper-counterexample", "instance": instance,
        "traces": traces, "trace_position": counterexample.trace_position.to_string()});
    match &counterexample.kind {
        HyperCounterexampleKind::Lockstep { loop_entry } => {
            written["kind"] = json!("lockstep");
            written["loop_entry"] = json!(loop_entry.to_string());
        }
        HyperCounterexampleKind::WitnessExhausted {
            loop_entry,
            position,
        } => {
            written["kind"] = json!("witness-exhausted");
            written["loop_entry"] = json!(loop_entry.to_string());
            written["position"] = json!(position.to_string());
        }
        HyperCounterexampleKind::Projected => written["kind"] = json!("projected"),
        HyperCounterexampleKind::Closed => written["kind"] = json!("closed"),
        HyperCounterexampleKind::StepTuple => written["kind"] = json!("step-tuple"),
        HyperCounterexampleKind::Undefined(undefined) => {
            written["kind"] = json!("undefined");
            let variables: Vec<Json> = undefined
                .variables
                .iter()
                .map(|(variable, alias)| json!({"variable": variable, "alias": alias}))
                .collect();
            let state_keys = undefined
                .state_keys
                .iter()
                .map(state)
                .collect::<Result<Vec<_>, _>>()?;
            written["undefined"] = json!({"type": "undefined-evaluation", "where": {
                "position": undefined.position.to_string(), "state_keys": state_keys,
                "variables": variables, "locus": locus(claim)?,
            }, "cause": undefined_reason(&undefined.cause)});
            if let Some(transition) = &undefined.transition {
                written["undefined"]["where"]["transition"] = model_transition(transition)?;
            }
        }
    }
    Ok(written)
}
/// The protocol subject a counterexample was found over (FSpec FR-433's
/// `subject` and `max_live_instances` members).
#[derive(Clone, Debug)]
pub struct ProtocolWire {
    /// The protocol clause's qualified name.
    pub protocol: String,
    /// The reference the clause's `over` parameter is bound to.
    pub over: ObjectReference,
    /// Each static role and the domain package whose model plays it.
    pub roles: Vec<(String, String)>,
    /// Each symbolic capacity name and its bound value (FSpec FR-785);
    /// empty when the clause has no symbolic capacity.
    pub capacities: Vec<(String, u64)>,
    /// For an `on each` subject, the instance budget the run used.
    pub max_live_instances: Option<u64>,
}

/// FSpec FR-433's wire form of a counterexample over a protocol subject.
///
/// # Errors
///
/// [`CounterexampleWireError`] for a member FR-433 does not spell here.
#[implements("FR-741-AC-7")]
pub fn protocol_temporal_wire(
    counterexample: &TemporalCounterexample<ProtocolTransition>,
    subject: &ProtocolWire,
    claim: Option<&OccurrenceKey>,
) -> Result<Json, CounterexampleWireError> {
    write_protocol_temporal(
        counterexample,
        subject,
        claim,
        &Derived::of_producer(counterexample, None),
    )
}

/// The field writer of a FR-433 protocol document: each member is copied from
/// `counterexample` and `subject`, except the `derived` ones, which the
/// caller supplies.
pub(crate) fn write_protocol_temporal(
    counterexample: &TemporalCounterexample<ProtocolTransition>,
    subject: &ProtocolWire,
    claim: Option<&OccurrenceKey>,
    derived: &Derived<'_>,
) -> Result<Json, CounterexampleWireError> {
    let mut written = write_temporal(counterexample, Some(&subject.over), claim, derived)?;
    let roles: serde_json::Map<String, Json> = subject
        .roles
        .iter()
        .map(|(role, model)| (role.clone(), json!(model)))
        .collect();
    written["subject"] = json!({
        "type": "protocol-subject",
        "protocol": subject.protocol,
        "over": typed_reference(&subject.over)?,
        "roles": roles,
    });
    // FSpec FR-433, FR-785: present exactly when the clause has a symbolic
    // capacity, each value as canonical decimal text.
    if !subject.capacities.is_empty() {
        let capacities: serde_json::Map<String, Json> = subject
            .capacities
            .iter()
            .map(|(name, value)| (name.clone(), json!(value.to_string())))
            .collect();
        written["subject"]["capacities"] = Json::Object(capacities);
    }
    if let Some(bound) = subject.max_live_instances {
        written["max_live_instances"] = json!(bound);
    }
    if matches!(counterexample.kind, CounterexampleKind::Deadlock) {
        written["blocked"] = Json::Array(
            counterexample
                .blocked
                .iter()
                .map(|thread| {
                    blocked_json(thread).ok_or(CounterexampleWireError::Unspelled("blocked thread"))
                })
                .collect::<Result<Vec<_>, _>>()?,
        );
    }
    Ok(written)
}

/// FR-286's `Assignments` spelling `{type: "assignments", values}`: one typed
/// value per parameter node, in the parameters' order, each in FR-181's typed
/// canonical form read from `types` and `variants`.
///
/// # Errors
///
/// [`CounterexampleWireError`] for a parameter node or value with no typed
/// form, or an assignment that does not give one value per parameter.
pub fn assignments_wire(
    parameters: &[filament_exact::NodeKey],
    values: &[Value],
    types: &filament_semantic_value::declaration::TypeEnvironment,
    variants: &[filament_checked::model::scope::CheckedVariantType],
) -> Result<Json, CounterexampleWireError> {
    assignments_wire_using(parameters, values, |value| {
        fsl_eval::simulation::model::typed_value_json(value, types, variants, &[])
    })
}

/// Assignment spelling with Source enum identities as well as model variants.
///
/// # Errors
///
/// As [`assignments_wire`], retaining its parameter order and arity checks.
pub fn assignments_wire_with_enum_members(
    parameters: &[filament_exact::NodeKey],
    values: &[Value],
    types: &filament_semantic_value::declaration::TypeEnvironment,
    variants: &[filament_checked::model::scope::CheckedVariantType],
    enum_members: &filament_semantic_value::enumeration::EnumMemberIndex,
) -> Result<Json, CounterexampleWireError> {
    assignments_wire_using(parameters, values, |value| {
        fsl_eval::simulation::model::typed_value_json_with_enum_members(
            value,
            types,
            variants,
            enum_members,
        )
    })
}

fn assignments_wire_using(
    parameters: &[filament_exact::NodeKey],
    values: &[Value],
    encode: impl Fn(&Value) -> Option<Json>,
) -> Result<Json, CounterexampleWireError> {
    if parameters.len() != values.len() {
        return Err(CounterexampleWireError::Unspelled("assignment arity"));
    }
    let values = parameters
        .iter()
        .zip(values)
        .map(|(parameter, value)| {
            Ok(json!({
                "parameter": node_key_to_json(parameter)
                    .map_err(|_| CounterexampleWireError::Unspelled("parameter"))?,
                "value": encode(value)
                    .ok_or(CounterexampleWireError::Unspelled("assignment value"))?,
            }))
        })
        .collect::<Result<Vec<_>, CounterexampleWireError>>()?;
    Ok(json!({"type": "assignments", "values": values}))
}

/// A `ProbabilisticCounterexample`'s `path-set` spelling (FSpec FR-413
/// "ProbabilisticCounterexample"): the subject's one initial state, the
/// binding, the claim's bound, the witness scheduler's entries and each path's
/// steps with their drawn random vectors. `state_key` reads a state's FR-181
/// key and `scheduler` is the scheduler's entries by the key of the state
/// each is made at.
///
/// # Errors
///
/// [`CounterexampleWireError::Unspelled`] when a state or value has no
/// encoding, including a value absent from `value_schema`'s enum-member index.
pub fn probabilistic_wire(
    witness: &crate::ProbabilisticCounterexample,
    bound: &ProbabilisticBound,
    value_schema: &ProbabilisticValueSchema<'_>,
    state_key: &dyn Fn(
        &fsl_eval::simulation::model::ModelSimState,
    ) -> Option<fsl_eval::simulation::StateKey>,
    scheduler: &[(
        fsl_eval::simulation::StateKey,
        fsl_eval::simulation::model::ScheduledIdentity,
    )],
) -> Result<Json, CounterexampleWireError> {
    probabilistic_wire_using(witness, bound, state_key, scheduler, |value| {
        value_schema.encode(value)
    })
}

/// The written transition of one scheduled identity of a witness scheduler,
/// each argument spelled by `encode`.
#[implements("FR-120-AC-41")]
fn scheduled_transition(
    identity: &fsl_eval::simulation::model::ScheduledIdentity,
    encode: &dyn Fn(&Value) -> Option<Json>,
) -> Result<TransitionIdentity<'static>, CounterexampleWireError> {
    let unspelled = || CounterexampleWireError::Unspelled("probabilistic scheduled identity");
    let text = |value: &Json| serde_json::to_string(value).map_err(|_| unspelled());
    let receiver = text(&engine_reference(&identity.receiver)?)?;
    let arguments = identity
        .arguments
        .iter()
        .map(|value| {
            let written =
                encode(value).ok_or(CounterexampleWireError::Unspelled("probabilistic value"))?;
            text(&written)
        })
        .collect::<Result<Vec<_>, _>>()?;
    ModelTransition::new(
        identity.operation.clone(),
        Some(receiver),
        arguments,
        filament_canonical::Limits::new(u64::MAX),
    )
    .map(TransitionIdentity::owned)
    .map_err(|_| unspelled())
}

#[implements("FR-267-AC-32", "FR-201-AC-81", "FR-202-AC-3", "FR-286-AC-14")]
fn probabilistic_wire_using(
    witness: &crate::ProbabilisticCounterexample,
    bound: &ProbabilisticBound,
    state_key: &dyn Fn(
        &fsl_eval::simulation::model::ModelSimState,
    ) -> Option<fsl_eval::simulation::StateKey>,
    scheduler: &[(
        fsl_eval::simulation::StateKey,
        fsl_eval::simulation::model::ScheduledIdentity,
    )],
    encode: impl Fn(&Value) -> Option<Json>,
) -> Result<Json, CounterexampleWireError> {
    use CounterexampleWireError::Unspelled;
    let typed = |value: &Value| encode(value).ok_or(Unspelled("probabilistic value"));
    let key = |at: &fsl_eval::simulation::model::ModelSimState| {
        state_key(at)
            .ok_or(Unspelled("probabilistic state"))
            .and_then(|key| state(&key))
    };
    let identity = |identity: &fsl_eval::simulation::model::ScheduledIdentity| {
        serde_json::to_value(scheduled_transition(identity, &encode)?)
            .map_err(|_| Unspelled("probabilistic scheduled identity"))
    };
    let paths = witness
        .paths
        .iter()
        .map(|path| {
            path.steps
                .iter()
                .map(|step| {
                    let transition = step.transition.as_ref().map(model_transition).transpose()?;
                    let random = step
                        .draw
                        .as_ref()
                        .map(|draw| draw.iter().map(typed).collect::<Result<Vec<_>, _>>())
                        .transpose()?;
                    let mut written = json!({
                        "transition": transition,
                        "post_state": key(&step.post)?,
                        "random": random,
                    });
                    if step.elapsed != Rational::from_integer(filament_exact::Integer::from(0_i64))
                    {
                        written["delay"] = rational(&step.elapsed);
                    }
                    Ok(written)
                })
                .collect::<Result<Vec<_>, CounterexampleWireError>>()
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut written = json!({
        "initial_state": 0,
        "binding": witness.binding.as_ref().map(typed_reference).transpose()?,
        "instance": witness.instance.as_ref().map(typed_reference).transpose()?,
        "bound": bound,
        "evidence": {"type": "path-set", "paths": paths},
    });
    if let Some(subsystem) = &witness.subsystem {
        if !witness.paths.is_empty() {
            return Err(Unspelled("mixed probabilistic evidence"));
        }
        let certificate: Json = serde_json::from_slice(subsystem.as_bytes())
            .map_err(|_| Unspelled("probabilistic subsystem certificate"))?;
        written["instance"] = Json::Null;
        written["evidence"] = json!({"type":"subsystem","certificates":[certificate]});
    }
    // A randomized entry spells its identity alternatives from the scheduler
    // rows of its state, in alternative order (FR-413).
    let randomized_at = witness
        .scheduler
        .iter()
        .filter(|(_, entry)| matches!(entry, crate::ProbabilisticSchedulerChoice::Randomized(_)))
        .map(|(at, _)| at.as_bytes().to_vec())
        .collect::<std::collections::BTreeSet<_>>();
    let mut entries = scheduler
        .iter()
        .filter(|(at, _)| !randomized_at.contains(at.as_bytes()))
        .map(|(at, choice)| Ok(json!({"state": state(at)?, "choice": identity(choice)?})))
        .collect::<Result<Vec<_>, CounterexampleWireError>>()?;
    for (at, entry) in &witness.scheduler {
        let at = fsl_eval::simulation::StateKey::from_canonical_bytes(at.as_bytes().to_vec());
        match entry {
            crate::ProbabilisticSchedulerChoice::Deterministic(choice) => {
                if !matches!(
                    choice,
                    crate::ProductAction::PostState(_)
                        | crate::ProductAction::TerminalStutter
                        | crate::ProductAction::EnterIdleDelay
                        | crate::ProductAction::IdleDelay
                        | crate::ProductAction::IdleObserve
                ) {
                    continue;
                }
                let bytes = choice
                    .to_bytes()
                    .map_err(|_| Unspelled("probabilistic internal choice"))?;
                let choice: Json = serde_json::from_slice(&bytes)
                    .map_err(|_| Unspelled("probabilistic internal choice"))?;
                entries.push(json!({"state": state(&at)?, "choice": choice}));
            }
            crate::ProbabilisticSchedulerChoice::Randomized(distribution) => {
                let spelled = scheduler
                    .iter()
                    .filter(|(row, _)| row.as_bytes() == at.as_bytes())
                    .map(|(_, choice)| identity(choice))
                    .collect::<Result<Vec<_>, _>>()?;
                entries.push(randomized_scheduler_wire_entry(
                    &at,
                    distribution,
                    &spelled,
                )?);
            }
        }
    }
    if !entries.is_empty() {
        written["scheduler"] = json!({"entries": entries});
    }
    Ok(written)
}

fn randomized_scheduler_wire_entry(
    at: &fsl_eval::simulation::StateKey,
    distribution: &[(crate::ProductAction, Rational)],
    spelled: &[Json],
) -> Result<Json, CounterexampleWireError> {
    // One encoding per choice: a single certain choice is a deterministic entry.
    if distribution.len() < 2 {
        return Err(CounterexampleWireError::Unspelled(
            "probabilistic internal choice",
        ));
    }
    let alternatives = distribution
        .iter()
        .enumerate()
        .map(|(index, (action, weight))| {
            if matches!(action, crate::ProductAction::Identity(_)) {
                let ordinal = distribution[..index]
                    .iter()
                    .filter(|(earlier, _)| matches!(earlier, crate::ProductAction::Identity(_)))
                    .count();
                let spelled = spelled
                    .get(ordinal)
                    .ok_or(CounterexampleWireError::Unspelled(
                        "probabilistic internal choice",
                    ))?;
                return Ok(json!({"choice": spelled, "probability": rational(weight)}));
            }
            let bytes = action
                .to_bytes()
                .map_err(|_| CounterexampleWireError::Unspelled("probabilistic internal choice"))?;
            let action: Json = serde_json::from_slice(&bytes)
                .map_err(|_| CounterexampleWireError::Unspelled("probabilistic internal choice"))?;
            Ok(json!({"choice": action, "probability": rational(weight)}))
        })
        .collect::<Result<Vec<_>, CounterexampleWireError>>()?;
    // The shape follows FR-412's randomized policy choice.
    Ok(json!({
        "state": state(at)?,
        "choice": {"type": "randomized", "choices": alternatives}
    }))
}

/// Spell a checked-subject undefined path with its complete pre-read product key.
/// This writes untrusted evidence; only semantic replay can reproduce it.
pub fn probabilistic_undefined_wire(
    witness: &crate::ProbabilityUndefinedWitness,
    claim: &OccurrenceKey,
    bound: &ProbabilisticBound,
    value_schema: &ProbabilisticValueSchema<'_>,
    state_key: &dyn Fn(
        &fsl_eval::simulation::model::ModelSimState,
    ) -> Option<fsl_eval::simulation::StateKey>,
    scheduler: &[(
        fsl_eval::simulation::StateKey,
        fsl_eval::simulation::model::ScheduledIdentity,
    )],
) -> Result<Json, CounterexampleWireError> {
    let mut written = probabilistic_wire(&witness.path, bound, value_schema, state_key, scheduler)?;
    let paths = written["evidence"]["paths"].take();
    let mut evaluation = undefined(&witness.evaluation, Some(claim))?;
    evaluation["where"]["product_state"] =
        state(&fsl_eval::simulation::StateKey::from_canonical_bytes(
            witness.product_state.as_bytes().to_vec(),
        ))?;
    written["evidence"] =
        json!({"type": "undefined-path", "path": paths[0], "undefined": evaluation});
    Ok(written)
}

fn graph_step(step: &crate::model_check::counterexample::ModelStep) -> ModelStepRead {
    ModelStepRead {
        kind: Some(StepTag::Step),
        transition: ModelTransitionRead::Transition(step.transition.clone()),
        post_state: StateLocus::from(&step.post_state),
        delay: step.delay.as_ref().map(rational),
    }
}

fn graph_steps(steps: &[crate::model_check::counterexample::ModelStep]) -> Vec<ModelStepRead> {
    steps.iter().map(graph_step).collect()
}

fn model_path(path: &crate::model_check::state_graph::ModelPath) -> ModelPathDocument {
    ModelPathDocument {
        kind: ModelPathTag::ModelPath,
        initial: path.initial.to_string(),
        steps: graph_steps(&path.steps),
    }
}

fn graph_witness(
    path: &crate::model_check::state_graph::WitnessPath,
    source: &crate::model_check::state_graph::WitnessSource,
) -> GraphWitnessDocument {
    let (path, loop_entry) = match path {
        crate::model_check::state_graph::WitnessPath::Path(path) => (model_path(path), None),
        crate::model_check::state_graph::WitnessPath::Lasso(lasso) => {
            (model_path(&lasso.path), Some(lasso.loop_entry.to_string()))
        }
    };
    GraphWitnessDocument {
        path,
        source: source.into(),
        loop_entry,
    }
}

/// FSpec FR-393's spelling of the state-graph `evidence` of the instance
/// bound to `over` (the claim's `over` parameter `parameter`), with
/// `locus` the `{node, occurrence}` an `undefined` arm writes: the occurrence
/// of the expression with no value, or the claim's where the evaluator located
/// none (see [`graph_undefined_occurrence`]).
///
/// # Errors
///
/// [`CounterexampleWireError`] for a state or transition with no spelling.
pub fn graph_evidence_wire(
    evidence: &crate::model_check::state_graph::GraphEvidence,
    form: crate::model_check::state_graph::StateGraphPropertyForm,
    parameter: Option<&str>,
    over: Option<&ObjectReference>,
    locus: Option<&OccurrenceKey>,
) -> Result<Json, CounterexampleWireError> {
    let instance = GraphInstanceDocument::Single(super::StateGraphInstance::new(parameter, over)?);
    graph_evidence_wire_with_instance(evidence, form, instance, locus)
}

/// FSpec FR-393's spelling of HP-5 evidence, whose `instance` names every
/// object parameter in declaration order. With two or more parameters the
/// member is FR-400's list of `{parameter, key}` bindings.
///
/// # Errors
///
/// [`CounterexampleWireError`] for a state, transition or object reference
/// with no spelling.
#[implements("FSpec-FR-393-AC-6", "FR-181-AC-12")]
pub fn graph_evidence_wire_for_parameters(
    evidence: &crate::model_check::state_graph::GraphEvidence,
    form: crate::model_check::state_graph::StateGraphPropertyForm,
    parameters: &[(&str, &ObjectReference)],
    locus: Option<&OccurrenceKey>,
) -> Result<Json, CounterexampleWireError> {
    let one = |parameter, over| {
        super::StateGraphInstance::new(parameter, over).map(GraphInstanceDocument::Single)
    };
    let instance = match parameters {
        [] => one(None, None)?,
        [(parameter, reference_value)] => one(Some(*parameter), Some(*reference_value))?,
        bindings => GraphInstanceDocument::List(
            bindings
                .iter()
                .map(|(parameter, reference_value)| {
                    Ok(GraphBinding {
                        parameter: (*parameter).to_owned(),
                        key: typed_reference(reference_value)?,
                    })
                })
                .collect::<Result<Vec<_>, CounterexampleWireError>>()?,
        ),
    };
    graph_evidence_wire_with_instance(evidence, form, instance, locus)
}

/// The occurrence an `undefined` arm's `locus` names for `evidence` over a
/// source package: the expression the evaluator located, or `claim` where it
/// located none, which a reader reads as no location.
#[implements("FSpec-FR-393-AC-1")]
pub fn graph_undefined_occurrence(
    package: &fsl_package::CheckedPackage,
    evidence: &crate::model_check::state_graph::GraphEvidence,
    claim: Option<&OccurrenceKey>,
) -> Option<OccurrenceKey> {
    let location = match evidence {
        crate::model_check::state_graph::GraphEvidence::Undefined { undefined, .. } => {
            undefined.locus.as_ref()
        }
        _ => None,
    };
    let Some(location) = location else {
        return claim.cloned();
    };
    fsl_eval::value::expression_locus(package, location)
}

/// [`graph_undefined_occurrence`] over a package-route subject, whose
/// predicates, state clauses and `terminal when` predicates carry their
/// occurrences in their projections.
#[implements("FSpec-FR-393-AC-1")]
pub fn package_graph_undefined_occurrence(
    input: &fsl_eval::simulation::model::PackageModelInput<'_>,
    evidence: &crate::model_check::state_graph::GraphEvidence,
    claim: Option<&OccurrenceKey>,
) -> Option<OccurrenceKey> {
    use fsl_eval::simulation::model::{ModelTerminalDeclaration, TerminalWhen};
    let location = match evidence {
        crate::model_check::state_graph::GraphEvidence::Undefined { undefined, .. } => {
            undefined.locus.as_ref()
        }
        _ => None,
    };
    let Some(location) = location else {
        return claim.cloned();
    };
    let expression = filament_exact::Role::new("expression");
    let at = |projection: &fsl_package::ReaderProtocolProjection| {
        projection
            .located_applications()
            .find(|(found, occurrence)| {
                *found == location && *occurrence.origin().role() == expression
            })
            .map(|(_, occurrence)| occurrence.clone())
            .or_else(|| {
                // A clause body's root is the location the evaluator reports
                // for the clause as a whole.
                let root = projection.root();
                (projection.location(root) == Some(location))
                    .then(|| projection.occurrence(root).cloned())
                    .flatten()
            })
    };
    if let Some(claim) = claim {
        for role in [
            filament_checked::model::state_graph::PredicateRole::From,
            filament_checked::model::state_graph::PredicateRole::Target,
        ] {
            // A claim with no written predicate for the role has none to read.
            let Ok(predicate) = input.package().project_state_graph_predicate(claim, role) else {
                continue;
            };
            if let Some(found) = at(predicate.projection()) {
                return Some(found);
            }
        }
    }
    for entry in input.state_clauses() {
        let body = input
            .package()
            .project_state_clause(&entry.identity, &entry.name)
            .ok()?;
        if let Some(found) = at(body.projection()) {
            return Some(found);
        }
    }
    let lent = input.input();
    lent.terminals
        .as_ref()
        .ok()?
        .iter()
        .find_map(|terminal| match terminal.declaration {
            ModelTerminalDeclaration::When(TerminalWhen::Package(predicate)) => {
                at(predicate.projection())
            }
            ModelTerminalDeclaration::When(TerminalWhen::Source(_))
            | ModelTerminalDeclaration::Any => None,
        })
}

fn graph_evidence_wire_with_instance(
    evidence: &crate::model_check::state_graph::GraphEvidence,
    form: crate::model_check::state_graph::StateGraphPropertyForm,
    instance: GraphInstanceDocument,
    locus: Option<&OccurrenceKey>,
) -> Result<Json, CounterexampleWireError> {
    use crate::model_check::state_graph::{GraphEvidence, StateGraphPropertyForm};
    let mut written = GraphEvidenceDocument {
        kind: GraphEvidenceTag::GraphEvidence,
        arm: GraphArm::Witness,
        instance,
        paths: None,
        stem: None,
        first: None,
        second: None,
        undefined: None,
    };
    match evidence {
        GraphEvidence::Witness { paths, .. } => {
            written.paths = Some(
                paths
                    .iter()
                    .map(|(path, source)| graph_witness(path, source))
                    .collect(),
            );
        }
        GraphEvidence::Trap { stem, .. } => {
            written.arm = GraphArm::Trap;
            written.stem = Some(model_path(stem));
        }
        GraphEvidence::PathPair {
            stem,
            first,
            second,
            ..
        } => {
            written.arm = GraphArm::PathPair;
            written.stem = Some(model_path(stem));
            written.first = Some(graph_steps(first));
            written.second = Some(graph_steps(second));
        }
        GraphEvidence::Undefined {
            stem, undefined, ..
        } => {
            let predicate = undefined.predicate.map(|role| match (role, form) {
                (
                    filament_checked::model::state_graph::PredicateRole::Target,
                    StateGraphPropertyForm::UniquePath,
                ) => PredicateLetter::Y,
                (filament_checked::model::state_graph::PredicateRole::Target, _) => {
                    PredicateLetter::P
                }
                (
                    filament_checked::model::state_graph::PredicateRole::From,
                    StateGraphPropertyForm::AlwaysPossible,
                ) => PredicateLetter::Q,
                (filament_checked::model::state_graph::PredicateRole::From, _) => {
                    PredicateLetter::X
                }
            });
            let locus = locus.ok_or(CounterexampleWireError::Unspelled("undefined locus"))?;
            written.arm = GraphArm::Undefined;
            written.stem = Some(model_path(stem));
            written.undefined = Some(GraphUndefinedDocument {
                kind: UndefinedEvaluationTag::UndefinedEvaluation,
                at: GraphWhereDocument {
                    position: u64::try_from(stem.steps.len())
                        .map_err(|_| CounterexampleWireError::Unspelled("undefined position"))?,
                    state_key: StateLocus::from(&undefined.state_key),
                    locus: super::WireLocus::of(locus),
                    predicate,
                    transition: undefined
                        .transition
                        .clone()
                        .map(ModelTransitionRead::Transition),
                },
                cause: undefined_reason(&undefined.cause).to_owned(),
            });
        }
    }
    serde_json::to_value(written).map_err(|_| CounterexampleWireError::Unspelled("graph evidence"))
}

/// FSpec FR-331's `TransitionIdentity` spelling of one task-derived
/// transition: a source `transition`, a `task-transition` or the
/// `terminal-stutter` marker.
///
/// # Errors
///
/// [`CounterexampleWireError`] when the identity has no canonical spelling.
pub fn task_product_transition_wire(
    transition: &TaskProductTransition,
) -> Result<Json, CounterexampleWireError> {
    Spelling::transition(transition)
}

/// FSpec FR-331's `State` locus `{key}` of a state key.
///
/// # Errors
///
/// [`CounterexampleWireError`] when the key has no wire spelling.
pub fn state_key_wire(
    key: &fsl_eval::simulation::StateKey,
) -> Result<Json, CounterexampleWireError> {
    state(key)
}

#[cfg(test)]
mod tests {
    use filament_checked::model::temporal::FormulaNodeId;
    use filament_exact::{Integer, Origin, Role, Undefined};
    use filament_semantic_value::model_transition::ModelTransition;
    use fsl_eval::simulation::StateKey;
    use ix_trace_rs::trace;

    use super::*;
    use crate::model_check::counterexample::{Lasso, UndefinedSite};
    use crate::refinement::RefinementFailure;
    use filament_exact::NodeKey;

    fn rational(numerator: i64, denominator: i64) -> Rational {
        Rational::new(Integer::from(numerator), Integer::from(denominator))
            .expect("a nonzero denominator")
    }

    fn key(index: usize) -> StateKey {
        StateKey::from_canonical_bytes(format!("[{index},[]]").into_bytes())
    }

    #[trace("FR-217-AC-11")]
    #[test]
    fn raw_protocol_step_retains_claimed_members_without_native_execution() {
        let transition =
            json!({"type":"protocol-transition", "step":"event", "record":{"ok":true}});
        let mut wrapper = json!({"transition":transition, "post_state":{"key":"WzAsW11d"}});
        for send_record in [None, Some(Json::Null), Some(json!({"ok":false}))] {
            if let Some(record) = &send_record {
                wrapper["send_record"] = record.clone();
            } else {
                wrapper
                    .as_object_mut()
                    .expect("wrapper")
                    .remove("send_record");
            }
            let step = read_protocol_step(&wrapper, "/lifecycle/prefix/3").expect("raw step shape");
            assert_eq!(step.pointer(), "/lifecycle/prefix/3");
            assert_eq!(step.transition(), &transition);
            assert_eq!(step.send_record(), send_record.as_ref());
            assert_eq!(step.post_state().as_bytes(), b"[0,[]]");
        }
    }

    #[trace("FR-217-AC-11")]
    #[test]
    fn raw_protocol_step_refuses_wrapper_and_state_shape_at_the_original_pointer() {
        let valid =
            json!({"transition":{"type":"protocol-transition"}, "post_state":{"key":"WzAsW11d"}});
        let changed = |member: &str, replacement: Json| {
            let mut value = valid.clone();
            value[member] = replacement;
            value
        };
        let missing = |member: &str| {
            let mut value = valid.clone();
            value.as_object_mut().expect("wrapper").remove(member);
            value
        };
        for (value, cause, suffix) in [
            (Json::Null, "wrong-value-kind", ""),
            (missing("transition"), "missing-member", "/transition"),
            (missing("post_state"), "missing-member", "/post_state"),
            (changed("extra", json!(true)), "unknown-member", "/extra"),
            (
                changed("transition", json!([])),
                "wrong-value-kind",
                "/transition",
            ),
            (
                changed("transition", json!({})),
                "missing-member",
                "/transition/type",
            ),
            (
                changed("transition", json!({"type":7})),
                "wrong-value-kind",
                "/transition/type",
            ),
            (
                changed("post_state", json!({})),
                "missing-member",
                "/post_state/key",
            ),
            (
                changed("post_state", json!({"key":7})),
                "wrong-value-kind",
                "/post_state/key",
            ),
            (
                changed("post_state", json!({"key":"!"})),
                "invalid-value",
                "/post_state/key",
            ),
            (
                changed("post_state", json!({"key":"WzAsW11d","extra":0})),
                "unknown-member",
                "/post_state/extra",
            ),
        ] {
            assert_eq!(
                read_protocol_step(&value, "/lifecycle/prefix/3").expect_err("malformed wrapper"),
                TemporalCounterexampleReadRefusal::MalformedWire {
                    cause,
                    pointer: format!("/lifecycle/prefix/3{suffix}"),
                }
            );
        }
        for alphabet in [
            "delay",
            "closure-stutter",
            "terminal-stutter",
            "model-transition",
        ] {
            let wrapper = changed("transition", json!({"type":alphabet}));
            assert_eq!(
                read_protocol_step(&wrapper, "/lifecycle/prefix/3").expect_err("foreign alphabet"),
                TemporalCounterexampleReadRefusal::TraceAlphabet {
                    pointer: "/lifecycle/prefix/3/transition/type".to_owned(),
                }
            );
        }
    }

    #[trace("FR-217-AC-11")]
    #[test]
    fn protocol_counterexample_uses_the_same_raw_step_reader_and_numeric_selector() {
        let wrapper = json!({"transition":{"type":"protocol-transition","step":"event"},
            "post_state":{"key":"WzAsW11d"}, "send_record":{"value":true}});
        let mut document = json!({
            "trace":"model", "kind":"deadlock", "initial_state":7,
            "prefix":[wrapper], "loop":[], "over_binding":null,
            "fairness":[], "interval":null, "trace_position":0,
            "subject":{"type":"protocol-subject", "protocol":"P",
                "over":{"type":"reference","universe":"u","object_type":"Cell","identity":"x"},
                "roles":{}}
        });
        let read = read_protocol_counterexample(&document).expect("counterexample shape");
        assert_eq!(read.document(), &document);
        assert_eq!(read.initial_state, 7);
        assert_eq!(read.steps.len(), 1);
        let step = read_protocol_step(&document["prefix"][0], "/prefix/0").expect("same wrapper");
        assert_eq!(read.steps[0].pointer(), step.pointer());
        assert_eq!(read.steps[0].transition(), step.transition());
        assert_eq!(read.steps[0].send_record(), step.send_record());
        assert_eq!(read.steps[0].post_state(), step.post_state());
        document["prefix"][0]["extra"] = json!(true);
        assert_eq!(
            read_protocol_counterexample(&document).expect_err("bad legacy wrapper"),
            read_protocol_step(&document["prefix"][0], "/prefix/0").expect_err("same refusal")
        );
        document["prefix"][0]
            .as_object_mut()
            .expect("wrapper")
            .remove("extra");
        for selector in [json!(-1), json!("7"), json!({"key":"WzAsW11d"})] {
            document["initial_state"] = selector;
            assert_eq!(
                read_protocol_counterexample(&document).expect_err("not a numeric selector"),
                TemporalCounterexampleReadRefusal::MalformedWire {
                    cause: "wrong-value-kind",
                    pointer: "/initial_state".to_owned()
                }
            );
        }
    }

    #[test]
    fn randomized_scheduler_writer_refuses_fewer_than_two_choices() {
        let one = [(crate::ProductAction::TerminalStutter, rational(1, 1))];
        assert!(randomized_scheduler_wire_entry(&key(0), &one, &[]).is_err());
        assert!(randomized_scheduler_wire_entry(&key(0), &[], &[]).is_err());
    }

    #[test]
    fn randomized_scheduler_writer_spells_the_witness_entry_shape() {
        let entry = randomized_scheduler_wire_entry(
            &key(0),
            &[
                (crate::ProductAction::TerminalStutter, rational(1, 3)),
                (crate::ProductAction::UnitDelay, rational(2, 3)),
            ],
            &[],
        )
        .expect("randomized entry is spellable");
        assert_eq!(
            entry["state"],
            state(&key(0)).expect("state key is spellable")
        );
        let alternatives = entry["choice"]["choices"]
            .as_array()
            .expect("randomized choice contains alternatives");
        assert_eq!(entry["choice"]["type"], "randomized");
        assert_eq!(alternatives.len(), 2);
        assert_eq!(
            alternatives[0]["choice"],
            serde_json::from_slice::<Json>(
                &crate::ProductAction::TerminalStutter
                    .to_bytes()
                    .expect("terminal choice is canonical"),
            )
            .expect("terminal choice is JSON"),
        );
        assert_eq!(
            alternatives[0]["probability"],
            json!({"numerator": "1", "denominator": "3"}),
        );
        assert_eq!(
            alternatives[1]["choice"],
            serde_json::from_slice::<Json>(
                &crate::ProductAction::UnitDelay
                    .to_bytes()
                    .expect("delay choice is canonical"),
            )
            .expect("delay choice is JSON"),
        );
        assert_eq!(
            alternatives[1]["probability"],
            json!({"numerator": "2", "denominator": "3"}),
        );
    }

    fn step(index: usize) -> ModelStep {
        ModelStep {
            transition: ModelTransition::new(
                format!(r#"{{"name":"s{index}"}}"#),
                None,
                Vec::new(),
                filament_canonical::Limits::new(u64::MAX),
            )
            .expect("a canonical transition"),
            post_state: key(index),
            delay: None,
        }
    }

    /// FSpec FR-331 `State`, FR-400: a hyper step's `post_state` is the
    /// State object. `[1,[]]` is `WzEsW11d` in unpadded base64url.
    #[trace("FSpec-FR-400")]
    #[test]
    fn a_hyper_step_writes_its_post_state_as_a_state_object() {
        let counterexample = crate::HyperCounterexample {
            kind: crate::HyperCounterexampleKind::Closed,
            instance: Vec::new(),
            traces: vec![crate::HyperTrace {
                variable: "a".to_owned(),
                alias: "M".to_owned(),
                initial: 0,
                steps: vec![crate::HyperStep::Model(step(1))],
                results: Vec::new(),
                marks: Vec::new(),
            }],
            trace_position: 0,
        };
        let wire = hyper_counterexample_wire(&counterexample, None).expect("spelled");
        assert_eq!(
            wire["traces"][0]["steps"][0]["post_state"],
            json!({"key": "WzEsW11d"})
        );
    }

    /// FSpec FR-400 `UndefinedEvaluation`: `where.state_keys` is one State
    /// object per component. `[1,[]]` is `WzEsW11d` and `[2,[]]` is
    /// `WzIsW11d`.
    #[trace("FSpec-FR-400")]
    #[test]
    fn a_hyper_undefined_locus_writes_state_objects() {
        let counterexample = crate::HyperCounterexample {
            kind: crate::HyperCounterexampleKind::Undefined(crate::HyperUndefined {
                position: 0,
                state_keys: vec![key(1), key(2)],
                variables: vec![
                    ("a".to_owned(), "M".to_owned()),
                    ("b".to_owned(), "M".to_owned()),
                ],
                locus: crate::HyperLocus::RelationBody,
                transition: None,
                cause: fsl_eval::temporal::UndefinedCause::Kernel(Undefined::DivisionByZero),
            }),
            instance: Vec::new(),
            traces: Vec::new(),
            trace_position: 0,
        };
        let wire = hyper_counterexample_wire(&counterexample, Some(&claim())).expect("spelled");
        assert_eq!(
            wire["undefined"]["where"]["state_keys"],
            json!([{"key": "WzEsW11d"}, {"key": "WzIsW11d"}])
        );
    }

    /// FSpec FR-712 timed state-graph paths retain the chosen exact delay
    /// before each discrete step. Untimed paths keep the FR-393 shape.
    #[test]
    fn a_timed_graph_step_carries_its_exact_delay() {
        let mut found = step(1);
        found.delay = Some(rational(3, 2));

        assert_eq!(
            serde_json::to_value(graph_step(&found)).expect("spelled"),
            json!({
                "type": "step",
                "transition": {"type": "transition", "operation": r#"{"name":"s1"}"#, "receiver": null, "arguments": []},
                "post_state": {"key": "WzEsW11d"},
                "delay": {"numerator": "3", "denominator": "2"},
            })
        );
    }

    // A temporal step with a reference receiver and argument: `c1` is written
    // 6331 (FSpec FR-181) and reads back as `c1`.
    #[trace("TC-1160", "FR-267-AC-32")]
    #[test]
    fn a_counterexample_reference_identity_reads_back_as_written() {
        let reference = r#"{"identity":"c1","type":"reference"}"#;
        let mut found = counterexample(1, CounterexampleKind::Formula);
        found.lasso = Some(Lasso {
            entry: 0,
            terminal_stutter: false,
            terminal_stutter_delay: None,
        });
        found.prefix[0].transition = ModelTransition::new(
            r#""tick""#.to_owned(),
            Some(reference.to_owned()),
            vec![reference.to_owned()],
            filament_canonical::Limits::new(u64::MAX),
        )
        .expect("a canonical identity");
        let wire = temporal_wire(&found, None, None).expect("lasso spelling");
        let step = &wire["loop"][0]["transition"];
        assert_eq!(step["receiver"]["identity"], "6331");
        assert_eq!(step["arguments"][0]["identity"], "6331");
        let read = read_temporal_counterexample::<ModelTransition>(&wire).expect("reads");
        assert_eq!(read.prefix[0].transition, found.prefix[0].transition);
    }

    // A task step's `release` and `source_transition` are source transitions:
    // `a` is written 61 and `b` 62.
    #[trace("TC-1160", "FR-267-AC-32")]
    #[test]
    fn task_transition_wire_writes_reference_identities_as_hex() {
        let source = |identity: &str| {
            ModelTransition::new(
                r#""tick""#.to_owned(),
                Some(format!(r#"{{"identity":"{identity}","type":"reference"}}"#)),
                Vec::new(),
                filament_canonical::Limits::new(u64::MAX),
            )
            .expect("a canonical identity")
        };
        let written = task_transition_wire(&TaskTransitionIdentity {
            action: crate::TaskTransitionAction::Release,
            task_set: "S".to_owned(),
            task: "T".to_owned(),
            job: 0,
            slot: 0,
            generation: 0,
            release: source("a"),
            source_transition: Some(source("b")),
            demand: rational(2, 1),
            jitter: rational(0, 1),
            deadline: rational(1, 1),
            priority: None,
            budget_delta: None,
        })
        .expect("spelled task step");
        assert_eq!(written["release"]["receiver"]["identity"], "61");
        assert_eq!(written["source_transition"]["receiver"]["identity"], "62");
    }

    /// FR-120-AC-39 (TC-471): an operation string spelled like a JSON literal
    /// or array is a name, an identity text keeps its reading, and any other
    /// member, an object among them, is refused.
    #[trace("TC-471", "FR-120-AC-39")]
    #[test]
    fn a_counterexample_operation_spelled_like_a_literal_is_a_name() {
        let mut found = counterexample(1, CounterexampleKind::Formula);
        found.lasso = Some(Lasso {
            entry: 0,
            terminal_stutter: false,
            terminal_stutter_delay: None,
        });
        let wire = temporal_wire(&found, None, None).expect("lasso spelling");
        let read = |operation: Json| {
            let mut written = wire.clone();
            written["loop"][0]["transition"]["operation"] = operation;
            read_temporal_counterexample::<ModelTransition>(&written)
                .map(|read| read.prefix[0].transition.operation().to_owned())
        };
        for name in ["tick", "true", "false", "null", "1", "[1]", "ix://a/b/C/d"] {
            assert_eq!(read(json!(name)).expect("a name"), format!("\"{name}\""));
        }
        assert_eq!(
            read(json!(r#"{"name":"s1"}"#)).expect("an identity"),
            r#"{"name":"s1"}"#.to_owned()
        );
        for other in [
            json!({"name": "s1"}),
            json!(true),
            json!(1),
            json!([1]),
            json!(null),
        ] {
            assert_eq!(
                read(other),
                Err(TemporalCounterexampleReadRefusal::MalformedWire {
                    cause: "wrong-value-kind",
                    pointer: "/loop/0/transition/operation".to_owned(),
                })
            );
        }
        for empty in [json!(""), json!(r#""""#)] {
            assert_eq!(
                read(empty),
                Err(TemporalCounterexampleReadRefusal::MalformedWire {
                    cause: "invalid-value",
                    pointer: "/loop/0/transition/operation".to_owned(),
                })
            );
        }
        for (member, replacement, cause) in [
            ("receiver", None, "missing-member"),
            ("arguments", None, "missing-member"),
            ("receiver", Some(json!(1)), "wrong-value-kind"),
        ] {
            let mut written = wire.clone();
            let members = written["loop"][0]["transition"]
                .as_object_mut()
                .expect("a transition");
            match replacement {
                Some(replacement) => members.insert(member.to_owned(), replacement),
                None => members.remove(member),
            };
            assert_eq!(
                read_temporal_counterexample::<ModelTransition>(&written)
                    .map(|read| read.prefix.len()),
                Err(TemporalCounterexampleReadRefusal::MalformedWire {
                    cause,
                    pointer: format!("/loop/0/transition/{member}"),
                })
            );
        }
    }

    /// FR-120-AC-40 (TC-471): the temporal counterexample writes a source
    /// step's declaration identity text as its `node` URI and a name identity
    /// as the bare name. The reader of the checked package restores the
    /// declaration identity text, refuses a URI the package has no operation
    /// for, and the context-free reader reads the URI as a name.
    #[trace("TC-471", "FR-120-AC-40")]
    #[test]
    fn a_temporal_source_step_keeps_its_declaration_identity() {
        let object = r#"{"node":"ix://test/counters/Counter/increment","package":"test/counters"}"#;
        let uri = "ix://test/counters/Counter/increment";
        let package = OperationIdentities::from_identity_texts([object]);
        let other = OperationIdentities::from_identity_texts([
            r#"{"node":"ix://test/counters/Counter/reset","package":"test/counters"}"#,
        ]);
        for (identity, written, blind) in [
            (object, uri, r#""ix://test/counters/Counter/increment""#),
            (r#""tick""#, "tick", r#""tick""#),
        ] {
            let mut found = counterexample(1, CounterexampleKind::Formula);
            found.prefix[0].transition = ModelTransition::new(
                identity.to_owned(),
                None,
                Vec::new(),
                filament_canonical::Limits::new(u64::MAX),
            )
            .expect("a canonical transition");
            found.lasso = Some(Lasso {
                entry: 0,
                terminal_stutter: false,
                terminal_stutter_delay: None,
            });
            let wire = temporal_wire(&found, None, None).expect("lasso spelling");
            assert_eq!(wire["loop"][0]["transition"]["operation"], written);
            let read = read_temporal_counterexample::<ModelTransition>(&wire).expect("reads");
            assert_eq!(read.prefix[0].transition.operation(), blind);
            let restored = read_temporal_counterexample_in::<ModelTransition>(&wire, &package)
                .expect("the package restores");
            assert_eq!(restored.prefix[0].transition.operation(), identity);
        }
        let mut found = counterexample(1, CounterexampleKind::Formula);
        found.prefix[0].transition = ModelTransition::new(
            object.to_owned(),
            None,
            Vec::new(),
            filament_canonical::Limits::new(u64::MAX),
        )
        .expect("a canonical transition");
        let wire = temporal_wire(&found, None, None).expect("spelling");
        assert_eq!(
            read_temporal_counterexample_in::<ModelTransition>(&wire, &other),
            Err(TemporalCounterexampleReadRefusal::MalformedWire {
                cause: "invalid-value",
                pointer: "/prefix/0/transition/operation".to_owned(),
            }),
            "a URI the checked package has no operation for is refused"
        );
    }

    /// FR-120-AC-41 (TC-471): a scheduled identity of a witness scheduler
    /// writes its `node` URI, and a name identity as the bare name.
    #[trace("TC-471", "FR-120-AC-41")]
    #[test]
    fn a_scheduled_identity_writes_operation_by_the_one_rule() {
        let object = r#"{"node":"ix://a/b/C/d","package":"a/b"}"#;
        for (identity, written) in [(object, "ix://a/b/C/d"), (r#""tick""#, "tick")] {
            let scheduled = fsl_eval::simulation::model::ScheduledIdentity {
                operation: identity.to_owned(),
                receiver: filament_exact::ObjectReference::new(
                    crate::fixture_universe(1),
                    crate::fixture_effective(2),
                    filament_exact::ObjectId::new("n").expect("a key"),
                ),
                arguments: Vec::new(),
            };
            let wire = serde_json::to_value(
                scheduled_transition(&scheduled, &|_| None).expect("no argument to encode"),
            )
            .expect("JSON");
            assert_eq!(wire["type"], "transition");
            assert_eq!(wire["operation"], written, "{identity}");
        }
    }

    #[trace("FR-267-AC-32", "FR-201-AC-81", "FR-202-AC-3")]
    #[test]
    fn probabilistic_bindings_write_the_actual_reference_identity_as_hex() {
        for (identity, expected) in [("m", "6d"), ("é", "c3a9"), ("6d", "3664")] {
            let bound = ObjectReference::new(
                crate::fixture_universe(1),
                crate::fixture_effective(2),
                filament_exact::ObjectId::new(identity).unwrap(),
            );
            let raw = engine_reference(&bound).unwrap();
            let written = binding_wire(Some(&bound)).unwrap();
            assert_eq!(written["identity"], expected);
            assert_eq!(written["object_type"], raw["object_type"]);
            assert_eq!(written["universe"], raw["universe"]);
        }
        assert_eq!(binding_wire(None).unwrap(), Json::Null);
    }

    /// FR-741-AC-7: the receiver of a scheduled identity is written as the
    /// FR-181 reference with the lowercase hexadecimal identity, not the key
    /// text.
    #[trace("TC-2066", "FR-741-AC-7")]
    #[test]
    fn a_scheduled_receiver_is_written_as_the_hex_reference() {
        let scheduled = fsl_eval::simulation::model::ScheduledIdentity {
            operation: r#""tick""#.to_owned(),
            receiver: filament_exact::ObjectReference::new(
                crate::fixture_universe(1),
                crate::fixture_effective(2),
                filament_exact::ObjectId::new("n").expect("a key"),
            ),
            arguments: vec![Value::Reference(filament_exact::ObjectReference::new(
                crate::fixture_universe(1),
                crate::fixture_effective(2),
                filament_exact::ObjectId::new("o").expect("a key"),
            ))],
        };
        let wire = serde_json::to_value(
            scheduled_transition(&scheduled, &fsl_eval::simulation::model::value_json)
                .expect("the argument encodes"),
        )
        .expect("JSON");
        assert_eq!(wire["receiver"]["type"], "reference", "{wire}");
        assert_eq!(wire["receiver"]["identity"], "6e", "{wire}");
        let typed = typed_reference(&ObjectReference::new(
            crate::fixture_universe(1),
            crate::fixture_effective(2),
            filament_exact::ObjectId::new("n").expect("a key"),
        ))
        .expect("spelled");
        assert_eq!(wire["receiver"], typed, "{wire}");
        // The argument is respelled once: `o` is 0x6f, not the hex of "6f".
        assert_eq!(wire["arguments"][0]["identity"], "6f", "{wire}");
    }

    fn counterexample(steps: usize, kind: CounterexampleKind) -> TemporalCounterexample {
        TemporalCounterexample {
            initial_state: 0,
            prefix: (1..=steps).map(step).collect(),
            over_binding: None,
            fairness: Vec::new(),
            kind,
            lasso: None,
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters: Vec::new(),
        }
    }

    /// FR-364 retains the existing model arm when an unbounded task queue is
    /// carried as its checked continuation.
    #[trace(
        "FR-237-AC-7",
        "FR-237-AC-10",
        "FR-237-AC-11",
        "FR-237-AC-12",
        "FR-364-AC-2"
    )]
    #[test]
    fn task_queue_growth_uses_the_existing_model_counterexample_shape() {
        let release = step(1).transition;
        let source_release = task_source_transition_wire(&release).expect("source transition");
        let one = json!({"base": 0, "cycle_stride": 0, "cohort_stride": 0});
        let one_rational = json!({
            "base": {"numerator": "0", "denominator": "1"},
            "cycle_stride": {"numerator": "0", "denominator": "1"},
            "cohort_stride": {"numerator": "0", "denominator": "1"}
        });
        let job = json!({
            "ref": "G",
            "taskset": "S",
            "task": "t",
            "occurrence": one,
            "generation": one,
            "queue_position": one,
            "demand": {"numerator": "2", "denominator": "1"},
            "remaining": {"numerator": "2", "denominator": "1"},
            "activation_offset": one_rational,
            "deadline_offset": one_rational,
            "jitter": {"numerator": "0", "denominator": "1"},
            "priority": 1,
            "allowance": {"numerator": "2", "denominator": "1"},
            "status": "ready"
        });
        let queue_word = json!({
            "cycle_offset": 0,
            "block_offset": 0,
            "prefix": [],
            "growth_block": [job],
            "suffix": []
        });
        let missed_job = TaskTransitionIdentity {
            action: crate::TaskTransitionAction::DeadlineMiss,
            task_set: "S".to_owned(),
            task: "t".to_owned(),
            job: 0,
            slot: 0,
            generation: 0,
            release: release.clone(),
            source_transition: None,
            demand: rational(2, 1),
            jitter: rational(0, 1),
            deadline: rational(1, 1),
            priority: Some(1),
            budget_delta: None,
        };
        let task_counterexample = TemporalCounterexample {
            initial_state: 0,
            prefix: vec![ModelStep {
                transition: TaskProductTransition::Task(Box::new(missed_job.clone())),
                post_state: key(1),
                delay: Some(rational(1, 1)),
            }],
            over_binding: None,
            fairness: Vec::new(),
            kind: CounterexampleKind::Formula,
            lasso: None,
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters: Vec::new(),
        };
        let mut activation = missed_job.clone();
        activation.action = crate::TaskTransitionAction::Activate;
        activation.source_transition = Some(release.clone());
        let readable_counterexample = TemporalCounterexample {
            initial_state: 0,
            prefix: vec![
                ModelStep {
                    transition: TaskProductTransition::Task(Box::new(activation)),
                    post_state: key(0),
                    delay: Some(rational(0, 1)),
                },
                task_counterexample.prefix[0].clone(),
                ModelStep {
                    transition: TaskProductTransition::Source(step(2).transition),
                    post_state: key(2),
                    delay: Some(rational(1, 1)),
                },
            ],
            over_binding: None,
            fairness: Vec::new(),
            kind: CounterexampleKind::Formula,
            lasso: Some(Lasso {
                entry: 2,
                terminal_stutter: false,
                terminal_stutter_delay: None,
            }),
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters: Vec::new(),
        };
        let readable_wire = task_temporal_wire(&readable_counterexample, None, None)
            .expect("activation, miss and loop use the task-product alphabet");
        let independently_read = read_task_temporal_counterexample(&readable_wire)
            .expect("the task-product document reads without a typed expectation");
        assert_eq!(
            task_temporal_wire(&independently_read, None, None)
                .expect("independently read task trace rewrites losslessly"),
            readable_wire
        );
        let admitted = read_temporal_counterexample::<TaskProductTransition>(&readable_wire)
            .expect("the typed task counterexample reads back");
        assert_eq!(
            task_temporal_wire(&admitted, None, None).expect("rewritten task trace"),
            readable_wire
        );

        let mut unknown_member = readable_wire.clone();
        unknown_member["prefix"][1]["transition"]["phase"] = json!("hi");
        assert_eq!(
            read_task_temporal_counterexample(&unknown_member),
            Err(TemporalCounterexampleReadRefusal::MalformedWire {
                cause: "unknown-member",
                pointer: "/prefix/1/transition/phase".to_owned(),
            })
        );
        let mut alphabet_then_malformed = readable_wire.clone();
        alphabet_then_malformed["prefix"][0]["transition"] = json!({"type": "other"});
        alphabet_then_malformed["prefix"][1]["transition"]["phase"] = json!("hi");
        assert_eq!(
            read_task_temporal_counterexample(&alphabet_then_malformed),
            Err(TemporalCounterexampleReadRefusal::MalformedWire {
                cause: "unknown-member",
                pointer: "/prefix/1/transition/phase".to_owned(),
            })
        );
        assert_eq!(
            read_temporal_counterexample::<TaskProductTransition>(&unknown_member),
            Err(TemporalCounterexampleReadRefusal::MalformedWire {
                cause: "unknown-member",
                pointer: "/prefix/1/transition/phase".to_owned(),
            })
        );
        let mut unknown_action = readable_wire.clone();
        unknown_action["prefix"][1]["transition"]["action"] = json!("overflow");
        assert_eq!(
            read_temporal_counterexample::<TaskProductTransition>(&unknown_action),
            Err(TemporalCounterexampleReadRefusal::MalformedWire {
                cause: "unknown-variant",
                pointer: "/prefix/1/transition/action".to_owned(),
            })
        );
        let mut unexpected_delta = readable_wire.clone();
        unexpected_delta["prefix"][0]["transition"]["budget_delta"] = json!({
            "numerator": "1",
            "denominator": "1"
        });
        assert_eq!(
            read_temporal_counterexample::<TaskProductTransition>(&unexpected_delta),
            Err(TemporalCounterexampleReadRefusal::MalformedWire {
                cause: "budget-delta-presence",
                pointer: "/prefix/0/transition/budget_delta".to_owned(),
            })
        );
        let mut missing_delay = readable_wire.clone();
        missing_delay["prefix"][0]
            .as_object_mut()
            .unwrap()
            .remove("delay");
        assert_eq!(
            read_temporal_counterexample::<TaskProductTransition>(&missing_delay),
            Err(TemporalCounterexampleReadRefusal::MalformedWire {
                cause: "missing-member",
                pointer: "/prefix/0/delay".to_owned(),
            })
        );
        let mut wrong_job_kind = readable_wire.clone();
        wrong_job_kind["prefix"][0]["transition"]["job"] = json!("0");
        assert_eq!(
            read_temporal_counterexample::<TaskProductTransition>(&wrong_job_kind),
            Err(TemporalCounterexampleReadRefusal::MalformedWire {
                cause: "wrong-value-kind",
                pointer: "/prefix/0/transition/job".to_owned(),
            })
        );
        // A step outside the requested alphabet is an alphabet refusal, and
        // a shape fault anywhere wins over it.
        assert_eq!(
            read_temporal_counterexample::<ModelTransition>(&readable_wire),
            Err(TemporalCounterexampleReadRefusal::TraceAlphabet {
                pointer: "/prefix/0/transition/type".to_owned(),
            })
        );
        let mut malformed_before_alphabet = readable_wire.clone();
        malformed_before_alphabet["prefix"][0]["transition"]["phase"] = json!("hi");
        assert_eq!(
            read_temporal_counterexample::<ModelTransition>(&malformed_before_alphabet),
            Err(TemporalCounterexampleReadRefusal::MalformedWire {
                cause: "unknown-member",
                pointer: "/prefix/0/transition/phase".to_owned(),
            })
        );
        let mut tampered_deadline = readable_wire.clone();
        tampered_deadline["prefix"][1]["transition"]["deadline"]["numerator"] = json!("2");
        // A well-shaped value is the replay's to check against the rebuilt
        // product, not the reader's: it reads back, and rewriting gives the
        // tampered JSON unchanged.
        let tampered_read =
            read_temporal_counterexample::<TaskProductTransition>(&tampered_deadline)
                .expect("a well-shaped tampered value reads");
        assert_eq!(
            task_temporal_wire(&tampered_read, None, None).expect("rewritten tampered trace"),
            tampered_deadline
        );
        let continuation = json!({
            "version": "queue-growth/v1",
            "stem": [],
            "source_entry": {"key": "AA"},
            "source_exit": {"key": "AA"},
            "clock_order": ["0"],
            "region_entry": [[{"bound": "0", "strict": false}]],
            "region_exit": [[{"bound": "0", "strict": false}]],
            "elapsed": {"numerator": "1", "denominator": "1"},
            "before": {
                "cycle_offset": 0,
                "block_offset": 0,
                "prefix": [],
                "growth_block": [job],
                "suffix": []
            },
            "after": {
                "cycle_offset": 1,
                "block_offset": 1,
                "prefix": [],
                "growth_block": [job],
                "suffix": []
            },
            "cycle": [{
                "transition": {
                    "type": "task-queue-growth-transition",
                    "action": "complete",
                    "taskset": "S",
                    "task": "t",
                    "job_ref": "G",
                    "occurrence": one,
                    "generation": one,
                    "virtual_position": one,
                    "release_transition": source_release,
                    "source_transition": null,
                    "demand": {"numerator": "2", "denominator": "1"},
                    "jitter": {"numerator": "0", "denominator": "1"},
                    "deadline_offset": one_rational,
                    "priority": 1
                },
                "job_ref": "G",
                "delay": {"numerator": "1", "denominator": "1"},
                "service": {"numerator": "2", "denominator": "1"},
                "ready_order": queue_word
            }],
            "iteration_shift": 1,
            "identity_map": [],
            "fresh_releases": [],
            "backlog_growth": 1
        });
        let wire = task_temporal_wire_with_queue_growth(
            &task_counterexample,
            None,
            None,
            continuation.clone(),
            0,
        )
        .expect("the typed task prefix keeps the existing FR-364 model arm");
        assert_eq!(wire["trace"], "model");
        assert_eq!(wire["prefix"].as_array().map(Vec::len), Some(1));
        assert_eq!(wire["loop"], json!([]));
        assert_eq!(wire["trace_position"], 0);
        assert_eq!(wire["queue_growth"], continuation);
        assert!(wire.get("task_automaton_trace").is_none());
        let read_document = read_task_temporal_document(&wire)
            .expect("the queue-growth model arm reads as one FR-364 document");
        assert_eq!(read_document.queue_growth.as_ref(), Some(&continuation));
        assert!(read_document.counterexample.lasso.is_none());

        assert!(task_temporal_wire_with_queue_growth(
            &task_counterexample,
            None,
            None,
            wire["queue_growth"].clone(),
            1,
        )
        .is_err());
        let mut repeated_miss = task_counterexample.clone();
        repeated_miss.prefix.push(repeated_miss.prefix[0].clone());
        assert!(task_temporal_wire_with_queue_growth(
            &repeated_miss,
            None,
            None,
            wire["queue_growth"].clone(),
            0,
        )
        .is_err());
        let mut looped = task_counterexample.clone();
        looped.lasso = Some(Lasso {
            entry: 0,
            terminal_stutter: false,
            terminal_stutter_delay: None,
        });
        assert!(task_temporal_wire_with_queue_growth(
            &looped,
            None,
            None,
            wire["queue_growth"].clone(),
            0,
        )
        .is_err());
        let mut trailing_step = task_counterexample.clone();
        trailing_step.prefix.push(ModelStep {
            transition: TaskProductTransition::Source(step(2).transition),
            post_state: key(2),
            delay: Some(rational(0, 1)),
        });
        assert!(task_temporal_wire_with_queue_growth(
            &trailing_step,
            None,
            None,
            wire["queue_growth"].clone(),
            0,
        )
        .is_err());

        for (member, value) in [
            ("backlog_growth", json!(0)),
            ("elapsed", json!({"numerator": "2", "denominator": "1"})),
        ] {
            let mut invalid = wire["queue_growth"].clone();
            invalid[member] = value;
            assert!(task_temporal_wire_with_queue_growth(
                &task_counterexample,
                None,
                None,
                invalid,
                0,
            )
            .is_err());
        }
        let mut invalid_offset = wire["queue_growth"].clone();
        invalid_offset["after"]["block_offset"] = json!(0);
        assert!(task_temporal_wire_with_queue_growth(
            &task_counterexample,
            None,
            None,
            invalid_offset,
            0,
        )
        .is_err());

        let mut duplicate_destination = wire["queue_growth"].clone();
        let mapping = json!({
            "from_ref": "G",
            "from_index_start": 0,
            "from_index_end": 0,
            "to_ref": "head",
            "to_index_start": 0,
            "to_index_stride": 1,
            "cycle_shift": 1
        });
        duplicate_destination["identity_map"] = json!([mapping.clone(), mapping]);
        assert!(task_temporal_wire_with_queue_growth(
            &task_counterexample,
            None,
            None,
            duplicate_destination,
            0,
        )
        .is_err());

        let mut malformed_identity = wire["queue_growth"].clone();
        malformed_identity["identity_map"] = json!([{
            "from_ref": "G",
            "from_index_start": 0,
            "from_index_end": "past-end",
            "to_ref": "head",
            "to_index_start": 0,
            "to_index_stride": 1,
            "cycle_shift": 1
        }]);
        assert!(task_temporal_wire_with_queue_growth(
            &task_counterexample,
            None,
            None,
            malformed_identity,
            0,
        )
        .is_err());
    }

    /// A foreign task lasso keeps its own miss position during shape checks.
    #[trace("FR-237-AC-10", "FR-237-AC-11")]
    #[test]
    fn foreign_task_lasso_validates_its_miss_position_before_alphabet_refusal() {
        let miss = TaskTransitionIdentity {
            action: crate::TaskTransitionAction::DeadlineMiss,
            task_set: "S".to_owned(),
            task: "t".to_owned(),
            job: 0,
            slot: 0,
            generation: 0,
            release: step(1).transition,
            source_transition: None,
            demand: rational(2, 1),
            jitter: rational(0, 1),
            deadline: rational(1, 1),
            priority: Some(1),
            budget_delta: None,
        };
        let mut activation = miss.clone();
        activation.action = crate::TaskTransitionAction::Activate;
        let task = TemporalCounterexample {
            initial_state: 0,
            prefix: vec![
                ModelStep {
                    transition: TaskProductTransition::Task(Box::new(activation)),
                    post_state: key(0),
                    delay: Some(rational(0, 1)),
                },
                ModelStep {
                    transition: TaskProductTransition::Task(Box::new(miss)),
                    post_state: key(1),
                    delay: Some(rational(1, 1)),
                },
                ModelStep {
                    transition: TaskProductTransition::Source(step(2).transition),
                    post_state: key(2),
                    delay: Some(rational(1, 1)),
                },
            ],
            over_binding: None,
            fairness: Vec::new(),
            kind: CounterexampleKind::Formula,
            lasso: Some(Lasso {
                entry: 2,
                terminal_stutter: false,
                terminal_stutter_delay: None,
            }),
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters: Vec::new(),
        };
        let wire = task_temporal_wire(&task, None, None).expect("task lasso spelling");
        assert_eq!(wire["trace_position"], 1);
        let read = read_temporal_counterexample::<TaskProductTransition>(&wire)
            .expect("the task lasso reads with its actual alphabet");
        assert_eq!(
            task_temporal_wire(&read, None, None).expect("task lasso rewrites"),
            wire
        );
        assert_eq!(
            read_temporal_counterexample::<ModelTransition>(&wire),
            Err(TemporalCounterexampleReadRefusal::TraceAlphabet {
                pointer: "/prefix/0/transition/type".to_owned(),
            })
        );
        let mut wrong_position = wire.clone();
        wrong_position["trace_position"] = json!(0);
        for refusal in [
            read_temporal_counterexample::<ModelTransition>(&wrong_position).unwrap_err(),
            read_temporal_counterexample::<TaskProductTransition>(&wrong_position).unwrap_err(),
        ] {
            assert_eq!(
                refusal,
                TemporalCounterexampleReadRefusal::MalformedWire {
                    cause: "invalid-value",
                    pointer: "/trace_position".to_owned(),
                }
            );
        }
        let mut later_shape_fault = wire;
        later_shape_fault["loop"][0]["transition"]["phase"] = json!("hi");
        assert_eq!(
            read_temporal_counterexample::<ModelTransition>(&later_shape_fault),
            Err(TemporalCounterexampleReadRefusal::MalformedWire {
                cause: "unknown-member",
                pointer: "/loop/0/transition/phase".to_owned(),
            })
        );
    }

    /// Plain and closure-only model lassos retain origin-position validation.
    #[trace("FR-237-AC-10", "FR-128-AC-14")]
    #[test]
    fn model_lassos_validate_origin_position_with_and_without_closure_steps() {
        for closure in [false, true] {
            let mut model = counterexample(2, CounterexampleKind::Formula);
            model.lasso = Some(Lasso {
                entry: if closure { 2 } else { 1 },
                terminal_stutter: false,
                terminal_stutter_delay: None,
            });
            if closure {
                model.closure_stutters.push(ClosureStutter {
                    site: StepSite::Loop(0),
                    post_state: key(2),
                    delay: None,
                });
            }
            let wire = temporal_wire(&model, None, None).expect("model lasso spelling");
            assert_eq!(wire["trace_position"], 0);
            let read = read_temporal_counterexample::<ModelTransition>(&wire)
                .expect("model lasso reads at its origin");
            assert_eq!(
                temporal_wire(&read, None, None).expect("model lasso rewrites"),
                wire
            );
            let mut wrong_position = wire.clone();
            wrong_position["trace_position"] = json!(1);
            assert_eq!(
                read_temporal_counterexample::<ModelTransition>(&wrong_position),
                Err(TemporalCounterexampleReadRefusal::MalformedWire {
                    cause: "invalid-value",
                    pointer: "/trace_position".to_owned(),
                })
            );
            let mut misplaced_stutter = wire;
            misplaced_stutter["loop"]
                .as_array_mut()
                .unwrap()
                .push(json!({
                    "transition": {"type": "terminal-stutter"},
                    "post_state": state(&key(2)).expect("terminal state key"),
                    "delay": {"numerator": "1", "denominator": "1"},
                }));
            assert_eq!(
                read_temporal_counterexample::<ModelTransition>(&misplaced_stutter),
                Err(TemporalCounterexampleReadRefusal::MalformedWire {
                    cause: "invalid-value",
                    pointer: "/loop/0/transition/type".to_owned(),
                })
            );
        }
    }

    /// FSpec FR-364-AC-15: task-transition spelling preserves a checked
    /// declared priority and omits priority when the task has none.
    #[trace("FSpec-FR-364-AC-15", "TC-471", "FR-120-AC-40")]
    #[test]
    fn task_transition_wire_preserves_optional_priority() {
        let release = ModelTransition::new(
            r#"{"name":"release"}"#.to_owned(),
            None,
            Vec::new(),
            filament_canonical::Limits::new(u64::MAX),
        )
        .expect("a canonical release identity");
        let identity = |priority| TaskTransitionIdentity {
            action: crate::TaskTransitionAction::Activate,
            task_set: "S".to_owned(),
            task: "T".to_owned(),
            job: 0,
            slot: 0,
            generation: 0,
            release: release.clone(),
            source_transition: Some(release.clone()),
            demand: rational(2, 1),
            jitter: rational(0, 1),
            deadline: rational(1, 1),
            priority,
            budget_delta: None,
        };

        let with_priority = task_transition_wire(&identity(Some(3))).expect("spelled task step");
        assert_eq!(with_priority["priority"], json!(3));
        assert_eq!(
            with_priority["release"]["operation"],
            r#"{"name":"release"}"#
        );

        let without_priority = task_transition_wire(&identity(None)).expect("spelled task step");
        assert!(without_priority.get("priority").is_none());
    }

    fn claim() -> OccurrenceKey {
        OccurrenceKey::new(crate::fixture_node(7), Origin::new(Role::new("claim"), 2))
    }

    fn undefined_at(time: bool) -> CounterexampleKind {
        CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation {
            site: UndefinedSite {
                position: 2,
                state_key: key(2),
                locus: UndefinedLocus::Atom(FormulaNodeId::from_arena_index(1)),
                transition: None,
                time: time.then(|| {
                    Box::new(crate::model_check::counterexample::TimedPoint {
                        stamp: rational(3, 2),
                        clocks: vec![rational(1, 2)],
                    })
                }),
            },
            cause: filament_eval_undefined(),
        })
    }

    fn filament_eval_undefined() -> fsl_eval::temporal::UndefinedCause {
        fsl_eval::temporal::UndefinedCause::Kernel(Undefined::DivisionByZero)
    }

    /// FR-286-AC-14: a lasso writes its stem as `prefix` and its loop as
    /// `loop`, split at the entry the lasso re-enters.
    #[trace("TC-770", "FR-286-AC-14")]
    #[test]
    fn a_lasso_splits_its_stem_from_a_non_empty_loop() {
        let mut found = counterexample(3, CounterexampleKind::Formula);
        found.lasso = Some(Lasso {
            entry: 1,
            terminal_stutter: false,
            terminal_stutter_delay: None,
        });
        let wire = temporal_wire(&found, None, None).expect("spelled");
        assert_eq!(wire["prefix"].as_array().map(Vec::len), Some(1));
        let looped = wire["loop"].as_array().expect("a loop");
        assert_eq!(looped.len(), 2);
        assert_eq!(looped[1]["post_state"], state(&key(3)).expect("a key"));
        assert_eq!(wire["trace_position"], 0);
    }

    /// FR-237-AC-10: analyze only settles a refutation after its emitted
    /// document matches the canonical typed trace and that trace replays.
    #[trace("FR-237-AC-10")]
    #[test]
    fn emitted_model_trace_is_re_admitted_before_replay() {
        let found = counterexample(1, CounterexampleKind::Formula);
        let wire = temporal_wire(&found, None, None).expect("spelled");
        assert!(replay_model_trace_document(
            &wire,
            TraceAlphabet::Model,
            &OperationIdentities::default(),
            |_| Ok(true)
        )
        .expect("wire can be checked"));

        let mut changed = wire;
        changed["kind"] = json!("time-lock");
        let mut replayed = false;
        assert!(replay_model_trace_document(
            &changed,
            TraceAlphabet::Model,
            &OperationIdentities::default(),
            |_| {
                replayed = true;
                Ok(true)
            }
        )
        .is_err());
        assert!(!replayed, "mismatched wire must not reach replay");
    }

    /// FR-286-AC-14: a loop that is the terminal stutter appends the
    /// terminal-stutter identity at the last post-state, and one at an
    /// initial state has no step to repeat.
    #[trace("TC-770", "FR-286-AC-14")]
    #[test]
    fn a_terminal_stutter_loop_repeats_the_last_post_state() {
        let mut found = counterexample(2, CounterexampleKind::Formula);
        found.lasso = Some(Lasso {
            entry: 2,
            terminal_stutter: true,
            terminal_stutter_delay: None,
        });
        let wire = temporal_wire(&found, None, None).expect("spelled");
        assert_eq!(wire["prefix"].as_array().map(Vec::len), Some(2));
        assert_eq!(
            wire["loop"],
            json!([{
                "transition": {"type": "terminal-stutter"},
                "post_state": state(&key(2)).expect("a key"),
            }])
        );
        let mut initial = counterexample(0, CounterexampleKind::Formula);
        initial.lasso = Some(Lasso {
            entry: 0,
            terminal_stutter: true,
            terminal_stutter_delay: None,
        });
        assert_eq!(
            temporal_wire(&initial, None, None),
            Err(CounterexampleWireError::Unspelled(
                "initial terminal stutter"
            ))
        );
    }

    /// FSpec FR-190-AC-33: over the model alphabet the terminal-stutter
    /// `loop` step has no `delay`, and the reader admits it.
    #[trace("FSpec-TC-1600", "FSpec-FR-190-AC-33")]
    #[test]
    fn a_model_terminal_stutter_loop_without_a_delay_is_read() {
        let mut found = counterexample(2, CounterexampleKind::Formula);
        found.lasso = Some(Lasso {
            entry: 2,
            terminal_stutter: true,
            terminal_stutter_delay: None,
        });
        let wire = temporal_wire(&found, None, None).expect("spelled");
        assert_eq!(wire["loop"][0].get("delay"), None);
        let read = read_temporal_counterexample::<ModelTransition>(&wire)
            .expect("a delay-less terminal stutter over the model alphabet");
        assert_eq!(temporal_wire(&read, None, None).expect("rewrites"), wire);
    }

    /// FSpec FR-190-AC-33: over a task product the same step carries a
    /// `delay`, and the reader refuses it without one.
    #[trace("FSpec-TC-1600", "FSpec-FR-190-AC-33")]
    #[test]
    fn a_task_product_terminal_stutter_loop_without_a_delay_is_refused() {
        let activation = TaskTransitionIdentity {
            action: crate::TaskTransitionAction::Activate,
            task_set: "S".to_owned(),
            task: "t".to_owned(),
            job: 0,
            slot: 0,
            generation: 0,
            release: step(1).transition,
            source_transition: None,
            demand: rational(2, 1),
            jitter: rational(0, 1),
            deadline: rational(1, 1),
            priority: Some(1),
            budget_delta: None,
        };
        let mut miss = activation.clone();
        miss.action = crate::TaskTransitionAction::DeadlineMiss;
        let task = TemporalCounterexample {
            initial_state: 0,
            prefix: vec![
                ModelStep {
                    transition: TaskProductTransition::Task(Box::new(activation)),
                    post_state: key(0),
                    delay: Some(rational(0, 1)),
                },
                ModelStep {
                    transition: TaskProductTransition::Task(Box::new(miss)),
                    post_state: key(1),
                    delay: Some(rational(1, 1)),
                },
            ],
            over_binding: None,
            fairness: Vec::new(),
            kind: CounterexampleKind::Formula,
            lasso: Some(Lasso {
                entry: 2,
                terminal_stutter: true,
                terminal_stutter_delay: Some(rational(1, 1)),
            }),
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters: Vec::new(),
        };
        let mut wire = task_temporal_wire(&task, None, None).expect("task lasso spelling");
        read_temporal_counterexample::<TaskProductTransition>(&wire)
            .expect("the task lasso reads with its delay");
        wire["loop"][0]
            .as_object_mut()
            .expect("the loop step")
            .remove("delay")
            .expect("the written delay");
        assert_eq!(
            read_temporal_counterexample::<TaskProductTransition>(&wire),
            Err(TemporalCounterexampleReadRefusal::MalformedWire {
                cause: "missing-member",
                pointer: "/loop/0/delay".to_owned(),
            })
        );
    }

    /// FR-128-AC-14: a closure-only engine lasso is written as the sole
    /// `closure-stutter` loop step at the entry state's key, with an empty
    /// prefix as with a stem, and reads back for the model alphabet only.
    #[trace("TC-523", "FR-128-AC-14")]
    #[test]
    fn a_closure_only_lasso_is_written_and_read_back_as_the_sole_loop_step() {
        let closure_lasso = |stem: usize| {
            let mut found = counterexample(stem, CounterexampleKind::Formula);
            found.lasso = Some(Lasso {
                entry: stem,
                terminal_stutter: false,
                terminal_stutter_delay: None,
            });
            found.closure_stutters = vec![ClosureStutter {
                site: StepSite::Loop(0),
                post_state: key(stem),
                delay: None,
            }];
            found
        };
        let empty = closure_lasso(0);
        let wire = temporal_wire(&empty, None, None).expect("an initial closure lasso is spelled");
        assert_eq!(wire["prefix"], json!([]));
        assert_eq!(
            wire["loop"],
            json!([{
                "transition": {"type": "closure-stutter"},
                "post_state": state(&key(0)).expect("a key"),
            }])
        );
        assert_eq!(
            read_temporal_counterexample::<ModelTransition>(&wire),
            Ok(empty)
        );

        let stemmed = closure_lasso(1);
        let wire = temporal_wire(&stemmed, None, None).expect("spelled");
        assert_eq!(wire["prefix"].as_array().map(Vec::len), Some(1));
        assert_eq!(
            wire["loop"][0]["post_state"],
            state(&key(1)).expect("a key")
        );
        let read = read_temporal_counterexample::<ModelTransition>(&wire).expect("reads");
        assert_eq!(read.closure_stutters, stemmed.closure_stutters);
        assert_eq!(read.lasso, stemmed.lasso);
        assert!(read.closure_loop().is_some());

        // Only the model alphabet has the step.
        assert_eq!(
            read_temporal_counterexample::<TaskProductTransition>(&wire),
            Err(TemporalCounterexampleReadRefusal::TraceAlphabet {
                pointer: "/loop/0/transition/type".to_owned(),
            })
        );
    }

    /// FR-128-AC-14, FSpec FR-364 "Named limit": an engine lasso with a
    /// closure stutter among its model steps is written without it, and a
    /// position past the dropped stutter is re-indexed onto the written
    /// lasso.
    #[trace("TC-523", "FR-128-AC-14", "FSpec-FR-364-AC-29")]
    #[test]
    fn a_mixed_engine_lasso_is_written_without_its_closure_stutters() {
        let CounterexampleKind::UndefinedEvaluation(mut evaluation) = undefined_at(false) else {
            unreachable!("undefined_at builds an undefined evaluation");
        };
        evaluation.site.position = 3;
        let mut mixed = counterexample(2, CounterexampleKind::UndefinedEvaluation(evaluation));
        // Product steps: s1, closure, s2: the closure stutter stands at step 1.
        mixed.closure_stutters = vec![ClosureStutter {
            site: StepSite::Prefix(1),
            post_state: key(1),
            delay: None,
        }];
        assert_eq!(mixed.written_position(1), 1);
        assert_eq!(mixed.written_position(2), 1, "a position past the stutter");
        assert_eq!(mixed.written_position(3), 2);
        let wire = temporal_wire(&mixed, None, Some(&claim())).expect("spelled");
        assert_eq!(wire["prefix"].as_array().map(Vec::len), Some(2));
        assert_eq!(wire["kind"]["where"]["position"], 2);
        assert_eq!(wire["trace_position"], 2);
    }

    fn fairness_member(
        kind: filament_semantic_value::fairness::FairnessKind,
        name: &str,
    ) -> FairnessConstraint {
        use filament_semantic_value::fairness::{FairnessGranularity, FairnessOperation};
        FairnessConstraint::new(
            kind,
            FairnessOperation::new(
                filament_exact::EffectiveId::new(
                    None,
                    filament_exact::OriginalDeclarationKey::new("fixture", "T"),
                ),
                name.to_owned(),
            ),
            FairnessGranularity::Each,
        )
    }

    /// FR-237-AC-14: a fair lasso reads back as written, its fairness
    /// members included, and a changed member is refused at its own pointer.
    #[trace("FR-237-AC-14")]
    #[test]
    fn a_fair_lasso_reads_back_as_written() {
        use filament_semantic_value::fairness::FairnessKind;
        let mut found = counterexample(3, CounterexampleKind::Formula);
        found.lasso = Some(Lasso {
            entry: 1,
            terminal_stutter: false,
            terminal_stutter_delay: None,
        });
        found.fairness = vec![
            fairness_member(FairnessKind::Weak, "go"),
            fairness_member(FairnessKind::Strong, "stop"),
        ];
        let wire = temporal_wire(&found, None, None).expect("spelled");
        let read = read_temporal_counterexample::<ModelTransition>(&wire).expect("read");
        assert_eq!(read, found);
        assert_eq!(temporal_wire(&read, None, None).expect("rewrites"), wire);

        let mut unknown = wire.clone();
        unknown["fairness"][1]["kind"] = json!("eventual");
        assert_eq!(
            read_temporal_counterexample::<ModelTransition>(&unknown),
            Err(TemporalCounterexampleReadRefusal::MalformedWire {
                cause: "invalid-value",
                pointer: "/fairness/1".to_owned(),
            })
        );
        let mut scalar = wire;
        scalar["fairness"] = json!("weak");
        assert_eq!(
            read_temporal_counterexample::<ModelTransition>(&scalar),
            Err(TemporalCounterexampleReadRefusal::MalformedWire {
                cause: "wrong-value-kind",
                pointer: "/fairness".to_owned(),
            })
        );
    }

    /// FR-237-AC-14: a timed time-lock reads back with its step delays and
    /// `final_delay`; the delay is refused on any other kind or when it is
    /// not a rational.
    #[trace("FR-237-AC-14")]
    #[test]
    fn a_timed_time_lock_reads_back_as_written() {
        let mut found = counterexample(2, CounterexampleKind::TimeLock);
        found.prefix[0].delay = Some(rational(0, 1));
        found.prefix[1].delay = Some(rational(1, 4));
        found.final_delay = Some(rational(3, 2));
        let wire = temporal_wire(&found, None, None).expect("spelled");
        let read = read_temporal_counterexample::<ModelTransition>(&wire).expect("read");
        assert_eq!(read, found);

        let mut deadlock = wire.clone();
        deadlock["kind"] = json!("deadlock");
        assert_eq!(
            read_temporal_counterexample::<ModelTransition>(&deadlock),
            Err(TemporalCounterexampleReadRefusal::MalformedWire {
                cause: "invalid-value",
                pointer: "/final_delay".to_owned(),
            })
        );
        let mut unit = wire;
        unit["final_delay"] = json!({"numerator": "3", "denominator": "0"});
        assert_eq!(
            read_temporal_counterexample::<ModelTransition>(&unit),
            Err(TemporalCounterexampleReadRefusal::MalformedWire {
                cause: "invalid-value",
                pointer: "/final_delay".to_owned(),
            })
        );
        let deadlock = counterexample(1, CounterexampleKind::Deadlock);
        let wire = temporal_wire(&deadlock, None, None).expect("spelled");
        assert_eq!(
            read_temporal_counterexample::<ModelTransition>(&wire).expect("read"),
            deadlock
        );
    }

    /// FR-286-AC-14: a time-lock counterexample carries its `final_delay`,
    /// and no other kind does.
    #[trace("TC-770", "FR-286-AC-14")]
    #[test]
    fn a_time_lock_carries_its_final_delay() {
        let mut found = counterexample(1, CounterexampleKind::TimeLock);
        found.final_delay = Some(rational(3, 2));
        let wire = temporal_wire(&found, None, None).expect("spelled");
        assert_eq!(wire["kind"], "time-lock");
        assert_eq!(
            wire["final_delay"],
            json!({"numerator": "3", "denominator": "2"})
        );
        assert_eq!(wire["trace_position"], Json::Null);
        let formula = temporal_wire(&counterexample(1, CounterexampleKind::Formula), None, None)
            .expect("spelled");
        assert!(formula.get("final_delay").is_none());
    }

    /// FR-286-AC-14: a timed step carries the delay that elapses before it.
    #[trace("TC-770", "FR-286-AC-14")]
    #[test]
    fn a_timed_step_carries_its_delay() {
        let mut found = counterexample(2, CounterexampleKind::Formula);
        found.prefix[1].delay = Some(rational(1, 4));
        let wire = temporal_wire(&found, None, None).expect("spelled");
        assert!(wire["prefix"][0].get("delay").is_none());
        assert_eq!(
            wire["prefix"][1]["delay"],
            json!({"numerator": "1", "denominator": "4"})
        );
    }

    /// FR-286-AC-14: an undefined evaluation is FSpec FR-364's envelope: the
    /// item's claim is the `{node, occurrence}` locus, a timed site is
    /// spelled without its clock valuation, and a counterexample with no
    /// claim has no locus.
    #[trace("TC-770", "FR-286-AC-14")]
    #[test]
    fn an_undefined_evaluation_names_the_claim_as_its_locus() {
        for time in [false, true] {
            let found = counterexample(2, undefined_at(time));
            let wire = temporal_wire(&found, None, Some(&claim())).expect("spelled");
            assert_eq!(wire["kind"]["type"], "undefined-evaluation");
            assert_eq!(wire["kind"]["cause"], "division-by-zero");
            let at = &wire["kind"]["where"];
            assert_eq!(at["position"], 2);
            assert_eq!(at["state_key"], state(&key(2)).expect("a key"));
            assert_eq!(
                at["locus"]["occurrence"],
                json!({"role": "claim", "ordinal": 2})
            );
            assert!(at["locus"]["node"]["path"].is_array());
            assert!(at.get("time").is_none());
            assert_eq!(at.as_object().map(serde_json::Map::len), Some(3));
        }
        assert_eq!(
            temporal_wire(&counterexample(2, undefined_at(false)), None, None),
            Err(CounterexampleWireError::Unspelled("undefined locus"))
        );
    }

    /// FSpec FR-379: a `Divergence` names the constraint it violates, and one
    /// without a constraint is not spelled.
    #[trace("TC-770", "FR-286-AC-14")]
    #[test]
    fn a_divergence_without_a_constraint_is_not_spelled() {
        let mut found = counterexample(1, CounterexampleKind::Formula);
        found.refinement = Some(RefinementFailure::Divergence {
            constraint: None,
            protocol_class: None,
        });
        assert_eq!(
            temporal_wire(&found, None, None),
            Err(CounterexampleWireError::Unspelled("divergence constraint"))
        );
    }

    /// FR-286: a refinement failure with a position writes the FR-379 member
    /// and no other.
    #[trace("TC-770", "FR-286-AC-14")]
    #[test]
    fn a_refinement_failure_is_written_as_its_own_member() {
        let mut found = counterexample(1, CounterexampleKind::Formula);
        found.refinement = Some(RefinementFailure::StutterChanged { position: 1 });
        let wire = temporal_wire(&found, None, None).expect("spelled");
        assert_eq!(
            wire["refinement_failure"],
            json!({"kind": "StutterChanged", "position": "1"})
        );
    }

    /// FR-286: an assignment gives one value per parameter, and one that does
    /// not is not spelled.
    #[trace("TC-770", "FR-286-AC-14")]
    #[test]
    fn an_assignment_that_does_not_match_its_parameters_is_not_spelled() {
        let parameter = NodeKey::new(
            "fixture",
            vec![filament_exact::PathSegment::Text("x".to_owned())],
            0,
        )
        .expect("a node");
        let types = filament_semantic_value::declaration::TypeEnvironment::default();
        let one = [Value::Integer(Integer::from(1_i64))];
        let wire = assignments_wire(std::slice::from_ref(&parameter), &one, &types, &[])
            .expect("one value per parameter");
        assert_eq!(
            wire["values"][0]["value"],
            json!({"type": "integer", "value": "1"})
        );
        for (parameters, values) in [
            (std::slice::from_ref(&parameter), &[][..]),
            (&[][..], &one[..]),
        ] {
            assert_eq!(
                assignments_wire(parameters, values, &types, &[]),
                Err(CounterexampleWireError::Unspelled("assignment arity"))
            );
        }
    }

    /// FSpec FR-410-AC-14 (TC-431 BP-77): the spelled sampled witness is
    /// admitted by the published `SampledWitness` schema: a timed step with
    /// both racers' delay draws (the loser's included), one with a `null`
    /// choice, a reward and each run end, and an untimed step whose draw is
    /// an item with no `end`; a trailing stutter step has no draw and no
    /// reward.
    #[trace("FSpec-FR-410-AC-14")]
    #[test]
    fn a_spelled_sampled_witness_is_admitted_by_the_published_schema() {
        use crate::statistical::{MeasureValue, SampledWitness, WitnessValue};
        use filament_exact::{Identifier, Value};
        use fsl_eval::simulation::model::TransitionId;
        use fsl_eval::simulation::{Draw, DrawValue, SampleEnd, SampledStep};

        let published = |path: &str| -> Json {
            let bytes = filament_specification::published_file(path).expect("FSpec publishes it");
            serde_json::from_slice(bytes).expect("the schema is JSON")
        };
        let schema = published("proposals/backend-provider-v1/schema.json");
        let definition = json!({
            "$schema": schema["$schema"],
            "$defs": schema["$defs"],
            "$ref": "#/$defs/SampledWitness",
        });
        let compiled = jsonschema::JSONSchema::options()
            .with_draft(jsonschema::Draft::Draft202012)
            .with_document(
                "urn:filament:checked-package:v2".to_owned(),
                published("proposals/checked-package-v2/schema.json"),
            )
            .compile(&definition)
            .expect("the schema compiles");
        /// A subject with no declared types and no random parameter.
        struct Plain(filament_semantic_value::declaration::TypeEnvironment);
        impl super::WitnessDeclarations for Plain {
            fn typed_value(&self, value: &Value) -> Option<Json> {
                fsl_eval::simulation::model::typed_value_json(value, &self.0, &[], &[])
            }

            fn transition(&self, transition: &ModelTransition) -> Option<Json> {
                super::model_transition(transition).ok()
            }

            fn scheduled(&self, transition: &ModelTransition) -> Option<ModelTransition> {
                Some(transition.clone())
            }
        }
        let types = Plain(
            filament_semantic_value::declaration::TypeEnvironment::new(Vec::new(), Vec::new())
                .expect("the empty environment is valid"),
        );
        let identity = |name: &str| {
            ModelTransition::new(
                format!(r#""{name}""#),
                None,
                Vec::new(),
                filament_canonical::Limits::new(u64::MAX),
            )
            .expect("a canonical transition")
        };
        let (reply, timeout) = (identity("reply"), identity("timeout"));
        let delay = |identity: &ModelTransition, choice: Option<u32>, delay: Rational| Draw {
            choice,
            value: DrawValue::Delay {
                identity: identity.clone(),
                delay,
            },
        };
        let raced = SampledStep {
            transition: TransitionId::Operation(reply.clone()),
            delay: Some(rational(1, 1)),
            post_state: key(1),
            draws: vec![
                delay(&reply, Some(0), rational(1, 1)),
                delay(&timeout, Some(1), rational(5, 2)),
            ],
            random: Vec::new(),
            probability: rational(1, 2),
            rewards: Vec::new(),
        };
        let stutter = SampledStep {
            transition: TransitionId::Stutter,
            delay: None,
            post_state: key(1),
            draws: Vec::new(),
            random: Vec::new(),
            probability: rational(1, 1),
            rewards: vec![(
                Identifier::new("cost".to_owned()).expect("a reward name"),
                Value::Integer(Integer::from(0_i64)),
            )],
        };
        let mut rewarded = raced.clone();
        rewarded.draws[1].choice = None;
        rewarded.rewards = vec![(
            Identifier::new("cost".to_owned()).expect("a reward name"),
            Value::Integer(Integer::from(1_i64)),
        )];
        let witness = |steps: Vec<SampledStep>, end: Option<SampleEnd>| SampledWitness {
            test: 0,
            trace: 3,
            steps,
            end,
            path_probability: rational(1, 2),
            value: WitnessValue::Event(false),
            wire: None,
        };
        let ends = [
            SampleEnd::TimeLock {
                state: key(2),
                stamp: rational(7, 2),
            },
            SampleEnd::Crossing(Box::new(raced.clone())),
            SampleEnd::DenseIdleTail,
            SampleEnd::Complete,
        ];
        let mut item = raced.clone();
        item.delay = None;
        item.draws = vec![Draw {
            choice: Some(0),
            value: DrawValue::Item { selected: 1 },
        }];
        let mut witnesses: Vec<SampledWitness> = ends
            .into_iter()
            .map(|end| witness(vec![raced.clone(), stutter.clone()], Some(end)))
            .collect();
        witnesses.push(witness(vec![rewarded], Some(SampleEnd::Complete)));
        witnesses.push(witness(vec![item], None));
        for witness in &witnesses {
            let written =
                sampled_witness_wire(witness, &types).expect("the witness has a spelling");
            let errors: Vec<String> = match compiled.validate(&written) {
                Ok(()) => Vec::new(),
                Err(errors) => errors.map(|error| error.to_string()).collect(),
            };
            assert!(
                errors.is_empty(),
                "the witness violates the schema: {errors:?}\n{written}"
            );
        }
        let first = sampled_witness_wire(&witnesses[0], &types).expect("spelled");
        assert_eq!(
            first["steps"][0]["draws"],
            json!([
                {"choice": 0, "delay": {"identity": model_transition(&reply).expect("spelled"),
                    "delay": {"numerator": "1", "denominator": "1"}}},
                {"choice": 1, "delay": {"identity": model_transition(&timeout).expect("spelled"),
                    "delay": {"numerator": "5", "denominator": "2"}}},
            ])
        );
        assert_eq!(first["steps"][1]["rewards"], json!([]));
        assert_eq!(
            first["end"],
            json!({"type": "time-lock", "state": state(&key(2)).expect("spelled"),
                "stamp": {"numerator": "7", "denominator": "2"}})
        );
        assert_eq!(witnesses[5].end, None);
        assert!(sampled_witness_wire(&witnesses[5], &types)
            .expect("spelled")
            .get("end")
            .is_none());

        let mut missing_horizon = witnesses[0].clone();
        missing_horizon.value = WitnessValue::Measure(MeasureValue::Censored { horizon: None });
        assert_eq!(
            sampled_witness_wire(&missing_horizon, &types)
                .expect_err("a censored measure without a finite horizon is unspelled")
                .at,
            "/value/horizon"
        );
    }
}
