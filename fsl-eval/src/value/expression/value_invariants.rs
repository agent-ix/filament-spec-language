// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-366: the invariants of a model type, evaluated once for every value
//! they range over, each false result located by its FSpec FR-207 runtime
//! value path.
//!
//! [`evaluate`] collects the values an admitted observation reaches, pairs
//! each with every checked invariant that applies to its type, orders the
//! pairs by path and clause key, and evaluates them under the one execution
//! context the caller gives it. A result is the FR-107 [`Evaluation`] of the
//! invariant.

use filament_checked::key::DeclarationKey;
use filament_checked::model::type_invariant::{CheckedTypeInvariant, TypeSlot};
use filament_eval::FamilyOutcome;
use filament_exact::{FieldValue, ObjectReference, Outcome, Presence, Stop, Value};
use filament_semantic_value::declaration::{CompositeShape, TypeEnvironment};
use filament_semantic_value::value_path::InvocationIdentity;
use fsl_foundation::budget::OutputAdmission;
use fsl_foundation::runtime_value_path::{runtime_value_path_cmp, RuntimeValuePathCompareFailure};
use fsl_package_base::CheckedPackage;
use fsl_package_read::BarePackage;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::{
    AdmittedObservations, Observation, SelfKind, ValueInvariantObservations,
};
use ix_trace_rs::implements;

use crate::context::EvalContext;

use super::evaluate::reader_source::ReaderNode;
use super::evaluate::{Machine, PreObservation};
use super::s6a::separation::{
    observation_identity, InvocationBinding, RuntimeValuePath, ValuePathStep, ValuePathSubject,
};
use filament_eval::CallFailure;
use filament_eval::Evaluation;

/// One invariant's result for one value (FR-366 "Evaluation per reachable
/// value").
#[derive(Debug)]
pub struct ValueInvariantResult {
    /// The invariant's clause key.
    pub clause: DeclarationKey,
    /// The FSpec FR-207 runtime value path of the value the invariant was
    /// evaluated over.
    pub path: RuntimeValuePath,
    /// The FR-107 evaluation of the invariant over that value: a linked
    /// invariant completes `true` or `false`, and a false result is a Boolean
    /// with no diagnostic code or cause.
    pub evaluation: Evaluation,
}

impl ValueInvariantResult {
    /// Whether the invariant holds for the value.
    pub fn holds(&self) -> bool {
        matches!(
            self.evaluation.outcome,
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true)))
        )
    }
}

/// The outcome of evaluating every invariant over every value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ValueInvariantOutcome {
    /// Every result is true, or there is none.
    True,
    /// Some result is false.
    False,
    /// The kernel stopped the evaluation (a value limit, a storage bound or
    /// a cancellation): it stopped at the invariant whose evaluation was
    /// stopped, which has no result.
    Stopped {
        /// The kernel's stop, unchanged.
        stop: Stop,
        /// Where the stop happened, when the evaluation recorded it.
        at: Option<Box<filament_eval::StopRecord>>,
    },
}

/// FR-366: the results of `CheckedPackageEvaluation::evaluate_value_invariants` and
/// their outcome.
#[derive(Debug)]
pub struct ValueInvariantEvaluation {
    /// One result for each invariant and value, in the FR-207 key order of
    /// their paths, then by clause key.
    pub results: Vec<ValueInvariantResult>,
    /// The combined outcome.
    pub outcome: ValueInvariantOutcome,
}

/// Why ordered invariant evaluation could not complete under its caller's owners.
#[derive(Debug)]
pub enum ValueInvariantEvaluationFailure {
    /// Admission or evaluation failed with its original typed cause.
    Call(CallFailure),
    /// Ordering the original typed paths could not complete under the output owner.
    PathComparison(RuntimeValuePathCompareFailure),
    /// Walking or copying the reachable values stopped under the context's
    /// bounds or storage, with the kernel's original stop.
    Stopped(Stop),
}

impl From<Stop> for ValueInvariantEvaluationFailure {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

impl From<CallFailure> for ValueInvariantEvaluationFailure {
    fn from(failure: CallFailure) -> Self {
        Self::Call(failure)
    }
}

/// A copy of `path` whose map keys and references are copied under the
/// context's bounds and storage.
fn copy_path(path: &RuntimeValuePath, ctx: &EvalContext<'_>) -> Result<RuntimeValuePath, Stop> {
    let mut steps = Vec::with_capacity(path.steps.len());
    for step in &path.steps {
        steps.push(match step {
            ValuePathStep::Field(name) => ValuePathStep::Field(name.clone()),
            ValuePathStep::OptionValue => ValuePathStep::OptionValue,
            ValuePathStep::Member(name) => ValuePathStep::Member(name.clone()),
            ValuePathStep::Index(index) => ValuePathStep::Index(*index),
            ValuePathStep::MapKey(key) => {
                ValuePathStep::MapKey(key.checked_copy(ctx.bounds(), ctx.builder())?)
            }
            ValuePathStep::Reference(reference) => ValuePathStep::Reference(reference.clone()),
        });
    }
    Ok(RuntimeValuePath {
        observation: path.observation.clone(),
        subject: path.subject.clone(),
        steps,
    })
}

/// One value to check, with the environment its invariants read.
struct Pending<'a> {
    path: RuntimeValuePath,
    value: Value,
    slot: TypeSlot,
    environment: Option<&'a ObjectEnvironment>,
}

impl<'a> Pending<'a> {
    /// A copy of this pending value, its path and value copied under the
    /// context's bounds and storage.
    fn checked_copy(&self, ctx: &EvalContext<'_>) -> Result<Self, Stop> {
        Ok(Self {
            path: copy_path(&self.path, ctx)?,
            value: self.value.checked_copy(ctx.bounds(), ctx.builder())?,
            slot: self.slot.clone(),
            environment: self.environment,
        })
    }
}

/// A value still to be walked.
struct Walk {
    path: RuntimeValuePath,
    value: Value,
}

/// The values `observations` reach, as `(path, value, type)` triples:
/// objects with their members, the invocation's parameters and result, and
/// a state machine's context in each side of the invocation.
fn collect<'a>(
    types: &TypeEnvironment,
    observations: &'a AdmittedObservations,
    ctx: &EvalContext<'_>,
) -> Result<Vec<Pending<'a>>, ValueInvariantEvaluationFailure> {
    let mut pending = Vec::new();
    // A state machine's context has no declared object identity: its only
    // values are its contexts at the invocation's receiver binding, on the
    // `pre` and `post` side. A `Context` selection holds the one side as
    // `current`, so a context is never walked as an object.
    let contexts: Vec<&ObjectReference> = [
        observations.receiver_pre.as_ref(),
        observations.receiver_post.as_ref(),
    ]
    .into_iter()
    .flatten()
    .collect();
    if let Some(current) = &observations.current {
        let own = observation_identity(&current.identity);
        for reference in current.environment.references() {
            if contexts.contains(&reference) {
                continue;
            }
            let root = RuntimeValuePath {
                observation: own.clone(),
                subject: ValuePathSubject::Object(reference.clone()),
                steps: Vec::new(),
            };
            push_object(
                types,
                &mut pending,
                root,
                reference,
                &current.environment,
                ctx,
            )?;
        }
    }
    let Some(invocation) = observations.invocation.as_ref().map(observation_identity) else {
        return Ok(pending);
    };
    let binding = |observation: &Observation, binding: InvocationBinding| RuntimeValuePath {
        observation: observation_identity(&observation.identity),
        subject: ValuePathSubject::Invocation {
            invocation: InvocationIdentity::Observation(invocation.clone()),
            binding,
        },
        steps: Vec::new(),
    };
    if let (Some(pre), Some(post)) = (observations.pre.as_ref(), observations.post.as_ref()) {
        let mut walks = Vec::new();
        for (name, value) in &observations.parameters {
            walks.push(Walk {
                path: binding(pre, InvocationBinding::Parameter(name.clone())),
                value: value.checked_copy(ctx.bounds(), ctx.builder())?,
            });
        }
        if let Some(result) = &observations.result {
            walks.push(Walk {
                path: binding(post, InvocationBinding::Result),
                value: result.checked_copy(ctx.bounds(), ctx.builder())?,
            });
        }
        walk(types, &mut pending, walks, ctx)?;
    }
    if observations.self_kind == SelfKind::Context {
        for (reference, side) in [
            (
                observations.receiver_pre.as_ref(),
                observations.pre.as_ref().or(observations.current.as_ref()),
            ),
            (
                observations.receiver_post.as_ref(),
                observations.post.as_ref().or(observations.current.as_ref()),
            ),
        ] {
            let (Some(reference), Some(side)) = (reference, side) else {
                continue;
            };
            pending.push(Pending {
                path: binding(side, InvocationBinding::Receiver),
                value: Value::Reference(reference.clone()),
                slot: TypeSlot::Object(reference.object_type().clone()),
                environment: Some(&side.environment),
            });
        }
    }
    Ok(pending)
}

/// FR-652's current-snapshot `ValueInvariants` selection: the reachable
/// values of one admitted current snapshot, with no clause or invocation.
fn collect_current<'a>(
    types: &TypeEnvironment,
    current: &'a Observation,
    ctx: &EvalContext<'_>,
) -> Result<Vec<Pending<'a>>, ValueInvariantEvaluationFailure> {
    let mut pending = Vec::new();
    let own = observation_identity(&current.identity);
    for reference in current.environment.references() {
        let root = RuntimeValuePath {
            observation: own.clone(),
            subject: ValuePathSubject::Object(reference.clone()),
            steps: Vec::new(),
        };
        push_object(
            types,
            &mut pending,
            root,
            reference,
            &current.environment,
            ctx,
        )?;
    }
    Ok(pending)
}

/// FR-652's current snapshot plus the explicitly selected invocation's
/// reachable parameter, result, and state-machine receiver values.
fn collect_selection<'a>(
    types: &TypeEnvironment,
    observations: &'a ValueInvariantObservations,
    ctx: &EvalContext<'_>,
) -> Result<Vec<Pending<'a>>, ValueInvariantEvaluationFailure> {
    let mut pending = collect_current(types, &observations.current, ctx)?;
    let (Some(pre), Some(post), Some(invocation)) = (
        observations.pre.as_ref(),
        observations.post.as_ref(),
        observations.invocation.as_ref().map(observation_identity),
    ) else {
        return Ok(pending);
    };
    let binding = |observation: &Observation, binding: InvocationBinding| RuntimeValuePath {
        observation: observation_identity(&observation.identity),
        subject: ValuePathSubject::Invocation {
            invocation: InvocationIdentity::Observation(invocation.clone()),
            binding,
        },
        steps: Vec::new(),
    };
    let mut walks = Vec::with_capacity(observations.parameters.len() + 1);
    for (name, value) in &observations.parameters {
        walks.push(Walk {
            path: binding(pre, InvocationBinding::Parameter(name.clone())),
            value: value.checked_copy(ctx.bounds(), ctx.builder())?,
        });
    }
    if let Some(result) = &observations.result {
        walks.push(Walk {
            path: binding(post, InvocationBinding::Result),
            value: result.checked_copy(ctx.bounds(), ctx.builder())?,
        });
    }
    walk(types, &mut pending, walks, ctx)?;
    if observations.self_kind == SelfKind::Context {
        for (reference, side) in [
            (observations.receiver_pre.as_ref(), pre),
            (observations.receiver_post.as_ref(), post),
        ] {
            let Some(reference) = reference else { continue };
            pending.push(Pending {
                path: binding(side, InvocationBinding::Receiver),
                value: Value::Reference(reference.clone()),
                slot: TypeSlot::Object(reference.object_type().clone()),
                environment: Some(&side.environment),
            });
        }
    }
    Ok(pending)
}

/// The object `reference` of `environment` as a value of its type, then each
/// member of it walked.
fn push_object<'a>(
    types: &TypeEnvironment,
    pending: &mut Vec<Pending<'a>>,
    root: RuntimeValuePath,
    reference: &ObjectReference,
    environment: &'a ObjectEnvironment,
    ctx: &EvalContext<'_>,
) -> Result<(), ValueInvariantEvaluationFailure> {
    pending.push(Pending {
        path: copy_path(&root, ctx)?,
        value: Value::Reference(reference.clone()),
        slot: TypeSlot::Object(reference.object_type().clone()),
        environment: Some(environment),
    });
    let attributes = types
        .attributes(reference.object_type().clone())
        .ok_or_else(|| {
            filament_eval::CallFailure::Fault(crate::fault::identity(
                "S6a",
                "admitted-object-type-not-declared",
            ))
        })?;
    let mut walks = Vec::new();
    for attribute in attributes {
        let slot = environment
            .attribute(types, reference, &attribute.identity())
            .ok_or_else(|| {
                filament_eval::CallFailure::Fault(crate::fault::identity(
                    "S6a",
                    "admitted-object-member-not-stored",
                ))
            })?;
        let FieldValue::Present(value) = slot else {
            continue;
        };
        let mut path = copy_path(&root, ctx)?;
        path.steps
            .push(ValuePathStep::Member(attribute.field().name().to_owned()));
        present_payload(&mut path, attribute.field().presence());
        walks.push(Walk {
            path,
            value: value.checked_copy(ctx.bounds(), ctx.builder())?,
        });
    }
    walk(types, pending, walks, ctx)?;
    Ok(())
}

/// A present slot of an optional field is the payload of an optional value
/// (FSpec FR-207's option-value selection).
fn present_payload(path: &mut RuntimeValuePath, presence: Presence) {
    if presence == Presence::Optional {
        path.steps.push(ValuePathStep::OptionValue);
    }
}

/// Every record or event value contained in the walked values, each at its
/// path: a field of a record, the payload of a present optional and an
/// element of a collection. A reference is not followed.
fn walk(
    types: &TypeEnvironment,
    pending: &mut Vec<Pending<'_>>,
    start: Vec<Walk>,
    ctx: &EvalContext<'_>,
) -> Result<(), ValueInvariantEvaluationFailure> {
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    let mut stack = start;
    while let Some(Walk { path, value }) = stack.pop() {
        bounds.poll()?;
        match &value {
            Value::Composite(composite) => {
                pending.push(Pending {
                    path: copy_path(&path, ctx)?,
                    value: value.checked_copy(bounds, storage)?,
                    slot: TypeSlot::Composite(composite.declaration().clone()),
                    environment: None,
                });
                let Some(CompositeShape::Record(fields)) = types
                    .composite(composite.declaration(), bounds, storage)?
                    .map(filament_semantic_value::declaration::CompositeDeclaration::shape)
                else {
                    continue;
                };
                for (field, slot) in fields.iter().zip(composite.slots()) {
                    if let FieldValue::Present(inner) = slot {
                        let mut path = copy_path(&path, ctx)?;
                        path.steps
                            .push(ValuePathStep::Field(field.name().to_owned()));
                        present_payload(&mut path, field.presence());
                        stack.push(Walk {
                            path,
                            value: inner.checked_copy(bounds, storage)?,
                        });
                    }
                }
            }
            Value::Option(option) => {
                if let Some(inner) = option.payload() {
                    let mut path = copy_path(&path, ctx)?;
                    path.steps.push(ValuePathStep::OptionValue);
                    stack.push(Walk {
                        path,
                        value: inner.checked_copy(bounds, storage)?,
                    });
                }
            }
            Value::Collection(collection) => {
                for (index, element) in collection.elements().iter().enumerate() {
                    let mut path = copy_path(&path, ctx)?;
                    let index = u64::try_from(index).map_err(|_| {
                        filament_eval::CallFailure::Fault(crate::fault::identity(
                            "S6a",
                            "collection-index-exceeds-u64",
                        ))
                    })?;
                    path.steps.push(ValuePathStep::Index(index));
                    stack.push(Walk {
                        path,
                        value: element.checked_copy(bounds, storage)?,
                    });
                }
            }
            // FR-207 has no map-entry value-path step; refusing retains a
            // typed diagnostic instead of misattributing nested invariants.
            Value::Map(_) => {
                return Err(super::unsupported_construct_failure(
                    "map",
                    filament_eval::CallAdmissionLocus::Package,
                )
                .into());
            }
            Value::Reference(_)
            | Value::Boolean(_)
            | Value::Integer(_)
            | Value::Rational(_)
            | Value::Decimal(_)
            | Value::Float(_)
            | Value::Quantity(_)
            | Value::Text(_)
            | Value::String(_)
            | Value::Bytes(_)
            | Value::JsonObject(_)
            | Value::Uuid(_)
            | Value::Timestamp(_)
            | Value::Enum(_)
            | Value::Union(_)
            | Value::ClockReference(_)
            | Value::Population(_)
            | Value::UnavailableSequenceOccurrence => {}
        }
    }
    Ok(())
}

/// An invariant the walker orders and matches by its clause and applicable
/// types. Which evaluator runs its body is the caller's choice.
trait ValueInvariant {
    /// The clause's original declaration key.
    fn clause(&self) -> &DeclarationKey;
    /// Whether the clause is an effective invariant of the type `slot`.
    fn applies_to(&self, slot: &TypeSlot) -> bool;
}

impl ValueInvariant for CheckedTypeInvariant {
    fn clause(&self) -> &DeclarationKey {
        CheckedTypeInvariant::clause(self)
    }

    fn applies_to(&self, slot: &TypeSlot) -> bool {
        CheckedTypeInvariant::applies_to(self, slot.clone())
    }
}

impl ValueInvariant for fsl_package_read::BareTypeInvariant {
    fn clause(&self) -> &DeclarationKey {
        fsl_package_read::BareTypeInvariant::clause(self)
    }

    fn applies_to(&self, slot: &TypeSlot) -> bool {
        fsl_package_read::BareTypeInvariant::applies_to(self, slot)
    }
}

/// FR-366: evaluate every checked type invariant of `package` over every
/// value `observations` reach, under the one execution context.
#[implements("FR-366-AC-4", "FSpec-FR-331-AC-87")]
pub(super) fn evaluate(
    package: &CheckedPackage,
    observations: &AdmittedObservations,
    ctx: &mut EvalContext<'_>,
    owner: &mut OutputAdmission,
) -> Result<ValueInvariantEvaluation, ValueInvariantEvaluationFailure> {
    let values = collect(package.checked().scope().types(), observations, ctx)?;
    evaluate_checked(package, values, ctx, owner)
}

/// FR-652: evaluate the values of an admitted current snapshot using the same
/// FR-366 ordering and context as `evaluate`.
#[implements("FSpec-FR-331-AC-87")]
pub(crate) fn evaluate_current(
    package: &CheckedPackage,
    current: &Observation,
    ctx: &mut EvalContext<'_>,
    owner: &mut OutputAdmission,
) -> Result<ValueInvariantEvaluation, ValueInvariantEvaluationFailure> {
    let values = collect_current(package.checked().scope().types(), current, ctx)?;
    evaluate_checked(package, values, ctx, owner)
}

/// FR-652: evaluate a no-clause current-snapshot selection, optionally
/// including the invocation admitted alongside it.
#[implements("FSpec-FR-331-AC-87")]
pub(crate) fn evaluate_selection(
    package: &CheckedPackage,
    observations: &ValueInvariantObservations,
    ctx: &mut EvalContext<'_>,
    owner: &mut OutputAdmission,
) -> Result<ValueInvariantEvaluation, ValueInvariantEvaluationFailure> {
    let values = collect_selection(package.checked().scope().types(), observations, ctx)?;
    evaluate_checked(package, values, ctx, owner)
}

/// FR-652, FR-940: the no-clause selection over an admitted package's own
/// invariant table and nodes, the reachable values walked exactly as the
/// checked-source form walks them. `invariants` were read under the caller's
/// original native ledger and cancellation.
#[implements("FR-366-AC-4", "FR-940-AC-65")]
#[implements("FSpec-FR-331-AC-87")]
pub(super) fn evaluate_selection_over_package(
    package: &BarePackage<'_>,
    world: &fsl_package_read::BareWorld,
    invariants: &[fsl_package_read::BareTypeInvariant],
    observations: &ValueInvariantObservations,
    ctx: &mut EvalContext<'_>,
    owner: &mut OutputAdmission,
) -> Result<ValueInvariantEvaluation, ValueInvariantEvaluationFailure> {
    over_package(package, world, invariants, ctx, owner, |types, ctx| {
        collect_selection(types, observations, ctx)
    })
}

#[implements("FR-366-AC-4", "FSpec-FR-331-AC-87")]
fn over_package<'o>(
    _package: &BarePackage<'_>,
    world: &fsl_package_read::BareWorld,
    invariants: &[fsl_package_read::BareTypeInvariant],
    ctx: &mut EvalContext<'_>,
    owner: &mut OutputAdmission,
    collect: impl FnOnce(
        &TypeEnvironment,
        &EvalContext<'_>,
    ) -> Result<Vec<Pending<'o>>, ValueInvariantEvaluationFailure>,
) -> Result<ValueInvariantEvaluation, ValueInvariantEvaluationFailure> {
    let values = collect(world.types(), ctx)?;
    evaluate_values(invariants, values, ctx, owner, |invariant, task, ctx| {
        let bindings = if invariant.reads_self() {
            vec![task.value.checked_copy(ctx.bounds(), ctx.builder())?]
        } else {
            Vec::new()
        };
        let empty = ObjectEnvironment::default();
        Machine::from_bare_package(world, task.environment.unwrap_or(&empty), ctx)
            .run(
                ReaderNode::root(invariant.projection()),
                invariant.projection().frame_slots(),
                bindings,
            )
            .map_err(|fault| CallFailure::Fault(fault).into())
    })
}

#[implements("FR-366-AC-4", "FSpec-FR-331-AC-87")]
fn evaluate_checked(
    package: &CheckedPackage,
    values: Vec<Pending<'_>>,
    ctx: &mut EvalContext<'_>,
    owner: &mut OutputAdmission,
) -> Result<ValueInvariantEvaluation, ValueInvariantEvaluationFailure> {
    let graph = package.checked();
    let no_reads = std::collections::BTreeMap::new();
    evaluate_values(
        graph.type_invariants(),
        values,
        ctx,
        owner,
        |invariant, task, ctx| {
            let argument = task.value.checked_copy(ctx.bounds(), ctx.builder())?;
            let empty = ObjectEnvironment::default();
            Machine::with_pre(
                graph.scope(),
                graph,
                Some(package.clock_declaration_table()),
                task.environment.unwrap_or(&empty),
                PreObservation {
                    pre_objects: None,
                    reads: Some(&no_reads),
                },
                ctx,
                graph.dispatch_tables(),
            )
            .run(invariant.body(), invariant.slots(), vec![argument])
            .map_err(|fault| CallFailure::Fault(fault).into())
        },
    )
}

/// The one walker: pair every value with each invariant that applies to its
/// type, order the pairs by path and clause key, and run each body through
/// `run` under the one context, stopping at the first kernel stop.
/// The caller's shared output owner funds path comparisons and row movement.
#[implements("FR-366-AC-4", "FSpec-FR-331-AC-87")]
fn evaluate_values<I: ValueInvariant>(
    invariants: &[I],
    values: Vec<Pending<'_>>,
    ctx: &mut EvalContext<'_>,
    owner: &mut OutputAdmission,
    mut run: impl FnMut(
        &I,
        &Pending<'_>,
        &mut EvalContext<'_>,
    ) -> Result<Evaluation, ValueInvariantEvaluationFailure>,
) -> Result<ValueInvariantEvaluation, ValueInvariantEvaluationFailure> {
    let mut tasks: Vec<(&I, Pending<'_>)> = Vec::new();
    for value in values {
        for invariant in invariants
            .iter()
            .filter(|candidate| candidate.applies_to(&value.slot))
        {
            tasks.push((invariant, value.checked_copy(ctx)?));
        }
    }
    for index in 1..tasks.len() {
        let mut position = index;
        while position > 0 {
            let (left_clause, left) = &tasks[position - 1];
            let (right_clause, right) = &tasks[position];
            let order =
                runtime_value_path_cmp(&left.path, &right.path, ctx.bounds(), ctx.builder(), owner)
                    .map_err(ValueInvariantEvaluationFailure::PathComparison)?;
            let order = if order.is_eq() {
                owner.admit_work(1).map_err(|failure| {
                    ValueInvariantEvaluationFailure::PathComparison(
                        RuntimeValuePathCompareFailure::Admission(failure),
                    )
                })?;
                left_clause.clause().cmp(right_clause.clause())
            } else {
                order
            };
            if order.is_le() {
                break;
            }
            owner.admit_work(1).map_err(|failure| {
                ValueInvariantEvaluationFailure::PathComparison(
                    RuntimeValuePathCompareFailure::Admission(failure),
                )
            })?;
            tasks.swap(position - 1, position);
            position -= 1;
        }
    }
    let mut results = Vec::with_capacity(tasks.len());
    let mut violated = false;
    for (invariant, task) in tasks {
        let evaluation = run(invariant, &task, ctx)?;
        match evaluation.outcome {
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(holds))) => {
                violated |= !holds;
            }
            FamilyOutcome::Evaluated(Outcome::Stopped(
                stop @ (Stop::ValueLimit { .. } | Stop::Cancelled { .. } | Stop::Physical(_)),
            )) => {
                return Ok(ValueInvariantEvaluation {
                    results,
                    outcome: ValueInvariantOutcome::Stopped {
                        stop,
                        at: evaluation.stop,
                    },
                });
            }
            _ => {
                return Err(filament_eval::CallFailure::Fault(crate::fault::identity(
                    "S6a",
                    "linked-type-invariant-completed-no-boolean",
                ))
                .into())
            }
        }
        results.push(ValueInvariantResult {
            clause: invariant.clause().clone(),
            path: task.path,
            evaluation,
        });
    }
    Ok(ValueInvariantEvaluation {
        results,
        outcome: if violated {
            ValueInvariantOutcome::False
        } else {
            ValueInvariantOutcome::True
        },
    })
}

#[cfg(test)]
mod funded_order_tests {
    use super::*;
    use crate::context::{StorageLimits, StorageSettings};
    use crate::test_support::value_limits;
    use filament_exact::{Bounds, Cancel, Integer, NodeKey, PathSegment};
    use filament_semantic_value::value_path::{ObservationIdentity, ValuePathSubject};
    use fsl_foundation::budget::{OutputAdmissionFailure, OutputAdmissionLimits};
    use ix_trace_rs::trace;

    struct Invariant(DeclarationKey);

    impl ValueInvariant for Invariant {
        fn clause(&self) -> &DeclarationKey {
            &self.0
        }

        fn applies_to(&self, _slot: &TypeSlot) -> bool {
            true
        }
    }

    fn invariant() -> Invariant {
        Invariant(DeclarationKey {
            package: "fixture".to_owned(),
            node: "Invariant".to_owned(),
        })
    }

    fn pending(key: Value) -> Pending<'static> {
        Pending {
            path: RuntimeValuePath {
                observation: ObservationIdentity {
                    authority: "fixture".to_owned(),
                    identity: "run".to_owned(),
                },
                subject: ValuePathSubject::Invocation {
                    invocation: InvocationIdentity::Observation(ObservationIdentity {
                        authority: "fixture".to_owned(),
                        identity: "call".to_owned(),
                    }),
                    binding: InvocationBinding::Result,
                },
                steps: vec![ValuePathStep::MapKey(key)],
            },
            value: Value::Boolean(true),
            slot: TypeSlot::Composite(
                NodeKey::new(
                    "fixture",
                    vec![PathSegment::Text("Invariant".to_owned())],
                    0,
                )
                .expect("fixture node identity"),
            ),
            environment: None,
        }
    }

    /// A route context over `bounds` with generous storage.
    fn route(bounds: &Bounds) -> EvalContext<'_> {
        EvalContext::route_root(
            bounds,
            StorageLimits {
                pending_bytes: 1 << 20,
                builder_bytes: 1 << 20,
            },
            StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.pending_bytes",
            },
        )
    }

    fn completed() -> Evaluation {
        Evaluation {
            outcome: FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true))),
            location: None,
            losses: Vec::new(),
            stop: None,
            peak_live_occurrences: 0,
        }
    }

    #[test]
    #[trace("FSpec-FR-331-AC-87")]
    fn typed_map_key_paths_are_ordered_before_evaluating_invariants() {
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 10_000,
            output_bytes: 10_000,
        });
        let bounds = Bounds::new(value_limits(), Cancel::new());
        let mut ctx = route(&bounds);
        let result = evaluate_values(
            &[invariant()],
            [3_i64, 1, 2]
                .into_iter()
                .map(|key| pending(Value::Integer(Integer::from(key))))
                .collect(),
            &mut ctx,
            &mut owner,
            |_, _, _| Ok(completed()),
        )
        .expect("the caller funds exact typed path order");
        assert_eq!(result.results.len(), 3);
        for (row, expected) in result.results.iter().zip([1_i64, 2, 3]) {
            assert!(matches!(
                row.path.steps.first(),
                Some(ValuePathStep::MapKey(Value::Integer(key)))
                    if key == &Integer::from(expected)
            ));
        }
        assert!(owner.work_units() > 0);
    }

    #[test]
    #[trace("FSpec-FR-331-AC-87")]
    fn denied_path_ordering_keeps_the_original_owner_failure() {
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: 10_000,
        });
        let bounds = Bounds::new(value_limits(), Cancel::new());
        let result = evaluate_values(
            &[invariant()],
            vec![
                pending(Value::Boolean(true)),
                pending(Value::Boolean(false)),
            ],
            &mut route(&bounds),
            &mut owner,
            |_, _, _| panic!("no invariant runs after ordering stops"),
        );
        assert!(matches!(
            result,
            Err(ValueInvariantEvaluationFailure::PathComparison(
                RuntimeValuePathCompareFailure::Admission(OutputAdmissionFailure::Work {
                    limit: 0,
                    consumed: 0,
                    ..
                })
            ))
        ));
        assert_eq!(owner.work_units(), 0);
    }

    #[test]
    #[trace("FSpec-FR-331-AC-87")]
    fn incomparable_map_keys_stop_ordering_instead_of_becoming_equal() {
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 10_000,
            output_bytes: 10_000,
        });
        let bounds = Bounds::new(value_limits(), Cancel::new());
        let result = evaluate_values(
            &[invariant()],
            vec![
                pending(Value::Boolean(true)),
                pending(Value::Integer(Integer::one())),
            ],
            &mut route(&bounds),
            &mut owner,
            |_, _, _| panic!("no invariant runs after an incomparable key"),
        );
        assert!(matches!(
            result,
            Err(ValueInvariantEvaluationFailure::PathComparison(
                RuntimeValuePathCompareFailure::IncomparableMapKey
            ))
        ));
    }

    #[test]
    #[trace("FSpec-FR-331-AC-87")]
    fn a_kernel_stop_ends_the_evaluation_at_the_stopped_invariant() {
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 10_000,
            output_bytes: 10_000,
        });
        let bounds = Bounds::new(value_limits(), Cancel::new());
        let mut ctx = route(&bounds);
        let mut runs = 0_u8;
        let result = evaluate_values(
            &[invariant()],
            [1_i64, 2]
                .into_iter()
                .map(|key| pending(Value::Integer(Integer::from(key))))
                .collect(),
            &mut ctx,
            &mut owner,
            |_, _, _| {
                runs += 1;
                if runs == 1 {
                    return Ok(completed());
                }
                Ok(Evaluation {
                    outcome: FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Cancelled {
                        cause: filament_exact::CancelCause::Requested,
                    })),
                    ..completed()
                })
            },
        )
        .expect("a kernel stop is an outcome, not a failure");
        assert_eq!(
            result.results.len(),
            1,
            "the stopped invariant has no result"
        );
        assert!(matches!(
            result.outcome,
            ValueInvariantOutcome::Stopped {
                stop: Stop::Cancelled {
                    cause: filament_exact::CancelCause::Requested
                },
                at: None,
            }
        ));
    }
}
