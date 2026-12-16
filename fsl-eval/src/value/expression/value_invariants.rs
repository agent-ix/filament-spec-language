// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-366: the invariants of a model type, evaluated once for every value
//! they range over, each false result located by its FSpec FR-207 runtime
//! value path.
//!
//! [`evaluate`] collects the values an admitted observation reaches, pairs
//! each with every checked invariant that applies to its type, orders the
//! pairs by path and clause key, and evaluates them under the one `Meter` the
//! caller gives it. A result is the FR-107 [`Evaluation`] of the invariant.

use filament_checked::key::DeclarationKey;
use filament_checked::model::type_invariant::{CheckedTypeInvariant, TypeSlot};
use filament_eval::FamilyOutcome;
use filament_exact::{FieldValue, Incomplete, Meter, ObjectReference, Outcome, Presence, Value};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::declaration::{CompositeShape, TypeEnvironment};
use filament_semantic_value::value_path::InvocationIdentity;
use fsl_foundation::budget::OutputAdmission;
use fsl_foundation::runtime_value_path::{
    runtime_value_path_cmp_with_funding, RuntimeValuePathCompareFailure,
};
use fsl_package_base::CheckedPackage;
use fsl_package_read::BarePackage;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::{
    AdmittedObservations, Observation, SelfKind, ValueInvariantObservations,
};
use ix_trace_rs::implements;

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
    /// A charge was denied: the evaluation stopped at the invariant whose
    /// evaluation was denied, which has no result.
    Incomplete(Incomplete),
}

impl ValueInvariantOutcome {
    /// The catalog code of an evaluation that stopped on a denied charge,
    /// `resource_exhausted`/`insufficient-next-charge` (ADR-014 section 1);
    /// `None` for an evaluation that completed.
    #[must_use]
    pub fn catalog_code(&self) -> Option<filament_semantic_value::catalog::CatalogCode> {
        match self {
            Self::Incomplete(_) => Some(filament_semantic_value::catalog::CatalogCode::new(
                "resource_exhausted",
                "insufficient-next-charge",
            )),
            Self::True | Self::False => None,
        }
    }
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
}

impl From<CallFailure> for ValueInvariantEvaluationFailure {
    fn from(failure: CallFailure) -> Self {
        Self::Call(failure)
    }
}

/// One value to check, with the environment its invariants read.
struct Pending<'a> {
    path: RuntimeValuePath,
    value: Value,
    slot: TypeSlot,
    environment: Option<&'a ObjectEnvironment>,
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
) -> Result<Vec<Pending<'a>>, CallFailure> {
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
            push_object(types, &mut pending, root, reference, &current.environment)?;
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
                value: value.clone(),
            });
        }
        if let Some(result) = &observations.result {
            walks.push(Walk {
                path: binding(post, InvocationBinding::Result),
                value: result.clone(),
            });
        }
        walk(types, &mut pending, walks)?;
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
) -> Result<Vec<Pending<'a>>, CallFailure> {
    let mut pending = Vec::new();
    let own = observation_identity(&current.identity);
    for reference in current.environment.references() {
        let root = RuntimeValuePath {
            observation: own.clone(),
            subject: ValuePathSubject::Object(reference.clone()),
            steps: Vec::new(),
        };
        push_object(types, &mut pending, root, reference, &current.environment)?;
    }
    Ok(pending)
}

/// FR-652's current snapshot plus the explicitly selected invocation's
/// reachable parameter, result, and state-machine receiver values.
fn collect_selection<'a>(
    types: &TypeEnvironment,
    observations: &'a ValueInvariantObservations,
) -> Result<Vec<Pending<'a>>, CallFailure> {
    let mut pending = collect_current(types, &observations.current)?;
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
    let mut walks = observations
        .parameters
        .iter()
        .map(|(name, value)| Walk {
            path: binding(pre, InvocationBinding::Parameter(name.clone())),
            value: value.clone(),
        })
        .collect::<Vec<_>>();
    if let Some(result) = &observations.result {
        walks.push(Walk {
            path: binding(post, InvocationBinding::Result),
            value: result.clone(),
        });
    }
    walk(types, &mut pending, walks)?;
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
) -> Result<(), CallFailure> {
    pending.push(Pending {
        path: root.clone(),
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
        let mut path = root.clone();
        path.steps
            .push(ValuePathStep::Member(attribute.field().name().to_owned()));
        present_payload(&mut path, attribute.field().presence());
        walks.push(Walk {
            path,
            value: value.clone(),
        });
    }
    walk(types, pending, walks)?;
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
) -> Result<(), CallFailure> {
    let mut stack = start;
    while let Some(Walk { path, value }) = stack.pop() {
        match &value {
            Value::Composite(composite) => {
                pending.push(Pending {
                    path: path.clone(),
                    value: value.clone(),
                    slot: TypeSlot::Composite(composite.declaration().clone()),
                    environment: None,
                });
                let Some(CompositeShape::Record(fields)) = types
                    .composite(composite.declaration().clone())
                    .map(filament_semantic_value::declaration::CompositeDeclaration::shape)
                else {
                    continue;
                };
                for (field, slot) in fields.iter().zip(composite.slots()) {
                    if let FieldValue::Present(inner) = slot {
                        let mut path = path.clone();
                        path.steps
                            .push(ValuePathStep::Field(field.name().to_owned()));
                        present_payload(&mut path, field.presence());
                        stack.push(Walk {
                            path,
                            value: inner.clone(),
                        });
                    }
                }
            }
            Value::Option(option) => {
                if let Some(inner) = option.payload() {
                    let mut path = path.clone();
                    path.steps.push(ValuePathStep::OptionValue);
                    stack.push(Walk {
                        path,
                        value: inner.clone(),
                    });
                }
            }
            Value::Collection(collection) => {
                for (index, element) in collection.elements().iter().enumerate() {
                    let mut path = path.clone();
                    let index = u64::try_from(index).map_err(|_| {
                        filament_eval::CallFailure::Fault(crate::fault::identity(
                            "S6a",
                            "collection-index-exceeds-u64",
                        ))
                    })?;
                    path.steps.push(ValuePathStep::Index(index));
                    stack.push(Walk {
                        path,
                        value: element.clone(),
                    });
                }
            }
            // FR-207 has no map-entry value-path step; refusing retains a
            // typed diagnostic instead of misattributing nested invariants.
            Value::Map(_) => {
                return Err(super::unsupported_construct_failure(
                    "map",
                    filament_eval::CallAdmissionLocus::Package,
                ));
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
/// value `observations` reach, under the one `meter`.
#[implements("FR-366-AC-4", "FSpec-FR-331-AC-87")]
pub(super) fn evaluate(
    package: &CheckedPackage,
    observations: &AdmittedObservations,
    meter: &mut Meter,
    owner: &mut OutputAdmission,
) -> Result<ValueInvariantEvaluation, ValueInvariantEvaluationFailure> {
    evaluate_checked(
        package,
        collect(package.checked().scope().types(), observations)?,
        meter,
        owner,
    )
}

/// FR-652: evaluate the values of an admitted current snapshot using the same
/// FR-366 ordering and meter as `evaluate`.
#[implements("FSpec-FR-331-AC-87")]
pub(crate) fn evaluate_current(
    package: &CheckedPackage,
    current: &Observation,
    meter: &mut Meter,
    owner: &mut OutputAdmission,
) -> Result<ValueInvariantEvaluation, ValueInvariantEvaluationFailure> {
    evaluate_checked(
        package,
        collect_current(package.checked().scope().types(), current)?,
        meter,
        owner,
    )
}

/// FR-652: evaluate a no-clause current-snapshot selection, optionally
/// including the invocation admitted alongside it.
#[implements("FSpec-FR-331-AC-87")]
pub(crate) fn evaluate_selection(
    package: &CheckedPackage,
    observations: &ValueInvariantObservations,
    meter: &mut Meter,
    owner: &mut OutputAdmission,
) -> Result<ValueInvariantEvaluation, ValueInvariantEvaluationFailure> {
    evaluate_checked(
        package,
        collect_selection(package.checked().scope().types(), observations)?,
        meter,
        owner,
    )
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
    meter: &mut Meter,
    owner: &mut OutputAdmission,
) -> Result<ValueInvariantEvaluation, ValueInvariantEvaluationFailure> {
    over_package(package, world, invariants, meter, owner, |types| {
        collect_selection(types, observations)
    })
}

#[implements("FR-366-AC-4", "FSpec-FR-331-AC-87")]
fn over_package<'o>(
    _package: &BarePackage<'_>,
    world: &fsl_package_read::BareWorld,
    invariants: &[fsl_package_read::BareTypeInvariant],
    meter: &mut Meter,
    owner: &mut OutputAdmission,
    collect: impl FnOnce(&TypeEnvironment) -> Result<Vec<Pending<'o>>, CallFailure>,
) -> Result<ValueInvariantEvaluation, ValueInvariantEvaluationFailure> {
    let values = collect(world.types())?;
    evaluate_values(
        invariants,
        values,
        meter,
        owner,
        |invariant, task, meter| {
            let bindings = if invariant.reads_self() {
                vec![task.value.clone()]
            } else {
                Vec::new()
            };
            let empty = ObjectEnvironment::default();
            Machine::from_bare_package(world, task.environment.unwrap_or(&empty), meter).run(
                ReaderNode::root(invariant.projection()),
                invariant.projection().frame_slots(),
                bindings,
            )
        },
    )
}

#[implements("FR-366-AC-4", "FSpec-FR-331-AC-87")]
fn evaluate_checked(
    package: &CheckedPackage,
    values: Vec<Pending<'_>>,
    meter: &mut Meter,
    owner: &mut OutputAdmission,
) -> Result<ValueInvariantEvaluation, ValueInvariantEvaluationFailure> {
    let graph = package.checked();
    let no_reads = std::collections::BTreeMap::new();
    evaluate_values(
        graph.type_invariants(),
        values,
        meter,
        owner,
        |invariant, task, meter| {
            let empty = ObjectEnvironment::default();
            Machine::with_pre(
                graph.scope(),
                graph,
                Some(package.clock_declaration_table()),
                task.environment.unwrap_or(&empty),
                PreObservation { pre_objects: None, reads: Some(&no_reads) },
                meter,
                graph.dispatch_tables(),
            )
            .run(
                invariant.body(),
                invariant.slots(),
                vec![task.value.clone()],
            )
        },
    )
}

/// The one walker: pair every value with each invariant that applies to its
/// type, order the pairs by path and clause key, and run each body through
/// `run` under the one `meter`, stopping at the first denied charge.
/// The caller's shared output owner funds path comparisons and row movement.
#[implements("FR-366-AC-4", "FSpec-FR-331-AC-87")]
fn evaluate_values<I: ValueInvariant>(
    invariants: &[I],
    values: Vec<Pending<'_>>,
    meter: &mut Meter,
    owner: &mut OutputAdmission,
    mut run: impl FnMut(&I, &Pending<'_>, &mut Meter) -> Result<Evaluation, InternalFault>,
) -> Result<ValueInvariantEvaluation, ValueInvariantEvaluationFailure> {
    let mut tasks: Vec<(&I, Pending<'_>)> = Vec::new();
    for value in values {
        for invariant in invariants
            .iter()
            .filter(|candidate| candidate.applies_to(&value.slot))
        {
            tasks.push((
                invariant,
                Pending {
                    path: value.path.clone(),
                    value: value.value.clone(),
                    slot: value.slot.clone(),
                    environment: value.environment,
                },
            ));
        }
    }
    for index in 1..tasks.len() {
        let mut position = index;
        while position > 0 {
            let (left_clause, left) = &tasks[position - 1];
            let (right_clause, right) = &tasks[position];
            let order = runtime_value_path_cmp_with_funding(&left.path, &right.path, owner)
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
        let evaluation = run(invariant, &task, meter).map_err(CallFailure::Fault)?;
        match &evaluation.outcome {
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(holds))) => {
                violated |= !holds;
            }
            FamilyOutcome::Evaluated(Outcome::Incomplete(incomplete)) => {
                return Ok(ValueInvariantEvaluation {
                    results,
                    outcome: ValueInvariantOutcome::Incomplete(incomplete.clone()),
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
    use filament_exact::{Integer, NodeKey, PathSegment};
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

    fn evaluation_meter() -> Meter {
        Meter::new(filament_exact::ScalarLimits {
            integer_bits: 10_000,
            decimal_digits: 10_000,
            scale_expansion: 10_000,
            text_input_bytes: 10_000,
            text_scalars: 10_000,
            normalized_scalars: 10_000,
            unit_edges: 10_000,
            value_occurrences: 10_000,
            work_units: 10_000,
            result_units: 10_000,
            projection_bytes: 0,
        })
    }

    fn completed() -> Evaluation {
        Evaluation {
            outcome: FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true))),
            location: None,
            losses: Vec::new(),
            frame_depth: 0,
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
        let mut meter = evaluation_meter();
        let result = evaluate_values(
            &[invariant()],
            [3_i64, 1, 2]
                .into_iter()
                .map(|key| pending(Value::Integer(Integer::from(key))))
                .collect(),
            &mut meter,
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
        let result = evaluate_values(
            &[invariant()],
            vec![
                pending(Value::Boolean(true)),
                pending(Value::Boolean(false)),
            ],
            &mut evaluation_meter(),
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
        let result = evaluate_values(
            &[invariant()],
            vec![
                pending(Value::Boolean(true)),
                pending(Value::Integer(Integer::one())),
            ],
            &mut evaluation_meter(),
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
}
