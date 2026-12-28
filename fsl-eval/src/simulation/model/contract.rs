// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-485: what the `operation-contract` check arm reads of a model
//! system.
//!
//! The arm decides a claim over *pre-states of the declared types*, not over
//! reachable states (FR-485 "Common premises"). This module gives it those
//! pre-states and the same readings FR-120's expansion makes, so the arm and
//! EN-1 evaluate one contract relation:
//!
//! * [`ModelSystem::declared_states`] enumerates every closed state over the
//!   system's universes: each universe key absent or holding an object of a
//!   non-abstract member type of its population, and each such object's
//!   fields over their FR-120 domains.
//! * [`ModelSystem::invariant_findings_at`] reads a state's invariants and
//!   unit bounds (FR-120 "Invariants").
//! * [`ModelSystem::operation_cases`] applies one operation at a state under
//!   the `pre` and `post` clauses a selection admits, and gives each
//!   successor with its receiver, arguments and result, and each contract
//!   clause that decided no Boolean with the case it was evaluated at.
//! * [`ModelSystem::precondition_cases`] evaluates one precondition alone at
//!   every argument vector.

use std::collections::BTreeMap;
use std::sync::Arc;

use filament_checked::key::DeclarationKey;
use filament_exact::{EffectiveId, NodeKey, ObjectReference, Stop, StorageBox, Value};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_semantics::model::observation::{AnchorKind, SelectedAnchor};
use fsl_semantics::model::state::{ModelState, StateObject};
use ix_trace_rs::implements;

use super::application::OperationRef;
use super::clock_domain::construction_stop;
use super::domain::{Domain, Odometer};
use super::frames;
use super::key_budget::ModelKeyExpansionError;
use super::walk::{rows_of, walk_of, Applied};
use super::SharedClauseOutcome;
use super::{
    ClauseInfo, ModelFinding, ModelKeyError, ModelRestoreError, ModelSimState, ModelSystem,
};
use crate::context::EvalContext;
use crate::simulation::expansion::ExpansionFailure;

/// The kind of a state clause the system evaluates.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ContractClauseKind {
    /// An `invariant` of its context.
    Invariant,
    /// A `pre` clause of an operation.
    Precondition,
    /// A `post` clause of an operation.
    Postcondition,
}

/// A state clause as the system evaluates it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ContractClause {
    /// The clause's declared name, the name its findings carry.
    pub name: String,
    /// The clause's checked identity.
    pub identity: NodeKey,
    /// The clause's kind.
    pub kind: ContractClauseKind,
    /// The clause's context type.
    pub context: EffectiveId,
    /// The operation a `pre` or `post` clause resolves to: its declaring
    /// type and name.
    pub operation: Option<(EffectiveId, String)>,
}

/// Why a system's declared pre-states cannot be enumerated.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DeclaredStatesRefusal {
    /// The model lists a relationship, whose extents the enumeration does
    /// not range over.
    Relationship,
    /// The model holds a clock member, which has no value domain here.
    ClockMember,
    /// A field of a member type has no finite domain.
    Field {
        /// The field's declared name.
        field: String,
    },
    /// The enumeration stopped under the route's bounds before it began:
    /// the stop, carried as it arose, is neither a refusal nor a fault.
    Stopped(ExpansionFailure),
}

/// One universe key a declared state may hold an object under.
struct Slot {
    population: DeclarationKey,
    key: String,
    /// The non-abstract types an object under the key may have.
    types: Vec<DeclarationKey>,
}

/// One field of one present object of a declared state.
struct Dimension {
    population: DeclarationKey,
    key: String,
    field: DeclarationKey,
    optional: bool,
    domain: Domain,
}

impl Dimension {
    fn radix(&self, ctx: &EvalContext<'_>) -> Result<u128, ModelKeyExpansionError> {
        Ok(self
            .domain
            .len(ctx)?
            .saturating_add(u128::from(self.optional)))
    }

    /// The value at `index`: `Some(None)` for an absent `?` field.
    fn value(
        &self,
        index: u128,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Option<Value>>, ModelKeyExpansionError> {
        if self.optional {
            match index.checked_sub(1) {
                None => Ok(Some(None)),
                Some(position) => Ok(self.domain.nth(position, ctx)?.map(Some)),
            }
        } else {
            Ok(self.domain.nth(index, ctx)?.map(Some))
        }
    }
}

/// The field assignments of one membership choice.
struct Fields {
    objects: BTreeMap<DeclarationKey, Arc<fsl_semantics::model::state::StateObjects>>,
    dimensions: Vec<Dimension>,
    values: Odometer,
}

/// Every declared pre-state of a system (FSpec FR-485 "Common premises"
/// premise 1), memberships in odometer order (the last universe key
/// fastest, absent first), then field values in FR-120's domain order.
///
/// Each state is built under the route's context, so the enumeration is
/// driven by [`DeclaredStates::next_state`] and not by an iterator that
/// would build values with no bounds.
pub struct DeclaredStates<'s, 'a> {
    system: &'s ModelSystem<'a>,
    anchor: SelectedAnchor,
    slots: Vec<Slot>,
    memberships: Odometer,
    current: Option<Fields>,
}

impl DeclaredStates<'_, '_> {
    /// The next declared pre-state, built under `ctx`; `None` once every
    /// state has been given.
    ///
    /// # Errors
    ///
    /// An [`ExpansionFailure`] when building the state stops under `ctx`.
    pub fn next_state(
        &mut self,
        ctx: &EvalContext<'_>,
    ) -> Option<Result<ModelSimState, ExpansionFailure>> {
        loop {
            if let Some(fields) = &mut self.current {
                if let Some(digits) = fields.values.next_digits() {
                    return Some(self.build(&digits, ctx));
                }
                self.current = None;
            }
            let membership = self.memberships.next_digits()?;
            match self.fields_of(&membership, ctx) {
                Ok(fields) => self.current = Some(fields),
                Err(stop) => return Some(Err(stop)),
            }
        }
    }

    /// The objects and field dimensions of one membership choice.
    fn fields_of(
        &self,
        membership: &[u128],
        ctx: &EvalContext<'_>,
    ) -> Result<Fields, ExpansionFailure> {
        let system = self.system;
        let mut objects: BTreeMap<DeclarationKey, Arc<fsl_semantics::model::state::StateObjects>> =
            BTreeMap::new();
        let mut present = Vec::new();
        for (slot, choice) in self.slots.iter().zip(membership) {
            let Some(position) = choice.checked_sub(1) else {
                continue;
            };
            let type_key = usize::try_from(position)
                .ok()
                .and_then(|position| slot.types.get(position))
                .cloned()
                .ok_or_else(broken)?;
            let reference = system
                .model
                .object_reference(&type_key, &slot.key, ctx.bounds(), ctx.builder())
                .map_err(|failure| match failure {
                    fsl_semantics::model::observation::AdmissionFailure::Stopped(stop) => {
                        ExpansionFailure::from_stop(stop)
                    }
                    fsl_semantics::model::observation::AdmissionFailure::Recorded(record) => {
                        super::walk::stopped(record)
                    }
                    _ => broken(),
                })?;
            Arc::make_mut(objects.entry(slot.population.clone()).or_default()).insert(
                Arc::<str>::from(slot.key.as_str()),
                Arc::new(StateObject {
                    type_identity: type_key.clone(),
                    fields: BTreeMap::new(),
                }),
            );
            present.push((slot, type_key, reference));
        }
        let references: Vec<ObjectReference> = present
            .iter()
            .map(|(_, _, reference)| reference.clone())
            .collect();
        let mut dimensions = Vec::new();
        for (slot, type_key, _) in &present {
            let fields = system.fields.get(type_key).ok_or_else(broken)?;
            for field in fields.iter() {
                let domain = system
                    .field_domain(type_key, field, &references, ctx)?
                    .ok_or_else(broken)?;
                dimensions.push(Dimension {
                    population: slot.population.clone(),
                    key: slot.key.clone(),
                    field: field.key.clone(),
                    optional: field.optional,
                    domain,
                });
            }
        }
        let values = Odometer::new(
            dimensions
                .iter()
                .map(|dimension| dimension.radix(ctx))
                .collect::<Result<_, _>>()
                .map_err(construction_stop)?,
        );
        Ok(Fields {
            objects,
            dimensions,
            values,
        })
    }

    /// The state `digits` selects from the current membership.
    fn build(
        &self,
        digits: &[u128],
        ctx: &EvalContext<'_>,
    ) -> Result<ModelSimState, ExpansionFailure> {
        let fields = self.current.as_ref().ok_or_else(broken)?;
        let mut populations = fields.objects.clone();
        for (dimension, digit) in fields.dimensions.iter().zip(digits) {
            let value = dimension
                .value(*digit, ctx)
                .map_err(construction_stop)?
                .ok_or_else(broken)?;
            let object = populations
                .get_mut(&dimension.population)
                .and_then(|objects| Arc::make_mut(objects).get_mut(dimension.key.as_str()))
                .map(Arc::make_mut)
                .ok_or_else(broken)?;
            if let Some(value) = value {
                object.fields.insert(
                    dimension.field.clone(),
                    StorageBox::admitted(value, ctx.bounds(), ctx.builder())
                        .map_err(ExpansionFailure::from_stop)?,
                );
            }
        }
        Ok(self.system.pre_state(
            ModelState {
                populations,
                extents: Vec::new(),
            },
            self.anchor.clone(),
        ))
    }
}

fn broken() -> ExpansionFailure {
    super::walk::stop(super::BROKEN)
}

/// One successor of one application at a pre-state (FSpec FR-485 "The
/// oracle": a behaviour of the contract relation).
#[derive(Debug)]
pub struct OperationStep {
    /// The FR-120 transition identity.
    pub transition: ModelTransition,
    /// The receiver.
    pub receiver: ObjectReference,
    /// The arguments, in parameter order.
    pub arguments: Vec<Value>,
    /// The result; `None` for an operation with no result.
    pub result: Option<Value>,
    /// The post-state.
    pub post: ModelSimState,
}

impl From<Applied> for OperationStep {
    fn from(applied: Applied) -> Self {
        Self {
            transition: applied.transition,
            receiver: applied.receiver,
            arguments: applied.arguments,
            result: applied.result,
            post: applied.state,
        }
    }
}

/// A `pre` or `post` clause that decided no Boolean at one application.
#[derive(Debug)]
pub struct UndecidedContract {
    /// The application's transition identity.
    pub transition: ModelTransition,
    /// The receiver.
    pub receiver: ObjectReference,
    /// The arguments, in parameter order.
    pub arguments: Vec<Value>,
    /// The clause's name.
    pub clause: String,
    /// Why it decided no Boolean.
    pub evaluation: SharedClauseOutcome,
    /// For a postcondition, the candidate post-state and result it was
    /// evaluated at; `None` for a precondition.
    pub post: Option<(ModelState, Option<Value>)>,
}

/// The one application a received counterexample records (FSpec FR-485
/// "Replay"): its receiver, when it names one, and its argument vector in
/// parameter order.
#[derive(Debug)]
pub struct BoundApplication {
    /// The receiver `context_object` names; `None` binds the one object a
    /// model with no population holds.
    pub receiver: Option<ObjectReference>,
    /// The recorded arguments, in parameter order.
    pub arguments: Vec<Value>,
}

impl BoundApplication {
    /// Whether the application is at the object `reference`.
    fn binds(&self, reference: &ObjectReference) -> bool {
        self.receiver
            .as_ref()
            .is_none_or(|receiver| receiver == reference)
    }
}

/// What applying one operation at a pre-state gave.
#[derive(Debug, Default)]
pub struct OperationCases {
    /// Every successor, receivers in ascending (population, key) order.
    pub steps: Vec<OperationStep>,
    /// Every contract clause that decided no Boolean, in FR-120's sibling
    /// order.
    pub undecided: Vec<UndecidedContract>,
    /// The argument vectors whose selected preconditions held, enabled
    /// whether or not a candidate satisfied the postconditions.
    pub enabled: usize,
}

/// One argument vector of an operation and how its one precondition read
/// there (FSpec FR-485 "Clause").
#[derive(Debug)]
pub struct PreconditionCase {
    /// The application's transition identity.
    pub transition: ModelTransition,
    /// The receiver.
    pub receiver: ObjectReference,
    /// The arguments, in parameter order.
    pub arguments: Vec<Value>,
    /// Whether the precondition decided true.
    pub satisfied: bool,
    /// The evaluation that decided no Boolean; `None` when the clause
    /// decided one.
    pub undecided: Option<SharedClauseOutcome>,
}

fn clause_of(info: &ClauseInfo, kind: ContractClauseKind) -> ContractClause {
    ContractClause {
        name: info.name.clone(),
        identity: info.identity.clone(),
        kind,
        context: info.context.clone(),
        operation: info.operation.clone(),
    }
}

impl<'a> ModelSystem<'a> {
    /// Every state clause this system evaluates, invariants first, each kind
    /// in ascending name order.
    pub fn contract_clauses(&self) -> Vec<ContractClause> {
        let clauses = &self.clauses;
        clauses
            .invariants
            .iter()
            .map(|info| clause_of(info, ContractClauseKind::Invariant))
            .chain(
                clauses
                    .preconditions
                    .iter()
                    .map(|info| clause_of(info, ContractClauseKind::Precondition)),
            )
            .chain(
                clauses
                    .postconditions
                    .iter()
                    .map(|info| clause_of(info, ContractClauseKind::Postcondition)),
            )
            .collect()
    }

    /// Whether the object type `object` conforms to `ancestor`, decided
    /// under `ctx`.
    ///
    /// # Errors
    ///
    /// The kernel stop of the conformance walk.
    pub fn conforms(
        &self,
        object: &EffectiveId,
        ancestor: &EffectiveId,
        ctx: &EvalContext<'_>,
    ) -> Result<bool, Stop> {
        self.types
            .conforms(object, ancestor, ctx.bounds(), ctx.builder())
    }

    /// Every operation an object of the type `context`, or of a type that
    /// conforms to it, applies: its declaring type and name, in ascending
    /// order, each once, conformance decided under `ctx`.
    ///
    /// # Errors
    ///
    /// The kernel stop of a conformance walk.
    pub fn context_operations(
        &self,
        context: &EffectiveId,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<(EffectiveId, String)>, Stop> {
        let mut operations: Vec<(EffectiveId, String)> = Vec::new();
        for (type_id, applications) in &self.applications {
            if !self.conforms(type_id, context, ctx)? {
                continue;
            }
            for application in applications {
                operations.push((application.declaring.clone(), application.name.clone()));
            }
        }
        operations.sort();
        operations.dedup();
        Ok(operations)
    }

    /// `state` as a pre-state anchored at `anchor`, reached by no step.
    pub fn pre_state(&self, state: ModelState, anchor: SelectedAnchor) -> ModelSimState {
        ModelSimState::anchored(state, anchor)
    }

    /// The anchor a declared pre-state carries: the first initial state's,
    /// else an unnamed initialization. The anchor is no part of a state's
    /// key.
    pub fn declared_anchor(&self) -> SelectedAnchor {
        self.initial_base
            .first()
            .and_then(ModelSimState::anchor)
            .cloned()
            .unwrap_or_else(|| SelectedAnchor {
                kind: AnchorKind::Initialization,
                name: String::new(),
            })
    }

    /// Every declared pre-state of this system over its universes (FSpec
    /// FR-485 "Common premises" premise 1).
    ///
    /// # Errors
    ///
    /// [`DeclaredStatesRefusal`] when the model has a relationship or a clock
    /// member, or a member type's field has no finite domain;
    /// [`DeclaredStatesRefusal::Stopped`] when reading the domains stops
    /// under `ctx`.
    pub fn declared_states(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<DeclaredStates<'_, 'a>, DeclaredStatesRefusal> {
        if self
            .initial_base
            .iter()
            .any(|initial| !initial.state().extents.is_empty())
        {
            return Err(DeclaredStatesRefusal::Relationship);
        }
        if !self.clock_counts.is_empty() || !self.clock_bits.is_empty() {
            return Err(DeclaredStatesRefusal::ClockMember);
        }
        let mut slots = Vec::new();
        for population in &self.populations {
            let Some(keys) = self.universes.get(&population.key) else {
                continue;
            };
            let types = self
                .instantiable(&population.member_types, ctx)
                .map_err(|stop| {
                    DeclaredStatesRefusal::Stopped(ExpansionFailure::from_stop(stop))
                })?;
            for type_key in &types {
                for field in self.fields_of(type_key).into_iter().flatten() {
                    if super::domain::Domain::of(
                        &field.value_type,
                        &[],
                        self.types,
                        &self.record_orders,
                        ctx,
                    )
                    .map_err(|error| DeclaredStatesRefusal::Stopped(construction_stop(error)))?
                    .is_none()
                        && !matches!(*field.value_type, filament_exact::ValueType::Reference(_))
                    {
                        return Err(DeclaredStatesRefusal::Field {
                            field: field.name.clone(),
                        });
                    }
                }
            }
            for key in keys {
                slots.push(Slot {
                    population: population.key.clone(),
                    key: key.clone(),
                    types: types.clone(),
                });
            }
        }
        let memberships = Odometer::new(
            slots
                .iter()
                .map(|slot| 1 + slot.types.len() as u128)
                .collect(),
        );
        Ok(DeclaredStates {
            system: self,
            anchor: self.declared_anchor(),
            slots,
            memberships,
            current: None,
        })
    }

    /// The non-abstract object types that conform to one of `members`, in
    /// ascending declaration-key order, conformance decided under `ctx`.
    fn instantiable(
        &self,
        members: &[DeclarationKey],
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<DeclarationKey>, Stop> {
        let mut instantiable = Vec::new();
        for declaration in self.types.object_types() {
            let Some(key) = self.model.type_key(declaration.key()) else {
                continue;
            };
            if self.model.is_abstract(key) {
                continue;
            }
            for member in members {
                let Some(target) = self.model.type_identity(member) else {
                    continue;
                };
                if self.conforms(&declaration.key(), &target, ctx)? {
                    instantiable.push(key.clone());
                    break;
                }
            }
        }
        instantiable.sort();
        instantiable.dedup();
        Ok(instantiable)
    }

    /// FR-120 "Invariants": the invariant and unit-bound findings of
    /// `state`.
    ///
    /// # Errors
    ///
    /// An [`ExpansionFailure`] when an evaluation stops.
    pub fn invariant_findings_at(
        &self,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<ModelFinding>, ExpansionFailure> {
        self.invariant_findings(state, ctx)
    }

    /// Apply the operation `name` declared by `declaring` at every object of
    /// `state` whose type conforms to `receiver`, under the `pre` and `post`
    /// clauses whose checked identity `select` admits.
    ///
    /// # Errors
    ///
    /// An [`ExpansionFailure`] when the candidate bound runs out or an
    /// evaluation stops.
    pub fn operation_cases(
        &self,
        state: &ModelSimState,
        declaring: EffectiveId,
        name: &str,
        receiver: EffectiveId,
        select: &dyn Fn(NodeKey) -> bool,
        ctx: &mut EvalContext<'_>,
    ) -> Result<OperationCases, ExpansionFailure> {
        self.operation_cases_of(
            state,
            OperationRef {
                declaring,
                name,
                receiver,
            },
            None,
            None,
            select,
            ctx,
        )
    }

    /// FSpec FR-485 "Replay": [`Self::operation_cases`] of the one recorded
    /// application `bound` alone, its receiver and argument vector, with no
    /// walk over the other receivers or argument vectors.
    ///
    /// # Errors
    ///
    /// An [`ExpansionFailure`] when the candidate bound runs out or an
    /// evaluation stops.
    #[implements("FSpec-FR-485-AC-18")]
    pub fn operation_cases_bound(
        &self,
        state: &ModelSimState,
        operation: OperationRef<'_>,
        bound: &BoundApplication,
        select: &dyn Fn(NodeKey) -> bool,
        ctx: &mut EvalContext<'_>,
    ) -> Result<OperationCases, ExpansionFailure> {
        self.operation_cases_of(state, operation, Some(bound), None, select, ctx)
    }

    /// Apply the one transition identity supplied by a replay payload at its
    /// exact receiver and typed argument vector. This avoids expanding every
    /// argument vector of the operation when replay already has the complete
    /// application identity.
    ///
    /// # Errors
    ///
    /// An [`ExpansionFailure`] when admitting the supplied values or applying
    /// the operation stops. `None` means the transition does not name an
    /// operation admitted by this model.
    #[implements("FSpec-FR-485-AC-18")]
    pub fn operation_cases_for_transition(
        &self,
        state: &ModelSimState,
        transition: &ModelTransition,
        select: &dyn Fn(NodeKey) -> bool,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<OperationCases>, ExpansionFailure> {
        let Some(receiver) = Self::transition_receiver(transition, ctx.bounds(), ctx.builder())
            .map_err(ExpansionFailure::from)?
        else {
            return Ok(None);
        };
        let receiver_type = receiver.object_type().clone();
        let Some(application) = self
            .applications
            .get(&receiver_type)
            .into_iter()
            .flatten()
            .find(|application| application.text == transition.operation())
        else {
            return Ok(None);
        };
        let parameters = application.declaration.parameters();
        if parameters.len() != transition.arguments().len() {
            return Ok(None);
        }
        let mut arguments = Vec::new();
        arguments.try_reserve_exact(parameters.len()).map_err(|_| {
            ExpansionFailure::Allocation {
                requested_bytes: parameters
                    .len()
                    .saturating_mul(std::mem::size_of::<Value>()),
            }
        })?;
        for (text, (_, value_type)) in transition.arguments().iter().zip(parameters) {
            let Ok(wire) = serde_json::from_str::<serde_json::Value>(text) else {
                return Ok(None);
            };
            let value = match self.restore_typed_value(&wire, value_type, ctx) {
                Ok(value) => value,
                Err(ModelRestoreError::Malformed(_)) => return Ok(None),
                Err(ModelRestoreError::Key(ModelKeyError::Stopped(stop))) => {
                    return Err(ExpansionFailure::Stopped(stop));
                }
                Err(error) => return Err(super::restore_stop(error)),
            };
            arguments.push(value);
        }
        let operation = OperationRef {
            declaring: application.declaring.clone(),
            name: &application.name,
            receiver: receiver_type,
        };
        let bound = BoundApplication {
            receiver: Some(receiver),
            arguments: Vec::new(),
        };
        self.operation_cases_of(
            state,
            operation,
            Some(&bound),
            Some(&arguments),
            select,
            ctx,
        )
        .map(Some)
    }

    /// Check the effective precondition of a supplied, typed operation
    /// invocation without constructing any candidate post-state. A root
    /// record also supplies the observation used by its entry invariants.
    ///
    /// # Errors
    /// The existing application evaluator's stop.
    #[implements("FSpec-FR-485-AC-18")]
    pub fn contract_entry_outcome(
        &self,
        state: &ModelSimState,
        root: Option<&super::ContractRootObservation>,
        operation: Option<(&EffectiveId, &str)>,
        context: &EffectiveId,
        (receiver, arguments): (&ObjectReference, &[(String, Value)]),
        ctx: &mut EvalContext<'_>,
    ) -> Result<super::ContractEntryOutcome, ExpansionFailure> {
        let walk = match root {
            Some(root) => {
                let mut walk = super::walk::walk_with_observation(
                    self,
                    state,
                    std::borrow::Cow::Borrowed(&root.observation),
                    None,
                    ctx,
                )?;
                walk.rows.push(super::walk::Row {
                    population: root.context.clone(),
                    key: root.receiver.object().as_str().to_owned(),
                    reference: root.receiver.clone(),
                    type_key: root.context.clone(),
                });
                walk
            }
            None => walk_of(self, state, None, ctx)?,
        };
        if let Some(root) = root {
            if !root.bounds_hold {
                return Ok(super::ContractEntryOutcome::DoesNotHold);
            }
            let findings = super::contracts::invariants(&walk)?;
            if findings
                .iter()
                .any(|finding| matches!(finding, super::ModelFinding::InvariantViolated { .. }))
            {
                return Ok(super::ContractEntryOutcome::DoesNotHold);
            }
            if let Some(evaluation) = findings.into_iter().find_map(|finding| match finding {
                super::ModelFinding::InvariantUndetermined { evaluation, .. } => Some(evaluation),
                _ => None,
            }) {
                return Ok(super::ContractEntryOutcome::Undecided(evaluation));
            }
        }
        let Some((declaring, name)) = operation else {
            return Ok(super::ContractEntryOutcome::Holds);
        };
        let operation = OperationRef {
            declaring: declaring.clone(),
            name,
            receiver: context.clone(),
        };
        for row in &walk.rows {
            if &row.reference != receiver {
                continue;
            }
            let Some(application) = self.application_at(row, &operation, &walk.ctx())? else {
                continue;
            };
            let clauses = walk.model_selected(row, application, |_| true)?;
            let ordinary = super::contracts::conjunction(&walk, &clauses.preconditions, |info| {
                frames::pre_observations(&walk, info, row, arguments)
            })?;
            let population = walk.observation.environment.population_node(
                &fsl_semantics::model::key::PopulationKey::from_declaration(&row.population),
            );
            let verdict = super::contracts::requires(
                &walk,
                &clauses.operation_preconditions,
                row,
                arguments,
                population,
                Default::default(),
                ordinary,
            )?;
            return Ok(match verdict {
                super::contracts::Conjunction::True => super::ContractEntryOutcome::Holds,
                super::contracts::Conjunction::False(_) => super::ContractEntryOutcome::DoesNotHold,
                super::contracts::Conjunction::Undecided(outcomes) => outcomes
                    .first()
                    .map(|(_, evaluation)| {
                        super::ContractEntryOutcome::Undecided(std::sync::Arc::clone(evaluation))
                    })
                    .ok_or_else(broken)?,
                super::contracts::Conjunction::DiagnosticUndecided(_) => {
                    return Err(broken());
                }
            });
        }
        Ok(super::ContractEntryOutcome::DoesNotHold)
    }

    fn operation_cases_of(
        &self,
        state: &ModelSimState,
        operation: OperationRef<'_>,
        bound: Option<&BoundApplication>,
        exact_arguments: Option<&[Value]>,
        select: &dyn Fn(NodeKey) -> bool,
        ctx: &mut EvalContext<'_>,
    ) -> Result<OperationCases, ExpansionFailure> {
        let walk = walk_of(self, state, None, ctx)?;
        let mut budget = self.budget();
        let mut contract = Vec::new();
        let mut successors = Vec::new();
        let mut enabled = Vec::new();
        for row in &walk.rows {
            if bound.is_some_and(|bound| !bound.binds(&row.reference)) {
                continue;
            }
            let Some(application) = self.application_at(row, &operation, &walk.ctx())? else {
                continue;
            };
            let clauses = walk.selected(row, application, select)?;
            let outputs = frames::Outputs {
                recommendations: None,
                contract: &mut contract,
                successors: &mut successors,
                enabled: Some(&mut enabled),
                enabled_transitions: None,
                selected_transitions: None,
                charged: None,
            };
            match (bound, exact_arguments) {
                (_, Some(arguments)) => frames::apply_exact(
                    &walk,
                    row,
                    application,
                    &clauses,
                    arguments,
                    &mut budget,
                    outputs,
                )?,
                (Some(bound), None) => frames::apply_bound(
                    &walk,
                    row,
                    application,
                    &clauses,
                    &bound.arguments,
                    &mut budget,
                    outputs,
                )?,
                (None, None) => {
                    frames::apply(&walk, row, application, &clauses, &mut budget, outputs)?
                }
            }
        }
        let undecided = contract
            .into_iter()
            .filter_map(|entry| {
                let ModelFinding::ContractUndetermined {
                    transition,
                    clause,
                    evaluation,
                    ..
                } = entry.finding
                else {
                    return None;
                };
                let case = *entry
                    .case
                    .expect("ordinary contract counterexamples retain their actual native case");
                Some(UndecidedContract {
                    transition,
                    receiver: case.receiver,
                    arguments: case.arguments,
                    clause,
                    evaluation,
                    post: case.post,
                })
            })
            .collect();
        Ok(OperationCases {
            steps: successors.into_iter().map(OperationStep::from).collect(),
            undecided,
            enabled: enabled.len(),
        })
    }

    /// FSpec FR-485 "Clause": the precondition whose checked identity is
    /// `clause`, evaluated alone at every application of its operation at
    /// `state`.
    ///
    /// # Errors
    ///
    /// An [`ExpansionFailure`] when the candidate bound runs out or an
    /// evaluation stops.
    pub fn precondition_cases(
        &self,
        state: &ModelSimState,
        clause: NodeKey,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<PreconditionCase>, ExpansionFailure> {
        self.precondition_cases_of(state, clause, None, ctx)
    }

    /// FSpec FR-485 "Replay": [`Self::precondition_cases`] at the one
    /// recorded application `bound` alone.
    ///
    /// # Errors
    ///
    /// An [`ExpansionFailure`] when an evaluation stops.
    #[implements("FSpec-FR-485-AC-18")]
    pub fn precondition_cases_bound(
        &self,
        state: &ModelSimState,
        clause: NodeKey,
        bound: &BoundApplication,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<PreconditionCase>, ExpansionFailure> {
        self.precondition_cases_of(state, clause, Some(bound), ctx)
    }

    fn precondition_cases_of(
        &self,
        state: &ModelSimState,
        clause: NodeKey,
        bound: Option<&BoundApplication>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<PreconditionCase>, ExpansionFailure> {
        let Some(info) = self
            .clauses
            .preconditions
            .iter()
            .find(|info| info.identity == clause)
        else {
            return Ok(Vec::new());
        };
        let Some((declaring, name)) = &info.operation else {
            return Ok(Vec::new());
        };
        let operation = OperationRef {
            declaring: declaring.clone(),
            name,
            receiver: info.context.clone(),
        };
        let walk = walk_of(self, state, None, ctx)?;
        let mut budget = self.budget();
        let mut cases = Vec::new();
        for row in &walk.rows {
            if bound.is_some_and(|bound| !bound.binds(&row.reference)) {
                continue;
            }
            let Some(application) = self.application_at(row, &operation, &walk.ctx())? else {
                continue;
            };
            if walk
                .selected(row, application, |identity| identity == info.identity)?
                .preconditions
                .is_empty()
            {
                continue;
            }
            let found = match bound {
                Some(bound) => frames::precondition_case_bound(
                    &walk,
                    row,
                    application,
                    info,
                    &bound.arguments,
                    &mut budget,
                )?,
                None => frames::precondition_cases(&walk, row, application, info, &mut budget)?,
            };
            for case in found {
                cases.push(PreconditionCase {
                    transition: case.transition,
                    receiver: row.reference.clone(),
                    arguments: case.arguments,
                    satisfied: case.satisfied,
                    undecided: case.undecided,
                });
            }
        }
        Ok(cases)
    }

    /// The objects of `state`, in ascending (population, key) order.
    ///
    /// # Errors
    ///
    /// An [`ExpansionFailure`] when an object is not one of this model's.
    pub fn objects_of(
        &self,
        state: &ModelSimState,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<ObjectReference>, ExpansionFailure> {
        Ok(rows_of(self, state.state(), ctx)?
            .into_iter()
            .map(|row| row.reference)
            .collect())
    }
}
