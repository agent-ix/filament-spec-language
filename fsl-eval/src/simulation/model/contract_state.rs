// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-485 "State record": the FR-181 typed `record` a
//! `contract-counterexample` writes for `pre_state` and `post_state`.
//!
//! The record is named by the RFC 8785 text of the context's declaration key.
//! Its fields are the context object's fields, then one member per population
//! of the context model (a `map` from each object's reference to its record,
//! in population declaration order), then one member per relationship of that
//! model (a `set` of link records, in ascending declaration key). A population
//! or relationship the state does not list is written empty, never left out.

use filament_checked::key::DeclarationKey;
use filament_exact::{EffectiveId, ObjectReference, Stop, StorageBox, Value, ValueType};
use fsl_foundation::ident::PopulationName;
use fsl_semantics::model::observation::AdmissionFailure;
use fsl_semantics::model::state::{ModelState, StateModelMembers, StateObject};
use ix_trace_rs::implements;
use serde_json::{json, Value as Json};

use super::encode::{self, Enc};
use super::{ModelRestoreError, ModelSystem};
use crate::context::EvalContext;

/// Why a state has no FR-485 record.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ContractStateError {
    /// The item reads a population of a model other than the context's, which
    /// this writer does not carry (FR-485-AC-20).
    OtherModel {
        /// The context model's name.
        context: String,
        /// The name of every other model the item reads, in ascending
        /// declaration key of the first population it reads of each.
        others: Vec<String>,
    },
    /// A declaration, object or value has no canonical form, or the context
    /// is declared by no selected model.
    Unspelled,
    /// Native allocation for argument restoration failed.
    Allocation {
        /// The requested allocation size.
        requested_bytes: usize,
    },
    /// The kernel stopped spelling the record under the route's bounds,
    /// carried as it arose: neither a refusal nor a fault.
    Stopped(fsl_foundation::stop_record::StopRecord),
}

impl From<Stop> for ContractStateError {
    fn from(stop: Stop) -> Self {
        match crate::simulation::ExpansionFailure::from_stop(stop) {
            crate::simulation::ExpansionFailure::Stopped(record) => Self::Stopped(record),
            crate::simulation::ExpansionFailure::Allocation { requested_bytes } => {
                Self::Allocation { requested_bytes }
            }
            crate::simulation::ExpansionFailure::Fault(_)
            | crate::simulation::ExpansionFailure::NativePredicateProvider(_) => Self::Unspelled,
        }
    }
}

/// An admission failure met while spelling a record: a stop stays the stop;
/// any other failure leaves the record unspelled.
fn unspelled(failure: AdmissionFailure) -> ContractStateError {
    match failure {
        AdmissionFailure::Stopped(stop) => ContractStateError::from(stop),
        AdmissionFailure::Recorded(record) => ContractStateError::Stopped(record),
        _ => ContractStateError::Unspelled,
    }
}

/// The local name of a population: the last path segment of its declaration
/// node (FR-485 "Population name").
pub fn population_name(population: &DeclarationKey) -> PopulationName {
    PopulationName::decode(
        population
            .node
            .rsplit('/')
            .next()
            .unwrap_or(population.node.as_str())
            .to_owned(),
    )
}

fn field(name: &str, value: Json) -> Json {
    json!({"name": name, "value": value})
}

fn spelled(enc: &Enc) -> Result<Json, ContractStateError> {
    encode::canonical_json(enc).ok_or(ContractStateError::Unspelled)
}

/// What the execution of one `contract-counterexample` (FSpec FR-485
/// "Counterexample") holds for the system that spells it: the one shared
/// interface between the contract checker's document and the model-based
/// test's evidence, so neither assembles the execution by hand.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ContractExecutionParts {
    /// The FR-181 `reference` of the context object, or `null`.
    pub context_object: Option<Json>,
    /// The pre-state's typed `record`.
    pub pre_state: Json,
    /// One `(parameter declaration identity text, typed value)` per
    /// parameter, in order.
    pub arguments: Vec<(String, Json)>,
    /// The typed result, or `null`.
    pub result: Option<Json>,
    /// The post-state's typed `record`, or `null` when the obligation reads
    /// none.
    pub post_state: Option<Json>,
    /// A `simulation-step` execution's abstract operation arguments.
    pub abstract_arguments: Option<Vec<(String, Json)>>,
}

/// The execution a writer holds before its states are spelled.
pub struct ContractExecutionSource<'e> {
    /// The context type's declaration key.
    pub context: &'e DeclarationKey,
    /// The receiver the operation applies to, if any.
    pub receiver: Option<&'e ObjectReference>,
    /// The state the execution starts from.
    pub pre_state: &'e ModelState,
    /// The state it ends in, when the obligation reads one.
    pub post_state: Option<&'e ModelState>,
    /// The typed arguments beside their parameters' declaration identities.
    pub arguments: Vec<(String, Json)>,
    /// The typed result, if any.
    pub result: Option<Json>,
    /// The typed abstract arguments of a `simulation-step`.
    pub abstract_arguments: Option<Vec<(String, Json)>>,
    /// The populations the item reads ([`ModelSystem::contract_item_reads`]).
    pub reads: &'e [DeclarationKey],
}

impl<'a> ModelSystem<'a> {
    /// The declaration key of the type with effective identity `identity`.
    pub fn declaration_key_of_type(&self, identity: &EffectiveId) -> Option<DeclarationKey> {
        self.model.type_key(identity.clone()).cloned()
    }

    /// The FR-181 `reference` value of `object`.
    pub fn contract_reference(&self, object: &ObjectReference) -> Option<Json> {
        encode::canonical_json(&encode::reference_enc(object))
    }

    /// The declaration identity text of each parameter of the operation
    /// declared under `operation`, in declaration order.
    pub fn operation_key_parameters(&self, operation: &DeclarationKey) -> Option<Vec<String>> {
        self.model
            .operation_by_key(operation)?
            .parameters
            .iter()
            .map(|parameter| encode::declaration_identity_text(&parameter.key))
            .collect()
    }

    /// The context of a `simulation` item's initial-state rule.
    pub fn simulation_initial_context(&self) -> Option<DeclarationKey> {
        self.model.initial_context()
    }

    /// The FR-181 `reference` of the context object of an execution of the
    /// type `context`: `null` in a model with no population, which has a root.
    ///
    /// # Errors
    ///
    /// [`ContractStateError::Unspelled`] when the context is declared by no
    /// model or the object has no canonical form.
    pub fn contract_context_object(
        &self,
        context: &DeclarationKey,
        object: Option<&ObjectReference>,
    ) -> Result<Option<Json>, ContractStateError> {
        let members = self
            .model
            .members_declaring(context)
            .ok_or(ContractStateError::Unspelled)?;
        if members.populations.is_empty() {
            return Ok(None);
        }
        object
            .map(|object| {
                self.contract_reference(object)
                    .ok_or(ContractStateError::Unspelled)
            })
            .transpose()
    }

    /// The one assembly of an FR-485 execution (FR-485-AC-15, FR-485-AC-16,
    /// FR-485-AC-20): the context object, both state records and the FR-181
    /// respelling of every reference, so the contract checker and the
    /// model-based test write one execution by one rule.
    ///
    /// # Errors
    ///
    /// As [`Self::contract_state_record`] and [`Self::contract_context_object`];
    /// [`ContractStateError::Unspelled`] when a reference cannot be respelled.
    #[implements("FSpec-FR-485-AC-15")]
    #[implements("FSpec-FR-485-AC-16")]
    #[implements("FSpec-FR-485-AC-20")]
    pub fn contract_execution(
        &self,
        source: ContractExecutionSource<'_>,
        ctx: &EvalContext<'_>,
    ) -> Result<ContractExecutionParts, ContractStateError> {
        let record = |state: &ModelState| {
            self.contract_state_record(state, source.context, source.receiver, source.reads, ctx)
        };
        let mut parts = ContractExecutionParts {
            pre_state: record(source.pre_state)?,
            post_state: source.post_state.map(record).transpose()?,
            context_object: self.contract_context_object(source.context, source.receiver)?,
            arguments: source.arguments,
            result: source.result,
            abstract_arguments: source.abstract_arguments,
        };
        let respelled = std::iter::once(&mut parts.pre_state)
            .chain(parts.context_object.as_mut())
            .chain(parts.post_state.as_mut())
            .chain(parts.result.as_mut())
            .chain(parts.arguments.iter_mut().map(|(_, value)| value))
            .chain(
                parts
                    .abstract_arguments
                    .iter_mut()
                    .flatten()
                    .map(|(_, value)| value),
            );
        for value in respelled {
            respell_references(value)?;
        }
        Ok(parts)
    }

    /// The object `object` names in `state`, whichever population holds it.
    fn state_object<'s>(
        state: &'s ModelState,
        object: &ObjectReference,
    ) -> Option<&'s StateObject> {
        state
            .populations
            .values()
            .find_map(|objects| objects.get(object.object().as_str()))
            .map(|held| &**held)
    }

    /// FSpec FR-485 "State record" of `state` for an execution whose context
    /// is the type `context` and whose context object is `object`.
    ///
    /// With no object the first part of the fields is empty, except that a
    /// context model with no population has one root object, whose fields are
    /// the first part in every state.
    ///
    /// # Errors
    ///
    /// [`ContractStateError::OtherModel`] when `reads`, the populations the
    /// item reads, holds one of another model than the context's; [`ContractStateError::Unspelled`] when
    /// a name, reference or value has no canonical form;
    /// [`ContractStateError::Stopped`] when the kernel stops under `ctx`.
    #[implements("FSpec-FR-485-AC-15")]
    #[implements("FSpec-FR-485-AC-16")]
    #[implements("FSpec-FR-485-AC-17")]
    #[implements("FSpec-FR-485-AC-20")]
    pub fn contract_state_record(
        &self,
        state: &ModelState,
        context: &DeclarationKey,
        object: Option<&ObjectReference>,
        reads: &[DeclarationKey],
        ctx: &EvalContext<'_>,
    ) -> Result<Json, ContractStateError> {
        let members = self
            .model
            .members_declaring(context)
            .ok_or(ContractStateError::Unspelled)?;
        self.refuse_other_models(reads, &members)?;
        let typing = self.typing();
        let object_record =
            |held: &StateObject| spelled(&encode::object_enc(&self.model, held, typing, &|_| None));
        let first_part: Vec<Json> = {
            let held = if members.populations.is_empty() {
                let mut all = state
                    .populations
                    .values()
                    .flat_map(|objects| objects.values());
                all.next()
                    .filter(|_| all.next().is_none())
                    .map(|held| &**held)
            } else {
                object.and_then(|object| Self::state_object(state, object))
            };
            match held {
                Some(held) => object_record(held)?
                    .get("fields")
                    .and_then(Json::as_array)
                    .cloned()
                    .ok_or(ContractStateError::Unspelled)?,
                None => Vec::new(),
            }
        };
        let mut fields = first_part;
        for population in &members.populations {
            let mut entries = Vec::new();
            if let Some(objects) = state.populations.get(&population.key) {
                for (identity, held) in objects.iter() {
                    let reference = self
                        .model
                        .object_reference(
                            &held.type_identity,
                            identity,
                            ctx.bounds(),
                            ctx.builder(),
                        )
                        .map_err(unspelled)?;
                    entries.push((
                        encode::reference_enc(&reference),
                        encode::object_enc(&self.model, held, typing, &|_| None),
                    ));
                }
            }
            fields.push(field(
                population_name(&population.key).as_str(),
                spelled(&encode::map_enc(entries))?,
            ));
        }
        for relationship in &members.relationships {
            let mut links = Vec::new();
            if let Some(extent) = state
                .extents
                .iter()
                .find(|extent| &extent.relationship == relationship)
            {
                for instance in &extent.instances {
                    let mut link = vec![
                        field("source", spelled(&encode::reference_enc(&instance.source))?),
                        field("target", spelled(&encode::reference_enc(&instance.target))?),
                    ];
                    for (name, position) in [
                        ("source_position", instance.positions.source),
                        ("target_position", instance.positions.target),
                    ] {
                        if let Some(position) = position {
                            link.push(field(
                                name,
                                json!({"type": "integer", "value": position.to_string()}),
                            ));
                        }
                    }
                    let record = json!({
                        "type": "record",
                        "name": encode::declaration_identity_text(relationship)
                            .ok_or(ContractStateError::Unspelled)?,
                        "fields": link,
                    });
                    links.push((canonical_text(&record)?, record));
                }
            }
            links.sort_by(|left, right| left.0.cmp(&right.0));
            links.dedup_by(|later, earlier| later.0 == earlier.0);
            fields.push(field(
                &encode::declaration_identity_text(relationship)
                    .ok_or(ContractStateError::Unspelled)?,
                json!({
                    "type": "set",
                    "elements": links.into_iter().map(|(_, link)| link).collect::<Vec<_>>(),
                }),
            ));
        }
        Ok(json!({
            "type": "record",
            "name": encode::declaration_identity_text(context)
                .ok_or(ContractStateError::Unspelled)?,
            "fields": fields,
        }))
    }

    /// FSpec FR-485 "State record": the populations the item whose claim is
    /// `claim` reads, the populations its requirement record references (a
    /// clause, bound frame or step relation ranging over them by a
    /// quantifier, `allInstances` or `reaches`). Where the system holds no
    /// source package, or the claim no record, to read them from, every
    /// population the system holds: an unknown read set is never taken to
    /// read less than it may.
    ///
    /// # Errors
    ///
    /// [`ContractStateError::Unspelled`] when the record references a
    /// declaration the package does not hold; [`ContractStateError::Stopped`]
    /// when the kernel stops resolving a claim under `ctx`.
    #[implements("FSpec-FR-485-AC-20")]
    #[implements("FR-940-AC-28")]
    pub fn contract_item_reads(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<DeclarationKey>, ContractStateError> {
        let Some(package) = self.input.source else {
            let Some(owner) = self.input.package_owner() else {
                return Err(ContractStateError::Unspelled);
            };
            let package = owner.package();
            let mut row = None;
            for candidate in package.package().requirement_items() {
                if candidate.kind == filament_contract_model::CapabilityKind::OperationContract
                    && candidate.occurrence.role.as_wire() == claim.origin().role().as_str()
                    && candidate.occurrence.ordinal == claim.origin().ordinal()
                    && package
                        .node_key(&candidate.claim, ctx.bounds(), ctx.builder())?
                        .as_ref()
                        == Some(claim.node())
                {
                    row = Some(candidate);
                    break;
                }
            }
            let Some(row) = row else {
                return Ok(self.held_populations());
            };
            let Some(filament_contract_model::RequirementRecord::OperationContract(record)) =
                &row.record
            else {
                return Err(ContractStateError::Unspelled);
            };
            let populations = record
                .populations
                .iter()
                .map(|population| {
                    self.input
                        .contract_population(&population.member_type, population.ordinal)
                        .ok_or(ContractStateError::Unspelled)
                })
                .collect::<Result<std::collections::BTreeSet<_>, _>>()?;
            return Ok(populations.into_iter().collect());
        };
        match package.checked().claim_populations(claim) {
            None => Ok(self.held_populations()),
            Some(Err(_)) => Err(ContractStateError::Unspelled),
            Some(Ok(populations)) => Ok(populations.iter().cloned().collect()),
        }
    }

    /// [`Self::contract_item_reads`] of the claim of the state clause whose
    /// identity is `clause`.
    ///
    /// # Errors
    ///
    /// As [`Self::contract_item_reads`].
    #[implements("FR-940-AC-28")]
    pub fn contract_clause_reads(
        &self,
        clause: &filament_exact::NodeKey,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<DeclarationKey>, ContractStateError> {
        let claim = self
            .input
            .state_clauses
            .iter()
            .find(|checked| checked.identity == *clause)
            .map(|checked| {
                filament_semantic_value::provenance::OccurrenceKey::new(
                    checked.identity.clone(),
                    checked.claim.clone(),
                )
            });
        match claim {
            Some(claim) => self.contract_item_reads(&claim, ctx),
            None => Ok(self.held_populations()),
        }
    }

    /// Every population this system holds.
    fn held_populations(&self) -> Vec<DeclarationKey> {
        self.populations
            .iter()
            .map(|population| population.key.clone())
            .collect()
    }

    /// FSpec FR-485-AC-20: an item that reads a population of another model
    /// than the context's is not carried, whatever the state lists. A
    /// population of another model the item does not read is not a member of
    /// the record and is not written.
    fn refuse_other_models(
        &self,
        reads: &[DeclarationKey],
        members: &StateModelMembers,
    ) -> Result<(), ContractStateError> {
        let held = |key: &DeclarationKey| {
            members
                .populations
                .iter()
                .any(|population| &population.key == key)
        };
        let mut read: Vec<&DeclarationKey> = reads.iter().filter(|key| !held(key)).collect();
        read.sort();
        // Every other model the item reads, once each, in ascending
        // declaration key: the one cause names every other model.
        let mut others: Vec<String> = Vec::new();
        for key in read {
            let name = self
                .model
                .model_name_declaring(key)
                .unwrap_or_else(|| key.package.clone());
            if !others.contains(&name) {
                others.push(name);
            }
        }
        if others.is_empty() {
            return Ok(());
        }
        Err(ContractStateError::OtherModel {
            context: members.name.clone(),
            others,
        })
    }
}

/// The RFC 8785 bytes of `value`, the order FR-181 gives set elements.
fn canonical_text(value: &Json) -> Result<Vec<u8>, ContractStateError> {
    filament_canonical::to_vec(value, filament_canonical::Limits::new(u64::MAX))
        .map_err(|_| ContractStateError::Unspelled)
}

/// A kernel stop met while reading a record, kept as the restore's stop.
fn stopped(stop: filament_exact::Stop) -> ModelRestoreError {
    ModelRestoreError::Key(super::ModelKeyError::from(stop))
}

fn stopped_record(record: fsl_foundation::stop_record::StopRecord) -> ModelRestoreError {
    ModelRestoreError::Key(super::ModelKeyError::Stopped(record))
}

/// An admission failure met while restoring a record: a stop stays the stop;
/// any other failure is a malformed record.
fn restore_admission(failure: AdmissionFailure) -> ModelRestoreError {
    match failure {
        AdmissionFailure::Stopped(stop) => super::ModelKeyError::from(stop).into(),
        AdmissionFailure::Recorded(record) => stopped_record(record),
        _ => malformed_contract_state(),
    }
}

/// One population of a model as a reader of its state records knows it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PopulationShape {
    /// The population's name.
    pub name: String,
    /// The declaration-key text of each object type the population covers: its
    /// declared member types and their subtypes.
    pub covers: Vec<String>,
    /// The most objects the population holds, when it has a maximum.
    pub maximum: Option<u64>,
}

/// One object type a reader of state records knows.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObjectShape {
    /// The type's declaration-key text.
    pub name: String,
    /// The type's field names, in declared order.
    pub fields: Vec<String>,
}

/// What a reader derives from the item and the checked package to read a state
/// record (FSpec FR-485 "Replay"): the record's name and its `T` members.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StateRecordShape {
    /// The declaration-key text of the context.
    pub context: String,
    /// The populations of the context model, in population declaration order.
    pub populations: Vec<PopulationShape>,
    /// The name of each relationship, in ascending declaration key.
    pub relationships: Vec<String>,
    /// Every object type the reader knows.
    pub types: Vec<ObjectShape>,
}

impl<'a> ModelSystem<'a> {
    /// The shape of the state records of an execution whose context is the
    /// type `context`, conformance decided under `ctx`; `Ok(None)` when the
    /// context or a member has no canonical form.
    ///
    /// # Errors
    ///
    /// The kernel stop of a conformance walk.
    pub fn contract_state_shape(
        &self,
        context: &DeclarationKey,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<StateRecordShape>, Stop> {
        let Some(members) = self.model.members_declaring(context) else {
            return Ok(None);
        };
        let types: Option<Vec<ObjectShape>> = self
            .fields
            .iter()
            .map(|(key, fields)| {
                Some(ObjectShape {
                    name: encode::declaration_identity_text(key)?,
                    fields: fields.iter().map(|field| field.name.clone()).collect(),
                })
            })
            .collect::<Option<_>>();
        let Some(types) = types else {
            return Ok(None);
        };
        let mut populations = Vec::new();
        for population in &members.populations {
            let mut covers = Vec::new();
            for candidate in self.fields.keys() {
                let mut covered = false;
                for member in &population.member_types {
                    if let (Some(object), Some(ancestor)) = (
                        self.model.type_identity(candidate),
                        self.model.type_identity(member),
                    ) {
                        if self.conforms(&object, &ancestor, ctx)? {
                            covered = true;
                            break;
                        }
                    }
                }
                if !covered {
                    continue;
                }
                let Some(name) = encode::declaration_identity_text(candidate) else {
                    return Ok(None);
                };
                covers.push(name);
            }
            populations.push(PopulationShape {
                name: population_name(&population.key).as_str().to_owned(),
                covers,
                maximum: self
                    .universes
                    .get(&population.key)
                    .and_then(|universe| u64::try_from(universe.len()).ok()),
            });
        }
        let (Some(context), Some(relationships)) = (
            encode::declaration_identity_text(context),
            members
                .relationships
                .iter()
                .map(encode::declaration_identity_text)
                .collect::<Option<Vec<_>>>(),
        ) else {
            return Ok(None);
        };
        Ok(Some(StateRecordShape {
            context,
            populations,
            relationships,
            types,
        }))
    }
}

/// One link of a relationship member, as the strict reader reads it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReadLink {
    /// The FR-181 `reference` of the link's source.
    pub source: Json,
    /// The FR-181 `reference` of the link's target.
    pub target: Json,
    /// The source's position, for an end the relationship declares ordered.
    pub source_position: Option<u64>,
    /// The target's position, for an end the relationship declares ordered.
    pub target_position: Option<u64>,
}

/// A state record read under the rules of FSpec FR-485-AC-19: what the strict
/// reader gives and [`ModelSystem::contract_state_of_record`] decodes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReadStateRecord {
    /// The context object's fields: every entry before the members.
    pub first_part: Vec<Json>,
    /// The references of each population's objects with their records, in
    /// population declaration order.
    pub populations: Vec<Vec<(Json, Json)>>,
    /// The links of each relationship, in ascending declaration key.
    pub links: Vec<Vec<ReadLink>>,
}

/// An admitted FR-485 root kept outside the model's population state.
pub struct ContractRootObservation {
    pub(super) receiver: ObjectReference,
    pub(super) observation: fsl_semantics::model::observation::Observation,
    pub(super) context: DeclarationKey,
    pub(super) bounds_hold: bool,
}

impl ContractRootObservation {
    /// The private evaluator binding for the root's `self`.
    pub fn receiver(&self) -> &ObjectReference {
        &self.receiver
    }

    /// Move the root's admitted observation into the checked invocation.
    pub fn into_observation(self) -> fsl_semantics::model::observation::Observation {
        self.observation
    }
}

impl<'a> ModelSystem<'a> {
    /// The object an FR-181 `reference` of a state record names, its identity
    /// read back from the hexadecimal FR-181-AC-21 spells it in, its
    /// identities admitted under `bounds` and `storage`. `Ok(None)` when the
    /// record names no reference.
    ///
    /// # Errors
    /// The kernel stop that ended admitting the reference's identities.
    pub fn contract_reference_of(
        &self,
        reference: &Json,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<ObjectReference>, filament_exact::Stop> {
        let mut reference = reference.clone();
        if unspell_references(&mut reference).is_err() {
            return Ok(None);
        }
        let Some(text) = canonical_text(&reference)
            .ok()
            .and_then(|bytes| String::from_utf8(bytes).ok())
        else {
            return Ok(None);
        };
        encode::parse_reference(&text, bounds, storage)
    }

    /// FSpec FR-485 "Replay": the typed values of the recorded `arguments`
    /// of the operation `name` that `declaring` declares, each
    /// `(parameter declaration identity text, FR-181 typed value)`. `None`
    /// when the parameters are not the operation's, in declaration order,
    /// or a value is not one of its parameter's declared type.
    ///
    /// # Errors
    /// The kernel stop that ended restoring a value under `ctx`.
    #[implements("FSpec-FR-485-AC-18")]
    pub fn contract_arguments_of(
        &self,
        declaring: &EffectiveId,
        name: &str,
        arguments: &[(&str, &Json)],
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Vec<filament_exact::Value>>, ContractStateError> {
        let Some(identities) = self.operation_parameter_identities(declaring, name) else {
            return Ok(None);
        };
        let Some(application) =
            self.applications.values().flatten().find(|application| {
                &application.declaring == declaring && application.name == name
            })
        else {
            return Ok(None);
        };
        let parameters = application.declaration.parameters();
        if identities.len() != arguments.len() || parameters.len() != arguments.len() {
            return Ok(None);
        }
        let mut values = Vec::new();
        values
            .try_reserve(arguments.len())
            .map_err(|_| ContractStateError::Allocation {
                requested_bytes: arguments.len().saturating_mul(size_of::<Value>()),
            })?;
        for ((identity, (_, value_type)), (parameter, value)) in
            identities.iter().zip(parameters).zip(arguments)
        {
            if identity != parameter {
                return Ok(None);
            }
            match self.contract_value_of(value, value_type, ctx) {
                Ok(value) => values.push(value),
                Err(ModelRestoreError::Key(super::ModelKeyError::Stopped(stop))) => {
                    return Err(ContractStateError::Stopped(stop))
                }
                Err(_) => return Ok(None),
            }
        }
        Ok(Some(values))
    }

    /// Restore one FR-485 image value at its checked declaration type, polling
    /// the route's cancellation throughout the typed walk.
    ///
    /// # Errors
    /// The existing typed-value refusal, resource stop or cancellation.
    #[implements("FSpec-FR-485-AC-18")]
    pub fn contract_value_of(
        &self,
        value: &Json,
        expected: &ValueType,
        ctx: &EvalContext<'_>,
    ) -> Result<Value, ModelRestoreError> {
        ctx.bounds().poll().map_err(stopped)?;
        let mut value = value.clone();
        unspell_references(&mut value).map_err(|_| malformed_contract_state())?;
        ctx.bounds().poll().map_err(stopped)?;
        self.restore_typed_value(&value, expected, ctx)
    }

    /// Admit the fields before the relationship members of an FR-485
    /// state record with no population. The internal receiver key never
    /// names a population member and is absent from replay evidence.
    ///
    /// # Errors
    /// The original typed-value refusal, or malformed root fields.
    #[implements("FSpec-FR-485-AC-16", "FSpec-FR-485-AC-18")]
    pub fn contract_root_observation(
        &self,
        state: &ModelState,
        context: &DeclarationKey,
        fields: &[Json],
        ctx: &EvalContext<'_>,
        mut refused_field: impl FnMut(&str),
    ) -> Result<ContractRootObservation, ModelRestoreError> {
        use filament_exact::FieldValue;
        use filament_semantic_value::object_closure::ObjectClosure;
        use fsl_semantics::model::object_environment::ObjectEnvironment;

        if !state.populations.is_empty()
            || self.model.is_abstract(context)
            || !self
                .model
                .members_declaring(context)
                .is_some_and(|members| members.populations.is_empty())
        {
            return Err(malformed_contract_state());
        }
        let declared = self
            .fields_of(context)
            .ok_or_else(malformed_contract_state)?;
        if fields.len() != declared.len() {
            if let Some(missing) = declared.get(fields.len()) {
                refused_field(&missing.name);
            }
            return Err(malformed_contract_state());
        }
        let mut bounds_hold = true;
        let mut slots = Vec::with_capacity(declared.len());
        for (row, field) in fields.iter().zip(declared) {
            ctx.bounds().poll().map_err(stopped)?;
            let value = row
                .get("value")
                .filter(|_| row.get("name").and_then(Json::as_str) == Some(&field.name))
                .ok_or_else(|| {
                    refused_field(&field.name);
                    malformed_contract_state()
                })?;
            let slot = if value.is_null() && field.optional {
                FieldValue::Absent
            } else {
                let value = self
                    .contract_value_of(value, &field.value_type, ctx)
                    .inspect_err(|_| refused_field(&field.name))?;
                for bound in self
                    .member_bounds
                    .iter()
                    .filter(|bound| bound.member == field.key)
                {
                    if bound
                        .violation(&value, self.types, ctx.bounds(), ctx.builder())
                        .map_err(stopped)?
                        .is_some()
                    {
                        bounds_hold = false;
                        break;
                    }
                }
                FieldValue::Present(value)
            };
            slots.push((field.name.as_str(), slot));
        }
        let receiver = self
            .model
            .object_reference(
                context,
                "$contract-replay-root",
                ctx.bounds(),
                ctx.builder(),
            )
            .map_err(restore_admission)?;
        let closure = ObjectClosure::new(
            self.types,
            [(receiver.clone(), slots)],
            &[],
            ctx.bounds(),
            ctx.builder(),
        )
        .map_err(|failure| match failure {
            filament_semantic_value::object_closure::ObjectClosureError::Stopped(stop) => {
                stopped(stop)
            }
            _ => malformed_contract_state(),
        })?;
        let original = self
            .model
            .observation(state, super::state_document(), ctx.bounds(), ctx.builder())
            .map_err(restore_admission)?;
        let mut environment = ObjectEnvironment::new(closure);
        if let Some(extents) = original.environment.extents() {
            environment = environment.with_extents(extents.clone());
        }
        Ok(ContractRootObservation {
            receiver,
            observation: fsl_semantics::model::observation::Observation {
                environment,
                ..original
            },
            context: context.clone(),
            bounds_hold,
        })
    }

    /// FSpec FR-485 "Replay": the model state the members of `read` hold,
    /// for an execution whose context is the type `context`. Each population
    /// holds exactly the objects of its map, each with the fields of its
    /// record, and each relationship exactly the links of its extent, listed
    /// complete. The context object's fields are not read here: they are the
    /// record of one entry of a population map.
    ///
    /// # Errors
    ///
    /// [`ModelRestoreError`] when `read` does not have the members of
    /// the context model, a reference names no object type of the model or
    /// a key outside its population's universe, a field value is not a value
    /// of its declared type, or the state does not admit.
    #[implements("FSpec-FR-485-AC-18")]
    pub fn contract_state_of_record(
        &self,
        read: &ReadStateRecord,
        context: &DeclarationKey,
        ctx: &EvalContext<'_>,
    ) -> Result<ModelState, ModelRestoreError> {
        self.contract_state_of_record_with(read, context, ctx, |_| {})
    }

    /// Restore a record with the strict reader, reporting the declared field
    /// name if a field value is refused, and polling the route's cancellation
    /// throughout every typed field walk.
    ///
    /// # Errors
    /// As with [`Self::contract_state_of_record`], including cancellation.
    #[implements("FSpec-FR-485-AC-18")]
    pub fn contract_state_of_record_with(
        &self,
        read: &ReadStateRecord,
        context: &DeclarationKey,
        ctx: &EvalContext<'_>,
        mut refused_field: impl FnMut(&str),
    ) -> Result<ModelState, ModelRestoreError> {
        use filament_semantic_value::relationship_extent::{
            RelationshipExtent, RelationshipInstance, RelationshipPositions,
        };
        use std::collections::BTreeMap;
        use std::sync::Arc;
        ctx.bounds().poll().map_err(stopped)?;
        let members = self
            .model
            .members_declaring(context)
            .ok_or_else(malformed_contract_state)?;
        if read.populations.len() != members.populations.len()
            || read.links.len() != members.relationships.len()
        {
            return Err(malformed_contract_state());
        }
        let mut populations = BTreeMap::new();
        for (population, entries) in members.populations.iter().zip(&read.populations) {
            let universe = self.universes.get(&population.key);
            let mut objects = BTreeMap::new();
            for (key, record) in entries {
                ctx.bounds().poll().map_err(stopped)?;
                let reference = self
                    .contract_reference_of(key, ctx.bounds(), ctx.builder())
                    .map_err(stopped)?
                    .ok_or_else(malformed_contract_state)?;
                let object_type = self
                    .model
                    .type_key(reference.object_type().clone())
                    .ok_or_else(malformed_contract_state)?
                    .clone();
                let identity = reference.object().as_str();
                let named = match self.model.object_reference(
                    &object_type,
                    identity,
                    ctx.bounds(),
                    ctx.builder(),
                ) {
                    Ok(named) => Some(named),
                    Err(AdmissionFailure::Stopped(stop)) => {
                        return Err(super::ModelKeyError::from(stop).into())
                    }
                    Err(_) => None,
                };
                if named.as_ref() != Some(&reference)
                    || self.model.is_abstract(&object_type)
                    || universe.is_some_and(|keys| !keys.iter().any(|key| key == identity))
                {
                    return Err(malformed_contract_state());
                }
                let declared = self
                    .fields
                    .get(&object_type)
                    .ok_or_else(malformed_contract_state)?;
                let rows = record
                    .get("fields")
                    .and_then(Json::as_array)
                    .filter(|rows| rows.len() == declared.len())
                    .ok_or_else(malformed_contract_state)?;
                let mut fields = BTreeMap::new();
                for (row, field) in rows.iter().zip(declared.iter()) {
                    if row.get("name").and_then(Json::as_str) != Some(field.name.as_str()) {
                        return Err(malformed_contract_state());
                    }
                    let value = row.get("value").ok_or_else(malformed_contract_state)?;
                    if value.is_null() && field.optional {
                        continue;
                    }
                    let value = self
                        .contract_value_of(value, &field.value_type, ctx)
                        .inspect_err(|_| refused_field(&field.name))?;
                    fields.insert(
                        field.key.clone(),
                        StorageBox::admitted(value, ctx.bounds(), ctx.builder())
                            .map_err(stopped)?,
                    );
                }
                let held = Arc::new(StateObject {
                    type_identity: object_type,
                    fields,
                });
                if objects.insert(Arc::<str>::from(identity), held).is_some() {
                    return Err(malformed_contract_state());
                }
            }
            populations.insert(population.key.clone(), Arc::new(objects));
        }
        let mut extents = Vec::with_capacity(members.relationships.len());
        for (relationship, links) in members.relationships.iter().zip(&read.links) {
            let mut instances = Vec::with_capacity(links.len());
            for link in links {
                instances.push(RelationshipInstance {
                    source: self
                        .contract_reference_of(&link.source, ctx.bounds(), ctx.builder())
                        .map_err(stopped)?
                        .ok_or_else(malformed_contract_state)?,
                    target: self
                        .contract_reference_of(&link.target, ctx.bounds(), ctx.builder())
                        .map_err(stopped)?
                        .ok_or_else(malformed_contract_state)?,
                    positions: RelationshipPositions {
                        source: link.source_position,
                        target: link.target_position,
                    },
                });
            }
            extents.push(RelationshipExtent {
                relationship: relationship.clone(),
                complete: true,
                instances,
            });
        }
        let state = ModelState {
            populations,
            extents,
        };
        ctx.bounds().poll().map_err(stopped)?;
        self.model
            .observation(&state, super::state_document(), ctx.bounds(), ctx.builder())
            .map_err(restore_admission)?;
        Ok(state)
    }
}

/// FSpec FR-181-AC-21: respell every `reference` of `value` with its identity
/// as the lowercase hexadecimal of the identity's UTF-8 bytes, then put each
/// `map` entry and `set` element back in RFC 8785 byte order of the new
/// spelling.
///
/// # Errors
///
/// [`ContractStateError::Unspelled`] when a respelled member has no canonical
/// form.
pub fn respell_references(value: &mut Json) -> Result<(), ContractStateError> {
    rewrite_references(value, &|identity| {
        Some(identity.bytes().map(|byte| format!("{byte:02x}")).collect())
    })
}

/// The inverse of [`respell_references`]: every `reference` identity of
/// `value` read back from the lowercase hexadecimal of its UTF-8 bytes.
///
/// # Errors
///
/// [`ContractStateError::Unspelled`] when an identity is not the lowercase
/// hexadecimal of a UTF-8 text.
fn unspell_references(value: &mut Json) -> Result<(), ContractStateError> {
    rewrite_references(value, &|spelled| {
        let (pairs, rest) = spelled.as_bytes().as_chunks::<2>();
        if !rest.is_empty() {
            return None;
        }
        let bytes = pairs
            .iter()
            .map(|pair| {
                let digit = |byte: u8| match byte {
                    b'0'..=b'9' => Some(byte - b'0'),
                    b'a'..=b'f' => Some(byte - b'a' + 10),
                    _ => None,
                };
                Some(digit(pair[0])? * 16 + digit(pair[1])?)
            })
            .collect::<Option<Vec<u8>>>()?;
        String::from_utf8(bytes).ok()
    })
}

/// Rewrite every `reference` identity of `value` by `identity`, then put each
/// `map` entry and `set` element back in RFC 8785 byte order.
fn rewrite_references(
    value: &mut Json,
    identity: &dyn Fn(&str) -> Option<String>,
) -> Result<(), ContractStateError> {
    // The walk keeps its own work on a heap stack, so a value of any depth
    // costs heap and never thread stack (ADR-030). A container waits on the
    // task stack for its children, which are taken out of it.
    enum Shape {
        Object(Vec<String>),
        Array(usize),
    }
    enum Task {
        Enter(Json),
        Finish(Shape),
    }
    let mut tasks = vec![Task::Enter(std::mem::take(value))];
    let mut results: Vec<Json> = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Enter(Json::Object(object)) => {
                let (names, members): (Vec<String>, Vec<Json>) = object.into_iter().unzip();
                tasks.push(Task::Finish(Shape::Object(names)));
                tasks.extend(members.into_iter().rev().map(Task::Enter));
            }
            Task::Enter(Json::Array(items)) => {
                tasks.push(Task::Finish(Shape::Array(items.len())));
                tasks.extend(items.into_iter().rev().map(Task::Enter));
            }
            Task::Enter(scalar) => results.push(scalar),
            Task::Finish(shape) => {
                let count = match &shape {
                    Shape::Object(names) => names.len(),
                    Shape::Array(count) => *count,
                };
                let children = results.split_off(results.len().saturating_sub(count));
                let mut rebuilt = match shape {
                    Shape::Object(names) => Json::Object(names.into_iter().zip(children).collect()),
                    Shape::Array(_) => Json::Array(children),
                };
                if let Json::Object(members) = &mut rebuilt {
                    match members.get("type").and_then(Json::as_str) {
                        Some("reference") => {
                            if let Some(Json::String(spelled)) = members.get_mut("identity") {
                                *spelled =
                                    identity(spelled).ok_or(ContractStateError::Unspelled)?;
                            }
                        }
                        Some("map") => sort_by_canonical(members.get_mut("entries"), "key")?,
                        Some("set") => sort_by_canonical(members.get_mut("elements"), "")?,
                        _ => {}
                    }
                }
                results.push(rebuilt);
            }
        }
    }
    *value = results.pop().ok_or(ContractStateError::Unspelled)?;
    Ok(())
}

/// Order `items` by the RFC 8785 bytes of the member `by` of each, or of the
/// item itself when `by` is empty.
fn sort_by_canonical(items: Option<&mut Json>, by: &str) -> Result<(), ContractStateError> {
    let Some(Json::Array(items)) = items else {
        return Ok(());
    };
    let mut keyed = Vec::with_capacity(items.len());
    for item in items.drain(..) {
        let key = if by.is_empty() {
            canonical_text(&item)?
        } else {
            canonical_text(item.get(by).unwrap_or(&Json::Null))?
        };
        keyed.push((key, item));
    }
    keyed.sort_by(|left, right| left.0.cmp(&right.0));
    keyed.dedup_by(|later, earlier| later.0 == earlier.0 && by.is_empty());
    items.extend(keyed.into_iter().map(|(_, item)| item));
    Ok(())
}

/// Builds the stable malformed-record refusal for contract-state restoration.
fn malformed_contract_state() -> ModelRestoreError {
    ModelRestoreError::Malformed("contract state record")
}

#[cfg(test)]
mod tests {
    use super::respell_references;
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    /// FSpec FR-181-AC-21, ADR-030: a reference 100,000 levels deep is
    /// respelled as the hexadecimal of its identity on a 512 KiB stack.
    #[trace("FSpec-FR-181-AC-21")]
    #[test]
    fn respell_references_walks_a_deep_value_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut value = json!({"type": "reference", "identity": "ab"});
                for _ in 0..100_000 {
                    value = Value::Array(vec![value]);
                }
                respell_references(&mut value).expect("the deep value respells");
                let mut innermost = &value;
                while let Value::Array(items) = innermost {
                    innermost = &items[0];
                }
                assert_eq!(innermost["identity"], "6162");
                fsl_foundation::node_wire::discard_node_json(value);
            })
            .expect("the thread starts")
            .join()
            .expect("the walk does not overflow the stack");
    }

    /// FSpec FR-181-AC-21: a set is put back in byte order of the spelling.
    #[trace("FSpec-FR-181-AC-21")]
    #[test]
    fn a_set_of_references_is_ordered_by_its_respelling() {
        let mut value = json!({"type": "set", "elements": [
            {"type": "reference", "identity": "b"},
            {"type": "reference", "identity": "a"},
        ]});
        respell_references(&mut value).expect("respells");
        let order: Vec<&str> = value["elements"]
            .as_array()
            .expect("elements")
            .iter()
            .map(|element| element["identity"].as_str().expect("identity"))
            .collect();
        assert_eq!(order, ["61", "62"]);
    }
}
