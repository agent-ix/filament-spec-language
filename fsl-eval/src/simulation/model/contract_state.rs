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
use filament_exact::{EffectiveId, ObjectReference};
use fsl_semantics::model::state::{ModelState, StateModelMembers, StateObject};
use ix_trace_rs::implements;
use serde_json::{json, Value as Json};

use super::encode::{self, Enc};
use super::ModelSystem;

/// Why a state has no FR-485 record.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ContractStateError {
    /// The state lists a population or relationship of a model other than the
    /// context's, which this writer does not carry (FR-485-AC-20).
    OtherModel {
        /// The context model's name.
        context: String,
        /// The other model's name.
        other: String,
    },
    /// A declaration, object or value has no canonical form, or the context
    /// is declared by no selected model.
    Unspelled,
}

/// The local name of a population: the last path segment of its declaration
/// node (FR-485 "Population name").
pub fn population_name(population: &DeclarationKey) -> &str {
    population
        .node
        .rsplit('/')
        .next()
        .unwrap_or(population.node.as_str())
}

fn field(name: &str, value: Json) -> Json {
    json!({"name": name, "value": value})
}

fn spelled(enc: &Enc) -> Result<Json, ContractStateError> {
    encode::canonical_json(enc).ok_or(ContractStateError::Unspelled)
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
    /// [`ContractStateError::OtherModel`] when the state lists a population or
    /// relationship of another model; [`ContractStateError::Unspelled`] when
    /// a name, reference or value has no canonical form.
    #[implements("FR-485-AC-15")]
    #[implements("FR-485-AC-16")]
    #[implements("FR-485-AC-17")]
    #[implements("FR-485-AC-20")]
    pub fn contract_state_record(
        &self,
        state: &ModelState,
        context: &DeclarationKey,
        object: Option<&ObjectReference>,
    ) -> Result<Json, ContractStateError> {
        let members = self
            .model
            .members_declaring(context)
            .ok_or(ContractStateError::Unspelled)?;
        self.refuse_other_models(state, &members)?;
        let typing = self.typing();
        let object_record = |held: &StateObject| {
            spelled(&encode::object_enc(&self.model, held, typing, &|_| None))
        };
        let first_part: Vec<Json> = {
            let held = if members.populations.is_empty() {
                let mut all = state.populations.values().flat_map(|objects| objects.values());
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
                        .object_reference(&held.type_identity, identity)
                        .map_err(|_| ContractStateError::Unspelled)?;
                    entries.push((
                        encode::reference_enc(&reference),
                        encode::object_enc(&self.model, held, typing, &|_| None),
                    ));
                }
            }
            fields.push(field(
                population_name(&population.key),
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

    /// FSpec FR-485-AC-20: a state that lists a population or relationship of
    /// another model is not carried.
    fn refuse_other_models(
        &self,
        state: &ModelState,
        members: &StateModelMembers,
    ) -> Result<(), ContractStateError> {
        let held = |key: &DeclarationKey| {
            members.populations.iter().any(|population| &population.key == key)
                || members.relationships.iter().any(|relationship| relationship == key)
        };
        let stray = state
            .populations
            .keys()
            .chain(state.extents.iter().map(|extent| &extent.relationship))
            .find(|key| !held(key));
        match stray {
            None => Ok(()),
            Some(key) => Err(ContractStateError::OtherModel {
                context: members.name.clone(),
                other: self
                    .model
                    .model_name_declaring(key)
                    .unwrap_or_else(|| key.package.clone()),
            }),
        }
    }
}

/// The RFC 8785 bytes of `value`, the order FR-181 gives set elements.
fn canonical_text(value: &Json) -> Result<Vec<u8>, ContractStateError> {
    quire_canonical::to_vec(value, quire_canonical::Limits::new(u64::MAX))
        .map_err(|_| ContractStateError::Unspelled)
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
    /// type `context`.
    pub fn contract_state_shape(&self, context: &DeclarationKey) -> Option<StateRecordShape> {
        let members = self.model.members_declaring(context)?;
        let types: Vec<ObjectShape> = self
            .fields
            .iter()
            .map(|(key, fields)| {
                Some(ObjectShape {
                    name: encode::declaration_identity_text(key)?,
                    fields: fields.iter().map(|field| field.name.clone()).collect(),
                })
            })
            .collect::<Option<_>>()?;
        let populations = members
            .populations
            .iter()
            .map(|population| {
                let covers = self
                    .fields
                    .keys()
                    .filter(|candidate| {
                        population.member_types.iter().any(|member| {
                            match (
                                self.model.type_identity(candidate),
                                self.model.type_identity(member),
                            ) {
                                (Some(object), Some(ancestor)) => self.conforms(object, ancestor),
                                _ => false,
                            }
                        })
                    })
                    .map(encode::declaration_identity_text)
                    .collect::<Option<Vec<_>>>()?;
                Some(PopulationShape {
                    name: population_name(&population.key).to_owned(),
                    covers,
                    maximum: self
                        .universes
                        .get(&population.key)
                        .and_then(|universe| u64::try_from(universe.len()).ok()),
                })
            })
            .collect::<Option<Vec<_>>>()?;
        Some(StateRecordShape {
            context: encode::declaration_identity_text(context)?,
            populations,
            relationships: members
                .relationships
                .iter()
                .map(encode::declaration_identity_text)
                .collect::<Option<Vec<_>>>()?,
            types,
        })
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
    match value {
        Json::Array(items) => {
            for item in items {
                respell_references(item)?;
            }
        }
        Json::Object(members) => {
            for member in members.values_mut() {
                respell_references(member)?;
            }
            match members.get("type").and_then(Json::as_str) {
                Some("reference") => {
                    if let Some(Json::String(identity)) = members.get_mut("identity") {
                        *identity = identity
                            .bytes()
                            .map(|byte| format!("{byte:02x}"))
                            .collect();
                    }
                }
                Some("map") => sort_by_canonical(members.get_mut("entries"), "key")?,
                Some("set") => sort_by_canonical(members.get_mut("elements"), "")?,
                _ => {}
            }
        }
        _ => {}
    }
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
