// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-315: the view of a [`ModelSystem`] the SMT-LIB encoding reads. The
//! encoding declares one state copy per position, so it needs the subject's
//! objects and their fields, the initial states' field values, and each
//! object's operations with the `pre` and `post` clauses and frame that
//! apply to them, as data and not as a state to expand.

use std::collections::BTreeSet;

use filament_checked::key::DeclarationKey;
use filament_checked::model::operation::OperationKey;
use filament_checked::model::state_clause::CheckedStateClause;
use filament_checked::model::state_graph::CheckedStateGraphClaim;
use filament_exact::{Bounds, EffectiveId, ObjectReference, Stop, StorageBudget, Value, ValueType};
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_package_base::CheckedPackage;
use ix_trace_rs::implements;

use super::domain::Domain;
use super::encode::{reference_enc, value_enc, Typing};
use super::frames::text_limits;
use super::key_budget::{ModelKeyError, ModelKeyExpansionError};
use super::native_ir::{NativeClause, NativeIrExportError, NativeModelIr, NativeReferenceIdentity};
use super::{ClauseInfo, ModelSystem};
use crate::context::EvalContext;
use crate::simulation::ExpansionFailure;
use crate::smt::{LifecycleLocus, Refusal, SmtEncodingRefusal};

/// One declared field of a universe object.
#[derive(Debug)]
pub struct SymbolicField {
    /// The field's declaration key.
    pub key: DeclarationKey,
    /// The field's declared name.
    pub name: String,
    /// The field's declared type; an optional field's payload type.
    pub value_type: ValueType,
    /// Whether the field is declared `?`.
    pub optional: bool,
    /// The position of the field among the type's declared fields.
    pub declared: usize,
    /// The number of values of the field's finite domain (absent excluded);
    /// `None` for a field with no finite domain.
    pub domain_len: Option<u128>,
    /// The domain's values in FR-120's order, left empty when the domain
    /// holds more than [`MAX_FIELD_VALUES`].
    pub values: Vec<Value>,
}

/// The values of one parameter or result, in FR-120's order.
#[derive(Debug)]
pub enum ParameterValues {
    /// A finite domain within the encoding's limit.
    Values(Vec<Value>),
    /// A type with no finite domain.
    Unbounded,
    /// A finite domain with this many values, over the encoding's limit.
    TooMany(u128),
}

/// An operation's declared result.
#[derive(Debug)]
pub enum ResultValues {
    /// The operation declares no result.
    None,
    /// The result's domain.
    Declared(ParameterValues),
}

/// One operation that applies to an object, with the clauses that apply to
/// it as that object's operation.
pub struct SymbolicOperation<'a> {
    /// The declaration key of the operation's declaring object type.
    pub declaring: DeclarationKey,
    /// The operation's declared name.
    pub name: String,
    /// The text of the operation declaration's identity, which a transition
    /// of the operation carries (`ModelTransition::operation`).
    pub text: String,
    /// The declared parameters, in order.
    pub parameters: Vec<(String, ValueType)>,
    /// Each parameter's values in FR-120's domain order.
    pub domains: Vec<ParameterValues>,
    /// The operation's declared result and its values in FR-120's result
    /// order (ascending typed canonical bytes).
    pub result: ResultValues,
    /// The fields the frame lets the operation write on every object.
    pub modifies: BTreeSet<DeclarationKey>,
    /// The fields the frame lets the operation write on its receiver alone.
    pub receiver_modifies: BTreeSet<DeclarationKey>,
    /// The applicable `pre` clauses, in ascending name order.
    pub preconditions: Vec<&'a CheckedStateClause>,
    /// The applicable `post` clauses, in ascending name order.
    pub postconditions: Vec<&'a CheckedStateClause>,
    /// The declarations its argument values are encoded under.
    pub(crate) typing: Typing<'a>,
}

impl SymbolicOperation<'_> {
    /// Whether this is the checked operation key.
    pub fn matches_key(&self, key: &OperationKey) -> bool {
        self.declaring == key.declaring && self.name == key.operation.as_str()
    }

    /// The transition FR-120 gives this operation applied to `receiver` with
    /// `arguments`, one for each declared parameter.
    pub fn transition(
        &self,
        receiver: &ObjectReference,
        arguments: &[Value],
    ) -> Result<ModelTransition, SmtEncodingRefusal> {
        let broken = || SmtEncodingRefusal::fault("transition-identity-text");
        let receiver = reference_enc(receiver)
            .canonical_text(text_limits())
            .map_err(|_| broken())?;
        let arguments = arguments
            .iter()
            .map(|value| value_enc(value, self.typing).canonical_text(text_limits()))
            .collect::<Result<Vec<_>, _>>()
            .map_err(|_| broken())?;
        ModelTransition::new(self.text.clone(), Some(receiver), arguments, text_limits())
            .map_err(|_| broken())
    }
}

impl SymbolicOperation<'_> {
    /// Whether this is the operation `key` declares: its declaration text
    /// is the identity text of `key`, as FR-120 matches an abstract
    /// application to its operation.
    pub fn is(&self, key: &DeclarationKey) -> bool {
        super::encode::declaration_text(key, text_limits()).is_ok_and(|text| text == self.text)
    }

    /// The operation applied to `arguments` as a refusal names it:
    /// `receiver.name(a, b)`, without the receiver when `receiver` is `None`.
    /// An integer argument is spelled under the caller's `bounds` and
    /// `storage`.
    ///
    /// # Errors
    ///
    /// The kernel stop of spelling an integer argument.
    pub fn label(
        &self,
        receiver: Option<&str>,
        arguments: &[Value],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<String, Stop> {
        let texts = arguments
            .iter()
            .map(|value| match value {
                Value::Integer(integer) => integer
                    .to_decimal_text(bounds, storage)
                    .map(|text| text.as_str().to_owned()),
                Value::Boolean(boolean) => Ok(boolean.to_string()),
                Value::Enum(member) => Ok(format!("#{}", member.rank())),
                other => Ok(value_enc(other, self.typing)
                    .canonical_text(text_limits())
                    .unwrap_or_else(|_| "?".to_owned())),
            })
            .collect::<Result<Vec<String>, Stop>>()?;
        Ok(match receiver {
            Some(receiver) => format!("{receiver}.{}({})", self.name, texts.join(", ")),
            None => format!("{}({})", self.name, texts.join(", ")),
        })
    }
}

/// One object of the subject's universe.
pub struct SymbolicObject<'a> {
    /// The object's population.
    pub population: DeclarationKey,
    /// The object's key.
    pub key: String,
    /// The object's most-specific type's effective identity.
    pub type_id: EffectiveId,
    /// The object's most-specific type's declaration key.
    pub type_key: DeclarationKey,
    /// The object's reference.
    pub reference: ObjectReference,
    /// The type's fields in ascending name order.
    pub fields: Vec<SymbolicField>,
    /// The operations of the object's effective view, in ascending name
    /// order.
    pub operations: Vec<SymbolicOperation<'a>>,
}

/// The subject as the encoding reads it.
pub struct SymbolicSubject<'a> {
    /// The universe objects in ascending key order.
    pub objects: Vec<SymbolicObject<'a>>,
    /// For each initial state, for each object, the present value of each
    /// field in [`SymbolicObject::fields`] order; `None` for an absent field.
    pub initial: Vec<Vec<Vec<Option<Value>>>>,
    /// The package's type environment.
    pub types: &'a TypeEnvironment,
    /// The package.
    pub package: &'a CheckedPackage,
}

/// One checked Possible target bound to its exact receiver and the finite
/// action relation whose layout the target reads.
pub struct CheckedPossibleRelation {
    relation: NativeModelIr,
    target: NativeClause,
    receiver: ObjectReference,
}

impl CheckedPossibleRelation {
    /// Borrow the checked action relation and its target together.
    pub fn encoding(&self) -> (&NativeModelIr, &NativeClause) {
        (&self.relation, &self.target)
    }

    /// Move out the original checked binding for the settled witness.
    pub fn into_receiver(self) -> ObjectReference {
        self.receiver
    }
}

/// The most values an operation parameter's domain may hold.
const MAX_DOMAIN: u128 = 1 << 16;
/// The most values of a written field's domain kept for the candidates.
const MAX_FIELD_VALUES: u128 = 1 << 16;

impl<'a> ModelSystem<'a> {
    /// Bind a single-instance Possible target to this model's native action
    /// relation. The target and actions use the same checked field slots.
    /// A subject outside the fragment can use the ordinary exploration route.
    ///
    /// # Errors
    /// Propagate checked model-export failures and caller preparation stops.
    #[implements("FR-628-AC-6")]
    pub fn checked_possible_relation<E>(
        &self,
        claim: &CheckedStateGraphClaim,
        ctx: &EvalContext<'_>,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<Option<CheckedPossibleRelation>, NativeIrExportError<E>> {
        let Some(over) = claim.over() else {
            return Ok(None);
        };
        let declared = over.object();
        if self
            .identity_conflict(declared, ctx.bounds(), ctx.builder())
            .map_err(|stop| NativeIrExportError::Model(ExpansionFailure::from_stop(stop)))?
            .is_some()
        {
            return Ok(None);
        }
        let Ok(instances) = self.claim_instances(
            &ValueType::Reference(declared.clone()),
            ctx.bounds(),
            ctx.builder(),
        ) else {
            return Ok(None);
        };
        let [instance] = instances.as_slice() else {
            return Ok(None);
        };
        let Ok(Ok(reference)) =
            self.written_reference(declared.clone(), instance, ctx.bounds(), ctx.builder())
        else {
            return Ok(None);
        };
        let Some(relation) = self.native_model_ir(ctx, meter)? else {
            return Ok(None);
        };
        let [object] = relation.layout.objects.as_slice() else {
            return Ok(None);
        };
        let receiver = NativeReferenceIdentity { reference };
        if object.identity.population != instance.population
            || !object.contains_reference(&receiver)
        {
            return Ok(None);
        }
        let Some(target) = self.native_possible_target(claim, &relation.layout, ctx, meter)? else {
            return Ok(None);
        };
        Ok(Some(CheckedPossibleRelation {
            relation,
            target,
            receiver: receiver.reference,
        }))
    }

    /// The subject's universe objects, their operations and the initial
    /// states' values, for the SMT-LIB encoding (FR-315), each value copied
    /// and each domain enumerated under `ctx`.
    ///
    /// # Errors
    ///
    /// [`SmtEncodingRefusal`] when the subject has no initial state, when a
    /// universe object is not held at one type by every initial state, when
    /// two populations hold an object under one key, or when an operation
    /// creates or deletes objects; [`SmtEncodingRefusal::Stopped`] when the
    /// kernel stops a copy or a domain under `ctx`.
    pub fn symbolic(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<SymbolicSubject<'a>, SmtEncodingRefusal> {
        let package: &'a CheckedPackage = self
            .source_package()
            .ok_or_else(|| SmtEncodingRefusal::fault("smt-encoding-reads-source-forms"))?;
        let first = self.initial_base.first().ok_or(Refusal::NoInitialState)?;
        let mut rows: Vec<(DeclarationKey, String, DeclarationKey)> = Vec::new();
        for (population, objects) in &first.state().populations {
            for (key, object) in objects.iter() {
                reserve(&mut rows, 1)?;
                rows.push((
                    population.clone(),
                    key.to_string(),
                    object.type_identity.clone(),
                ));
            }
        }
        for (population, keys) in &self.universes {
            for key in keys {
                if !rows
                    .iter()
                    .any(|(held, held_key, _)| held == population && held_key == key)
                {
                    return Err(
                        Refusal::ObjectLifecycle(LifecycleLocus::Object(key.to_string())).into(),
                    );
                }
            }
        }
        for state in self.initial_states(ctx).map_err(construction)? {
            let mismatch = rows
                .iter()
                .find(|(population, key, type_key)| {
                    !state
                        .state()
                        .populations
                        .get(population)
                        .and_then(|objects| objects.get(key.as_str()))
                        .is_some_and(|object| &object.type_identity == type_key)
                })
                .map(|row| row.1.clone())
                .or_else(|| {
                    state
                        .state()
                        .populations
                        .iter()
                        .find_map(|(population, objects)| {
                            objects
                                .keys()
                                .find(|key| {
                                    !rows.iter().any(|(held, held_key, _)| {
                                        held == population && held_key.as_str() == key.as_ref()
                                    })
                                })
                                .map(|key| key.to_string())
                        })
                });
            if let Some(object) = mismatch {
                return Err(
                    Refusal::ObjectLifecycle(LifecycleLocus::Object(object.to_string())).into(),
                );
            }
        }
        rows.sort_by(|left, right| (&left.1, &left.0).cmp(&(&right.1, &right.0)));
        let mut references = Vec::new();
        let mut identified = Vec::new();
        reserve(&mut references, rows.len())?;
        reserve(&mut identified, rows.len())?;
        for (population, key, type_key) in &rows {
            let type_id = self
                .model
                .type_identity(type_key)
                .ok_or_else(|| SmtEncodingRefusal::fault("object-type-identity"))?;
            let reference = self
                .model
                .object_reference(type_key, key, ctx.bounds(), ctx.builder())
                .map_err(|failure| {
                    SmtEncodingRefusal::admission(failure, |_| {
                        SmtEncodingRefusal::fault("object-reference")
                    })
                })?;
            references.push(reference.clone());
            identified.push((population, key, type_key, type_id, reference));
        }

        let mut objects = Vec::new();
        reserve(&mut objects, identified.len())?;
        for (population, key, type_key, type_id, reference) in identified {
            let declared_fields = self
                .fields
                .get(type_key)
                .ok_or_else(|| SmtEncodingRefusal::fault("type-fields"))?;
            let mut fields: Vec<SymbolicField> = Vec::new();
            reserve(&mut fields, declared_fields.len())?;
            for (declared, field) in declared_fields.iter().enumerate() {
                let domain = self
                    .domain_with_clocks(&field.value_type, &references, ctx)
                    .map_err(construction)?;
                let domain_len = domain
                    .as_ref()
                    .map(|domain| domain.len(ctx))
                    .transpose()
                    .map_err(key_expansion)?;
                let values = match (&domain, domain_len) {
                    (Some(domain), Some(len)) if len <= MAX_FIELD_VALUES => {
                        enumerate(domain, len, ctx)?
                    }
                    _ => Vec::new(),
                };
                fields.push(SymbolicField {
                    key: field.key.clone(),
                    name: field.name.clone(),
                    value_type: field.value_type.checked_copy(ctx.bounds(), ctx.builder())?,
                    optional: field.optional,
                    declared,
                    domain_len,
                    values,
                });
            }
            fields.sort_by(|left, right| left.name.cmp(&right.name));
            let operations = self.symbolic_operations(type_id.clone(), &references, ctx)?;
            objects.push(SymbolicObject {
                population: population.clone(),
                key: key.clone(),
                type_id,
                type_key: type_key.clone(),
                reference,
                fields,
                operations,
            });
        }

        if let Some(pair) = rows.windows(2).find(|pair| pair[0].1 == pair[1].1) {
            return Err(Refusal::ConstantName {
                name: pair[0].1.clone(),
            }
            .into());
        }

        let states = self.initial_states(ctx).map_err(construction)?;
        let mut initial = Vec::new();
        reserve(&mut initial, states.len())?;
        for state in states {
            let mut by_object = Vec::new();
            reserve(&mut by_object, objects.len())?;
            for object in &objects {
                let held = state
                    .state()
                    .populations
                    .get(&object.population)
                    .and_then(|held| held.get(object.key.as_str()));
                let mut values = Vec::new();
                reserve(&mut values, object.fields.len())?;
                for field in &object.fields {
                    values.push(
                        held.and_then(|held| held.fields.get(&field.key))
                            .map(|value| value.checked_copy(ctx.bounds()))
                            .transpose()?,
                    );
                }
                by_object.push(values);
            }
            initial.push(by_object);
        }
        Ok(SymbolicSubject {
            objects,
            initial,
            types: self.types,
            package,
        })
    }

    fn symbolic_operations(
        &self,
        type_id: EffectiveId,
        references: &[ObjectReference],
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<SymbolicOperation<'a>>, SmtEncodingRefusal> {
        let package: &'a CheckedPackage = self
            .source_package()
            .ok_or_else(|| SmtEncodingRefusal::fault("smt-encoding-reads-source-forms"))?;
        let mut operations = Vec::new();
        for application in self.applications.get(&type_id).into_iter().flatten() {
            let effect = application.declaration.effect();
            let lifecycle = !effect.creates.is_empty()
                || !effect.deletes.is_empty()
                || effect.deletes_receiver
                || !effect.deletes_arguments.is_empty();
            if lifecycle {
                return Err(Refusal::ObjectLifecycle(LifecycleLocus::Operation(
                    application.name.clone(),
                ))
                .into());
            }
            let declared = application.declaration.parameters();
            let mut parameters = Vec::new();
            reserve(&mut parameters, declared.len())?;
            for (name, value_type) in declared {
                parameters.push((
                    name.clone(),
                    value_type.checked_copy(ctx.bounds(), ctx.builder())?,
                ));
            }
            let ordered =
                |domain: Domain, order: bool| -> Result<ParameterValues, SmtEncodingRefusal> {
                    let len = domain.len(ctx).map_err(key_expansion)?;
                    if len > MAX_DOMAIN {
                        return Ok(ParameterValues::TooMany(len));
                    }
                    let mut values = enumerate(&domain, len, ctx)?;
                    if order {
                        let mut keyed = Vec::new();
                        reserve(&mut keyed, values.len())?;
                        for value in values {
                            let bytes = filament_canonical::to_vec(
                                &value_enc(&value, self.typing()),
                                text_limits(),
                            )
                            .map_err(|_| SmtEncodingRefusal::fault("result-canonical-bytes"))?;
                            keyed.push((bytes, value));
                        }
                        keyed.sort_by(|left, right| left.0.cmp(&right.0));
                        values = keyed.into_iter().map(|(_, value)| value).collect();
                    }
                    Ok(ParameterValues::Values(values))
                };
            let mut domains = Vec::new();
            reserve(&mut domains, parameters.len())?;
            for (position, (_, value_type)) in parameters.iter().enumerate() {
                domains.push(
                    match self.probabilistic.support(
                        application.declaring.clone(),
                        &application.name,
                        position,
                    ) {
                        Some(support) => {
                            let mut values = Vec::new();
                            reserve(&mut values, support.items.len())?;
                            for item in &support.items {
                                values.push(item.value.checked_copy(ctx.bounds())?);
                            }
                            ParameterValues::Values(values)
                        }
                        None => match self
                            .domain_with_clocks(value_type, references, ctx)
                            .map_err(construction)?
                        {
                            Some(domain) => ordered(domain, false)?,
                            None => match self
                                .map_size_with_clocks(value_type, references, ctx)
                                .map_err(construction)?
                            {
                                Some(size) if size > MAX_DOMAIN => ParameterValues::TooMany(size),
                                _ => ParameterValues::Unbounded,
                            },
                        },
                    },
                );
            }
            let result = match application.declaration.result() {
                None => ResultValues::None,
                Some(result_type) => ResultValues::Declared(
                    match self
                        .domain_with_clocks(result_type, references, ctx)
                        .map_err(construction)?
                    {
                        Some(domain) => ordered(domain, true)?,
                        None => match self
                            .map_size_with_clocks(result_type, references, ctx)
                            .map_err(construction)?
                        {
                            Some(size) if size > MAX_DOMAIN => ParameterValues::TooMany(size),
                            _ => ParameterValues::Unbounded,
                        },
                    },
                ),
            };
            let applicable = |group: &[ClauseInfo]| {
                let mut clauses: Vec<&'a CheckedStateClause> = Vec::new();
                for clause in group {
                    let owned = clause.operation.as_ref().is_some_and(|(owner, name)| {
                        *owner == application.declaring && *name == application.name
                    });
                    if !owned
                        || !self.types.conforms(
                            &type_id,
                            &clause.context,
                            ctx.bounds(),
                            ctx.builder(),
                        )?
                    {
                        continue;
                    }
                    reserve(&mut clauses, 1)?;
                    clauses.push(
                        package
                            .checked()
                            .state_clause(&clause.name)
                            .ok_or_else(|| SmtEncodingRefusal::fault("clause-resolves"))?,
                    );
                }
                Ok::<_, SmtEncodingRefusal>(clauses)
            };
            reserve(&mut operations, 1)?;
            operations.push(SymbolicOperation {
                declaring: DeclarationKey {
                    package: application.declaring.original().package().to_owned(),
                    node: application.declaring.original().node().to_owned(),
                },
                name: application.name.clone(),
                text: application.text.clone(),
                parameters,
                domains,
                result,
                modifies: effect.modifies.iter().cloned().collect(),
                receiver_modifies: effect.receiver_modifies.iter().cloned().collect(),
                preconditions: applicable(&self.clauses.preconditions)?,
                postconditions: applicable(&self.clauses.postconditions)?,
                typing: self.value_typing(),
            });
        }
        Ok(operations)
    }
}

/// The first `len` values of `domain` in its order, each built under `ctx`.
fn enumerate(
    domain: &Domain,
    len: u128,
    ctx: &EvalContext<'_>,
) -> Result<Vec<Value>, SmtEncodingRefusal> {
    let mut values = Vec::new();
    reserve(
        &mut values,
        usize::try_from(len).map_err(|_| SmtEncodingRefusal::fault("domain-length"))?,
    )?;
    for index in 0..len {
        let value = domain
            .nth(index, ctx)
            .map_err(key_expansion)?
            .ok_or_else(|| SmtEncodingRefusal::fault("domain-index-within-length"))?;
        values.push(value);
    }
    Ok(values)
}

/// Room for `extra` more entries of `values`, or the allocator's stop.
fn reserve<T>(values: &mut Vec<T>, extra: usize) -> Result<(), SmtEncodingRefusal> {
    values
        .try_reserve(extra)
        .map_err(|_| SmtEncodingRefusal::Allocation {
            requested: extra.saturating_mul(size_of::<T>()),
        })
}

/// A model construction stop met while reading the subject: a kernel stop
/// stays the stop and a physical allocation failure keeps its bytes; any
/// other expansion stop is a broken invariant of a well-formed request.
fn construction(stop: ExpansionFailure) -> SmtEncodingRefusal {
    match stop {
        ExpansionFailure::Stopped(record) => SmtEncodingRefusal::Stopped(record),
        ExpansionFailure::Allocation { requested_bytes } => SmtEncodingRefusal::Allocation {
            requested: requested_bytes,
        },
        ExpansionFailure::Fault(_)
        | ExpansionFailure::NativePredicateProvider(_) => SmtEncodingRefusal::fault("model-construction"),
    }
}

/// A domain count or unranking failure: a kernel stop stays the stop; an
/// identity the domain cannot build is a broken invariant.
fn key_expansion(error: ModelKeyExpansionError) -> SmtEncodingRefusal {
    match error {
        ModelKeyExpansionError::Key(ModelKeyError::Stopped(stop)) => {
            SmtEncodingRefusal::Stopped(stop)
        }
        ModelKeyExpansionError::Key(ModelKeyError::Encoding(
            fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
        )) => SmtEncodingRefusal::Allocation { requested },
        ModelKeyExpansionError::Key(_) => SmtEncodingRefusal::fault("domain-identity"),
        ModelKeyExpansionError::Expansion(stop) => construction(stop),
    }
}
