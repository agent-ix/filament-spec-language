// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked evaluator observations with field values read at their use site.

use std::borrow::Cow;

use filament_checked::key::DeclarationKey;
use filament_checked::model::observation::Observation as Instant;
use filament_exact::{ObjectReference, Value};
use filament_semantic_value::declaration::FieldRef;
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::object_environment::ReferenceOriginIndices;
use fsl_semantics::model::observation::{
    AdmittedObservations, Observation, OperationContractObservations, SelfKind,
};
use ix_trace_rs::implements;

use super::super::{
    contracts, reference_bindings::ReferenceLiteralContext, state_document, walk, ClauseInfo,
    ModelSystem, ReferenceBindings,
};
use super::{scratch::Scratch, stop, EvalContext, ExpansionFailure, PackedLayout, RowRef, BROKEN};
use crate::simulation::runtime_contract::{
    Observation as PredicateObservation, ObservationContext, RowLayout, RowLayoutError,
    RowLayoutErrorCode,
};

type RowWithOrigins<'a> = (RowRef<'a>, Option<&'a ReferenceOriginIndices>);

impl ModelSystem<'_> {
    // Source intake already resolved clause literals. Read the original checked
    // package projection only when an exact row evaluator needs this clause.
    #[implements("FR-1097-AC-10")]
    fn exact_row_reference_bindings<'a>(
        &'a self,
        entry: &'a ClauseInfo,
        ctx: &EvalContext<'_>,
    ) -> Result<&'a ReferenceBindings, ExpansionFailure> {
        if self.source_package().is_some() {
            return Ok(&self.reference_bindings);
        }
        if let Some(bindings) = entry.row_reference_bindings.get() {
            return Ok(bindings);
        }
        let owner = self.input().package_owner().ok_or_else(|| stop(BROKEN))?;
        let mut literals = Vec::new();
        let clause = owner
            .package()
            .project_state_clause_with_types(
                &entry.identity,
                &entry.name,
                self.types,
                ctx.bounds(),
                ctx.builder(),
            )
            .map_err(|error| {
                crate::value::selection_stop(&error)
                    .map(ExpansionFailure::from_stop)
                    .unwrap_or_else(|| stop(BROKEN))
            })?;
        crate::value::action_frame::package_literals_live(
            &clause,
            ctx.bounds(),
            |object_type, identity| {
                let mut bytes = Vec::new();
                bytes
                    .try_reserve_exact(identity.len())
                    .map_err(|_| ExpansionFailure::allocation(identity.len()))?;
                bytes.extend_from_slice(identity);
                literals.try_reserve(1).map_err(|_| {
                    ExpansionFailure::allocation(std::mem::size_of::<(
                        filament_exact::EffectiveId,
                        Vec<u8>,
                    )>())
                })?;
                literals.push((object_type.clone(), bytes));
                Ok(true)
            },
        )?;
        let bindings = self
            .reference_bindings
            .with_literals(
                literals,
                Default::default(),
                ReferenceLiteralContext {
                    model: &self.model,
                    types: self.types,
                    populations: &self.populations,
                    universes: &self.universes,
                    initial: &self.initial_base,
                },
                ctx.bounds(),
                ctx.builder(),
            )
            .map_err(|failure| {
                failure
                    .stop_record()
                    .map(walk::stopped)
                    .unwrap_or_else(|| stop(BROKEN))
            })?;
        // Concurrent readers derive the same identities from this immutable
        // admitted model. Only a successful derivation is retained.
        let _ = entry.row_reference_bindings.set(bindings);
        entry
            .row_reference_bindings
            .get()
            .ok_or_else(|| stop(BROKEN))
    }
}

pub(super) struct RowObservations<'a> {
    layout: &'a PackedLayout,
    parent: RowRef<'a>,
    post: Option<RowRef<'a>>,
    pre_metadata: Cow<'a, Observation>,
    post_metadata: Option<Observation>,
    pub(super) origins: Option<ReferenceOriginIndices>,
}

pub(super) fn active(
    layout: &PackedLayout,
    row: RowRef<'_>,
    population: &DeclarationKey,
    reference: &ObjectReference,
) -> Result<bool, ExpansionFailure> {
    let object = layout
        .object(
            layout
                .object_id(population, reference)
                .map_err(read_failure)?,
        )
        .map_err(read_failure)?;
    let original = reference.object_type().original();
    Ok(layout
        .variant(row, &object)
        .map_err(read_failure)?
        .is_some_and(|variant| {
            let declaration = variant.declaration();
            declaration.package == original.package() && declaration.node == original.node()
        }))
}

pub(super) fn read_failure(error: RowLayoutError) -> ExpansionFailure {
    if let Some(cause) = error.stop {
        return ExpansionFailure::from_stop(cause);
    }
    if error.code == RowLayoutErrorCode::Allocation {
        return ExpansionFailure::allocation(std::mem::size_of::<Value>());
    }
    stop(BROKEN)
}

pub(super) fn live_members<'a>(
    system: &ModelSystem<'_>,
    layout: &'a PackedLayout,
    row: RowRef<'_>,
    ctx: &EvalContext<'_>,
) -> Result<Scratch<(&'a DeclarationKey, &'a ObjectReference)>, ExpansionFailure> {
    let mut members = Scratch::default();
    for (population, references) in layout.population_references() {
        for reference in references {
            ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            if active(layout, row, population, reference)? {
                members.push((population, reference), ctx)?;
            }
        }
    }
    members.as_mut_slice().sort_unstable_by(|(p, r), (q, s)| {
        p.cmp(q)
            .then_with(|| r.object().as_str().cmp(s.object().as_str()))
    });
    if members
        .iter()
        .any(|(_, reference)| system.type_key_of(reference).is_none())
    {
        return Err(stop(BROKEN));
    }
    Ok(members)
}

fn metadata(
    system: &ModelSystem<'_>,
    layout: &PackedLayout,
    row: RowRef<'_>,
    ctx: &EvalContext<'_>,
) -> Result<Observation, ExpansionFailure> {
    let mut listed: std::collections::BTreeMap<_, Vec<_>> = system
        .populations()
        .iter()
        .map(|population| (PopulationKey::from_declaration(&population.key), Vec::new()))
        .collect();
    for &(population, reference) in live_members(system, layout, row, ctx)?.iter() {
        listed
            .get_mut(&PopulationKey::from_declaration(population))
            .ok_or_else(|| stop(BROKEN))?
            .push(reference.clone());
    }
    system
        .reference_model()
        .observation_membership(listed, state_document(), ctx.bounds(), ctx.builder())
        .map_err(|failure| {
            failure
                .stop_record()
                .map(walk::stopped)
                .unwrap_or_else(|| stop(BROKEN))
        })
}

impl<'a> RowObservations<'a> {
    pub(super) fn for_context(
        system: &ModelSystem<'_>,
        layout: &'a PackedLayout,
        row: RowRef<'a>,
        context: &ObservationContext<'a>,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, ExpansionFailure> {
        let (parent, post) = match context.binding() {
            Some(step) => (
                (step.parent, step.parent_origins),
                Some((row, step.origins)),
            ),
            None => ((row, context.parent_origins), None),
        };
        Self::new(system, layout, parent, post, ctx)
    }

    pub(super) fn current_environment(
        &self,
    ) -> &fsl_semantics::model::object_environment::ObjectEnvironment {
        &self.post_metadata().environment
    }

    pub(super) fn read_observed_field(
        &self,
        system: &ModelSystem<'_>,
        pre: bool,
        reference: &ObjectReference,
        field: &FieldRef,
        ctx: &EvalContext<'_>,
    ) -> Result<filament_exact::FieldValue, RowLayoutError> {
        let row = if pre {
            self.parent
        } else {
            self.post.unwrap_or(self.parent)
        };
        self.field(system, row, reference, field, ctx)
    }

    pub(super) fn predicate_rows(&self) -> (RowRef<'a>, RowRef<'a>) {
        (self.parent, self.post.unwrap_or(self.parent))
    }

    #[implements("FR-1097-AC-10")]
    pub(super) fn new(
        system: &ModelSystem<'_>,
        layout: &'a PackedLayout,
        (parent, parent_origins): RowWithOrigins<'a>,
        post: Option<RowWithOrigins<'a>>,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, ExpansionFailure> {
        let pre_metadata = install_origins(metadata(system, layout, parent, ctx)?, parent_origins);
        let post_metadata = post
            .map(|(row, origins)| {
                metadata(system, layout, row, ctx)
                    .map(|observation| install_origins(observation, origins))
            })
            .transpose()?;
        Ok(Self {
            layout,
            parent,
            post: post.map(|(row, _)| row),
            pre_metadata: Cow::Owned(pre_metadata),
            post_metadata,
            origins: post.and_then(|(_, origins)| origins.cloned()),
        })
    }

    #[implements("FR-1097-AC-10")]
    pub(super) fn for_predicate(
        system: &ModelSystem<'_>,
        layout: &'a PackedLayout,
        observation: PredicateObservation<'a>,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, ExpansionFailure> {
        let row = observation.row();
        let (parent, post) = match observation.step {
            Some(step) => (
                (step.parent, step.parent_origins),
                Some((row, step.origins)),
            ),
            None => ((row, observation.parent_origins), None),
        };
        Self::new(system, layout, parent, post, ctx)
    }

    pub(super) fn with_post<'post>(
        &'post self,
        system: &ModelSystem<'_>,
        post: RowRef<'post>,
        same_membership: bool,
        origins: Option<ReferenceOriginIndices>,
        ctx: &EvalContext<'_>,
    ) -> Result<RowObservations<'post>, ExpansionFailure> {
        Ok(RowObservations {
            layout: self.layout,
            parent: self.parent,
            post: Some(post),
            pre_metadata: Cow::Borrowed(self.pre_metadata.as_ref()),
            post_metadata: if !same_membership {
                Some(install_origins(
                    metadata(system, self.layout, post, ctx)?,
                    origins.as_ref(),
                ))
            } else {
                origins.as_ref().map(|origins| {
                    install_origins(self.pre_metadata.as_ref().clone(), Some(origins))
                })
            },
            origins,
        })
    }

    fn post_metadata(&self) -> &Observation {
        self.post_metadata
            .as_ref()
            .unwrap_or(self.pre_metadata.as_ref())
    }

    fn field(
        &self,
        system: &ModelSystem<'_>,
        row: RowRef<'_>,
        reference: &ObjectReference,
        field: &FieldRef,
        ctx: &EvalContext<'_>,
    ) -> Result<filament_exact::FieldValue, RowLayoutError> {
        let unknown = || RowLayoutError::new(RowLayoutErrorCode::UnknownField);
        let type_key = system.type_key_of(reference).ok_or_else(unknown)?;
        let attribute = system
            .types
            .attributes(reference.object_type().clone())
            .and_then(|attributes| {
                attributes
                    .iter()
                    .find(|attribute| attribute.stands_for(field))
            })
            .ok_or_else(unknown)?;
        let field = system
            .fields
            .get(type_key)
            .and_then(|fields| {
                fields
                    .iter()
                    .find(|candidate| candidate.name == attribute.field().name())
            })
            .ok_or_else(unknown)?;
        let population = self.population(reference, row).ok_or_else(unknown)?;
        let handle = self.layout.field_id(population, reference, &field.key)?;
        self.layout
            .materialize_field(row, &self.layout.field(handle)?, ctx)
    }

    fn population(&self, reference: &ObjectReference, row: RowRef<'_>) -> Option<&DeclarationKey> {
        self.layout
            .population_references()
            .iter()
            .find_map(|(population, references)| {
                references
                    .contains(reference)
                    .then_some(population)
                    .filter(|population| {
                        active(self.layout, row, population, reference).unwrap_or(false)
                    })
            })
    }

    fn self_population(
        &self,
        reference: &ObjectReference,
        parent: bool,
    ) -> Option<filament_exact::NodeKey> {
        let metadata = if parent {
            self.pre_metadata.as_ref()
        } else {
            self.post_metadata()
        };
        let row = if parent {
            self.parent
        } else {
            self.post.unwrap_or(self.parent)
        };
        let population = self.population(reference, row)?;
        metadata
            .environment
            .population_node(&PopulationKey::from_declaration(population))
            .cloned()
    }

    fn clause_observations(
        &self,
        system: &ModelSystem<'_>,
        entry: &ClauseInfo,
        receiver: &ObjectReference,
        args: &[(String, Value)],
        result: Option<&Value>,
        instant: Instant,
        ctx: &EvalContext<'_>,
    ) -> Result<AdmittedObservations, ExpansionFailure> {
        Ok(AdmittedObservations {
            usage: Default::default(),
            clause: entry.identity.clone(),
            current: (instant == Instant::Current).then(|| self.post_metadata().clone()),
            pre: (instant != Instant::Current).then(|| self.pre_metadata.as_ref().clone()),
            post: (instant == Instant::Post).then(|| self.post_metadata().clone()),
            self_object: receiver.clone(),
            self_population: self.self_population(receiver, instant != Instant::Current),
            invocation: None,
            self_kind: SelfKind::Object,
            receiver_pre: None,
            receiver_post: None,
            parameters: copy_arguments(args, ctx)?,
            value_origins: super::origins::value_origins(
                self.pre_metadata.as_ref(),
                self.post_metadata(),
                args,
                result,
                system.types,
                ctx,
            )?,
            result: copy_result(result, ctx)?,
            created: Vec::new(),
            deleted: Vec::new(),
        })
    }

    /// Evaluate pre-state terms for simultaneous writes.
    pub(super) fn post_targets(
        &self,
        system: &ModelSystem<'_>,
        entry: &ClauseInfo,
        receiver: &ObjectReference,
        args: &[(String, Value)],
        result: Option<&Value>,
        admitted: &dyn Fn(&crate::value::PostField) -> bool,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<crate::value::PostTargets, filament_eval::CallFailure>, ExpansionFailure>
    {
        let observations =
            self.clause_observations(system, entry, receiver, args, result, Instant::Post, ctx)?;
        let row_field =
            |_, reference: &ObjectReference, field: &FieldRef, ctx: &EvalContext<'_>| {
                self.field(system, self.parent, reference, field, ctx)
            };
        Ok(system.evaluator().evaluate_post_targets(
            &entry.qualified,
            &observations,
            admitted,
            Some((system.types, &row_field)),
            ctx,
        ))
    }

    #[implements("FR-1097-AC-9", "FR-1097-AC-10")]
    pub(super) fn evaluate_clause(
        &self,
        system: &ModelSystem<'_>,
        entry: &ClauseInfo,
        receiver: &ObjectReference,
        args: &[(String, Value)],
        result: Option<&Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<crate::value::ClauseEvaluation, ExpansionFailure> {
        let instant = system.input.state_clauses[entry.source_index].observation;
        let observations =
            self.clause_observations(system, entry, receiver, args, result, instant, ctx)?;
        let reference_bindings = system.exact_row_reference_bindings(entry, ctx)?;
        let row_field =
            |pre, reference: &ObjectReference, field: &FieldRef, ctx: &EvalContext<'_>| {
                let row = if pre || instant == Instant::Pre {
                    self.parent
                } else {
                    self.post.unwrap_or(self.parent)
                };
                self.field(system, row, reference, field, ctx)
            };
        match system.source_package() {
            Some(source) => crate::value::evaluate_source_clause_on_rows(
                source,
                &entry.qualified,
                &observations,
                system.types,
                &row_field,
                reference_bindings,
                ctx,
            ),
            None => crate::value::evaluate_package_clause_on_rows(
                system
                    .input()
                    .package_owner()
                    .ok_or_else(|| stop(BROKEN))?
                    .package(),
                &entry.qualified,
                &observations,
                system.types,
                &row_field,
                reference_bindings,
                ctx,
            ),
        }
        .map_err(contracts::evaluation_stop)
    }

    pub(super) fn evaluate_operation(
        &self,
        system: &ModelSystem<'_>,
        clause: crate::value::OperationClause<'_>,
        receiver: &ObjectReference,
        args: &[(String, Value)],
        result: Option<&Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<filament_eval::Evaluation, ExpansionFailure> {
        let observations = OperationContractObservations {
            pre: self.pre_metadata.as_ref(),
            post: self.post_metadata(),
            self_reference: receiver.clone(),
            self_population: self.self_population(receiver, true),
            parameters: copy_arguments(args, ctx)?,
            result: copy_result(result, ctx)?,
            value_origins: super::origins::value_origins(
                self.pre_metadata.as_ref(),
                self.post_metadata(),
                args,
                result,
                system.types,
                ctx,
            )?,
        };
        let requires =
            clause.kind() == filament_semantic_value::location::OperationClauseKind::Requires;
        let row_field =
            |pre, reference: &ObjectReference, field: &FieldRef, ctx: &EvalContext<'_>| {
                let row = if pre || requires {
                    self.parent
                } else {
                    self.post.unwrap_or(self.parent)
                };
                self.field(system, row, reference, field, ctx)
            };
        clause
            .evaluate_with_rows(&observations, Some(&row_field), ctx)
            .map_err(|_| stop(BROKEN))
    }
}

fn install_origins(
    mut observation: Observation,
    origins: Option<&ReferenceOriginIndices>,
) -> Observation {
    if let Some(origins) = origins {
        observation.environment = origins.clone().install(observation.environment);
    }
    observation
}

fn copy_arguments(
    args: &[(String, Value)],
    ctx: &EvalContext<'_>,
) -> Result<Vec<(String, Value)>, ExpansionFailure> {
    args.iter()
        .map(|(name, value)| {
            value
                .checked_copy(ctx.bounds())
                .map(|value| (name.clone(), value))
                .map_err(ExpansionFailure::from_stop)
        })
        .collect()
}

fn copy_result(
    result: Option<&Value>,
    ctx: &EvalContext<'_>,
) -> Result<Option<Value>, ExpansionFailure> {
    result
        .map(|value| value.checked_copy(ctx.bounds()))
        .transpose()
        .map_err(ExpansionFailure::from_stop)
}
