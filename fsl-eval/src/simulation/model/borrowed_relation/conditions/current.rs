// SPDX-License-Identifier: AGPL-3.0-or-later
//! Current-state clauses bound once to the checked C1 receivers.

use std::{ops::ControlFlow, sync::Arc};

use filament_checked::key::DeclarationKey;
use filament_exact::{ObjectReference, Value};
use filament_semantic_value::{location::ExpressionLocation, provenance::OccurrenceKey};
use fsl_eval_kernel::row_view::{RowObject, RowRef};
use ix_trace_rs::implements;

use super::super::super::{
    contracts::{verdict, ClauseEvaluationVerdict},
    native_ir::{NativeIrExportError, NativeObservation},
    predicate_kernel::{
        CompiledPredicateKernel, NativePredicateBatch, PredicateCapability, PredicateOccurrence,
    },
    state_predicate::reading_from_verdict,
    ClauseInfo, ClauseOutcome, ConstraintValue, ModelFinding, ModelSystem,
    NativeKernelCompileError, NativeKernelCompiler, NativeKernelPreparationMeter, PackedLayout,
    PredicateReading, SelectedAnchor,
};
use super::super::{
    observation::{read_failure, RowObservations},
    root_loan::SelectedInvariantFinding,
    stop, BorrowedRelation, EvalContext, ExpansionFailure, NativeParentOrdinal, ObservationContext,
    StepRef, BROKEN,
};
use super::preparation::{self, PredicateBuilder, Selection};
use crate::simulation::runtime_contract::{Observation, RowLayout};

pub(in super::super) struct CurrentPredicates {
    receivers: Vec<Receiver>,
    clauses: Vec<Clause>,
    preconditions: Vec<PredicateBindings>,
    postconditions: Vec<PredicateBindings>,
    constraints: Vec<usize>,
    selected: Option<usize>,
    batch: Option<Arc<NativePredicateBatch>>,
    code: Option<Box<dyn CompiledPredicateKernel>>,
}

type PredicateBindings = Vec<(usize, Selection)>;

pub(super) struct Receiver {
    pub(super) population: DeclarationKey,
    pub(super) object: RowObject,
    pub(super) declaration: DeclarationKey,
    pub(super) reference: ObjectReference,
}

struct Clause {
    occurrence: OccurrenceKey,
    receivers: PredicateBindings,
}

impl CurrentPredicates {
    pub(in super::super) fn has_selected_invariant(&self) -> bool {
        self.selected.is_some()
    }

    #[implements("FR-1097-AC-10")]
    pub(in super::super) fn prepare(
        system: &ModelSystem<'_>,
        layout: &PackedLayout,
        invariant: Option<&str>,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, NativeIrExportError<ExpansionFailure>> {
        let mut meter = || ctx.bounds().poll().map_err(ExpansionFailure::from_stop);
        let builder =
            PredicateBuilder::new(system.native_predicate_layout(layout, ctx, &mut meter)?);
        Self::bind(system, layout, invariant, ctx, builder)
    }

    fn bind(
        system: &ModelSystem<'_>,
        layout: &PackedLayout,
        invariant: Option<&str>,
        ctx: &EvalContext<'_>,
        mut builder: PredicateBuilder,
    ) -> Result<Self, NativeIrExportError<ExpansionFailure>> {
        let mut receivers = Vec::new();
        for (population, references) in layout.population_references() {
            reserve(&mut receivers, references.len()).map_err(NativeIrExportError::Model)?;
            for reference in references {
                ctx.poll().map_err(|record| {
                    NativeIrExportError::Model(ExpansionFailure::Stopped(*record))
                })?;
                receivers.push(Receiver {
                    population: population.clone(),
                    object: layout
                        .object(
                            layout
                                .object_id(population, reference)
                                .map_err(read_failure)
                                .map_err(NativeIrExportError::Model)?,
                        )
                        .map_err(read_failure)
                        .map_err(NativeIrExportError::Model)?,
                    declaration: system
                        .type_key_of(reference)
                        .ok_or_else(|| NativeIrExportError::Model(stop(BROKEN)))?
                        .clone(),
                    reference: reference.clone(),
                });
            }
        }
        receivers.sort_unstable_by(|left, right| {
            (&left.reference, left.object.id().ordinal())
                .cmp(&(&right.reference, right.object.id().ordinal()))
        });

        let mut clauses = Vec::new();
        let mut constraints = Vec::new();
        reserve(&mut clauses, system.clauses.invariants.len())
            .map_err(NativeIrExportError::Model)?;
        let mut selected = None;
        for (index, clause) in system.clauses.invariants.iter().enumerate() {
            ctx.poll()
                .map_err(|record| NativeIrExportError::Model(ExpansionFailure::Stopped(*record)))?;
            let entry = &system.input().state_clauses[clause.source_index];
            let mut bound = Vec::new();
            let applicable = system
                .clauses
                .invariant_receivers
                .for_clause(clause)
                .map_err(NativeIrExportError::Model)?;
            let predicate = builder.clause(system, clause, NativeObservation::Current, ctx)?;
            for (receiver, binding) in receivers.iter().enumerate() {
                if !applicable.contains(binding.reference.object_type()) {
                    continue;
                }
                reserve(&mut bound, 1).map_err(NativeIrExportError::Model)?;
                let selection = builder
                    .bind(&predicate, binding, layout)
                    .map_err(NativeIrExportError::Model)?;
                bound.push((receiver, selection));
            }
            if entry.invariant
                && invariant == Some(clause.name.as_str())
                && entry.name == clause.name
                && entry.operation.is_none()
                && entry.observation == filament_checked::model::observation::Observation::Current
                && entry.identity == clause.identity
            {
                selected = Some(index);
            }
            if !entry.invariant && entry.operation.is_none() {
                reserve(&mut constraints, 1).map_err(NativeIrExportError::Model)?;
                constraints.push(index);
            }
            clauses.push(Clause {
                occurrence: OccurrenceKey::new(entry.identity.clone(), entry.claim.clone()),
                receivers: bound,
            });
        }
        let preconditions = bind_operation_clauses(
            system,
            layout,
            &mut builder,
            &receivers,
            NativeObservation::Pre,
            ctx,
        )?;
        let postconditions = bind_operation_clauses(
            system,
            layout,
            &mut builder,
            &receivers,
            NativeObservation::Post,
            ctx,
        )?;
        Ok(Self {
            receivers,
            clauses,
            preconditions,
            postconditions,
            constraints,
            selected,
            batch: builder.finish(),
            code: None,
        })
    }

    #[implements("FR-1070-AC-9", "FR-1097-AC-10")]
    pub(in super::super) fn compile(
        &mut self,
        compiler: Option<&dyn NativeKernelCompiler>,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<usize, NativeKernelCompileError> {
        if self.code.is_some() {
            return Err(NativeKernelCompileError::AlreadyPrepared);
        }
        let (Some(batch), Some(compiler)) = (&self.batch, compiler) else {
            return Ok(0);
        };
        let compiled = preparation::checked_entries(batch, compiler, meter)?;
        let mut count = 0;
        let entries = compiled
            .as_ref()
            .map_or(&[][..], |compiled| compiled.entries.as_slice());
        for (_, predicate) in self
            .clauses
            .iter_mut()
            .flat_map(|clause| &mut clause.receivers)
            .chain(self.preconditions.iter_mut().flatten())
            .chain(self.postconditions.iter_mut().flatten())
        {
            count += usize::from(preparation::install(predicate, entries));
        }
        self.batch = None;
        self.code = compiled.map(|compiled| compiled.predicates);
        Ok(count)
    }

    #[implements("FR-1097-AC-10")]
    pub(in super::super) fn has_compiled_preconditions(&self) -> bool {
        self.preconditions.iter().flatten().any(|(_, predicate)| {
            matches!(
                predicate,
                crate::simulation::runtime_contract::PreparedPredicate::Compiled(_)
            )
        })
    }

    pub(in super::super) fn read_operation(
        &self,
        system: &ModelSystem<'_>,
        layout: &PackedLayout,
        index: usize,
        object: RowObject,
        reference: &ObjectReference,
        rows: &RowObservations<'_>,
        pre: bool,
        allow_provider: bool,
        observe: bool,
        eval: &EvalContext<'_>,
    ) -> Result<Option<ClauseEvaluationVerdict>, ExpansionFailure> {
        let clauses = if pre {
            &self.preconditions
        } else {
            &self.postconditions
        };
        let matches_receiver = |receiver: &Receiver| {
            receiver.object.id() == object.id() && &receiver.reference == reference
        };
        let Some((receiver, predicate)) = clauses.get(index).and_then(|bindings| {
            bindings
                .iter()
                .find(|(index, _)| matches_receiver(&self.receivers[*index]))
        }) else {
            return Ok(None);
        };
        if !allow_provider
            && matches!(
                predicate,
                crate::simulation::runtime_contract::PreparedPredicate::Compiled(_)
            )
        {
            return Ok(None);
        }
        let binding = &self.receivers[*receiver];
        let (parent, post) = rows.predicate_rows();
        if !pre
            && !layout
                .variant(post, &binding.object)
                .map_err(read_failure)?
                .is_some_and(|variant| variant.declaration() == &binding.declaration)
        {
            return Ok(None);
        }
        let current = if pre { parent } else { post };
        if observe {
            self.read(system, layout, predicate, parent, current, eval)
        } else {
            Ok(
                preparation::read(predicate, None, layout, parent, current, eval)?.map(|truth| {
                    if truth {
                        ClauseEvaluationVerdict::True
                    } else {
                        ClauseEvaluationVerdict::False
                    }
                }),
            )
        }
    }

    fn read(
        &self,
        system: &ModelSystem<'_>,
        layout: &PackedLayout,
        predicate: &Selection,
        parent: RowRef<'_>,
        current: RowRef<'_>,
        eval: &EvalContext<'_>,
    ) -> Result<Option<ClauseEvaluationVerdict>, ExpansionFailure> {
        let value = preparation::read(
            predicate,
            self.code.as_deref(),
            layout,
            parent,
            current,
            eval,
        )?;
        if let Some(probe) = system.input().native_probe() {
            probe.borrowed_predicate(
                matches!(
                    predicate,
                    crate::simulation::runtime_contract::PreparedPredicate::Compiled(_)
                ) && value.is_some(),
            );
        }
        Ok(value.map(|truth| {
            if truth {
                ClauseEvaluationVerdict::True
            } else {
                ClauseEvaluationVerdict::False
            }
        }))
    }
}

fn bind_operation_clauses(
    system: &ModelSystem<'_>,
    layout: &PackedLayout,
    builder: &mut PredicateBuilder,
    receivers: &[Receiver],
    phase: NativeObservation,
    ctx: &EvalContext<'_>,
) -> Result<Vec<PredicateBindings>, NativeIrExportError<ExpansionFailure>> {
    let (pre, entries) = match phase {
        NativeObservation::Pre => (true, &system.clauses.preconditions),
        NativeObservation::Post => (false, &system.clauses.postconditions),
        NativeObservation::Current => return Err(NativeIrExportError::Model(stop(BROKEN))),
    };
    let mut clauses = Vec::new();
    reserve(&mut clauses, entries.len()).map_err(NativeIrExportError::Model)?;
    for (index, clause) in entries.iter().enumerate() {
        let mut pending = None;
        let mut applicable = Vec::new();
        for (receiver_index, receiver) in receivers.iter().enumerate() {
            let application = system
                .applications
                .get(receiver.reference.object_type())
                .into_iter()
                .flatten()
                .find(|application| {
                    let group = if pre {
                        &application.clauses.pre
                    } else {
                        &application.clauses.post
                    };
                    group.contains(&index)
                });
            let Some(application) = application else {
                continue;
            };
            let declaration = application.declaration;
            let selected = if declaration.parameters().len() != 0
                || (!pre && declaration.result().is_some())
            {
                preparation::invocation_bindings()
            } else {
                let pending = match &mut pending {
                    Some(pending) => pending,
                    slot @ None => slot.insert(builder.clause(system, clause, phase, ctx)?),
                };
                builder
                    .bind(pending, receiver, layout)
                    .map_err(NativeIrExportError::Model)?
            };
            reserve(&mut applicable, 1).map_err(NativeIrExportError::Model)?;
            applicable.push((receiver_index, selected));
        }
        clauses.push(applicable);
    }
    Ok(clauses)
}

impl BorrowedRelation<'_, '_> {
    /// Visit preparation decisions for checked clauses and their receivers.
    /// This visits the finite receiver universe without evaluating a row.
    #[implements("FR-1097-AC-10")]
    pub fn visit_predicate_capabilities(
        &self,
        mut visit: impl FnMut(
            PredicateOccurrence<'_>,
            &ObjectReference,
            NativeObservation,
            PredicateCapability<'_>,
        ),
    ) {
        let predicates = &self.predicates;
        let mut visit_bindings =
            |occurrence: &OccurrenceKey, phase, bindings: &PredicateBindings| {
                for (receiver, selection) in bindings {
                    visit(
                        PredicateOccurrence::State(occurrence),
                        &predicates.receivers[*receiver].reference,
                        phase,
                        preparation::capability(selection),
                    );
                }
            };
        for clause in &predicates.clauses {
            visit_bindings(
                &clause.occurrence,
                NativeObservation::Current,
                &clause.receivers,
            );
        }
        for (phase, clauses, bindings) in [
            (
                NativeObservation::Pre,
                &self.system.clauses.preconditions,
                &predicates.preconditions,
            ),
            (
                NativeObservation::Post,
                &self.system.clauses.postconditions,
                &predicates.postconditions,
            ),
        ] {
            for (clause, bindings) in clauses.iter().zip(bindings) {
                let entry = &self.system.input().state_clauses[clause.source_index];
                let occurrence = OccurrenceKey::new(entry.identity.clone(), entry.claim.clone());
                visit_bindings(&occurrence, phase, bindings);
            }
        }
        self.general.visit_declared_predicates(visit);
    }

    /// Check whether all applicable readings of the selected invariant hold.
    /// Use predicate or finding visits to inspect individual readings.
    #[implements("FR-1097-AC-10")]
    pub fn holds(
        &self,
        row: RowRef<'_>,
        eval: &mut EvalContext<'_>,
    ) -> Result<bool, ExpansionFailure> {
        let context = self.context(NativeParentOrdinal(0), row)?;
        self.property_holds(row, &context, eval)
    }

    /// Check the selected invariant using the original predecessor and step.
    #[implements("FR-1097-AC-10")]
    pub fn step_holds(
        &self,
        parent: NativeParentOrdinal,
        step: StepRef<'_>,
        eval: &mut EvalContext<'_>,
    ) -> Result<bool, ExpansionFailure> {
        let context = self.step_observation_context(parent, step)?;
        self.property_holds(step.post_state(), &context, eval)
    }

    /// Observe a named constraint in checked receiver order. An undefined
    /// reading takes precedence over false and identifies its exact receiver.
    #[implements("FR-158-AC-1", "FR-1097-AC-10")]
    pub fn constraint_value(
        &self,
        row: RowRef<'_>,
        name: &str,
        eval: &mut EvalContext<'_>,
    ) -> Result<ConstraintValue, ExpansionFailure> {
        let clauses = &self.system.clauses.invariants;
        let constraints = &self.predicates.constraints;
        let index = constraints.partition_point(|&index| clauses[index].name.as_str() < name);
        let property = constraints
            .get(index)
            .copied()
            .filter(|&index| clauses[index].name == name)
            .ok_or_else(|| stop(BROKEN))?;
        let context = self.context(NativeParentOrdinal(0), row)?;
        let mut result = ConstraintValue::Holds;
        self.visit_current(
            row,
            &context,
            Some(property),
            eval,
            |_, _, receiver, verdict, _| {
                match verdict {
                    ClauseEvaluationVerdict::True => {}
                    ClauseEvaluationVerdict::False => result = ConstraintValue::Boundary,
                    ClauseEvaluationVerdict::Undecided(outcome) => {
                        result = super::super::super::constraint::undecided_constraint(
                            receiver, outcome,
                        )?;
                        return Ok(ControlFlow::Break(()));
                    }
                }
                Ok(ControlFlow::Continue(()))
            },
        )?;
        Ok(result)
    }

    fn property_holds(
        &self,
        row: RowRef<'_>,
        context: &ObservationContext<'_>,
        eval: &mut EvalContext<'_>,
    ) -> Result<bool, ExpansionFailure> {
        let mut holds = true;
        self.visit_current(
            row,
            context,
            Some(self.predicates.selected.ok_or_else(|| stop(BROKEN))?),
            eval,
            |_, _, _, verdict, _| {
                match verdict {
                    ClauseEvaluationVerdict::True => {}
                    ClauseEvaluationVerdict::False => holds = false,
                    ClauseEvaluationVerdict::Undecided(ClauseOutcome::KernelStopped(record)) => {
                        return Err(record.into());
                    }
                    ClauseEvaluationVerdict::Undecided(_) => holds = false,
                }
                Ok(ControlFlow::Continue(()))
            },
        )?;
        Ok(holds)
    }

    /// Visit every applicable current-state predicate in clause and receiver
    /// order, lending its complete observation and typed reading.
    #[implements("FR-1097-AC-10")]
    pub fn visit_predicates<'a>(
        &'a self,
        row: RowRef<'a>,
        context: &ObservationContext<'a>,
        eval: &mut EvalContext<'_>,
        visit: impl FnMut(
            &ObservationContext<'a>,
            Observation<'a>,
            PredicateReading,
        ) -> Result<(), ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        self.visit_predicate_readings(row, context, eval, visit)
    }

    /// Visit the current-state predicates of an issued successor. The
    /// predecessor, operation binding and selected result stay with the step.
    #[implements("FR-1097-AC-10")]
    pub fn visit_step_predicates<'a>(
        &'a self,
        parent: NativeParentOrdinal,
        step: StepRef<'a>,
        eval: &mut EvalContext<'_>,
        visit: impl FnMut(
            &ObservationContext<'a>,
            Observation<'a>,
            PredicateReading,
        ) -> Result<(), ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        let context = self.step_observation_context(parent, step)?;
        self.visit_predicate_readings(step.post_state(), &context, eval, visit)
    }

    /// Evaluate an earlier occurrence against its original row and binding.
    /// The offset is counted from the latest matching occurrence.
    #[implements("FR-1097-AC-10")]
    pub fn read_historical_predicate<'a>(
        &'a self,
        context: &ObservationContext<'a>,
        occurrence: &OccurrenceKey,
        offset: usize,
        eval: &mut EvalContext<'_>,
    ) -> Result<Option<PredicateReading>, ExpansionFailure> {
        if context.relation_key() != Some(self.discovery_key())
            || !std::sync::Arc::ptr_eq(context.owner, &self.system.observation_owner)
            || !context.clocks.is_empty()
        {
            return Err(stop(BROKEN));
        }
        eval.poll()
            .map_err(|record| ExpansionFailure::Stopped(*record))?;
        let Some(observation) = context.historical(occurrence, offset) else {
            return Ok(None);
        };
        if !self.admits_row(observation.row()) {
            return Err(stop(BROKEN));
        }
        let index = self
            .predicates
            .clauses
            .iter()
            .position(|clause| &clause.occurrence == occurrence)
            .ok_or_else(|| stop(BROKEN))?;
        let exact = RowObservations::for_predicate(self.system, &self.layout, observation, eval)?;
        let (reading, location) = read_interpreted(
            self.system,
            &exact,
            &self.system.clauses.invariants[index],
            observation,
            eval,
        )?;
        reading_from_verdict(reading, location).map(Some)
    }

    fn visit_predicate_readings<'a>(
        &'a self,
        row: RowRef<'a>,
        context: &ObservationContext<'a>,
        eval: &mut EvalContext<'_>,
        mut visit: impl FnMut(
            &ObservationContext<'a>,
            Observation<'a>,
            PredicateReading,
        ) -> Result<(), ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        self.visit_current(
            row,
            context,
            None,
            eval,
            |_, observation, _, verdict, location| {
                let bound_context = ObservationContext {
                    predicate: Some(observation),
                    ..*context
                };
                visit(
                    &bound_context,
                    observation,
                    reading_from_verdict(verdict, location)?,
                )?;
                Ok(ControlFlow::Continue(()))
            },
        )
    }

    /// Visit root findings in clause and reference order.
    #[implements("FR-120-AC-5", "FR-1097-AC-10")]
    pub fn visit_root_findings(
        &self,
        eval: &mut EvalContext<'_>,
        emit: impl FnMut(ModelFinding) -> Result<(), ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        self.root
            .with_row_view(|row| self.visit_findings(row, &self.root_anchor, eval, emit))
            .map_err(|_| stop(BROKEN))?
    }

    /// Visit findings with the full observation of the issued successor.
    #[implements("FR-120-AC-5", "FR-1097-AC-10")]
    pub fn visit_step_findings(
        &self,
        parent: NativeParentOrdinal,
        step: StepRef<'_>,
        eval: &mut EvalContext<'_>,
        emit: impl FnMut(ModelFinding) -> Result<(), ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        let context = self.step_observation_context(parent, step)?;
        let anchor = self.step_anchor(step)?;
        self.visit_observed_findings(step.post_state(), &context, &anchor, eval, emit)
    }

    /// Read only this relation's selected claim on an issued successor.
    #[implements("FR-1097-AC-10")]
    pub fn selected_step_invariant_finding(
        &self,
        parent: NativeParentOrdinal,
        step: StepRef<'_>,
        eval: &mut EvalContext<'_>,
    ) -> Result<Option<SelectedInvariantFinding>, ExpansionFailure> {
        let context = self.step_observation_context(parent, step)?;
        self.selected_observed_invariant_finding(
            step.post_state(),
            &context,
            || self.step_anchor(step),
            eval,
        )
    }

    fn step_anchor(&self, step: StepRef<'_>) -> Result<SelectedAnchor, ExpansionFailure> {
        Ok(super::super::super::handler_anchor(
            self.step_handler_name(step)?,
        ))
    }

    pub(in super::super) fn step_handler_name(
        &self,
        step: StepRef<'_>,
    ) -> Result<&str, ExpansionFailure> {
        let receiver = step.receiver().ok_or_else(|| stop(BROKEN))?;
        let application = self
            .system
            .applications
            .get(receiver.object_type())
            .and_then(|actions| {
                actions
                    .iter()
                    .find(|action| &action.key == step.operation())
            })
            .ok_or_else(|| stop(BROKEN))?;
        Ok(&application.text)
    }

    #[implements("FR-1097-AC-10")]
    pub(in super::super) fn selected_observed_invariant_finding(
        &self,
        row: RowRef<'_>,
        context: &ObservationContext<'_>,
        anchor: impl FnOnce() -> Result<SelectedAnchor, ExpansionFailure>,
        eval: &mut EvalContext<'_>,
    ) -> Result<Option<SelectedInvariantFinding>, ExpansionFailure> {
        let selected = self.predicates.selected.ok_or_else(|| stop(BROKEN))?;
        let mut anchor = Some(anchor);
        let mut first = None;
        self.visit_current(
            row,
            context,
            Some(selected),
            eval,
            |clause, observation, receiver, verdict, location| {
                if let ClauseEvaluationVerdict::Undecided(ClauseOutcome::KernelStopped(record)) =
                    &verdict
                {
                    if context.binding().is_some() {
                        return Err(record.clone().into());
                    }
                }
                if first.is_none() && !matches!(verdict, ClauseEvaluationVerdict::True) {
                    let anchor = anchor.take().ok_or_else(|| stop(BROKEN))?;
                    let finding = invariant_finding(clause, receiver, anchor()?, verdict)
                        .ok_or_else(|| stop(BROKEN))?;
                    first = Some(SelectedInvariantFinding {
                        finding,
                        occurrence: observation.occurrence().clone(),
                        location,
                    });
                }
                Ok(ControlFlow::Continue(()))
            },
        )?;
        Ok(first)
    }

    pub(in super::super) fn visit_findings(
        &self,
        row: RowRef<'_>,
        anchor: &SelectedAnchor,
        eval: &mut EvalContext<'_>,
        emit: impl FnMut(ModelFinding) -> Result<(), ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        let context = self.context(NativeParentOrdinal(0), row)?;
        self.visit_observed_findings(row, &context, anchor, eval, emit)
    }

    pub(in super::super) fn visit_observed_findings(
        &self,
        row: RowRef<'_>,
        context: &ObservationContext<'_>,
        anchor: &SelectedAnchor,
        eval: &mut EvalContext<'_>,
        mut emit: impl FnMut(ModelFinding) -> Result<(), ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        self.visit_current(
            row,
            context,
            None,
            eval,
            |clause, _, receiver, verdict, _| {
                if !matches!(verdict, ClauseEvaluationVerdict::True) {
                    let finding = invariant_finding(clause, receiver, anchor.clone(), verdict)
                        .ok_or_else(|| stop(BROKEN))?;
                    emit(finding)?;
                }
                Ok(ControlFlow::Continue(()))
            },
        )
    }

    /// Lend the actual successor together with its original C3 binding.
    #[implements("FR-1097-AC-9", "FR-1097-AC-10")]
    pub fn step_observation_context<'a>(
        &'a self,
        parent: NativeParentOrdinal,
        step: StepRef<'a>,
    ) -> Result<ObservationContext<'a>, ExpansionFailure> {
        if !self.admits_row(step.parent) || !self.admits_row(step.post_state()) {
            return Err(stop(BROKEN));
        }
        ObservationContext::for_successor(
            &self.system.observation_owner,
            self.discovery_key(),
            parent,
            step,
            self.system.native_candidate_meter().limit(),
        )
        .ok_or_else(|| stop(BROKEN))
    }

    /// Lend the exact child of an authenticated product parent visit.
    ///
    /// The parent context supplies the producer's ordinal independently of
    /// the consumer's retained product ID.
    #[implements("FR-1097-AC-9", "FR-1097-AC-10")]
    pub fn product_child_observation<'a>(
        &'a self,
        parent: &ObservationContext<'_>,
        step: StepRef<'a>,
    ) -> Result<ObservationContext<'a>, ExpansionFailure> {
        if !step.is_successor_of_context(parent) {
            return Err(stop(BROKEN));
        }
        let (_, ordinal, _, _) = parent.relation.ok_or_else(|| stop(BROKEN))?;
        self.step_observation_context(ordinal, step)
    }

    #[implements("FR-1097-AC-10")]
    fn visit_current<'a>(
        &'a self,
        row: RowRef<'a>,
        context: &ObservationContext<'a>,
        selected: Option<usize>,
        eval: &mut EvalContext<'_>,
        mut visit: impl FnMut(
            &ClauseInfo,
            Observation<'a>,
            &ObjectReference,
            ClauseEvaluationVerdict,
            Option<ExpressionLocation>,
        ) -> Result<ControlFlow<()>, ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        let current = self.checked_observation_row(context)?;
        if current != row || !std::ptr::eq(current.bytes(), row.bytes()) {
            return Err(stop(BROKEN));
        }
        let step = context.binding();
        let parent = step.map_or(row, |step| step.parent);
        eval.poll()
            .map_err(|record| ExpansionFailure::Stopped(*record))?;
        let mut exact = None;
        let mut admitted_bindings = None;
        let selected_claim = selected.is_some() && selected == self.predicates.selected;
        let indices = selected.map_or(0..self.predicates.clauses.len(), |index| index..index + 1);
        for index in indices {
            let bound = &self.predicates.clauses[index];
            let clause = &self.system.clauses.invariants[index];
            let mut previous = None;
            for (receiver, predicate) in &bound.receivers {
                let receiver = &self.predicates.receivers[*receiver];
                eval.poll()
                    .map_err(|record| ExpansionFailure::Stopped(*record))?;
                let variant = self
                    .layout
                    .variant(row, &receiver.object)
                    .map_err(read_failure)?;
                if !variant.is_some_and(|variant| variant.declaration() == &receiver.declaration)
                    || previous == Some(&receiver.reference)
                {
                    continue;
                }
                previous = Some(&receiver.reference);
                let observation = Observation {
                    owner: context.owner,
                    relation: Some(self.discovery_key()),
                    step,
                    parent_origins: context.parent_origins,
                    row,
                    occurrence: &bound.occurrence,
                    receiver: Some(&receiver.reference),
                    arguments: step.map_or(&[], StepRef::arguments),
                    result: step.and_then(StepRef::result),
                    choice: step.map(StepRef::choice),
                    phase: context.phase(),
                };
                let admitted = *admitted_bindings.get_or_insert_with(|| {
                    step.is_none_or(|step| {
                        step.exact_result.is_none()
                            && (step.exact_arguments.is_empty()
                                || (selected_claim && inline_arguments_admitted(step, eval)))
                    })
                });
                let prepared = if admitted {
                    self.predicates
                        .read(self.system, &self.layout, predicate, parent, row, eval)?
                } else {
                    None
                };
                let (reading, location) = if let Some(verdict) = prepared {
                    (verdict, None)
                } else {
                    let exact = match &mut exact {
                        Some(exact) => exact,
                        slot @ None => slot.insert(RowObservations::for_predicate(
                            self.system,
                            &self.layout,
                            observation,
                            eval,
                        )?),
                    };
                    read_interpreted(self.system, exact, clause, observation, eval)?
                };
                if visit(clause, observation, &receiver.reference, reading, location)?.is_break() {
                    return Ok(());
                }
            }
        }
        Ok(())
    }
}

// The exact clause admits every argument before evaluating even a state-only
// expression. Inline scalars have no reference origins or retained payload
// to copy. Their value admission uses the same Exact limits as checked_copy.
// An unsupported value or failed admission keeps the original exact reading.
fn inline_arguments_admitted(step: StepRef<'_>, eval: &EvalContext<'_>) -> bool {
    step.exact_arguments.iter().all(|(_, value)| {
        let inline = match value {
            Value::Boolean(_) => true,
            Value::Integer(integer) => integer.to_i128().is_some(),
            _ => false,
        };
        inline && value.checked_retained_bytes(eval.bounds()).is_ok()
    })
}

fn invariant_finding(
    clause: &ClauseInfo,
    receiver: &ObjectReference,
    anchor: SelectedAnchor,
    verdict: ClauseEvaluationVerdict,
) -> Option<ModelFinding> {
    match verdict {
        ClauseEvaluationVerdict::True => None,
        ClauseEvaluationVerdict::False => Some(ModelFinding::InvariantViolated {
            clause: clause.name.clone(),
            self_object: receiver.clone(),
            anchor,
        }),
        ClauseEvaluationVerdict::Undecided(evaluation) => {
            Some(ModelFinding::InvariantUndetermined {
                clause: clause.name.clone(),
                self_object: receiver.clone(),
                anchor,
                evaluation: Arc::new(evaluation),
            })
        }
    }
}

fn read_interpreted(
    system: &ModelSystem<'_>,
    rows: &RowObservations<'_>,
    clause: &ClauseInfo,
    observation: Observation<'_>,
    eval: &mut EvalContext<'_>,
) -> Result<(ClauseEvaluationVerdict, Option<ExpressionLocation>), ExpansionFailure> {
    let receiver = observation.receiver().ok_or_else(|| stop(BROKEN))?;
    let step = observation.step;
    let evaluation = rows
        .evaluate_clause(
            system,
            clause,
            receiver,
            step.map_or(&[], |step| step.exact_arguments),
            step.and_then(|step| step.exact_result),
            eval,
        )?
        .evaluation;
    system.check_replay_evaluation(&evaluation.outcome)?;
    let location = evaluation.location;
    let reading = verdict(evaluation.outcome, location.as_ref());
    if let ClauseEvaluationVerdict::Undecided(outcome) = &reading {
        if let Some(stop) = current_execution_failure(outcome) {
            return Err(stop);
        }
    }
    Ok((reading, location))
}

fn current_execution_failure(outcome: &ClauseOutcome) -> Option<ExpansionFailure> {
    use fsl_foundation::stop_record::{is_interruption, StopCause};
    if let ClauseOutcome::KernelStopped(record) = outcome {
        if is_interruption(record) || record.cause == StopCause::StorageLimit {
            return Some(record.clone().into());
        }
    }
    outcome.allocation_stop()
}

pub(super) fn reserve<T>(items: &mut Vec<T>, additional: usize) -> Result<(), ExpansionFailure> {
    items.try_reserve(additional).map_err(|_| {
        ExpansionFailure::allocation(
            items
                .len()
                .saturating_add(additional)
                .saturating_mul(std::mem::size_of::<T>()),
        )
    })
}
