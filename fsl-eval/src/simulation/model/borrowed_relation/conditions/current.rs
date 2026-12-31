// SPDX-License-Identifier: AGPL-3.0-or-later
//! Current-state clauses bound once to the checked C1 receivers.

use std::ops::ControlFlow;

use filament_checked::key::DeclarationKey;
use filament_exact::ObjectReference;
use filament_semantic_value::{location::ExpressionLocation, provenance::OccurrenceKey};
use fsl_eval_kernel::row_view::{RowObject, RowRef};
use ix_trace_rs::implements;

use super::super::super::{
    contracts::{verdict, ClauseEvaluationVerdict},
    native_ir::NativeModelIr,
    state_predicate::reading_from_verdict,
    ClauseInfo, ClauseOutcome, ConstraintValue, ModelFinding, ModelSystem, PackedLayout,
    PredicateReading, SelectedAnchor,
};
use super::super::{
    bind,
    observation::{read_failure, RowObservations},
    stop, BorrowedRelation, EvalContext, ExpansionFailure, NativeParentOrdinal, ObservationContext,
    StepRef, BROKEN,
};
use crate::simulation::runtime_contract::{Observation, ObservationPhase, RowLayout};

pub(in super::super) struct CurrentPredicates {
    receivers: Vec<Receiver>,
    clauses: Vec<Clause>,
    constraints: Vec<usize>,
    selected: usize,
}

struct Receiver {
    object: RowObject,
    declaration: DeclarationKey,
    reference: ObjectReference,
}

struct Clause {
    occurrence: OccurrenceKey,
    receivers: Vec<(usize, Option<usize>)>,
}

impl CurrentPredicates {
    #[implements("FR-1097-AC-10")]
    pub(in super::super) fn prepare(
        system: &ModelSystem<'_>,
        layout: &PackedLayout,
        model: Option<&NativeModelIr>,
        plan: Option<&bind::Plan>,
        invariant: &str,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, ExpansionFailure> {
        let mut receivers = Vec::new();
        for (population, references) in layout.population_references() {
            reserve(&mut receivers, references.len())?;
            for reference in references {
                ctx.poll()
                    .map_err(|record| ExpansionFailure::Stopped(*record))?;
                receivers.push(Receiver {
                    object: layout
                        .object(
                            layout
                                .object_id(population, reference)
                                .map_err(read_failure)?,
                        )
                        .map_err(read_failure)?,
                    declaration: system
                        .type_key_of(reference)
                        .ok_or_else(|| stop(BROKEN))?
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
        reserve(&mut clauses, system.clauses.invariants.len())?;
        let mut selected = None;
        for (index, clause) in system.clauses.invariants.iter().enumerate() {
            ctx.poll()
                .map_err(|record| ExpansionFailure::Stopped(*record))?;
            let entry = &system.input().state_clauses[clause.source_index];
            let mut bound = Vec::new();
            let applicable = system.clauses.invariant_receivers.for_clause(clause)?;
            let native = model.zip(plan).and_then(|(model, plan)| {
                let property = model
                    .invariants
                    .iter()
                    .position(|item| item.identity == entry.identity && item.name == entry.name)?;
                Some((model, plan, property))
            });
            for (receiver, binding) in receivers.iter().enumerate() {
                if !applicable.contains(binding.reference.object_type()) {
                    continue;
                }
                let optimized = native.and_then(|(model, plan, property)| {
                    plan.invariants.iter().position(|test| {
                        test.property == property
                            && model.layout.references[test.reference].reference
                                == binding.reference
                    })
                });
                reserve(&mut bound, 1)?;
                bound.push((receiver, optimized));
            }
            if entry.invariant && clause.name == invariant {
                selected = Some(index);
            }
            if !entry.invariant && entry.operation.is_none() {
                reserve(&mut constraints, 1)?;
                constraints.push(index);
            }
            clauses.push(Clause {
                occurrence: OccurrenceKey::new(entry.identity.clone(), entry.claim.clone()),
                receivers: bound,
            });
        }
        Ok(Self {
            receivers,
            clauses,
            constraints,
            selected: selected.ok_or_else(|| stop(BROKEN))?,
        })
    }
}

impl BorrowedRelation<'_, '_> {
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
            Some(self.predicates.selected),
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
        if context.relation.map(|(binding, ..)| binding) != Some(self.binding)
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
        let anchor = super::super::super::handler_anchor(&application.text);
        self.visit_observed_findings(step.post_state(), &context, &anchor, eval, emit)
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

    pub(in super::super) fn visit_findings_with_origins(
        &self,
        row: RowRef<'_>,
        anchor: &SelectedAnchor,
        origins: Option<&fsl_semantics::model::object_environment::ReferenceOriginIndices>,
        eval: &mut EvalContext<'_>,
        emit: impl FnMut(ModelFinding) -> Result<(), ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        let mut context = self.context(NativeParentOrdinal(0), row)?;
        context.parent_origins = origins;
        self.visit_observed_findings(row, &context, anchor, eval, emit)
    }

    fn visit_observed_findings(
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
                let finding = match verdict {
                    ClauseEvaluationVerdict::True => return Ok(ControlFlow::Continue(())),
                    ClauseEvaluationVerdict::False => ModelFinding::InvariantViolated {
                        clause: clause.name.clone(),
                        self_object: receiver.clone(),
                        anchor: anchor.clone(),
                    },
                    ClauseEvaluationVerdict::Undecided(evaluation) => {
                        ModelFinding::InvariantUndetermined {
                            clause: clause.name.clone(),
                            self_object: receiver.clone(),
                            anchor: anchor.clone(),
                            evaluation: std::sync::Arc::new(evaluation),
                        }
                    }
                };
                emit(finding)?;
                Ok(ControlFlow::Continue(()))
            },
        )
    }

    fn step_observation_context<'a>(
        &'a self,
        parent: NativeParentOrdinal,
        step: StepRef<'a>,
    ) -> Result<ObservationContext<'a>, ExpansionFailure> {
        if !self.admits_row(step.parent) {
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
        let step = context.binding();
        let parent = step.map_or(row, |step| step.parent);
        if !context.relation.is_some_and(|(binding, _, _, expected)| {
            binding == self.binding
                && expected == parent
                && std::ptr::eq(expected.bytes(), parent.bytes())
        }) || !std::sync::Arc::ptr_eq(context.owner, &self.system.observation_owner)
            || !context.clocks.is_empty()
            || !self.admits_row(row)
            || step.is_some_and(|step| {
                step.post_state() != row || !std::ptr::eq(step.post_state().bytes(), row.bytes())
            })
        {
            return Err(stop(BROKEN));
        }
        eval.poll()
            .map_err(|record| ExpansionFailure::Stopped(*record))?;
        let mut stack = Vec::new();
        let mut exact = None;
        let indices = selected.map_or(0..self.predicates.clauses.len(), |index| index..index + 1);
        for index in indices {
            let bound = &self.predicates.clauses[index];
            let clause = &self.system.clauses.invariants[index];
            let mut previous = None;
            for &(receiver, optimized) in &bound.receivers {
                let receiver = &self.predicates.receivers[receiver];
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
                    phase: step.map_or(ObservationPhase::Parent, |_| ObservationPhase::Successor),
                };
                let (reading, location) = if let Some(test) = optimized {
                    let native = self.optimized.as_ref().ok_or_else(|| stop(BROKEN))?;
                    let verdict = if native.invariant_holds(
                        &native.plan.invariants[test],
                        observation.row(),
                        &mut stack,
                    )? {
                        ClauseEvaluationVerdict::True
                    } else {
                        ClauseEvaluationVerdict::False
                    };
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

fn reserve<T>(items: &mut Vec<T>, additional: usize) -> Result<(), ExpansionFailure> {
    items.try_reserve(additional).map_err(|_| {
        ExpansionFailure::allocation(
            items
                .len()
                .saturating_add(additional)
                .saturating_mul(std::mem::size_of::<T>()),
        )
    })
}
