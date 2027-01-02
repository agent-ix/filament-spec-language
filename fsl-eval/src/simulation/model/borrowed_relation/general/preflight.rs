// SPDX-License-Identifier: AGPL-3.0-or-later
//! Retain a checked parent's ordered events until its findings are complete.

use crate::simulation::runtime_contract::{BoundChoiceGroup, ChoiceGroupEvent};
use filament_exact::StorageLease;
use fsl_eval_kernel::row_view::RetainedRow;
use triomphe::Arc as TicketArc;

use super::super::super::{retained, walk::ContractFinding, ModelFinding, SharedClauseOutcome};
use super::*;

#[derive(Default)]
pub(super) struct Preflight {
    findings: Vec<StagedFinding>,
    events: Vec<(Event, StorageLease)>,
}

/// Source-ordered disabled and partial events awaiting the parent barrier.
#[derive(Default)]
pub(super) struct RejectionWindow {
    events: Scratch<StagedRejection>,
}

struct StagedRejection {
    occurrence: ActionOccurrence,
    reason: Option<Arc<ClauseOutcome>>,
    _lease: Option<StorageLease>,
}

impl RejectionWindow {
    pub(super) fn stage(
        &mut self,
        occurrence: ActionOccurrence,
        reason: Option<RejectionReading>,
        capacity: &mut StageCapacity<'_>,
        eval: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let bytes = reason.as_ref().map_or(0, RejectionReading::retained_bytes);
        capacity.add(0, bytes as u128)?;
        let lease = reason.as_ref().map(|_| reserve(bytes, eval)).transpose()?;
        capacity.push(
            &mut self.events,
            StagedRejection {
                occurrence,
                reason: reason.map(RejectionReading::into_shared),
                _lease: lease,
            },
            true,
            eval,
        )
    }

    pub(super) fn publish<S: SuccessorSink>(
        &mut self,
        eval: &mut EvalContext<'_>,
        sink: &mut S,
    ) -> Result<(), S::Error> {
        for event in self.events.drain() {
            eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            observe_rejection(event.occurrence, event.reason.as_deref(), eval, sink)?;
        }
        Ok(())
    }
}

struct StagedFinding {
    occurrence: ActionOccurrence,
    finding: ContractFinding,
    order: usize,
    _lease: StorageLease,
}

pub(super) enum Event {
    Enabled(TicketArc<StagedStep>),
    CompleteGroup {
        binding: u128,
        arguments: Vec<(String, Value)>,
    },
}

impl Preflight {
    pub(super) fn finding_shared(
        &mut self,
        occurrence: ActionOccurrence,
        label: &NativeScalarAction,
        candidate: Option<&crate::simulation::StateKey>,
        clause: String,
        outcome: Arc<ClauseOutcome>,
        capacity: Option<&mut StageCapacity<'_>>,
        ctx: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let candidate_bytes = candidate.map_or(0, |candidate| {
            let wire = candidate.as_bytes();
            wire.len()
                .saturating_add(if capacity.is_some() {
                    wire.len()
                } else {
                    retained::arc_allocation(wire)
                })
                .saturating_add(reselection::state_key_control_bytes())
        });
        let bytes = std::mem::size_of::<StagedFinding>()
            .saturating_add(label.transition.retained_bytes())
            .saturating_add(label.key.len())
            .saturating_add(candidate_bytes)
            .saturating_add(clause.capacity().saturating_add(clause.len()))
            .saturating_add(retained::arc_allocation(outcome.as_ref()));
        let old = self.findings.capacity();
        let replacement = u128::from(old == self.findings.len()) * (old as u128);
        let mut capacity = capacity;
        if let Some(capacity) = &mut capacity {
            capacity.add(
                1 + replacement,
                bytes as u128 + replacement * std::mem::size_of::<StagedFinding>() as u128,
            )?;
        }
        let lease = reserve(bytes, ctx)?;
        self.findings
            .try_reserve_exact(1)
            .map_err(|_| ExpansionFailure::allocation(bytes))?;
        if let Some(capacity) = capacity.filter(|_| replacement != 0) {
            let mut usage = *capacity.usage;
            usage.staged_output_slots -= replacement;
            usage.staged_output_bytes -= replacement * std::mem::size_of::<StagedFinding>() as u128;
            capacity.restore(usage)?;
        }
        // The published finding and the rejection share this original
        // outcome through the existing retained-refusal API.
        let finding = ModelFinding::ContractUndetermined {
            transition: label.transition.clone(),
            candidate: candidate.cloned(),
            clause: clause.clone(),
            evaluation: SharedClauseOutcome::from_reading(outcome),
        };
        self.findings.push(StagedFinding {
            occurrence,
            finding: ContractFinding {
                transition: label.key.to_vec(),
                candidate: candidate.map(|key| key.as_bytes().to_vec()),
                clause,
                finding,
                case: None,
            },
            order: self.findings.len(),
            _lease: lease,
        });
        Ok(())
    }

    pub(super) fn event(
        &mut self,
        event: Event,
        ctx: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let bytes = std::mem::size_of::<(Event, StorageLease)>();
        let lease = reserve(bytes, ctx)?;
        self.events
            .try_reserve_exact(1)
            .map_err(|_| ExpansionFailure::allocation(bytes))?;
        self.events.push((event, lease));
        Ok(())
    }

    fn sort_findings(&mut self) {
        // A result alternative can have the same transition, post key, clause
        // and frame as another result. Preserve their evaluated order.
        self.findings.sort_unstable_by(|left, right| {
            left.finding
                .transition
                .cmp(&right.finding.transition)
                .then_with(|| left.finding.candidate.cmp(&right.finding.candidate))
                .then_with(|| left.finding.clause.cmp(&right.finding.clause))
                .then_with(|| left.order.cmp(&right.order))
        });
    }

    pub(super) fn publish_groups<'parent>(
        mut self,
        prepared: &PreparedActions<'_>,
        parent: RowRef<'parent>,
        eval: &mut EvalContext<'_>,
        mut visit: impl FnMut(
            ChoiceGroupEvent<'_, 'parent>,
            &mut EvalContext<'_>,
        ) -> Result<(), ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        self.sort_findings();
        for item in &self.findings {
            visit(
                ChoiceGroupEvent::Finding {
                    occurrence: item.occurrence,
                    finding: &item.finding.finding,
                },
                eval,
            )?;
        }
        visit(ChoiceGroupEvent::PreflightComplete, eval)?;
        let mut alternatives = Vec::new();
        for (event, _lease) in self.events {
            match event {
                Event::Enabled(step) => {
                    alternatives
                        .try_reserve(1)
                        .map_err(|_| allocation::<BoundChoice<'_>>())?;
                    alternatives.push(BoundChoice {
                        parent,
                        occurrence: step.occurrence,
                        prepared: Some(step),
                    });
                }
                Event::CompleteGroup { binding, arguments } => {
                    let action = prepared.action_at(binding)?;
                    visit(
                        ChoiceGroupEvent::Complete(BoundChoiceGroup {
                            operation: &action.application.key,
                            receiver: &action.receiver,
                            arguments: &arguments,
                            choices: &alternatives,
                        }),
                        eval,
                    )?;
                    alternatives.clear();
                }
            }
        }
        Ok(())
    }

    pub(super) fn publish_findings<S: SuccessorSink>(
        &mut self,
        eval: &mut EvalContext<'_>,
        sink: &mut S,
    ) -> Result<bool, S::Error> {
        self.sort_findings();
        let finding = !self.findings.is_empty();
        for item in self.findings.drain(..) {
            sink.observe(
                ExpansionEvent::Finding {
                    occurrence: item.occurrence,
                    finding: &item.finding.finding,
                },
                eval,
            )?;
        }
        sink.preflight_complete(eval)?;
        Ok(finding)
    }
}

pub(in crate::simulation) struct StagedStep {
    pub(super) occurrence: ActionOccurrence,
    binding: u128,
    choice: u128,
    arguments: Vec<(String, Value)>,
    result: Option<Value>,
    post: Option<RetainedRow>,
    unchanged: bool,
    limits: filament_exact::ValueLimits,
    effects: Vec<Effect>,
    origins: Option<fsl_semantics::model::object_environment::ReferenceOriginIndices>,
    _lease: StorageLease,
}

pub(super) enum Effect {
    Field(DeclarationKey, ObjectReference, DeclarationKey, FieldValue),
    Create(DeclarationKey, ObjectReference),
    Remove(DeclarationKey, ObjectReference),
}

pub(super) fn value_payload(
    value: &Value,
    eval: &EvalContext<'_>,
) -> Result<usize, ExpansionFailure> {
    let bytes = value
        .checked_retained_bytes(eval.bounds())
        .map_err(ExpansionFailure::from_stop)?;
    Ok(bytes.saturating_sub(std::mem::size_of::<Value>()))
}

pub(super) fn declaration_payload(key: &DeclarationKey) -> usize {
    key.package.len().saturating_add(key.node.len())
}

impl Effect {
    fn copy(update: RowUpdate<'_>, ctx: &EvalContext<'_>) -> Result<Self, ExpansionFailure> {
        Ok(match update {
            RowUpdate::Field {
                population,
                object,
                field,
                value,
            } => Self::Field(
                population.clone(),
                object.clone(),
                field.clone(),
                match value {
                    FieldValue::Present(value) => FieldValue::Present(
                        value
                            .checked_copy(ctx.bounds())
                            .map_err(ExpansionFailure::from_stop)?,
                    ),
                    FieldValue::Absent => FieldValue::Absent,
                    FieldValue::Null => FieldValue::Null,
                },
            ),
            RowUpdate::Create { population, object } => {
                Self::Create(population.clone(), object.clone())
            }
            RowUpdate::Remove { population, object } => {
                Self::Remove(population.clone(), object.clone())
            }
        })
    }

    fn view(&self) -> RowUpdate<'_> {
        match self {
            Self::Field(population, object, field, value) => RowUpdate::Field {
                population,
                object,
                field,
                value,
            },
            Self::Create(population, object) => RowUpdate::Create { population, object },
            Self::Remove(population, object) => RowUpdate::Remove { population, object },
        }
    }
}

impl StagedStep {
    pub(super) fn capture_projected(
        occurrence: ActionOccurrence,
        binding: u128,
        choice: u128,
        arguments: Vec<(String, Value)>,
        post: RowRef<'_>,
        unchanged: bool,
        result: Option<Value>,
        origins: Option<&fsl_semantics::model::object_environment::ReferenceOriginIndices>,
        effects: impl Iterator<Item = Result<Effect, ExpansionFailure>>,
        effect_count: usize,
        effect_identity_bytes: usize,
        mut admit: impl FnMut(usize) -> Result<(), ExpansionFailure>,
        eval: &EvalContext<'_>,
    ) -> Result<Self, ExpansionFailure> {
        let row_bytes = if unchanged {
            0
        } else {
            post.retention_bytes()
                .ok_or_else(|| allocation::<RetainedRow>())?
        };
        let bytes = std::mem::size_of::<Self>()
            .saturating_add(std::mem::size_of::<std::sync::atomic::AtomicUsize>())
            .saturating_add(effect_count.saturating_mul(std::mem::size_of::<Effect>()))
            .saturating_add(effect_identity_bytes)
            .saturating_add(std::mem::size_of_val(arguments.as_slice()))
            .saturating_add(row_bytes);
        let bytes = arguments.iter().try_fold(bytes, |total, (name, value)| {
            Ok::<_, ExpansionFailure>(
                total
                    .saturating_add(name.capacity())
                    .saturating_add(value_payload(value, eval)?),
            )
        })?;
        let mut bytes = bytes.saturating_add(
            result
                .as_ref()
                .map(|value| value_payload(value, eval))
                .transpose()?
                .unwrap_or(0),
        );
        admit(bytes)?;
        let mut _lease = reserve(bytes, eval)?;
        let post = if unchanged {
            None
        } else {
            Some(
                post.retain()
                    .map_err(|_| ExpansionFailure::allocation(bytes))?,
            )
        };
        let mut copied = Vec::new();
        copied
            .try_reserve_exact(effect_count)
            .map_err(|_| allocation::<Effect>())?;
        for effect in effects {
            let effect = effect?;
            if let Effect::Field(_, _, _, FieldValue::Present(value)) = &effect {
                let payload = value_payload(value, eval)?;
                if payload != 0 {
                    bytes = bytes.saturating_add(payload);
                    admit(bytes)?;
                    _lease.resize(filament_exact::length_amount(bytes))?;
                }
            }
            copied.push(effect);
        }
        Ok(Self {
            occurrence,
            binding,
            choice,
            arguments,
            result,
            post,
            unchanged,
            limits: *eval.bounds().limits(),
            effects: copied,
            origins: origins.cloned(),
            _lease,
        })
    }

    pub(super) fn capture_bytes(
        invocation: &Invocation<'_>,
        parent: RowRef<'_>,
        post: RowRef<'_>,
        effects: &FrameEffects<'_>,
        result: Option<&Value>,
        origins: Option<&fsl_semantics::model::object_environment::ReferenceOriginIndices>,
        eval: &EvalContext<'_>,
    ) -> Result<usize, ExpansionFailure> {
        let row_bytes = if std::ptr::eq(parent.bytes(), post.bytes()) {
            0
        } else {
            post.retention_bytes()
                .ok_or_else(|| allocation::<RetainedRow>())?
        };
        // TicketArc has a single strong-count word preceding the aligned payload.
        let ticket = std::alloc::Layout::new::<std::sync::atomic::AtomicUsize>()
            .extend(std::alloc::Layout::new::<Self>())
            .map_err(|_| allocation::<Self>())?
            .0
            .pad_to_align()
            .size();
        let mut bytes = ticket
            .saturating_add(row_bytes)
            .saturating_add(effects.len().saturating_mul(std::mem::size_of::<Effect>()))
            .saturating_add(std::mem::size_of_val(invocation.arguments));
        if let Some(result) = result {
            bytes = bytes.saturating_add(value_payload(result, eval)?);
        }
        for (name, value) in invocation.arguments {
            bytes = bytes
                .saturating_add(name.len())
                .saturating_add(value_payload(value, eval)?);
        }
        for effect in effects.updates() {
            let (population, object) = match effect {
                RowUpdate::Field {
                    population,
                    object,
                    field,
                    value,
                } => {
                    bytes = bytes.saturating_add(declaration_payload(field));
                    if let FieldValue::Present(value) = value {
                        bytes = bytes.saturating_add(value_payload(value, eval)?);
                    }
                    (population, object)
                }
                RowUpdate::Create { population, object }
                | RowUpdate::Remove { population, object } => (population, object),
            };
            let identity = retained::reference(object, eval.bounds(), eval.builder())
                .map_err(ExpansionFailure::from_stop)?;
            bytes = bytes
                .saturating_add(declaration_payload(population))
                .saturating_add(identity.saturating_sub(std::mem::size_of::<Value>()));
        }
        if let Some(origins) = origins.filter(|origins| {
            invocation
                .observations
                .origins
                .as_ref()
                .is_none_or(|parent| !origins.shares_storage_with(parent))
        }) {
            let delta = retained::origin_delta_custody(origins, eval.bounds(), eval.builder())
                .map_err(ExpansionFailure::from_stop)?
                .ok_or_else(|| allocation::<StagedStep>())?;
            bytes = bytes.saturating_add(delta);
        }
        Ok(bytes)
    }

    pub(super) fn capture(
        invocation: &Invocation<'_>,
        occurrence: ActionOccurrence,
        choice: u128,
        parent: RowRef<'_>,
        post: RowRef<'_>,
        unchanged: bool,
        result: Option<Value>,
        effects: FrameEffects<'_>,
        origins: Option<&fsl_semantics::model::object_environment::ReferenceOriginIndices>,
        measured: Option<usize>,
        eval: &EvalContext<'_>,
    ) -> Result<Self, ExpansionFailure> {
        let retain = !std::ptr::eq(parent.bytes(), post.bytes());
        let bytes = match measured {
            Some(bytes) => bytes,
            None => Self::capture_bytes(
                invocation,
                parent,
                post,
                &effects,
                result.as_ref(),
                origins,
                eval,
            )?,
        };
        let _lease = reserve(bytes, eval)?;
        let post = retain
            .then(|| {
                post.retain()
                    .map_err(|_| ExpansionFailure::allocation(bytes))
            })
            .transpose()?;
        let arguments = try_collect(invocation.arguments.iter().map(|(name, value)| {
            value
                .checked_copy(eval.bounds())
                .map(|value| (name.clone(), value))
                .map_err(ExpansionFailure::from_stop)
        }))?
        .into_iter()
        .collect::<Result<_, _>>()?;
        let effects = try_collect(effects.updates().map(|effect| Effect::copy(effect, eval)))?
            .into_iter()
            .collect::<Result<_, _>>()?;
        Ok(Self {
            occurrence,
            binding: invocation.rank,
            choice,
            arguments,
            result,
            post,
            unchanged,
            limits: *eval.bounds().limits(),
            effects,
            origins: origins.cloned(),
            _lease,
        })
    }

    pub(in crate::simulation::model) fn publish<S: SuccessorSink>(
        staged: &TicketArc<Self>,
        relation: &BorrowedRelation<'_, '_>,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        usage: ResidentUsage,
        eval: &mut EvalContext<'_>,
        sink: &mut S,
    ) -> Result<(), S::Error> {
        let action = relation.general.action_at(staged.binding)?;
        let label = ActionLabel {
            system: relation.system,
            action,
            arguments: &staged.arguments,
        };
        with_funded_label(&label, usage, eval, sink, |label, usage, eval, sink| {
            Self::publish_labeled(staged, relation, parent, context, label, usage, eval, sink)
        })
    }

    pub(super) fn publish_labeled<S: SuccessorSink>(
        staged: &TicketArc<Self>,
        relation: &BorrowedRelation<'_, '_>,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        label: &dyn TransitionLabel,
        usage: ResidentUsage,
        eval: &mut EvalContext<'_>,
        sink: &mut S,
    ) -> Result<(), S::Error> {
        eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
        let step = &**staged;
        let action = relation.general.action_at(step.binding)?;
        let post = step
            .post
            .as_ref()
            .map(|row| row.row().map_err(|_| stop(BROKEN)))
            .transpose()?
            .unwrap_or(parent);
        let layout = &*relation.layout;
        let post_state = layout.canonical_row_view(post).map_err(read_failure)?;
        with_step_loans(
            layout,
            relation.system.types,
            action,
            step.binding,
            &step.arguments,
            step.result.as_ref(),
            step.effects.iter().map(Effect::view),
            step.effects.len(),
            usage,
            eval,
            sink,
            |arguments, result, ranks, effects, eval, sink| {
                let loan = StepRef {
                    parent,
                    post_state,
                    operation: &action.application.key,
                    receiver: Some(&action.receiver),
                    arguments,
                    exact_arguments: &step.arguments,
                    argument_ranks: ranks,
                    occurrence: step.occurrence,
                    choice: NativeRank::Present(step.choice),
                    result,
                    exact_result: step.result.as_ref(),
                    effects: StepEffects::Bound(effects),
                    prepared: Some(staged),
                    parent_origins: context.parent_origins,
                    origins: step.origins.as_ref(),
                    authenticated_origins: context.origin_custody.is_authenticated(),
                    history: context.history,
                    clocks: context.clocks,
                    label,
                };
                sink.observe(
                    if step.unchanged {
                        ExpansionEvent::EnabledSelfLoop(loan)
                    } else {
                        ExpansionEvent::Enabled(loan)
                    },
                    eval,
                )
            },
        )
    }
}

impl StagedStep {
    pub(in crate::simulation::model) fn resident_usage(&self) -> ResidentUsage {
        ResidentUsage {
            staged_output_slots: 1,
            staged_output_bytes: u128::from(self._lease.bytes()),
            ..ResidentUsage::default()
        }
    }

    pub(in crate::simulation::model) fn same_selection(
        &self,
        occurrence: ActionOccurrence,
        eval: &EvalContext<'_>,
    ) -> bool {
        self.occurrence == occurrence && self.limits == *eval.bounds().limits()
    }
}

fn reserve(bytes: usize, ctx: &EvalContext<'_>) -> Result<StorageLease, ExpansionFailure> {
    let bytes = u64::try_from(bytes).map_err(|_| ExpansionFailure::allocation(bytes))?;
    ctx.builder()
        .reserve(bytes)
        .map_err(ExpansionFailure::from_stop)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::simulation::runtime_contract::ActionKernel;
    use crate::simulation::sampled::world::{initial, Model, Operation, World, BOOLEAN};
    use crate::simulation::{StateKey, TransitionSystem};
    use ix_trace_rs::trace;
    use serde_json::json;

    #[test]
    #[trace("FR-1097-AC-9", "FR-120-AC-44")]
    fn all_results_narrow_result_independent_writes_under_the_exact_candidate_bound() {
        let model = Model {
            package: "test/all-results-narrow",
            object: "Cell",
            population: "cells",
            key: "a",
            integers: Vec::new(),
            fields: vec![("flag", BOOLEAN.into())],
            operations: vec![Operation {
                name: "write",
                parameters: Vec::new(),
                modifies: vec!["flag"],
            }],
            body: "post Write using v on M::Cell::write { self.flag = true }".into(),
            initial: json!({"flag": {"boolean": false}}),
        };
        let fixture = World::with_queries(&model, &[("write", BOOLEAN)]);

        #[derive(Default)]
        struct Capture(Vec<(NativeRowOrdinal, NativeRank, bool)>);

        impl SuccessorSink for Capture {
            type Error = ExpansionFailure;

            fn observe(
                &mut self,
                event: ExpansionEvent<'_>,
                _: &mut EvalContext<'_>,
            ) -> Result<(), Self::Error> {
                let ExpansionEvent::Enabled(step) = event else {
                    panic!("the checked frame writes true: {event:?}");
                };
                let Some(Value::Boolean(value)) = step.exact_result else {
                    panic!("expected a checked Boolean result");
                };
                self.0
                    .push((step.occurrence().ordinal(), step.result_rank(), *value));
                Ok(())
            }
        }

        let run = |limit| {
            let system = fixture.system_within(limit);
            let initial = initial(&system);
            crate::simulation::test_route::with_ctx(|eval| {
                let prepared = system
                    .borrowed_product_relation(&initial, eval)
                    .unwrap()
                    .unwrap();
                let row = prepared.root().row_view().unwrap();
                let context = prepared.context(NativeParentOrdinal(3), row).unwrap();
                let mut sink = Capture::default();
                let summary = prepared.expand_all_results(
                    row,
                    &context,
                    eval,
                    &mut ExpansionScratch::new(&mut []),
                    &mut sink,
                );
                (summary, sink.0)
            })
        };

        // One invocation, one solved frame and two result attempts.
        let (summary, steps) = run(4);
        assert_eq!(summary.unwrap().candidates, 1);
        assert_eq!(
            steps,
            [
                (NativeRowOrdinal(0), NativeRank::Present(0), false),
                (NativeRowOrdinal(0), NativeRank::Present(1), true),
            ]
        );
        let (limited, steps) = run(3);
        assert_eq!(
            limited.unwrap_err().limit(),
            Some(crate::simulation::ExpansionLimit::MaxCandidates),
        );
        assert!(steps.is_empty());
    }

    #[test]
    #[trace("FR-101-AC-1", "FR-1097-AC-9", "FR-1097-AC-10")]
    fn all_results_preserve_equal_rows_and_source_ranks_across_builder_pressure() {
        use filament_exact::{StorageBudget, StorageClass};

        const RESULTS: usize = 194;
        let model = Model {
            package: "test/all-results",
            object: "Cell",
            population: "cells",
            key: "a",
            integers: vec![("Bit", 0, 1), ("Return", 0, (RESULTS - 1) as i64)],
            fields: vec![("x", "ix://test/all-results/Bit".into())],
            operations: vec![Operation {
                name: "write",
                parameters: Vec::new(),
                modifies: vec!["x"],
            }],
            body: concat!(
                "invariant Live using v on M::Cell at current { true }\n",
                "post Write using v on M::Cell::write { ",
                "if result = 0 then self.x = 0 else self.x = 1 }",
            )
            .into(),
            initial: json!({"x": {"integer": "0"}}),
        };
        let fixture = World::with_queries(&model, &[("write", &model.ident("Return"))]);
        let system = fixture.system_within((3 + 2 * RESULTS) as u64);
        let initial = initial(&system);
        let prepared = crate::simulation::test_route::with_ctx(|eval| {
            system
                .borrowed_product_relation(&initial, eval)
                .unwrap()
                .unwrap()
        });

        struct Capture<'a, 's, 'm> {
            relation: &'a BorrowedRelation<'s, 'm>,
            parent: &'a ObservationContext<'a>,
            barrier: bool,
            steps: Vec<(NativeRowOrdinal, u128, i128, Vec<u8>, bool)>,
        }

        impl SuccessorSink for Capture<'_, '_, '_> {
            type Error = ExpansionFailure;

            fn observes_disabled(&self) -> bool {
                false
            }

            fn preflight_complete(&mut self, _: &mut EvalContext<'_>) -> Result<(), Self::Error> {
                assert!(!std::mem::replace(&mut self.barrier, true));
                Ok(())
            }

            fn observe(
                &mut self,
                event: ExpansionEvent<'_>,
                _: &mut EvalContext<'_>,
            ) -> Result<(), Self::Error> {
                assert!(self.barrier);
                let (step, self_loop) = match event {
                    ExpansionEvent::Enabled(step) => (step, false),
                    ExpansionEvent::EnabledSelfLoop(step) => (step, true),
                    other => panic!("unexpected all-results event {other:?}"),
                };
                assert!(step.is_successor_of_context(self.parent));
                let post = self
                    .relation
                    .step_observation_context(NativeParentOrdinal(7), step)?;
                assert!(!step.is_successor_of_context(&post));
                let NativeRank::Present(rank) = step.result_rank() else {
                    panic!("successful return must retain its original result rank");
                };
                let Some(Value::Integer(result)) = step.exact_result else {
                    panic!("expected integer return");
                };
                self.steps.push((
                    step.occurrence().ordinal(),
                    rank,
                    result.to_i128().unwrap(),
                    step.post_state().bytes().to_vec(),
                    self_loop,
                ));
                Ok(())
            }
        }

        let run = |budget| {
            let bounds = crate::simulation::test_route::bounds();
            let storage = StorageBudget::new(StorageClass::Builder, budget);
            let mut eval = EvalContext::route_root_with_owner(&bounds, storage);
            let row = prepared.root().row_view().unwrap();
            let parent = prepared.context(NativeParentOrdinal(7), row).unwrap();
            let mut sink = Capture {
                relation: &prepared,
                parent: &parent,
                barrier: false,
                steps: Vec::new(),
            };
            let summary = prepared
                .expand_all_results(
                    row,
                    &parent,
                    &mut eval,
                    &mut ExpansionScratch::new(&mut []),
                    &mut sink,
                )
                .unwrap();
            assert!(summary.enabled && !summary.finding);
            assert_eq!(summary.candidates, 2);
            sink.steps
        };

        let steps = run(64 * 1024);
        assert_eq!(steps, run(1024 * 1024));
        assert_eq!(steps.len(), RESULTS);
        let (unchanged, changed) = steps.split_first().unwrap();
        assert_eq!(
            (&unchanged.0, unchanged.1, unchanged.2, unchanged.4),
            (&NativeRowOrdinal(0), 0, 0, true)
        );
        for (index, step) in changed.iter().enumerate() {
            assert_eq!(
                (step.0, step.1, step.4),
                (NativeRowOrdinal(1), index as u128 + 1, false)
            );
            assert_eq!(step.3, changed[0].3);
        }
        let mut returned = changed.iter().map(|step| step.2).collect::<Vec<_>>();
        returned.sort_unstable();
        assert!(returned.into_iter().eq(1..RESULTS as i128));
    }

    type Finding = (ModelTransition, Option<StateKey>, String);

    fn finding(finding: &super::super::super::super::ModelFinding) -> Finding {
        use super::super::super::super::ModelFinding::ContractUndetermined;
        let ContractUndetermined {
            transition,
            candidate,
            clause,
            evaluation,
        } = finding
        else {
            panic!("expected operation finding: {finding:?}");
        };
        assert!(matches!(
            &**evaluation,
            ClauseOutcome::KernelUndefined(filament_exact::Undefined::DivisionByZero)
        ));
        (transition.clone(), candidate.clone(), clause.clone())
    }

    #[test]
    #[trace("FR-1097-AC-9")]
    fn a_false_conjunct_discards_the_owned_partial_reason() {
        use contracts::ClauseEvaluationVerdict::{False, Undecided};
        use filament_exact::{StorageBudget, StorageClass, Undefined};

        let bounds = crate::simulation::test_route::bounds();
        let bytes = (4 * std::mem::size_of::<(String, ClauseOutcome)>()) as u64;
        let storage = StorageBudget::new(StorageClass::Builder, bytes);
        let ctx = EvalContext::route_root_with_owner(&bounds, storage);
        let mut verdict = Verdict::True;
        let mut preflight = Preflight::default();
        let mut distribution = Distribution::<NoSink>::Choices(&mut preflight);
        merge_verdict(
            &mut verdict,
            Undecided(ClauseOutcome::KernelUndefined(Undefined::DivisionByZero)),
            format_args!("undefined"),
            &mut distribution,
            &ctx,
        )
        .unwrap();
        let Verdict::Partial(partials) = &verdict else {
            panic!("the original typed reason must still be owned");
        };
        assert!(matches!(
            &partials.readings.first().unwrap().1,
            ClauseOutcome::KernelUndefined(Undefined::DivisionByZero)
        ));

        merge_verdict(
            &mut verdict,
            False,
            format_args!(""),
            &mut distribution,
            &ctx,
        )
        .unwrap();
        assert!(matches!(verdict, Verdict::False));
        assert!(ctx.builder().reserve(bytes).is_ok());
    }

    #[test]
    #[trace("FR-101-AC-1", "FR-1070-AC-14", "FR-1097-AC-9", "FR-126-AC-26")]
    fn compiled_and_interpreted_successors_share_the_bounded_ordered_window() {
        use filament_exact::{StorageBudget, StorageClass};

        let window = super::super::order::WINDOW_EDGES;
        let fanout = window + 3;
        let package = "test/ordered-successors";
        let digit = format!("ix://{package}/Digit");
        let fixture = World::new(&Model {
            package,
            object: "Node",
            population: "nodes",
            key: "x",
            integers: vec![("Digit", 0, i64::try_from(fanout - 1).unwrap())],
            fields: vec![("x", digit.clone())],
            operations: vec![
                Operation {
                    name: "bind",
                    parameters: vec![("n", digit)],
                    modifies: Vec::new(),
                },
                Operation {
                    name: "blocked",
                    parameters: Vec::new(),
                    modifies: Vec::new(),
                },
                Operation {
                    name: "write",
                    parameters: Vec::new(),
                    modifies: vec!["x"],
                },
            ],
            body: "invariant Live using v on M::Node at current { self.x = self.x }\n\
                pre Blocked using v on M::Node::blocked { false }"
                .to_owned(),
            initial: json!({"x": {"integer": "0"}}),
        });

        struct Capture<'a, 's, 'm> {
            relation: &'a BorrowedRelation<'s, 'm>,
            parent: RowRef<'a>,
            preflight_complete: bool,
            rejected: usize,
            keys: Vec<(Arc<[u8]>, Vec<u8>, NativeRowOrdinal)>,
            arguments: Vec<(u128, NativeRowOrdinal)>,
            choices: Vec<(u128, NativeRowOrdinal)>,
        }

        impl SuccessorSink for Capture<'_, '_, '_> {
            type Error = ExpansionFailure;

            fn preflight_complete(&mut self, _: &mut EvalContext<'_>) -> Result<(), Self::Error> {
                assert!(!self.preflight_complete);
                self.preflight_complete = true;
                Ok(())
            }

            fn observe(
                &mut self,
                event: ExpansionEvent<'_>,
                eval: &mut EvalContext<'_>,
            ) -> Result<(), Self::Error> {
                assert!(self.preflight_complete);
                let step = match event {
                    ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => step,
                    ExpansionEvent::Disabled { .. } => {
                        self.rejected += 1;
                        return Ok(());
                    }
                    other => panic!("unexpected fixture event: {other:?}"),
                };
                assert!(step.is_successor_of(
                    self.relation.discovery_key(),
                    self.parent,
                    NativeParentOrdinal(0),
                ));
                // Compact pages and saved occurrences both lend the same
                // authenticated selection when reopening an ordered edge.
                let choice = step.bound_choice();
                assert_eq!(choice.occurrence(), step.occurrence());
                assert!(choice
                    .prepared
                    .as_ref()
                    .is_some_and(|saved| { saved.same_selection(step.occurrence(), eval) }));
                step.post_state().check_publication().unwrap();
                // A generated page shares label and frame data. Only the
                // reopened step must be live for this particular observation.
                assert!(
                    eval.builder().live()
                        >= filament_exact::length_amount(std::mem::size_of::<StagedStep>())
                );
                let ordinal = step.occurrence().ordinal();
                self.keys.push((
                    step.encode_transition(eval).unwrap(),
                    self.relation
                        .canonical_key_bytes(step.post_state(), eval)
                        .unwrap(),
                    ordinal,
                ));
                match step.argument_ranks() {
                    [NativeRank::Present(rank)] => self.arguments.push((*rank, ordinal)),
                    [] => {
                        let NativeRank::Present(rank) = step.choice() else {
                            panic!("the write must preserve its original frame choice");
                        };
                        self.choices.push((rank, ordinal));
                    }
                    _ => panic!("unexpected fixture argument ranks"),
                }
                Ok(())
            }
        }

        let [compiled, interpreted] = crate::simulation::test_route::with_ctx(|ctx| {
            [false, true].map(|interpreted| {
                let system = fixture.system();
                let root = initial(&system);
                let relation = if interpreted {
                    system.interpreted_borrowed_relation(&root, "Live", ctx)
                } else {
                    system.borrowed_relation(&root, "Live", ctx)
                }
                .unwrap()
                .unwrap();
                assert_eq!(relation.general.compiled_count() > 0, !interpreted);
                let row = relation.root().row_view().unwrap();
                let context = relation.context(NativeParentOrdinal(0), row).unwrap();
                let storage = StorageBudget::new(StorageClass::Builder, 512 * 1024);
                let mut eval = EvalContext::route_root_with_owner(ctx.bounds(), storage.clone());
                let mut sink = Capture {
                    relation: &relation,
                    parent: row,
                    preflight_complete: false,
                    rejected: 0,
                    keys: Vec::new(),
                    arguments: Vec::new(),
                    choices: Vec::new(),
                };
                let summary = relation
                    .expand(
                        row,
                        &context,
                        &mut eval,
                        &mut ExpansionScratch::new(&mut []),
                        &mut sink,
                    )
                    .unwrap();
                assert!(summary.enabled);
                assert!(!summary.finding);
                assert_eq!(summary.candidates, (2 * fanout + 1) as u64);
                assert_eq!(sink.rejected, 1);
                assert_eq!(sink.keys.len(), 2 * fanout);
                assert!(sink.keys.windows(2).all(|pair| pair[0] < pair[1]));
                for mut ranks in [sink.arguments, sink.choices] {
                    ranks.sort_unstable();
                    assert_eq!(
                        ranks.iter().map(|(rank, _)| *rank).collect::<Vec<_>>(),
                        (0..fanout as u128).collect::<Vec<_>>()
                    );
                    assert!(ranks.windows(2).all(|pair| pair[0].1 < pair[1].1));
                }
                (storage, summary, sink.keys)
            })
        });
        let (compiled_ledger, compiled_summary, compiled_keys) = compiled;
        let (interpreted_ledger, interpreted_summary, interpreted_keys) = interpreted;
        assert_eq!(compiled_summary, interpreted_summary);
        assert_eq!(compiled_keys, interpreted_keys);
        drop(fixture);
        for storage in [compiled_ledger, interpreted_ledger] {
            assert_eq!(storage.live(), 0);
        }
    }

    #[test]
    #[trace("FR-1097-AC-9")]
    fn general_choice_groups_share_draws_and_execute_a_late_selection() {
        use crate::simulation::{ChoicePoint, ChoiceSource, StepAt};
        use crate::temporal::Numbers;

        let package = "test/borrowed-choice-groups";
        let fixture = World::new(&Model {
            package,
            object: "Node",
            population: "nodes",
            key: "x",
            integers: vec![("Digit", 0, 8)],
            fields: vec![
                ("x", format!("ix://{package}/Digit")),
                ("marker", "ix://filament/native/Integer".to_owned()),
            ],
            operations: vec![
                Operation {
                    name: "blocked",
                    parameters: Vec::new(),
                    modifies: Vec::new(),
                },
                Operation {
                    name: "observe",
                    parameters: Vec::new(),
                    modifies: Vec::new(),
                },
                Operation {
                    name: "set",
                    parameters: Vec::new(),
                    modifies: vec!["x"],
                },
            ],
            body: "invariant Live using v on M::Node at current { self.x = self.x }\n\
                pre Blocked using v on M::Node::blocked { false }"
                .to_owned(),
            initial: json!({"x": {"integer": "0"}, "marker": {"integer": "123"}}),
        });
        let check = |system: ModelSystem<'_>| {
            let root = initial(&system);
            crate::simulation::test_route::with_ctx(|ctx| {
                let relation = system
                    .interpreted_borrowed_relation(&root, "Live", ctx)
                    .unwrap()
                    .unwrap();
                let row = relation.root().row_view().unwrap();
                let context = relation.context(NativeParentOrdinal(0), row).unwrap();
                let at = StepAt {
                    seed: 5,
                    trace: 2,
                    step: 7,
                };
                let weights: [_; 9] = std::array::from_fn(|_| Numbers::of(ctx).one().unwrap());
                let mut source = ChoiceSource::seeded(at);
                let mut sizes = Vec::new();
                let mut preflight_complete = false;
                let mut drawn = None;
                let mut late = None;
                relation
                    .visit_choice_groups(&context, ctx, |event, eval| {
                        match event {
                            ChoiceGroupEvent::PreflightComplete => {
                                assert!(!preflight_complete);
                                preflight_complete = true;
                            }
                            ChoiceGroupEvent::Complete(group) => {
                                assert!(preflight_complete);
                                assert!(group.arguments().is_empty());
                                let size = group.alternatives().len();
                                sizes.push(size);
                                let selected =
                                    group.choose(&weights[..size], &mut source, eval).unwrap();
                                if size == 9 {
                                    drawn = selected.map(|choice| choice.occurrence());
                                    late = group.alternatives().last().cloned();
                                } else {
                                    assert_eq!(selected.is_some(), size == 1);
                                }
                            }
                            ChoiceGroupEvent::Finding { .. } => {
                                panic!("the parent has no findings")
                            }
                        }
                        Ok(())
                    })
                    .unwrap();
                assert_eq!(sizes, [0, 1, 9]);
                let draws = source.finish().unwrap();
                assert_eq!(draws.len(), 1);
                assert_eq!(draws[0].choice, Some(0));
                let mut replay = ChoiceSource::recorded(
                    ChoicePoint {
                        seed: at.seed,
                        trace: at.trace,
                        step: at.step,
                        choice: 0,
                    },
                    &draws,
                );
                relation
                    .visit_choice_groups(&context, ctx, |event, eval| {
                        if let ChoiceGroupEvent::Complete(group) = event {
                            let size = group.alternatives().len();
                            let selected =
                                group.choose(&weights[..size], &mut replay, eval).unwrap();
                            if size == 9 {
                                assert_eq!(selected.map(|choice| choice.occurrence()), drawn);
                            }
                        }
                        Ok(())
                    })
                    .unwrap();
                assert!(replay.finish().unwrap().is_empty());

                struct Selected {
                    expected: ActionOccurrence,
                    seen: bool,
                }
                impl SuccessorSink for Selected {
                    type Error = ExpansionFailure;

                    fn observe(
                        &mut self,
                        event: ExpansionEvent<'_>,
                        _: &mut EvalContext<'_>,
                    ) -> Result<(), Self::Error> {
                        let ExpansionEvent::Enabled(step) = event else {
                            panic!("expected the last prepared edge: {event:?}");
                        };
                        assert!(!self.seen);
                        self.seen = true;
                        assert_eq!(step.occurrence(), self.expected);
                        assert_eq!(step.choice(), NativeRank::Present(8));
                        Ok(())
                    }
                }
                let late = late.unwrap();
                let mut sink = Selected {
                    expected: late.occurrence(),
                    seen: false,
                };
                let summary = relation
                    .execute_choice(
                        late,
                        &context,
                        ctx,
                        &mut ExpansionScratch::new(&mut []),
                        &mut sink,
                    )
                    .unwrap();
                assert!(sink.seen);
                assert_eq!(summary.candidates, 1);
                assert!(summary.enabled);
            });
        };
        check(fixture.system());
        fixture.with_package_system(check);
    }

    #[test]
    #[trace("FR-1097-AC-6", "FR-1097-AC-9")]
    fn lowered_action_finishes_later_candidate_findings_before_the_first_edge() {
        let model = Model {
            package: "test/ordered-parent-findings",
            object: "Node",
            population: "nodes",
            key: "x",
            integers: vec![("Digit", 0, 2)],
            fields: vec![
                ("x", "ix://test/ordered-parent-findings/Digit".to_owned()),
                ("marker", "ix://filament/native/Integer".to_owned()),
            ],
            operations: vec![
                Operation {
                    name: "step",
                    parameters: Vec::new(),
                    modifies: vec!["x"],
                },
                Operation {
                    name: "probe",
                    parameters: Vec::new(),
                    modifies: Vec::new(),
                },
            ],
            body: "function quotient using v(divisor: Integer): Integer pure { 2 div divisor }\n\
                invariant Live using v on M::Node at current { self.x = self.x }\n\
                post Z using v on M::Node::step { self.x = 0 or quotient(self.x - 1) = 2 }\n\
                post A using v on M::Node::step { self.x = 0 or quotient(self.x - 1) > 0 }\n\
                pre BeforeShortCircuit using v on M::Node::probe { quotient(self.x) = 2 }\n\
                pre Unreached using v on M::Node::probe { false }"
                .to_owned(),
            initial: json!({"x": {"integer": "0"}, "marker": {"integer": "123"}}),
        };
        let fixture = World::with_check_mode(
            &model,
            &[("d", "filament.value.integer-division.truncating/v1")],
            filament_semantic_value::checking::CheckMode::Kernel,
        );
        let check = |system: ModelSystem<'_>| {
            let root = initial(&system);
            crate::simulation::test_route::with_ctx(|ctx| {
                let ordinary = system
                    .successors(&root, ctx)
                    .expect("ordinary parent completes");
                let expected: Vec<_> = ordinary.findings.iter().map(finding).collect();
                assert_eq!(
                    expected
                        .iter()
                        .filter(|(_, candidate, _)| candidate.is_some())
                        .map(|(_, _, clause)| clause.as_str())
                        .collect::<Vec<_>>(),
                    ["A", "Z"]
                );
                assert_eq!(
                    expected
                        .iter()
                        .filter(|(_, candidate, _)| candidate.is_none())
                        .map(|(_, _, clause)| clause.as_str())
                        .collect::<Vec<_>>(),
                    ["BeforeShortCircuit"]
                );

                struct FirstEdge<'a> {
                    expected: &'a [Finding],
                    found: Vec<Finding>,
                    complete: bool,
                }
                impl SuccessorSink for FirstEdge<'_> {
                    type Error = ExpansionFailure;
                    fn preflight_complete(
                        &mut self,
                        _: &mut EvalContext<'_>,
                    ) -> Result<(), Self::Error> {
                        assert_eq!(self.found, self.expected);
                        self.complete = true;
                        Ok(())
                    }
                    fn observe(
                        &mut self,
                        event: ExpansionEvent<'_>,
                        _: &mut EvalContext<'_>,
                    ) -> Result<(), Self::Error> {
                        match event {
                            ExpansionEvent::Finding {
                                finding: report, ..
                            } => {
                                assert!(!self.complete);
                                self.found.push(finding(report));
                                Ok(())
                            }
                            ExpansionEvent::EnabledSelfLoop(_) => {
                                assert!(self.complete);
                                Err(ExpansionFailure::allocation(123))
                            }
                            ExpansionEvent::Undefined { cause, .. } => {
                                assert!(self.complete);
                                assert!(matches!(
                                    cause,
                                    crate::temporal::UndefinedCause::Kernel(
                                        filament_exact::Undefined::DivisionByZero
                                    )
                                ));
                                Ok(())
                            }
                            other => {
                                panic!("unexpected event before the first candidate: {other:?}")
                            }
                        }
                    }
                }

                for lower in [false, true] {
                    let relation = if lower {
                        system.borrowed_relation(&root, "Live", ctx)
                    } else {
                        system.interpreted_borrowed_relation(&root, "Live", ctx)
                    }
                    .expect("relation")
                    .expect("admitted row");
                    let row = relation.root().row_view().expect("root view");
                    let context = relation
                        .context(NativeParentOrdinal(0), row)
                        .expect("original parent");
                    let mut sink = FirstEdge {
                        expected: &expected,
                        found: Vec::new(),
                        complete: false,
                    };
                    let failure = relation
                        .expand(
                            row,
                            &context,
                            ctx,
                            &mut ExpansionScratch::new(&mut []),
                            &mut sink,
                        )
                        .expect_err("the first edge terminates traversal");
                    assert!(matches!(
                        failure,
                        ExpansionFailure::Allocation {
                            requested_bytes: 123
                        }
                    ));
                }
            });
        };
        check(fixture.system());
        fixture.with_package_system(check);
    }
}
