// SPDX-License-Identifier: AGPL-3.0-or-later
//! Retain a checked parent's ordered events until its findings are complete.

use crate::simulation::runtime_contract::{BoundChoiceGroup, ChoiceGroupEvent};
use filament_exact::StorageLease;
use fsl_eval_kernel::row_view::RetainedRow;
use triomphe::Arc as TicketArc;

use super::super::super::{retained, walk::ContractFinding, ModelFinding, SharedClauseOutcome};
use super::super::{canonical, ordered::OrderedSuccessors, ordered_runs::OrderedRuns};
use super::*;

mod spool;
use spool::StepRuns;

#[derive(Default)]
pub(super) struct Preflight {
    findings: Vec<StagedFinding>,
    events: Vec<(Event, StorageLease)>,
    successful: Option<OrderedSuccessors<TicketArc<StagedStep>>>,
    runs: Option<StepRuns>,
}

struct StagedFinding {
    occurrence: ActionOccurrence,
    finding: ContractFinding,
    order: usize,
    _lease: StorageLease,
}

pub(super) enum Event {
    Enabled(TicketArc<StagedStep>),
    Rejected(ActionOccurrence, Option<Arc<ClauseOutcome>>),
    CompleteGroup {
        binding: u128,
        arguments: Vec<(String, Value)>,
    },
}

impl Preflight {
    pub(super) fn finding(
        &mut self,
        occurrence: ActionOccurrence,
        label: &NativeScalarAction,
        candidate: Option<&crate::simulation::StateKey>,
        clause: String,
        reason: ClauseOutcome,
        ctx: &EvalContext<'_>,
    ) -> Result<Arc<ClauseOutcome>, ExpansionFailure> {
        let bytes = std::mem::size_of::<StagedFinding>()
            .saturating_add(label.key.len())
            .saturating_add(candidate.map_or(0, crate::simulation::StateKey::byte_len))
            .saturating_add(clause.len().saturating_mul(2))
            .saturating_add(retained::arc_allocation(&reason));
        let lease = reserve(bytes, ctx)?;
        self.findings
            .try_reserve_exact(1)
            .map_err(|_| ExpansionFailure::allocation(bytes))?;
        // The published finding and the rejection share this original
        // outcome through the existing retained-refusal API.
        let outcome = Arc::new(reason);
        let finding = ModelFinding::ContractUndetermined {
            transition: label.transition.clone(),
            candidate: candidate.cloned(),
            clause: clause.clone(),
            evaluation: SharedClauseOutcome::from_reading(Arc::clone(&outcome)),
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
        Ok(outcome)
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
                Event::Rejected(..) => {}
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

    pub(super) fn enabled(
        &mut self,
        step: TicketArc<StagedStep>,
        relation: &BorrowedRelation<'_, '_>,
        parent: RowRef<'_>,
        eval: &mut EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let label = step
            .label(relation)?
            .encode(eval)
            .map_err(|error| canonical::expansion_failure(error.into()))?;
        let successful = self.successful.get_or_insert_with(OrderedSuccessors::new);
        // The staged step already owns its builder charge. Scratch headroom
        // can prompt a run, while an in-memory push charges only the new entry.
        if self.runs.is_none() && successful.needs_run(label.len(), eval) {
            if let Some(runs) = OrderedRuns::try_new(eval) {
                let mut runs = StepRuns::new(runs);
                let tile = std::mem::replace(successful, OrderedSuccessors::new());
                for (label, _, step) in tile.into_unsorted() {
                    runs.push(&step, &label, relation, parent, eval)?;
                }
                self.runs = Some(runs);
            }
        }
        if let Some(runs) = &mut self.runs {
            runs.push(&step, &label, relation, parent, eval)
        } else {
            successful.push(label, step.occurrence.ordinal(), 0, eval, || Ok(step))
        }
    }

    pub(super) fn publish<S: SuccessorSink>(
        mut self,
        relation: &BorrowedRelation<'_, '_>,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        eval: &mut EvalContext<'_>,
        sink: &mut S,
    ) -> Result<bool, S::Error> {
        let finding = self.publish_findings(eval, sink)?;
        for (event, _) in self.events {
            match event {
                Event::Rejected(occurrence, reason) => {
                    observe_rejection(occurrence, reason.as_deref(), eval, sink)?
                }
                _ => return Err(stop(BROKEN).into()),
            }
        }
        if let Some(runs) = self.runs {
            runs.publish(relation, parent, context, eval, sink)?;
        } else if let Some(successful) = self.successful {
            successful.publish(
                eval,
                |step, eval| {
                    relation
                        .project_canonical_key(step.post_row(parent)?, eval)
                        .map_err(canonical::expansion_failure)
                },
                |step, _, eval| {
                    StagedStep::publish(&step, relation, parent, context, false, eval, sink)
                },
            )?;
        }
        Ok(finding)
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
    post: Option<StagedPost>,
    unchanged: bool,
    limits: filament_exact::ValueLimits,
    effects: Vec<Effect>,
    origins: Option<fsl_semantics::model::object_environment::ReferenceOriginIndices>,
    _lease: StorageLease,
}

enum StagedPost {
    Retained(RetainedRow),
    Scratch(RowBuffer),
}

enum Effect {
    Field(DeclarationKey, ObjectReference, DeclarationKey, FieldValue),
    Create(DeclarationKey, ObjectReference),
    Remove(DeclarationKey, ObjectReference),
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
    fn post_row<'loan>(
        &'loan self,
        parent: RowRef<'loan>,
    ) -> Result<RowRef<'loan>, ExpansionFailure> {
        self.post
            .as_ref()
            .map(|row| {
                match row {
                    StagedPost::Retained(row) => row.row(),
                    StagedPost::Scratch(row) => row.try_row(parent.schema()),
                }
                .map_err(|_| stop(BROKEN))
            })
            .transpose()
            .map(|row| row.unwrap_or(parent))
    }

    fn label<'loan, 'model>(
        &'loan self,
        relation: &'loan BorrowedRelation<'_, 'model>,
    ) -> Result<ActionLabel<'loan, 'model>, ExpansionFailure> {
        let action = relation.general.action_at(self.binding)?;
        Ok(ActionLabel {
            system: relation.system,
            action,
            arguments: &self.arguments,
        })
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
        eval: &EvalContext<'_>,
    ) -> Result<Self, ExpansionFailure> {
        let retain = !std::ptr::eq(parent.bytes(), post.bytes());
        let row_bytes = if retain {
            post.retention_bytes()
                .ok_or_else(|| allocation::<RetainedRow>())?
        } else {
            0
        };
        let _lease = reserve(
            row_bytes
                .saturating_add(effects.len().saturating_mul(std::mem::size_of::<Effect>()))
                .saturating_add(
                    invocation
                        .arguments
                        .len()
                        .saturating_mul(std::mem::size_of::<(String, Value)>()),
                ),
            eval,
        )?;
        let post = retain
            .then(|| {
                post.retain()
                    .map(StagedPost::Retained)
                    .map_err(|_| ExpansionFailure::allocation(row_bytes))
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
        expose_prepared_choice: bool,
        eval: &mut EvalContext<'_>,
        sink: &mut S,
    ) -> Result<(), S::Error> {
        let step = &**staged;
        let label = step.label(relation)?;
        let action = label.action;
        let layout = &*relation.layout;
        let post_state = layout
            .canonical_row_view(step.post_row(parent)?)
            .map_err(read_failure)?;
        let loans = try_collect(
            step.arguments
                .iter()
                .map(|(_, value)| ValueLoan::new(layout, relation.system.types, value, eval)),
        )?
        .into_iter()
        .collect::<Result<Vec<_>, _>>()?;
        let arguments = try_collect(loans.iter().map(ValueLoan::view))?;
        let result = step
            .result
            .as_ref()
            .map(|result| ValueLoan::new(layout, relation.system.types, result, eval))
            .transpose()?;
        let ranks = action.ranks(step.binding);
        let effects = try_collect(step.effects.iter().map(Effect::view))?;
        let loan = StepRef {
            parent,
            post_state,
            operation: &action.application.key,
            receiver: Some(&action.receiver),
            arguments: &arguments,
            exact_arguments: &step.arguments,
            argument_ranks: &ranks,
            occurrence: step.occurrence,
            choice: NativeRank::Present(step.choice),
            result: result.as_ref().map(ValueLoan::view),
            exact_result: step.result.as_ref(),
            effects: &effects,
            prepared: expose_prepared_choice.then_some(staged),
            parent_origins: context.parent_origins,
            origins: step.origins.as_ref(),
            history: context.history,
            clocks: context.clocks,
            label: &label,
        };
        sink.observe(
            if step.unchanged {
                ExpansionEvent::EnabledSelfLoop(loan)
            } else {
                ExpansionEvent::Enabled(loan)
            },
            eval,
        )
    }
}

impl StagedStep {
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
    use crate::simulation::expansion::ExpansionLimit;
    use crate::simulation::runtime_contract::ActionKernel;
    use crate::simulation::sampled::world::{initial, Model, Operation, World};
    use crate::simulation::{StateKey, TransitionSystem};
    use ix_trace_rs::trace;
    use serde_json::json;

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
        merge_verdict(
            &mut verdict,
            Undecided(ClauseOutcome::KernelUndefined(Undefined::DivisionByZero)),
            String::new,
            &ctx,
        )
        .unwrap();
        let Verdict::Partial(partials) = &verdict else {
            panic!("the original typed reason must still be owned");
        };
        assert!(matches!(
            &partials[0].1,
            ClauseOutcome::KernelUndefined(Undefined::DivisionByZero)
        ));

        merge_verdict(&mut verdict, False, || panic!("false needs no name"), &ctx).unwrap();
        assert!(matches!(verdict, Verdict::False));
        assert!(ctx.builder().reserve(bytes).is_ok());
    }

    #[test]
    #[trace("FR-1070-AC-14", "FR-1097-AC-9", "FR-126-AC-26")]
    fn enabled_steps_follow_transition_then_post_key_without_renumbering() {
        let package = "test/ordered-successors";
        let digit = format!("ix://{package}/Digit");
        let fixture = |maximum| {
            World::new(&Model {
                package,
                object: "Node",
                population: "nodes",
                key: "x",
                integers: vec![("Digit", 0, maximum)],
                fields: vec![("x", digit.clone())],
                operations: vec![
                    Operation {
                        name: "bind",
                        parameters: vec![("n", digit.clone())],
                        modifies: Vec::new(),
                    },
                    Operation {
                        name: "write",
                        parameters: Vec::new(),
                        modifies: vec!["x"],
                    },
                ],
                body: "invariant Live using v on M::Node at current { self.x = self.x }".to_owned(),
                initial: json!({"x": {"integer": "0"}}),
            })
        };

        #[derive(Default)]
        struct Capture {
            arguments: Vec<(u128, NativeRowOrdinal)>,
            choices: Vec<(u128, NativeRowOrdinal)>,
        }

        impl SuccessorSink for Capture {
            type Error = ExpansionFailure;

            fn observe(
                &mut self,
                event: ExpansionEvent<'_>,
                _: &mut EvalContext<'_>,
            ) -> Result<(), Self::Error> {
                let (ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step)) = event
                else {
                    panic!("the fixture has only successful occurrences: {event:?}");
                };
                let ordinal = step.occurrence().ordinal();
                match step.argument_ranks() {
                    [NativeRank::Present(rank)] => self.arguments.push((*rank, ordinal)),
                    [] => {
                        let NativeRank::Present(rank) = step.choice() else {
                            panic!("the write exposes its original frame choice");
                        };
                        self.choices.push((rank, ordinal));
                    }
                    _ => panic!("unexpected fixture argument ranks"),
                }
                Ok(())
            }
        }

        crate::simulation::test_route::with_ctx(|ctx| {
            use filament_exact::{StorageBudget, StorageClass};

            use super::super::super::ordered_runs::{
                take_opened_for_test, with_scratch_denied_for_test,
            };

            for (maximum, constrained_builder) in
                [(10, false), (32, false), (194, false), (2_048, true)]
            {
                let fixture = fixture(maximum);
                let system = fixture.system();
                let root = initial(&system);
                let relation = system
                    .borrowed_relation(&root, "Live", ctx)
                    .unwrap()
                    .unwrap();
                let row = relation.root().row_view().unwrap();
                let context = relation.context(NativeParentOrdinal(0), row).unwrap();
                let mut captured = Capture::default();
                let builder_bytes = if constrained_builder {
                    256 * 1024
                } else {
                    crate::simulation::test_route::storage().builder_bytes
                };
                let storage = StorageBudget::new(StorageClass::Builder, builder_bytes);
                let mut eval = EvalContext::route_root_with_owner(ctx.bounds(), storage);
                take_opened_for_test();
                let result = with_scratch_denied_for_test(true, || {
                    relation.expand(
                        row,
                        &context,
                        &mut eval,
                        &mut ExpansionScratch::new(&mut []),
                        &mut captured,
                    )
                });
                if constrained_builder {
                    assert_eq!(
                        result
                            .as_ref()
                            .expect_err("the available builder capacity cannot hold the parent")
                            .limit(),
                        Some(ExpansionLimit::Storage(StorageClass::Builder)),
                    );
                    assert!(captured.arguments.is_empty() && captured.choices.is_empty());
                    assert_eq!(take_opened_for_test(), 0);
                    continue;
                }
                let summary = result.unwrap();
                assert!(summary.enabled);
                let mut expected: Vec<_> = (0..=maximum as u128).collect();
                expected.sort_by_key(|rank| rank.to_string());
                assert_eq!(take_opened_for_test(), 0);
                for sequence in [captured.arguments, captured.choices] {
                    assert_eq!(
                        sequence.iter().map(|(rank, _)| *rank).collect::<Vec<_>>(),
                        expected
                    );
                    let position =
                        |rank| sequence.iter().find(|(value, _)| *value == rank).unwrap().1;
                    assert!(position(10) > position(2));
                }

                if maximum == 10 {
                    let mut steps = Vec::new();
                    relation
                        .visit_choices(&context, &mut eval, |_, choice| {
                            let step = choice.prepared.unwrap();
                            if !step.arguments.is_empty() && steps.len() < 2 {
                                steps.push(step);
                            }
                            Ok(())
                        })
                        .unwrap();
                    let [first, second]: [TicketArc<StagedStep>; 2] =
                        steps.try_into().ok().unwrap();
                    let label_len = |step: &StagedStep| {
                        step.label(&relation).unwrap().encode(&eval).unwrap().len()
                    };
                    assert_eq!(label_len(&first), label_len(&second));
                    let expected = [first.occurrence.ordinal(), second.occurrence.ordinal()];

                    let mut preflight = Preflight::default();
                    let live = eval.builder().live();
                    preflight.enabled(first, &relation, row, &mut eval).unwrap();
                    let entry_bytes = eval.builder().live() - live;
                    let headroom = eval.builder().bound() - eval.builder().live();
                    // Leave space for the second entry and no space for scratch headroom.
                    let pressure = eval.builder().reserve(headroom - entry_bytes).unwrap();
                    with_scratch_denied_for_test(true, || {
                        preflight.enabled(second, &relation, row, &mut eval)
                    })
                    .unwrap();
                    assert_eq!(eval.builder().live(), eval.builder().bound());
                    assert!(preflight.runs.is_none());
                    drop(pressure);

                    let mut captured = Capture::default();
                    preflight
                        .publish(&relation, row, &context, &mut eval, &mut captured)
                        .unwrap();
                    assert_eq!(captured.arguments, [(0, expected[0]), (1, expected[1])]);
                    assert!(captured.choices.is_empty());
                }
            }
        });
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
