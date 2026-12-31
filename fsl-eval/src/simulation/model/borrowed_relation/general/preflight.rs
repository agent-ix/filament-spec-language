// SPDX-License-Identifier: AGPL-3.0-or-later
//! Retain a checked parent's ordered events until its findings are complete.

use filament_exact::StorageLease;
use fsl_eval_kernel::row_view::RetainedRow;

use super::super::super::walk::ContractFinding;
use super::*;

#[derive(Default)]
pub(super) struct Preflight {
    findings: Vec<(ActionOccurrence, ContractFinding, StorageLease)>,
    events: Vec<(Event, StorageLease)>,
}

pub(super) enum Event {
    Rejected(ActionOccurrence, Option<Arc<ClauseOutcome>>),
    Enabled(StagedStep),
}

impl Preflight {
    pub(super) fn finding(
        &mut self,
        occurrence: ActionOccurrence,
        finding: ContractFinding,
        ctx: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let bytes = std::mem::size_of::<(ActionOccurrence, ContractFinding, StorageLease)>()
            .saturating_add(finding.transition.len())
            .saturating_add(finding.candidate.as_ref().map_or(0, Vec::len))
            .saturating_add(finding.clause.len());
        let lease = reserve(bytes, ctx)?;
        self.findings
            .try_reserve_exact(1)
            .map_err(|_| ExpansionFailure::allocation(bytes))?;
        self.findings.push((occurrence, finding, lease));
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

    pub(super) fn publish<S: SuccessorSink>(
        mut self,
        relation: &BorrowedRelation<'_, '_>,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        eval: &mut EvalContext<'_>,
        sink: &mut S,
    ) -> Result<bool, S::Error> {
        let finding = !self.findings.is_empty();
        self.findings
            .sort_unstable_by(|(l_occurrence, l, _), (r_occurrence, r, _)| {
                l.transition
                    .cmp(&r.transition)
                    .then_with(|| l.candidate.cmp(&r.candidate))
                    .then_with(|| l.clause.cmp(&r.clause))
                    .then_with(|| l_occurrence.ordinal().cmp(&r_occurrence.ordinal()))
            });
        for (occurrence, finding, _lease) in self.findings {
            sink.observe(
                ExpansionEvent::Finding {
                    occurrence,
                    finding: &finding.finding,
                },
                eval,
            )?;
        }
        sink.preflight_complete(eval)?;
        for (event, _lease) in self.events {
            match event {
                Event::Rejected(occurrence, reason) => {
                    observe_rejection(occurrence, reason.as_deref(), eval, sink)?
                }
                Event::Enabled(step) => step.publish(relation, parent, context, eval, sink)?,
            }
        }
        Ok(finding)
    }
}

pub(super) struct StagedStep {
    pub(super) occurrence: ActionOccurrence,
    binding: usize,
    choice: usize,
    arguments: Vec<(String, Value)>,
    result: Option<Value>,
    post: Option<RetainedRow>,
    unchanged: bool,
    effects: Vec<Effect>,
    origins: Option<fsl_semantics::model::object_environment::ReferenceOriginIndices>,
    _lease: StorageLease,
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
    pub(super) fn capture(
        invocation: &Invocation<'_>,
        occurrence: ActionOccurrence,
        choice: usize,
        parent: RowRef<'_>,
        post: RowRef<'_>,
        unchanged: bool,
        result: Option<Value>,
        effects: &[RowUpdate<'_>],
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
        let effects = try_collect(
            effects
                .iter()
                .copied()
                .map(|effect| Effect::copy(effect, eval)),
        )?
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
            effects,
            origins: origins.cloned(),
            _lease,
        })
    }

    pub(super) fn publish<S: SuccessorSink>(
        &self,
        relation: &BorrowedRelation<'_, '_>,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        eval: &mut EvalContext<'_>,
        sink: &mut S,
    ) -> Result<(), S::Error> {
        let action = relation
            .general
            .as_ref()
            .ok_or_else(|| stop(BROKEN))?
            .action_at(self.binding)?;
        let post_state = self
            .post
            .as_ref()
            .map(|row| row.row().map_err(|_| stop(BROKEN)))
            .transpose()?
            .unwrap_or(parent);
        let layout = &*relation.layout;
        let loans = try_collect(
            self.arguments
                .iter()
                .map(|(_, value)| ValueLoan::new(layout, value, eval)),
        )?
        .into_iter()
        .collect::<Result<Vec<_>, _>>()?;
        let arguments = try_collect(loans.iter().map(ValueLoan::view))?;
        let result = self
            .result
            .as_ref()
            .map(|result| ValueLoan::new(layout, result, eval))
            .transpose()?;
        let ranks = action.ranks(self.binding);
        let effects = try_collect(self.effects.iter().map(Effect::view))?;
        let label = ActionLabel {
            system: relation.system,
            action,
            arguments: &self.arguments,
        };
        let step = StepRef {
            parent,
            post_state,
            operation: &action.application.key,
            receiver: Some(&action.receiver),
            arguments: &arguments,
            exact_arguments: &self.arguments,
            argument_ranks: &ranks,
            occurrence: self.occurrence,
            choice: NativeRank::Present(self.choice as u128),
            result: result.as_ref().map(ValueLoan::view),
            exact_result: self.result.as_ref(),
            effects: &effects,
            parent_origins: context.parent_origins,
            origins: self.origins.as_ref(),
            history: context.history,
            clocks: context.clocks,
            label: &label,
        };
        sink.observe(
            if self.unchanged {
                ExpansionEvent::EnabledSelfLoop(step)
            } else {
                ExpansionEvent::Enabled(step)
            },
            eval,
        )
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
    #[trace("FR-1097-AC-6", "FR-1097-AC-9")]
    fn general_finishes_later_candidate_findings_before_the_first_edge() {
        let fixture = World::new(&Model {
            package: "test/ordered-parent-findings",
            object: "Node",
            population: "nodes",
            key: "x",
            integers: vec![("Digit", 0, 2)],
            fields: vec![
                ("x", "ix://test/ordered-parent-findings/Digit".to_owned()),
                ("marker", "ix://filament/native/Integer".to_owned()),
            ],
            operations: vec![Operation {
                name: "step",
                parameters: Vec::new(),
                modifies: vec!["x"],
            }],
            body: "invariant Live using v on M::Node at current { self.x = self.x }\n\
                post Z using v on M::Node::step { self.x = 0 or (2 div (self.x - 1)) = 2 }\n\
                post A using v on M::Node::step { self.x = 0 or (3 div (self.x - 1)) = 3 }"
                .to_owned(),
            initial: json!({"x": {"integer": "0"}, "marker": {"integer": "123"}}),
        });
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
                        .map(|(_, _, clause)| clause.as_str())
                        .collect::<Vec<_>>(),
                    ["A", "Z"]
                );
                assert!(expected.iter().all(|(_, candidate, _)| candidate.is_some()));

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
                            other => {
                                panic!("unexpected event before the first candidate: {other:?}")
                            }
                        }
                    }
                }

                let relation = system
                    .borrowed_relation(&root, "Live", ctx)
                    .expect("relation")
                    .expect("dynamic row");
                assert!(relation.uses_general_for_test());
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
            });
        };
        check(fixture.system());
        fixture.with_package_system(check);
    }
}
