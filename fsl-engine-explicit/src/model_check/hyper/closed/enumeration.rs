// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordered, suspended joint choices: only the visited successor is admitted
//! and charged as a move, and a completed real tuple is judged immediately.

use std::collections::BTreeMap;
use std::ops::Range;
use std::sync::Arc;

use fsl_eval::context::EvalContext;
use fsl_eval::hyper::{
    judge_closed_tuple, ClosedExecution, ClosedInputs, ClosedStep, ClosedVerdict,
};
use fsl_eval::simulation::model::{guard_stop, GuardSite, GuardStop};
use fsl_eval::simulation::TransitionSystem;
use fsl_replay_base::model_check::hyper_counterexample::{
    HyperCounterexample, HyperCounterexampleKind,
};
use fsl_replay_base::model_check::hyper_outcome::HyperOutcome;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use ix_trace_rs::implements;

use super::super::{fault, widen, Run, Totals};
use super::reduction::{Admission, ClosedOrderMember, Order, Scope, Stop};
use super::{ConstraintReading, Reading};

struct Open {
    paths: Vec<ClosedExecution>,
    ended: Vec<bool>,
    position: usize,
}

/// Component alternatives are stored once, never their Cartesian product.
/// Splitting ranges suspends all but the least pending joint candidate.
#[derive(Clone)]
struct Choices {
    paths: Arc<Vec<Vec<ClosedExecution>>>,
    ranges: Vec<Range<usize>>,
    previous: Option<Arc<Vec<ClosedExecution>>>,
    ended: Vec<bool>,
    position: usize,
}

enum Work {
    Open(Open),
    Choices(Choices),
}

type Frontier = BTreeMap<(Order, u8, usize), Work>;

struct Prefix<'p> {
    paths: &'p [ClosedExecution],
    previous: &'p [ClosedExecution],
    position: usize,
}

impl Run<'_, '_> {
    #[implements("FR-173-AC-7")]
    pub(super) fn enumerate_closed_joint(
        &self,
        inputs: &ClosedInputs<'_>,
        horizon: u64,
        totals: &mut Totals,
        matched: &mut bool,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Scope, Stop> {
        let selected = self.symmetric || self.request.reductions.constraint.is_some();
        let members = self.closed_order_members(inputs.instance, selected, ctx)?;
        let mut initial = Vec::with_capacity(self.slots.len());
        for subject in &self.slots {
            let system = self
                .systems
                .get(*subject)
                .ok_or_else(|| fault("a-finite-variable-names-a-subject"))?;
            let mut paths = Vec::new();
            for (index, state) in system
                .try_initial(ctx)
                .map_err(|stop| Stop::Expansion(*subject, stop))?
                .into_iter()
                .enumerate()
            {
                self.poll(ctx)?;
                paths.push(ClosedExecution {
                    initial: index,
                    states: vec![state],
                    steps: Vec::new(),
                });
            }
            if paths.is_empty() {
                return Ok(Scope::default());
            }
            initial.push(paths);
        }
        let mut frontier = Frontier::new();
        let mut serial = 0;
        let ranges = initial.iter().map(|paths| 0..paths.len()).collect();
        self.queue_closed_choices(
            Choices {
                paths: Arc::new(initial),
                ranges,
                previous: None,
                ended: vec![false; self.slots.len()],
                position: 0,
            },
            &members,
            selected,
            &mut frontier,
            &mut serial,
            ctx,
        )?;
        let mut scope = Scope::default();
        while let Some(((order, _, _), work)) = frontier.pop_first() {
            self.poll(ctx)?;
            match work {
                Work::Choices(choices) => {
                    if let Some(component) = choices.ranges.iter().position(|range| range.len() > 1)
                    {
                        let range = &choices.ranges[component];
                        let middle = range.start + range.len() / 2;
                        let mut left = choices.clone();
                        left.ranges[component].end = middle;
                        let mut right = choices;
                        right.ranges[component].start = middle;
                        self.queue_closed_choices(
                            left,
                            &members,
                            selected,
                            &mut frontier,
                            &mut serial,
                            ctx,
                        )?;
                        self.queue_closed_choices(
                            right,
                            &members,
                            selected,
                            &mut frontier,
                            &mut serial,
                            ctx,
                        )?;
                        continue;
                    }
                    // Only this singleton choice becomes an actual joint tuple.
                    let paths = choices
                        .paths
                        .iter()
                        .zip(&choices.ranges)
                        .map(|(paths, range)| paths[range.start].clone())
                        .collect::<Vec<_>>();
                    let previous = choices
                        .previous
                        .as_deref()
                        .map_or(paths.as_slice(), Vec::as_slice);
                    if !self.admit_closed_prefix(
                        inputs,
                        Prefix {
                            paths: &paths,
                            previous,
                            position: choices.position,
                        },
                        &mut scope,
                        totals,
                        ctx,
                    )? {
                        continue;
                    }
                    if choices.previous.is_some() {
                        let bound = widen(self.request.limits.limits.max_transitions);
                        if totals.edges >= bound {
                            return Err(Stop::Limit(ModelCheckLimit::MaxTransitions, bound));
                        }
                        totals.edges += 1;
                    }
                    // An admitted tuple is visited before another choice with
                    // the same bound; no later sibling is admitted in advance.
                    frontier.insert(
                        (order, 0, serial),
                        Work::Open(Open {
                            paths,
                            ended: choices.ended,
                            position: choices.position,
                        }),
                    );
                    serial += 1;
                }
                Work::Open(mut node) => {
                    let mut alternatives = Vec::with_capacity(node.paths.len());
                    for (component, path) in node.paths.iter().enumerate() {
                        if node.ended[component] || widen(path.steps.len()) >= horizon {
                            node.ended[component] = true;
                            alternatives.push(vec![path.clone()]);
                            continue;
                        }
                        let system = self
                            .slots
                            .get(component)
                            .and_then(|slot| self.systems.get(*slot))
                            .ok_or_else(|| fault("a-finite-component-has-a-system"))?;
                        let state = path
                            .states
                            .last()
                            .ok_or_else(|| fault("a-finite-prefix-has-a-current-state"))?;
                        let expanded = system
                            .successors(state, ctx)
                            .map_err(|stop| Stop::Expansion(component, stop))?;
                        // A contract conjunction with no value is no disabled
                        // step (ADR-018 UE-6); a refused one leaves the
                        // successors unknown.
                        match guard_stop(&expanded.findings) {
                            Some(GuardStop::Undefined(GuardSite::Contract(_))) => {
                                // The tuple is the joint prefix that reaches the
                                // state, shorter components included: the instance
                                // is refuted there, never read as a disabled step
                                // (ADR-018 UE-6, ADR-023 HV-8).
                                let tuple = node.paths.iter().collect::<Vec<_>>();
                                let outcome = self.read_prefix_undefined(
                                    inputs.instance,
                                    &tuple,
                                    totals,
                                    ctx,
                                )?;
                                return Err(Stop::Outcome(Box::new(outcome)));
                            }
                            Some(GuardStop::Undefined(GuardSite::Protocol { .. })) => {
                                // A model expansion records no protocol finding.
                                return Err(Stop::from(fault(
                                    "a-model-expansion-has-no-protocol-finding",
                                )));
                            }
                            Some(GuardStop::Refused) => {
                                return Err(Stop::Outcome(Box::new(HyperOutcome::Undecided {
                                    cause: fsl_replay_base::model_check::outcome::UndecidedCause::UndecidedSuccessor,
                                    stats: totals.stats(),
                                })));
                            }
                            None => {}
                        }
                        let mut options = Vec::with_capacity(expanded.successors.len());
                        for (transition, state) in expanded.successors {
                            self.poll(ctx)?;
                            let (_, post_state) = system
                                .state_key(
                                    &state,
                                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                                    ctx,
                                )
                                .map_err(crate::model_check::check::key_refusal)?;
                            let mut following = path.clone();
                            following.states.push(state);
                            following.steps.push(ClosedStep {
                                transition,
                                post_state,
                                skipped: false,
                            });
                            options.push(following);
                        }
                        if options.is_empty() {
                            node.ended[component] = true;
                            options.push(path.clone());
                        }
                        alternatives.push(options);
                    }
                    if node.ended.iter().all(|ended| *ended) {
                        self.visit_closed_tuple(
                            inputs,
                            &node.paths,
                            &mut scope,
                            totals,
                            matched,
                            ctx,
                        )?;
                        continue;
                    }
                    let bound = widen(self.request.limits.limits.max_transitions);
                    let position = node
                        .position
                        .checked_add(1)
                        .ok_or(Stop::Limit(ModelCheckLimit::MaxTransitions, bound))?;
                    let ranges = alternatives.iter().map(|paths| 0..paths.len()).collect();
                    self.queue_closed_choices(
                        Choices {
                            paths: Arc::new(alternatives),
                            ranges,
                            previous: Some(Arc::new(node.paths)),
                            ended: node.ended,
                            position,
                        },
                        &members,
                        selected,
                        &mut frontier,
                        &mut serial,
                        ctx,
                    )?;
                }
            }
        }
        Ok(scope)
    }

    fn queue_closed_choices(
        &self,
        choices: Choices,
        members: &[ClosedOrderMember],
        selected: bool,
        frontier: &mut Frontier,
        serial: &mut usize,
        ctx: &EvalContext<'_>,
    ) -> Result<(), Stop> {
        self.poll(ctx)?;
        let order =
            self.closed_choice_order(&choices.paths, &choices.ranges, members, selected, ctx)?;
        frontier.insert((order, 1, *serial), Work::Choices(choices));
        *serial += 1;
        Ok(())
    }

    fn visit_closed_tuple(
        &self,
        inputs: &ClosedInputs<'_>,
        paths: &[ClosedExecution],
        scope: &mut Scope,
        totals: &mut Totals,
        matched: &mut bool,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), Stop> {
        let canonical = self.retain_closed(
            paths,
            inputs.instance,
            Admission::Complete,
            scope,
            totals,
            ctx,
        )?;
        let representative = scope
            .complete
            .get(&canonical)
            .ok_or_else(|| fault("a-retained-closed-tuple-is-listed"))?;
        if representative.actual != canonical || !scope.judged.insert(canonical) {
            return Ok(());
        }
        let tuple = representative.paths.iter().collect::<Vec<_>>();
        let verdict = judge_closed_tuple(inputs, &tuple, ctx);
        match self.tuple_reading(verdict, matched, totals, ctx)? {
            Reading::Continue => Ok(()),
            Reading::Ended(outcome) => Err(Stop::Outcome(Box::new(outcome))),
            Reading::Undefined { found, .. } => Err(Stop::Outcome(Box::new(
                self.undefined_outcome(inputs.instance, &tuple, *found, totals, ctx)?,
            ))),
            Reading::Refuted(position) => Err(Stop::Outcome(Box::new(HyperOutcome::Violated {
                counterexample: Box::new(HyperCounterexample {
                    kind: HyperCounterexampleKind::Closed,
                    instance: Self::instance_of(inputs.instance),
                    traces: self.closed_traces(&tuple)?,
                    trace_position: position,
                }),
                stats: totals.stats(),
            }))),
        }
    }

    fn admit_closed_prefix(
        &self,
        inputs: &ClosedInputs<'_>,
        prefix: Prefix<'_>,
        scope: &mut Scope,
        totals: &mut Totals,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, Stop> {
        let paths = prefix.paths.iter().collect::<Vec<_>>();
        let reading = self.closed_admission(inputs, &paths, prefix.position, totals, ctx)?;
        ctx.route().poll().map_err(Stop::Stopped)?;
        match reading {
            ConstraintReading::Allowed => Ok(true),
            ConstraintReading::Unmatched => Ok(false),
            ConstraintReading::Cut => {
                self.retain_closed(
                    prefix.previous,
                    inputs.instance,
                    Admission::Boundary,
                    scope,
                    totals,
                    ctx,
                )?;
                Ok(false)
            }
            ConstraintReading::Ended(outcome) => Err(Stop::Outcome(Box::new(outcome))),
            ConstraintReading::Stopped(ClosedVerdict::Undefined(found)) => Err(Stop::Outcome(
                Box::new(self.undefined_outcome(inputs.instance, &paths, *found, totals, ctx)?),
            )),
            ConstraintReading::Stopped(verdict) => {
                match self.stopped_reading(verdict, totals, ctx)? {
                    Reading::Ended(outcome) => Err(Stop::Outcome(Box::new(outcome))),
                    Reading::Continue | Reading::Refuted(_) | Reading::Undefined { .. } => {
                        Err(fault("a-stopped-prefix-admission-ends-the-item").into())
                    }
                }
            }
        }
    }
}
