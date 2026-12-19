// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-173 "Event-position form" (ADR-018 TP-2, CX-1; ADR-023 HM-2, HM-3, HV-3):
//! EN-1's decision of an event-position HP-2 or HP-3 clause over tuples of
//! closed finite executions.
//!
//! A trace variable of such a clause ranges over the closed finite executions
//! of its subject: the paths from an initial state that end at a terminal
//! state or cover the body's ADR-014 TR-4 horizon, `h + 1` positions. No
//! trace is read as a lasso, a terminal state is not stutter-extended, and
//! the body's atoms over a component past its last position are false (FR-043).
//! The decision is by enumeration of the tuples, in the engine's canonical
//! order (instance, then each variable's executions in the subject's initial
//! state and successor-key order, the first variable slowest), so it is
//! exhaustive over the clause's whole scope:
//!
//! - HP-2: the clause holds when the body holds on every tuple that `μ_U`
//!   matches at every joint step all its components take, and is refuted by
//!   the first tuple on which the body is false, one closed trace per
//!   variable.
//! - HP-3: the clause is refuted by the first matched universal tuple that has
//!   no existential tuple, matched by `μ_E`, on which the body holds; the
//!   counterexample holds its universal traces alone and `trace_position` is
//!   the joint position at which the last existential candidate is lost.
//!
//! `fsl_replay::replay_hyper_trace_tuple` recomputes either verdict with the
//! same `fsl-eval` code.

mod enumeration;
mod reduction;

use std::collections::BTreeSet;
use std::num::NonZeroUsize;

use filament_exact::LimitKind;
use fsl_eval::hyper::{
    closed_executions, horizon, judge_closed_tuple, match_closed_step, search_partner,
    ClosedExecution, ClosedInputs, ClosedLocus, ClosedStop, ClosedUndefined, ClosedVerdict,
    MatchPart, MatchReading, ParameterBinding, PartnerSearch, Tuples,
};
use fsl_eval::simulation::{ConstraintValue, TransitionSystem};
use fsl_foundation::stop_record::StopRecord;
use fsl_replay_base::instance_records::vocabulary::InstanceVerdict;
use fsl_replay_base::model_check::counterexample::ModelStep;
use fsl_replay_base::model_check::hyper_counterexample::{
    HyperCounterexample, HyperCounterexampleKind, HyperStep, HyperTrace, HyperUndefined, StepMark,
};
use fsl_replay_base::model_check::hyper_outcome::HyperOutcome;
use fsl_replay_base::model_check::outcome::AppliedReduction;
use fsl_replay_base::model_check::outcome::UndecidedCause;
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_base::result::terminal_data::{ModelCheckLimit, ReachedLimit};
use ix_trace_rs::implements;

use super::closed_read::{closed_found_state_key, read_closed_undefined, ClosedRead};
use super::{combined, exhausted, fault, instance_verdict, stopped, widen, Ending, Run, Totals};
use crate::model_check::exec;
use crate::model_check::refusal::HyperRefusal;
use crate::model_check::refusal::ModelCheckRefusal;

/// What reading one tuple or searching one universal tuple ended with.
enum Reading {
    /// Nothing against the clause; the next tuple.
    Continue,
    /// The tuple is a counterexample at this position.
    Refuted(u64),
    /// An expression has no value on the tuple (ADR-023 HV-8): the clause is
    /// refuted over the tuple extended with the existential executions at
    /// these indices, none for an HP-2 clause.
    Undefined {
        found: Box<ClosedUndefined>,
        existentials: Vec<usize>,
    },
    /// The run ended with this outcome.
    Ended(HyperOutcome),
}

enum ConstraintReading {
    Allowed,
    Unmatched,
    Cut,
    Stopped(ClosedVerdict),
    Ended(HyperOutcome),
}

impl Run<'_, '_> {
    /// Decide the event-position HP-2 or HP-3 clause over `instances`, one
    /// instance at a time in order.
    #[implements("FR-173-AC-6")]
    pub(super) fn decide_closed(
        &self,
        instances: &[Vec<ParameterBinding>],
        mut totals: Totals,
    ) -> Result<HyperOutcome, ModelCheckRefusal> {
        let source_clause = self.request.clause;
        let evaluator_clause = self.request.evaluator_clause;
        let depth =
            horizon(evaluator_clause.formula()).ok_or_else(|| fault("a-body-has-a-horizon"))?;
        let limits = self.request.limits;
        if !self.witness && !self.projected {
            return self.decide_closed_universal(instances, depth, totals);
        }
        let mut lists: Vec<Vec<ClosedExecution>> = Vec::with_capacity(self.systems.len());
        for (index, system) in self.systems.iter().enumerate() {
            let skips: BTreeSet<String> = evaluator_clause
                .align_skip()
                .iter()
                .filter_map(|key| system.operation_text_of(key))
                .map(str::to_owned)
                .collect();
            match closed_executions(system, depth, limits.limits.max_states, &skips, self.cancel) {
                Ok(list) => {
                    totals.states = totals.states.saturating_add(widen(list.len()));
                    lists.push(list);
                }
                Err(stop) => return self.closed_stop(stop, index, instances, &totals),
            }
        }
        totals.depth = depth;
        let universals = fsl_semantics::source::hyper_universals(source_clause);
        let mut matched = false;
        let count = NonZeroUsize::new(instances.len())
            .ok_or_else(|| fault("a-decided-clause-has-an-instance"))?;
        let combine_instances = self.combine_instances;
        let mut remaining = instances.iter();
        let mut next = || {
            let Some(instance) = remaining.next() else {
                return Ok(None);
            };
            // What this instance ended with, `None` while it holds.
            let mut ended = None;
            let inputs = ClosedInputs {
                clause: evaluator_clause,
                instance,
                letters: self.request.letters,
                matcher: self.request.matcher,
                value: self.request.value,
                cancel: self.cancel,
            };
            let mut lens = Vec::with_capacity(universals);
            for slot in self.slots.iter().take(universals) {
                lens.push(lists.get(*slot).map_or(0, Vec::len));
            }
            for picked in Tuples::over(lens) {
                if self.cancel.poll() {
                    return Ok(Some(InstanceVerdict::RunStop {
                        outcome: Some(self.cancelled(&totals)?),
                        cancel: true,
                    }));
                }
                totals.edges = totals.edges.saturating_add(1);
                if totals.edges > widen(limits.limits.max_transitions) {
                    // Every later instance would stop at the same limit.
                    return Ok(Some(InstanceVerdict::RunStop {
                        outcome: Some(exhausted(
                            ModelCheckLimit::MaxTransitions,
                            widen(limits.limits.max_transitions),
                            &totals,
                        )),
                        cancel: false,
                    }));
                }
                let mut universal: Vec<&ClosedExecution> = Vec::with_capacity(universals);
                for (variable, index) in picked.iter().enumerate() {
                    let slot = self.slots.get(variable).copied();
                    universal.push(
                        slot.and_then(|slot| lists.get(slot))
                            .and_then(|list| list.get(*index))
                            .ok_or_else(|| fault("a-picked-execution-is-listed"))?,
                    );
                }
                let reading = if self.witness {
                    let existentials: Vec<&[ClosedExecution]> = self
                        .slots
                        .iter()
                        .skip(universals)
                        .map(|slot| lists.get(*slot).map_or(&[][..], Vec::as_slice))
                        .collect();
                    let searched =
                        search_partner(&inputs, &universal, &existentials, limits.max_witness_set);
                    self.partner_reading(searched, &mut matched, &totals)?
                } else {
                    let verdict = judge_closed_tuple(&inputs, &universal);
                    self.tuple_reading(verdict, &mut matched, &totals)?
                };
                match reading {
                    Reading::Continue => {}
                    Reading::Ended(outcome) => {
                        ended = Some(outcome);
                        break;
                    }
                    Reading::Undefined {
                        found,
                        existentials,
                    } => {
                        let mut tuple = universal.clone();
                        for (slot, index) in self.slots.iter().skip(universals).zip(&existentials) {
                            tuple.push(
                                lists
                                    .get(*slot)
                                    .and_then(|list| list.get(*index))
                                    .ok_or_else(|| fault("a-partner-execution-is-listed"))?,
                            );
                        }
                        ended = Some(self.undefined_outcome(instance, &tuple, *found, &totals)?);
                        break;
                    }
                    Reading::Refuted(position) => {
                        let counterexample = HyperCounterexample {
                            kind: HyperCounterexampleKind::Closed,
                            instance: Self::instance_of(instance),
                            traces: self.closed_traces(&universal)?,
                            trace_position: position,
                        };
                        ended = Some(HyperOutcome::Violated {
                            counterexample: Box::new(counterexample),
                            stats: totals.stats(),
                        });
                        break;
                    }
                }
            }
            Ok(Some(instance_verdict(ended)))
        };
        let selected = combine_instances(count, &mut next)?
            .ok_or_else(|| fault("every-instance-was-decided"))?;
        if let Some(outcome) = combined(selected, &totals) {
            return Ok(outcome);
        }
        if fsl_semantics::source::has_universal_match(source_clause) && !matched {
            return Ok(HyperOutcome::Undecided {
                cause: UndecidedCause::VacuousMatch,
                stats: totals.stats(),
            });
        }
        Ok(HyperOutcome::HoldsClosed {
            stats: totals.stats(),
        })
    }

    /// Traverse admitted joint prefixes. Excluded successors never reach a
    /// descendant expansion or the completed-tuple quotient.
    #[implements("FR-173-AC-6", "FR-174-AC-7")]
    fn decide_closed_universal(
        &self,
        instances: &[Vec<ParameterBinding>],
        depth: u64,
        mut totals: Totals,
    ) -> Result<HyperOutcome, ModelCheckRefusal> {
        let selected = self.symmetric || self.request.reductions.constraint.is_some();
        totals.depth = depth;
        let source_clause = self.request.clause;
        let evaluator_clause = self.request.evaluator_clause;
        let bounds = exec::bounds(self.request.value, self.cancel);
        let route = exec::route(&bounds);
        let mut matched = false;
        let mut reductions = Vec::new();
        let count = NonZeroUsize::new(instances.len())
            .ok_or_else(|| fault("a-decided-clause-has-an-instance"))?;
        let combine_instances = self.combine_instances;
        let mut remaining = instances.iter();
        let mut next = || {
            let Some(instance) = remaining.next() else {
                return Ok(None);
            };
            let cut = totals.boundary;
            let inputs = ClosedInputs {
                clause: evaluator_clause,
                instance,
                letters: self.request.letters,
                matcher: self.request.matcher,
                value: self.request.value,
                cancel: self.cancel,
            };
            let scope = match self.enumerate_closed_joint(
                &inputs,
                depth,
                &mut totals,
                &route,
                &mut matched,
            ) {
                Ok(scope) => scope,
                Err(stop) => {
                    let outcome = self.closed_graph_stop(stop, &totals)?;
                    return Ok(Some(instance_verdict(Some(outcome))));
                }
            };
            for (canonical, representative) in &scope.boundaries {
                if representative.actual != *canonical {
                    return Err(fault("a-canonical-cut-predecessor-was-actually-traversed"));
                }
            }
            for (canonical, representative) in scope.complete {
                if self.cancel.poll() {
                    return Ok(Some(InstanceVerdict::RunStop {
                        outcome: Some(self.cancelled(&totals)?),
                        cancel: true,
                    }));
                }
                if representative.actual != canonical {
                    return Err(fault(
                        "a-canonical-closed-representative-was-actually-traversed",
                    ));
                }
            }
            if self.symmetric {
                reductions.push(AppliedReduction::Symmetry {
                    groups: self.keys.classes.clone(),
                    orbit: self.orbit_of(instance),
                    stabiliser: self.stabiliser_of(instance).classes,
                });
            }
            let ended = (totals.boundary > cut).then(|| Self::constraint_reached(&totals));
            Ok(Some(instance_verdict(ended)))
        };
        let combination = combine_instances(count, &mut next)?
            .ok_or_else(|| fault("every-instance-was-decided"))?;
        if let Some(outcome) = combined(combination, &totals) {
            return Ok(outcome);
        }
        if fsl_semantics::source::has_universal_match(source_clause) && !matched {
            return Ok(HyperOutcome::Undecided {
                cause: UndecidedCause::VacuousMatch,
                stats: totals.stats(),
            });
        }
        if !selected {
            return Ok(HyperOutcome::HoldsClosed {
                stats: totals.stats(),
            });
        }
        if !self.copy.classes().is_empty() {
            reductions.push(AppliedReduction::CopySwap {
                classes: self.copy.classes().to_vec(),
            });
        }
        Ok(HyperOutcome::HoldsReduced {
            certificates: Vec::new(),
            scope: fsl_replay_base::model_check::hyper_outcome::HyperReducedScope::ClosedExecutions,
            reductions,
            stats: totals.stats(),
        })
    }

    fn closed_graph_stop(
        &self,
        stop: reduction::Stop,
        totals: &Totals,
    ) -> Result<HyperOutcome, ModelCheckRefusal> {
        match stop {
            reduction::Stop::Stopped(record) => self.record_stop(&record, totals),
            reduction::Stop::Limit(limit, value) => Ok(exhausted(limit, value, totals)),
            reduction::Stop::Refused(refusal) => Err(*refusal),
            reduction::Stop::Outcome(outcome) => Ok(*outcome),
            reduction::Stop::Expansion(component, stop) => {
                match self.expansion_ending(Some(component), stop)? {
                    Ending::Complete => Err(fault("a-stopped-joint-expansion-stops")),
                    Ending::Stopped(cause, limit, count) => {
                        Ok(stopped(cause, limit, count, totals))
                    }
                }
            }
        }
    }

    /// Read only the entering match and current constraint. Each caller has
    /// already admitted its predecessor; no later step is touched here.
    fn closed_admission(
        &self,
        inputs: &ClosedInputs<'_>,
        tuple: &[&ClosedExecution],
        position: usize,
        totals: &Totals,
    ) -> Result<ConstraintReading, ModelCheckRefusal> {
        if position > 0 && fsl_eval::hyper::has_universal_match(inputs.clause) {
            match match_closed_step(inputs, tuple, position, MatchPart::Universal) {
                Ok(MatchReading::Holds) => {}
                Ok(MatchReading::Fails) => return Ok(ConstraintReading::Unmatched),
                Ok(MatchReading::Undefined { conjunct, cause }) => {
                    return Ok(ConstraintReading::Stopped(ClosedVerdict::Undefined(
                        Box::new(ClosedUndefined {
                            position: widen(position),
                            locus: ClosedLocus::Match { conjunct },
                            components: (0..tuple.len()).collect(),
                            transition: None,
                            state: None,
                            cause,
                        }),
                    )));
                }
                Ok(MatchReading::Refused {
                    outcome:
                        fsl_eval::simulation::model::ClauseOutcome::Allocation { requested, .. },
                    ..
                }) => {
                    return Err(crate::model_check::check::not_simulated(
                        fsl_eval::simulation::NotSimulated::native_construction(
                            fsl_eval::simulation::ExpansionStop::allocation(requested),
                        ),
                    ))
                }
                Ok(MatchReading::Refused { .. }) => {
                    return Ok(ConstraintReading::Stopped(
                        ClosedVerdict::MatchUndetermined {
                            position: widen(position),
                        },
                    ));
                }
                Ok(MatchReading::Fault(internal)) => {
                    return Err(ModelCheckRefusal::Fault(internal))
                }
                Err(verdict) => return Ok(ConstraintReading::Stopped(verdict)),
            }
        }
        let Some(constraint) = &self.request.reductions.constraint else {
            return Ok(ConstraintReading::Allowed);
        };
        let mut cut = false;
        for (component, path) in tuple.iter().enumerate() {
            let Some(state) = path.states.get(position) else {
                continue;
            };
            let system = self
                .slots
                .get(component)
                .and_then(|slot| self.systems.get(*slot))
                .ok_or_else(|| fault("a-closed-constraint-has-a-component-system"))?;
            match system.constraint_value(state, constraint) {
                Ok(ConstraintValue::Holds) => {}
                Ok(ConstraintValue::Boundary) => cut = true,
                Ok(ConstraintValue::Undefined { cause, .. }) => {
                    return Err(HyperRefusal::ConstraintUndefined { cause }.into());
                }
                Ok(ConstraintValue::FamilyIncomplete(cause)) => {
                    return Ok(ConstraintReading::Stopped(ClosedVerdict::FamilyIncomplete(
                        cause,
                    )));
                }
                Err(stop) => {
                    return match self.expansion_ending(Some(component), stop)? {
                        Ending::Complete => Err(fault("a-stopped-constraint-expansion-stops")),
                        Ending::Stopped(cause, limit, count) => Ok(ConstraintReading::Ended(
                            stopped(cause, limit, count, totals),
                        )),
                    };
                }
            }
        }
        Ok(if cut {
            ConstraintReading::Cut
        } else {
            ConstraintReading::Allowed
        })
    }

    /// The reading of an HP-2 tuple's verdict.
    fn tuple_reading(
        &self,
        verdict: ClosedVerdict,
        matched: &mut bool,
        totals: &Totals,
    ) -> Result<Reading, ModelCheckRefusal> {
        Ok(match verdict {
            ClosedVerdict::UniversalUnmatched | ClosedVerdict::ExistentialUnmatched => {
                Reading::Continue
            }
            ClosedVerdict::Holds => {
                *matched = true;
                Reading::Continue
            }
            ClosedVerdict::Violated { at } => Reading::Refuted(at),
            ClosedVerdict::Undefined(found) => Reading::Undefined {
                found,
                existentials: Vec::new(),
            },
            stopped => self.stopped_reading(stopped, totals)?,
        })
    }

    /// The reading of an HP-3 universal tuple's search.
    fn partner_reading(
        &self,
        searched: PartnerSearch,
        matched: &mut bool,
        totals: &Totals,
    ) -> Result<Reading, ModelCheckRefusal> {
        Ok(match searched {
            PartnerSearch::UniversalUnmatched => Reading::Continue,
            PartnerSearch::Witnessed => {
                *matched = true;
                Reading::Continue
            }
            PartnerSearch::Exhausted { position } => Reading::Refuted(position),
            PartnerSearch::Undefined {
                found,
                existentials,
            } => Reading::Undefined {
                found,
                existentials,
            },
            PartnerSearch::TooMany { limit } => Reading::Ended(stopped(
                IncompleteCause::ResourceExhausted,
                Some(ReachedLimit {
                    limit: ModelCheckLimit::MaxWitnessSet,
                    value: limit,
                }),
                None,
                totals,
            )),
            PartnerSearch::Stopped(verdict) => self.stopped_reading(verdict, totals)?,
            PartnerSearch::Cancelled => Reading::Ended(self.cancelled(totals)?),
        })
    }

    /// The reading of a verdict that settles no tuple.
    fn stopped_reading(
        &self,
        verdict: ClosedVerdict,
        totals: &Totals,
    ) -> Result<Reading, ModelCheckRefusal> {
        match verdict {
            ClosedVerdict::MatchUndetermined { .. } => {
                Ok(Reading::Ended(HyperOutcome::Undecided {
                    cause: UndecidedCause::MatchUndetermined,
                    stats: totals.stats(),
                }))
            }
            // The callers that hold the tuple build the refutation.
            ClosedVerdict::Undefined(_) => Err(fault("an-undefined-reading-is-a-refutation")),
            ClosedVerdict::Incomplete {
                limit: counter,
                cancelled,
                ..
            } => {
                if let Some(source) = cancelled {
                    return Ok(Reading::Ended(stopped(
                        IncompleteCause::Cancelled { source },
                        None,
                        None,
                        totals,
                    )));
                }
                Ok(Reading::Ended(self.value_limit_stop(counter, totals)))
            }
            ClosedVerdict::FamilyIncomplete(cause) => Ok(Reading::Ended(stopped(
                IncompleteCause::FamilySemanticIncomplete(cause),
                None,
                None,
                totals,
            ))),
            ClosedVerdict::NativeConstruction(outcome) => match outcome.allocation_stop() {
                Some(stop) => Err(crate::model_check::check::not_simulated(
                    fsl_eval::simulation::NotSimulated::native_construction(stop),
                )),
                None => Err(fault(
                    "a-native-construction-outcome-retains-its-allocation",
                )),
            },
            ClosedVerdict::Fault(internal) => Err(ModelCheckRefusal::Fault(internal)),
            _ => {
                if self.cancel.poll() {
                    return self.cancelled(totals).map(Reading::Ended);
                }
                Err(fault("a-stopped-reading-is-not-a-verdict"))
            }
        }
    }
    fn value_limit_stop(&self, counter: LimitKind, totals: &Totals) -> HyperOutcome {
        exhausted(
            ModelCheckLimit::ValueLimit { counter },
            fsl_replay_base::model_check::limits::value_bound(&self.request.value, counter),
            totals,
        )
    }

    /// The outcome of a stop record: an interruption, a named bound or a
    /// bound with no limit name.
    pub(super) fn record_stop(
        &self,
        record: &StopRecord,
        totals: &Totals,
    ) -> Result<HyperOutcome, ModelCheckRefusal> {
        Ok(match exec::reached(record) {
            exec::Reached::Interrupted(source) => {
                stopped(IncompleteCause::Cancelled { source }, None, None, totals)
            }
            exec::Reached::Limit(limit, value) => exhausted(limit, value, totals),
            exec::Reached::Unnamed => {
                stopped(IncompleteCause::ResourceExhausted, None, None, totals)
            }
        })
    }

    /// The outcome a stopped enumeration of subject `index`'s executions
    /// settles.
    #[implements("FR-173-AC-7")]
    fn closed_stop(
        &self,
        stop: ClosedStop,
        index: usize,
        instances: &[Vec<ParameterBinding>],
        totals: &Totals,
    ) -> Result<HyperOutcome, ModelCheckRefusal> {
        match stop {
            ClosedStop::Cancelled => self.cancelled(totals),
            ClosedStop::Encoding(refusal) => Err(ModelCheckRefusal::Encoding(refusal)),
            ClosedStop::Executions { limit } => {
                Ok(exhausted(ModelCheckLimit::MaxStates, widen(limit), totals))
            }
            ClosedStop::Undefined { prefix, .. } => {
                // A contract conjunction with no value at a reachable state
                // refutes (ADR-018 UE-6, ADR-023 HV-8). The tuple is that
                // prefix for the variables over this subject and the initial
                // state of every other, read for its first expression with no
                // value by the replay's own reading.
                let instance = instances
                    .first()
                    .ok_or_else(|| fault("an-undefined-stop-has-an-instance"))?;
                let mut executions = Vec::with_capacity(self.slots.len());
                for slot in &self.slots {
                    if *slot == index {
                        executions.push(ClosedExecution::clone(&prefix));
                        continue;
                    }
                    let system = self
                        .systems
                        .get(*slot)
                        .ok_or_else(|| fault("an-undefined-subject-is-admitted"))?;
                    let Some(initial) = system
                        .try_initial()
                        .map_err(|stop| {
                            crate::model_check::check::not_simulated(
                                fsl_eval::simulation::NotSimulated::native_construction(stop),
                            )
                        })?
                        .into_iter()
                        .next()
                    else {
                        return Ok(HyperOutcome::Undecided {
                            cause: UndecidedCause::UndecidedSuccessor,
                            stats: totals.stats(),
                        });
                    };
                    executions.push(ClosedExecution {
                        initial: 0,
                        states: vec![initial],
                        steps: Vec::new(),
                    });
                }
                let tuple: Vec<&ClosedExecution> = executions.iter().collect();
                self.read_prefix_undefined(instance, &tuple, totals)
            }
            ClosedStop::Refused => Ok(HyperOutcome::Undecided {
                cause: UndecidedCause::UndecidedSuccessor,
                stats: totals.stats(),
            }),
            ClosedStop::Expansion(stop) => {
                let component = self.slots.iter().position(|slot| *slot == index);
                Ok(match self.expansion_ending(component, stop)? {
                    Ending::Stopped(cause, limit, count) => stopped(cause, limit, count, totals),
                    Ending::Complete => return Err(fault("a-stopped-expansion-stops")),
                })
            }
        }
    }

    /// The outcome of a joint prefix `tuple` that reaches a contract
    /// conjunction with no value (ADR-018 UE-6): the first expression with no
    /// value in the replay's reading order refutes; a prefix the clause's
    /// `match` rejects, or whose contract the replay does not read, leaves the
    /// successors unknown.
    pub(super) fn read_prefix_undefined(
        &self,
        instance: &[ParameterBinding],
        tuple: &[&ClosedExecution],
        totals: &Totals,
    ) -> Result<HyperOutcome, ModelCheckRefusal> {
        let inputs = ClosedInputs {
            clause: self.request.evaluator_clause,
            instance,
            letters: self.request.letters,
            matcher: self.request.matcher,
            value: self.request.value,
            cancel: self.cancel,
        };
        let systems = self
            .slots
            .iter()
            .map(|slot| self.systems.get(*slot))
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| fault("a-prefix-component-has-a-system"))?;
        match read_closed_undefined(&inputs, &systems, tuple) {
            ClosedRead::Undefined(found) => self.undefined_outcome(instance, tuple, *found, totals),
            ClosedRead::Unmatched | ClosedRead::Clear => Ok(HyperOutcome::Undecided {
                cause: UndecidedCause::UndecidedSuccessor,
                stats: totals.stats(),
            }),
            ClosedRead::Expansion { component, stop } => {
                match self.expansion_ending(Some(component), stop)? {
                    Ending::Stopped(cause, limit, count) => {
                        Ok(stopped(cause, limit, count, totals))
                    }
                    Ending::Complete => Err(fault("a-stopped-expansion-stops")),
                }
            }
            ClosedRead::Stopped(verdict) => match self.stopped_reading(verdict, totals)? {
                Reading::Ended(outcome) => Ok(outcome),
                _ => Err(fault("a-stopped-prefix-reading-ends-the-item")),
            },
        }
    }

    /// The refutation of a tuple of closed executions on which `found` has no
    /// value (ADR-023 HV-8): the counterexample names the evaluation and
    /// holds every variable's trace, of whatever length.
    #[implements("FR-173-AC-7")]
    pub(super) fn undefined_outcome(
        &self,
        instance: &[ParameterBinding],
        tuple: &[&ClosedExecution],
        found: ClosedUndefined,
        totals: &Totals,
    ) -> Result<HyperOutcome, ModelCheckRefusal> {
        let variables = self.variables();
        let mut state_keys = Vec::with_capacity(found.components.len());
        let mut named = Vec::with_capacity(found.components.len());
        for component in &found.components {
            let system = self
                .slots
                .get(*component)
                .and_then(|slot| self.systems.get(*slot))
                .ok_or_else(|| fault("an-undefined-component-has-a-system"))?;
            let execution = tuple
                .get(*component)
                .ok_or_else(|| fault("an-undefined-component-is-traced"))?;
            let key =
                closed_found_state_key(system, self.request.evaluator_clause, execution, &found)
                    .map_err(ModelCheckRefusal::Encoding)?
                    .ok_or_else(|| fault("an-undefined-position-is-a-state"))?;
            state_keys.push(key);
            named.push(
                variables
                    .get(*component)
                    .cloned()
                    .ok_or_else(|| fault("an-undefined-component-is-quantified"))?,
            );
        }
        let position = found.position;
        Ok(HyperOutcome::Violated {
            counterexample: Box::new(HyperCounterexample {
                kind: HyperCounterexampleKind::Undefined(HyperUndefined::of_closed(
                    found, state_keys, named,
                )),
                instance: Self::instance_of(instance),
                traces: self.closed_traces(tuple)?,
                trace_position: position,
            }),
            stats: totals.stats(),
        })
    }

    /// One trace per variable of `executions`, in quantifier order.
    fn closed_traces(
        &self,
        executions: &[&ClosedExecution],
    ) -> Result<Vec<HyperTrace>, ModelCheckRefusal> {
        let mut traces = Vec::with_capacity(executions.len());
        for ((variable, alias), execution) in self.variables().into_iter().zip(executions) {
            traces.push(HyperTrace {
                variable,
                alias,
                initial: u32::try_from(execution.initial)
                    .map_err(|_| fault("an-initial-index-fits-u32"))?,
                steps: execution
                    .steps
                    .iter()
                    .map(|step| {
                        HyperStep::Model(ModelStep {
                            transition: step.transition.clone(),
                            post_state: step.post_state.clone(),
                            delay: None,
                        })
                    })
                    .collect(),
                results: Vec::new(),
                marks: if self.request.clause.align_skip().is_empty() {
                    Vec::new()
                } else {
                    execution
                        .steps
                        .iter()
                        .map(|step| {
                            if step.skipped {
                                StepMark::Skipped
                            } else {
                                StepMark::Visible
                            }
                        })
                        .collect()
                },
            });
        }
        Ok(traces)
    }
}
