// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent witness-set recomputation after native trace/lasso validation.
//!
//! The caller retains the existing authenticated instance, trace execution,
//! universal matching and fairness checks. This helper recomputes only the
//! actual sets along that already checked universal lasso, using the checker
//! engine and body reader, without native product or execution helpers.

use super::{reader::Reader, witness::Witness, EngineHalt};
use crate::certificate::resources::CheckerResourceRefusal;
use crate::execute::ReplayRefusal;
use crate::model_check::hyper_counterexample::{HyperCounterexample, HyperStep};
use crate::model_check::limits::{ModelCheckLimit, ReachedLimit};
use crate::model_check::replay::{
    disagreement, fault, no_value_cause, state_key_of, ModelTraceSettlement, ModelTraceValue,
    Position,
};
use filament_exact::{Cancel, ScalarLimits};
use filament_semantic_value::catalog::Category;
use fsl_eval::hyper::{
    ComponentStep, Halt, HyperFinding, HyperState, HyperTransition, ParameterBinding, Property,
};
use fsl_eval::model_subject::AtomStop;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::TransitionSystem;
use fsl_semantics::check::CheckedHyperClause;

/// The private replay engine retains native input failures and resource causes.
pub(crate) enum WitnessReplayFailure {
    Input(ReplayRefusal),
    Resources(CheckerResourceRefusal),
}
impl From<ReplayRefusal> for WitnessReplayFailure {
    fn from(value: ReplayRefusal) -> Self {
        Self::Input(value)
    }
}

pub(crate) fn witness_sets<'r, 's>(
    clause: &CheckedHyperClause,
    systems: Vec<&'r ModelSystem<'s>>,
    instance: &'r [ParameterBinding],
    reader: &'r Reader<'r, 's>,
    counterexample: &HyperCounterexample,
    executed: &[Vec<Position>],
    loop_entry: u64,
    position: u64,
    max_witness_set: u64,
    meter: ScalarLimits,
    cancel: &'r Cancel,
) -> Result<ModelTraceSettlement, WitnessReplayFailure> {
    // Replay has always bounded its witness sets while reaching automaton
    // states under this native unbounded replay setting. It is distinct from
    // the certificate engine's supplied max_automaton_states.
    let mut product = Witness::new(
        clause,
        systems.clone(),
        instance,
        reader,
        u64::MAX,
        max_witness_set,
        meter,
        cancel,
    )
    .map_err(|_| fault("the-recompiled-body-translates"))?;
    if product.start().is_err() {
        return halted(&product, max_witness_set);
    }
    let steps = counterexample
        .traces
        .first()
        .map_or(0, |trace| trace.steps.len());
    let entry = usize::try_from(loop_entry).map_err(|_| fault("a-loop-entry-fits-usize"))?;
    let lasso = Unrolled {
        entry,
        loop_len: steps - entry,
        steps,
    };
    let at = |state: &HyperState, joint: usize| -> Result<bool, ReplayRefusal> {
        for (component, model) in state.components.iter().enumerate() {
            let key = state_key_of(systems[component], model)?;
            if executed[component][lasso.state(joint)].state_key != key {
                return Ok(false);
            }
        }
        Ok(true)
    };
    let mut current = None;
    for state in product.initial() {
        if at(&state, 0)? {
            current = Some(state);
            break;
        }
    }
    let mut current = current.ok_or_else(|| fault("a-trace-starts-at-an-initial-product-state"))?;
    let position = usize::try_from(position).map_err(|_| fault("a-position-fits-usize"))?;
    for joint in 0..=position {
        if joint > 0 {
            let step = HyperTransition(
                counterexample
                    .traces
                    .iter()
                    .map(|trace| match &trace.steps[lasso.step(joint)] {
                        HyperStep::Model(step) => ComponentStep::Model(step.transition.clone()),
                        HyperStep::TerminalStutter => ComponentStep::Stutter,
                    })
                    .collect(),
            );
            let Ok(expansion) = product.successors(&current) else {
                return halted(&product, max_witness_set);
            };
            if expansion.findings.iter().any(drops_a_member) {
                return Ok(no_value());
            }
            let mut next = None;
            for (taken, state) in expansion.successors {
                if taken == step
                    && matches!(state.property, Property::Witnesses(_))
                    && at(&state, joint)?
                {
                    next = Some(state);
                    break;
                }
            }
            current = next.ok_or_else(|| fault("a-matched-step-is-a-product-successor"))?;
        }
        let Property::Witnesses(set) = &current.property else {
            return Ok(ModelTraceSettlement::Inconclusive(disagreement(
                Category::Violation,
            )));
        };
        if set.members.is_empty() {
            if product.check_halt().is_err() {
                return halted(&product, max_witness_set);
            }
            return Ok(if joint == position {
                ModelTraceSettlement::Reproduced {
                    value: ModelTraceValue::Truth(false),
                    trace_position: Some(counterexample.trace_position),
                }
            } else {
                ModelTraceSettlement::Inconclusive(disagreement(Category::Success))
            });
        }
    }
    Ok(ModelTraceSettlement::Inconclusive(disagreement(
        Category::Success,
    )))
}

fn no_value() -> ModelTraceSettlement {
    ModelTraceSettlement::Inconclusive(no_value_cause())
}

struct Unrolled {
    entry: usize,
    loop_len: usize,
    steps: usize,
}
impl Unrolled {
    fn state(&self, joint: usize) -> usize {
        if joint <= self.steps {
            joint
        } else {
            self.entry + (joint - self.entry) % self.loop_len
        }
    }
    fn step(&self, joint: usize) -> usize {
        let from = joint - 1;
        if from < self.steps {
            from
        } else {
            self.entry + (from - self.entry) % self.loop_len
        }
    }
}

fn drops_a_member(finding: &HyperFinding) -> bool {
    match finding {
        HyperFinding::Contract { finding, .. } => {
            finding.undefined_contract().is_some() || finding.is_refused_contract()
        }
        HyperFinding::Enabled { .. } => false,
        HyperFinding::MatchUndefined { .. }
        | HyperFinding::MatchRefused
        | HyperFinding::ExistentialMatchUndefined { .. }
        | HyperFinding::MemberContract
        | HyperFinding::MemberUndefined { .. } => true,
    }
}

fn halted(
    product: &Witness<'_, '_>,
    max_witness_set: u64,
) -> Result<ModelTraceSettlement, WitnessReplayFailure> {
    let halt = match product.take_halt() {
        Some(EngineHalt::Semantic(halt)) => Some(halt),
        Some(EngineHalt::Resources(cause)) => return Err(WitnessReplayFailure::Resources(cause)),
        None => None,
    };
    match halt {
        Some(Halt::Atom(AtomStop::FamilyIncomplete(cause)))
        | Some(Halt::ConstraintFamilyIncomplete(cause)) => {
            Ok(ModelTraceSettlement::FamilyIncomplete(cause))
        }
        Some(Halt::WitnessSet(count)) => Ok(ModelTraceSettlement::Stopped {
            reached: ReachedLimit {
                limit: ModelCheckLimit::MaxWitnessSet,
                value: max_witness_set,
            },
            count: Some(count),
        }),
        Some(Halt::Fault(_) | Halt::Encoding(_) | Halt::Atom(AtomStop::Fault(_))) => {
            Err(fault("the-witness-product-expands").into())
        }
        Some(_) => Ok(no_value()),
        None => Err(fault("a-halted-product-recorded-its-halt").into()),
    }
}
