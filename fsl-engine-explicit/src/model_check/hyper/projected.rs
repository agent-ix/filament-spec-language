// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-178 (ADR-023 PA-2 to PA-6, HV-3): the run over an HP-6 item's projected
//! product, which shares the exploration, the first phase and the traces of
//! [`check_hyper`](super::check_hyper) and adds what only a projected product
//! has: the skipped and visible moves, the search horizon, the counterexample
//! of kind `Projected` and the three-valued confirmation of a rejecting state.

use fsl_eval::context::EvalContext;
use fsl_eval::hyper::{ComponentStep, HyperTransition, ParameterBinding};
use fsl_eval::temporal::{evaluate_projected_prefix, TemporalOutcome};
use fsl_replay_base::model_check::hyper_counterexample::{
    HyperCounterexample, HyperCounterexampleKind, StepMark,
};
use fsl_replay_base::model_check::hyper_outcome::{BoundCovers, HyperOutcome};
use fsl_replay_base::result::terminal_data::IncompleteCause;

use super::{
    fault, stopped, tree_path, widen, InstanceRun, Positions, ProductStateId, RetainedEdge, Run,
    Totals,
};
use crate::model_check::refusal::ModelCheckRefusal;

impl<'a> Run<'_, 'a> {
    /// Decide an HP-6 item (FR-178), one instance at a time: its first
    /// phase's rejecting monitor states, undefined evaluations and refused
    /// `match`es. A run in which no instance finds one holds, or reaches its
    /// search horizon with no counterexample of at most `max_depth` moves.
    pub(super) fn decide_projected<'b>(
        &self,
        instances: &[Vec<ParameterBinding>],
        totals: Totals,
        ctx: &mut EvalContext<'b>,
    ) -> Result<HyperOutcome, ModelCheckRefusal> {
        self.each_instance(
            instances,
            totals,
            |instance, totals, ctx| self.projected_instance(instance, totals, ctx),
            |explored, totals, ctx| {
                if let Some(options) = self.request.fingerprint {
                    return Ok(HyperOutcome::FingerprintComplete {
                        fingerprint_bits: options.bits.get(),
                        fingerprint_seed: options.seed.bytes(),
                        fingerprint_key_inputs: totals.fingerprint_key_inputs,
                        stats: totals.stats(),
                    });
                }
                if !self.evidence_mode.is_checked() {
                    return Ok(HyperOutcome::HoldsProductUnchecked {
                        reductions: None,
                        stats: totals.stats(),
                    });
                }
                Ok(HyperOutcome::Holds {
                    certificates: self.certificates(explored, ctx)?,
                    stats: totals.stats(),
                })
            },
            ctx,
        )
    }

    /// One instance of an HP-6 item.
    fn projected_instance<'x>(
        &'x self,
        instance: &'x [ParameterBinding],
        totals: &mut Totals,
        ctx: &mut EvalContext<'_>,
    ) -> Result<InstanceRun<'x, 'a>, ModelCheckRefusal> {
        let horizon = self.request.max_depth;
        let run = match self.explore(instance, horizon, totals, ctx)? {
            Ok(run) => run,
            Err(outcome) => return Ok((None, Some(outcome))),
        };
        let outcome = match self.first_phase(&run, totals, ctx)? {
            Some((_, hit)) => Some(Self::finding(hit, totals)?),
            None => match horizon {
                Some(depth) if run.bounded => Some(HyperOutcome::BoundReached {
                    depth: widen(depth),
                    covers: BoundCovers::Moves,
                    stats: totals.stats(),
                }),
                _ => None,
            },
        };
        Ok((Some(run), outcome))
    }

    /// Whether `transition` is a skip move: a component takes a skipped step.
    /// A visible move takes none.
    fn is_skip_move(run: &super::Explored<'_, '_>, transition: &HyperTransition) -> bool {
        transition.0.iter().enumerate().any(|(component, step)| {
            matches!(step, ComponentStep::Model(taken) if run.product.skipped(component, taken))
        })
    }

    /// The joint position the path `edges` ends at: its moves for a lockstep
    /// product, its visible moves for a projected one, since only a visible
    /// move enters a projected position (PA-2).
    pub(super) fn position_of(
        &self,
        run: &super::Explored<'_, '_>,
        edges: &[&RetainedEdge<HyperTransition>],
    ) -> u64 {
        if self.projected {
            widen(
                edges
                    .iter()
                    .filter(|edge| {
                        run.graph
                            .transition(edge)
                            .is_some_and(|transition| !Self::is_skip_move(run, transition))
                    })
                    .count(),
            )
        } else {
            widen(edges.len())
        }
    }

    /// The mark of `component`'s step in the move `transition`.
    pub(super) fn mark(
        run: &super::Explored<'_, '_>,
        component: usize,
        transition: &HyperTransition,
    ) -> StepMark {
        match transition.0.get(component) {
            Some(ComponentStep::Model(taken)) if run.product.skipped(component, taken) => {
                StepMark::Skipped
            }
            _ => StepMark::Visible,
        }
    }

    /// The monitor's rejection at `at` read back through the layer-5 evaluator
    /// (ADR-014 A-4): the joint projected prefix of the path to `at` is a bad
    /// prefix of the body. `Err(outcome)` is an evaluator that ran out of a
    /// value limit.
    pub(super) fn confirmed_rejection(
        &self,
        run: &super::Explored<'_, '_>,
        at: ProductStateId,
        totals: &Totals,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<(), HyperOutcome>, ModelCheckRefusal> {
        let (root, path) = tree_path(&run.graph, at)
            .ok_or_else(|| fault("a-state-belongs-to-the-retained-graph"))?;
        let mut retained = vec![run.state_at(root, ctx)?];
        // Projected position 0 is the initial state; each later one is the
        // state a visible move entered (PA-2).
        for edge in &path {
            let transition = run
                .graph
                .transition(edge)
                .ok_or_else(|| fault("a-retained-edge-has-a-transition"))?;
            if !Self::is_skip_move(run, transition) {
                retained.push(run.state_at(edge.target, ctx)?);
            }
        }
        let sequence: Vec<_> = retained.iter().collect();
        let len = widen(sequence.len());
        let mut letters = Positions {
            letters: self.request.letters,
            instance: run.instance,
            sequence,
        };
        let outcome =
            evaluate_projected_prefix(self.request.evaluator_clause, len, &mut letters, ctx)
                .map_err(|_| fault("the-evaluator-reads-the-projected-prefix"))?;
        match outcome {
            TemporalOutcome::Violated { .. } => Ok(Ok(())),
            TemporalOutcome::Incomplete(record) => Ok(Err(Self::record_stop(record, totals))),
            TemporalOutcome::WindowLimitReached(_) => Ok(Err(HyperOutcome::Incomplete {
                cause: IncompleteCause::ResourceExhausted,
                stats: totals.stats(),
            })),
            _ => Err(fault("the-evaluator-confirms-the-monitor")),
        }
    }

    /// The `Projected` counterexample for the rejecting state `at` (ADR-023
    /// PA-6): the breadth-first tree path to it split into one trace per
    /// variable, each step marked skipped or visible, `trace_position` the
    /// projected position the visible steps reach.
    pub(super) fn projected_counterexample(
        &self,
        run: &super::Explored<'_, '_>,
        at: ProductStateId,
        ctx: &mut EvalContext<'_>,
    ) -> Result<HyperCounterexample, ModelCheckRefusal> {
        let (root, path) = tree_path(&run.graph, at)
            .ok_or_else(|| fault("a-state-belongs-to-the-retained-graph"))?;
        let trace_position = self.position_of(run, &path);
        let lifted = self.lift(run, root, &path, ctx)?;
        let traces = self.traces(run, &lifted, None, None, true, ctx)?;
        Ok(HyperCounterexample {
            kind: HyperCounterexampleKind::Projected,
            instance: Self::instance_of(run.instance),
            traces,
            trace_position,
        })
    }
}
