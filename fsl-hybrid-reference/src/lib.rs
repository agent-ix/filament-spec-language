// SPDX-License-Identifier: AGPL-3.0-or-later
//! The first-party reference hybrid provider `fsl-hybrid-reference` (FR-1019,
//! ADR-011 layer H). It implements [`fsl_replay::HybridProvider`], which
//! `fsl-replay` defines so this crate sits below `fsl-analyze` with no
//! dependency cycle.
//!
//! The class check answers a model outside the class `Unsupported`, located;
//! `check_options` refuses an option value outside its domain; a model inside
//! the class goes to the flowpipe solver of FR-1019 "Method" (`solver`), whose
//! `proved` answers carry a certificate the solver's own `check_certificate`
//! accepted and whose refutations carry a trace exact replay reproduces or a
//! validated witness (`refute`). The core checks every certificate again.

mod arith;
mod box_arithmetic;
mod model_kernel;
mod options;
mod refute;
mod solver;
mod wire;

use ix_trace_rs::implements;
use std::collections::BTreeMap;

use filament_exact::Cancel;
use fsl_replay::{
    HybridAnswer, HybridPlanAnswer, HybridPlanCertificate, HybridPlanSolveRequest,
    HybridPlanVerdict, HybridProvider, HybridReplayMeter, HybridSolveRequest, HybridVerdict,
    OptionRefusal, SolverCoverage, SolverMethod, SolverOutcome, SolverResult, SolverStop,
};

pub use options::OPTION_DEFAULTS;

/// The provider's backend identity.
pub const BACKEND: &str = "fsl-hybrid-reference";

/// FR-286: this provider produces no diagnostic cause pairs of its own.
pub const CATALOG_PAIRS: &[fsl_foundation::diagnostic::CatalogCode] = &[];

/// The published `hybrid.max_solver_steps` default (FR-255).
pub const MAX_SOLVER_STEPS: u64 = 1_000_000;

/// The published `hybrid.max_solver_time` default, in seconds (FR-255).
pub const MAX_SOLVER_TIME: u64 = 60;

/// The work units the class check may spend expanding calls.
const CLASS_WORK_UNITS: u64 = 1_000_000;

/// The reference provider.
#[derive(Clone, Copy, Debug, Default)]
pub struct ReferenceProvider;

impl HybridProvider for ReferenceProvider {
    #[implements("FR-1019-AC-1", "FR-1019-AC-2", "FR-1019-AC-3")]
    fn solve(&self, request: &HybridSolveRequest<'_>, cancel: &Cancel) -> HybridAnswer {
        // Expanding a call is no Picard attempt, so the class check has a
        // bound of its own and spends none of `hybrid.max_solver_steps`.
        let mut meter = HybridReplayMeter::new(CLASS_WORK_UNITS);
        // The solver's original wall-clock window starts after preparation.
        // During classification the original frontend token still governs.
        let mut resources = model_kernel::Resources::new(&mut meter, cancel, None);
        match model_kernel::polynomial_class_gap(request.graph, request.model, &mut resources) {
            Ok(Some(construct)) => HybridAnswer {
                verdict: HybridVerdict::Unsupported(construct),
                certificate: None,
            },
            Ok(None) => solver::solve(request, cancel),
            // A class check that could not finish (its own bound spent, or no
            // body for a call) leaves the class unestablished: nothing is
            // proved or refuted.
            Err(model_kernel::Stop::Cancelled(cause)) => solver::cancelled(cause, cancel),
            Err(model_kernel::Stop::Deadline) => solver::stopped(SolverStop::Time),
            Err(model_kernel::Stop::Native(_)) => HybridAnswer::solved(SolverResult {
                method: SolverMethod::Unclassified,
                outcome: SolverOutcome::Unknown(None),
                coverage: SolverCoverage::Inductive,
            }),
        }
    }

    fn solve_plan(
        &self,
        request: &HybridPlanSolveRequest<'_>,
        cancel: &Cancel,
    ) -> HybridPlanAnswer {
        if cancel.poll() || request.schedule.dwells.len() != request.schedule.target_modes.len() {
            return HybridPlanAnswer::inconclusive();
        }
        let mut current = request.model.initial.first().map(|entry| entry.mode.get());
        let Some(mut current) = current.take() else {
            return HybridPlanAnswer::inconclusive();
        };
        let mut transitions = Vec::with_capacity(request.schedule.dwells.len());
        for target in &request.schedule.target_modes {
            let Some(mode) = request.model.modes.get(current) else {
                return HybridPlanAnswer::inconclusive();
            };
            let candidates = mode
                .transitions
                .iter()
                .enumerate()
                .filter(|(_, transition)| transition.target == *target)
                .map(|(index, _)| index)
                .collect::<Vec<_>>();
            let [transition] = candidates.as_slice() else {
                return HybridPlanAnswer::inconclusive();
            };
            transitions.push(*transition);
            current = target.get();
        }
        if current != request.goal_mode.get() {
            return HybridPlanAnswer::inconclusive();
        }
        let answer = HybridPlanAnswer {
            verdict: HybridPlanVerdict::Validated,
            trace: None,
            exact_certificate: Some(HybridPlanCertificate {
                initial_entry: 0,
                transitions,
            }),
        };
        if answer.check_exact_certificate(request).is_ok() {
            answer
        } else {
            HybridPlanAnswer::inconclusive()
        }
    }

    fn check_options(&self, options: &BTreeMap<String, String>) -> Result<(), OptionRefusal> {
        options::check(options)
    }
}

#[cfg(test)]
mod tests;
