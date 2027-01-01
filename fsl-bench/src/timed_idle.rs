// SPDX-License-Identifier: AGPL-3.0-or-later
//! Timed dense-idle-tail workloads for QSL-3578.

use crate::world::{Model, Operation, World, WorldError};
use filament_semantic_value::selection::{DefinitionRef, InvalidDefinitionComponent};
use fsl_analyze::statistical::{check_statistical, StatisticalRequest};
use fsl_replay::statistical::{
    StatisticalLimits, StatisticalMethod, StatisticalOutcome, StatisticalRefusal,
};

/// Builds adjacent always windows with exactly `pieces / 2` distinct bounds.
///
/// `None` when the requested shape is below four pieces or is odd.
pub fn invariant_flat_formula(pieces: usize) -> Option<String> {
    if pieces < 4 || !pieces.is_multiple_of(2) {
        return None;
    }
    let bounds = pieces / 2;
    let formula = (0..bounds - 1)
        .map(|index| {
            let lower = 3 + index;
            let upper = lower + 1;
            format!("always[{lower} ms, {upper} ms] holds(c.phase = 1)")
        })
        .collect::<Vec<_>>()
        .join(" and\n");
    Some(formula)
}

/// A one-step dense-time model whose send leaves the object in the flat idle
/// state read by `formula`.
///
/// # Errors
/// Returns a [`WorldError`] if the benchmark model is refused during build.
pub fn flat_dense_tail_world(
    formula: &str,
    parser: &fsl_cst::ParserContext,
) -> Result<World, WorldError> {
    let model = Model {
        package: "bench/timed-idle-tail".to_owned(),
        object: "Call".to_owned(),
        population: "calls".to_owned(),
        symmetric: false,
        integers: vec![("Level".to_owned(), 0, 1)],
        fields: vec![(
            "phase".to_owned(),
            "ix://bench/timed-idle-tail/Level".to_owned(),
        )],
        operations: vec![Operation {
            name: "send".to_owned(),
            parameters: Vec::new(),
            modifies: vec!["phase".to_owned()],
        }],
        profiles: "profile t = \"filament.temporal.complete/v1\";\n\
                    profile ev = \"filament.temporal.timed/v1\";\n"
            .to_owned(),
        body: format!(
            "dimension Time;\n\
             unit s : Time = rational(1, 1);\n\
             unit ms : Time = rational(1, 1000) * s;\n\
             time M dense unit ms;\n\
             pre Send using v on M::Call::send {{ self.phase = 0 }}\n\
             post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
             delay M::Call::send ~ discrete {{ 2 ms: 1 }};\n\
             workload Even on M {{ weight Call::send = 1; }}\n\
             probabilistic Probe using ev on M over (c: M::Call) under Even on origin\n\
                 with alpha 0.4, beta 0.4, indifference 0.05\n\
                 {{ probability >= 0.5 [ {formula} ] }}\n"
        ),
        objects: vec![("c".to_owned(), vec![("phase".to_owned(), 0)])],
        unrelated: 0,
    };
    World::build_with_context(&model, parser)
}

/// Why the timed sample claim did not run to an outcome.
#[derive(Debug)]
pub enum TimedIdleError {
    /// The checked package has no `Probe` claim.
    ClaimNotChecked,
    /// The sampler definition identity was rejected.
    SamplerIdentity(InvalidDefinitionComponent),
    /// The statistical request was refused.
    Statistical(StatisticalRefusal),
}

impl std::fmt::Display for TimedIdleError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ClaimNotChecked => formatter.write_str("Probe claim is not checked"),
            Self::SamplerIdentity(error) => write!(formatter, "sampler identity: {error:?}"),
            Self::Statistical(error) => write!(formatter, "statistical request: {error:?}"),
        }
    }
}

impl std::error::Error for TimedIdleError {}

/// Runs the timed sample claim once, returning its typed statistical outcome.
///
/// # Errors
/// Returns an error when the checked package has no `Probe` claim or the
/// statistical request is refused.
pub fn run_flat_dense_tail(world: &World) -> Result<StatisticalOutcome, TimedIdleError> {
    let bounds = crate::route::bounds(crate::world::AMPLE);
    let mut exec = crate::route::root(&bounds);
    let graph = world.package.checker_record();
    let claim = graph
        .checked()
        .probabilistic_model()
        .claims()
        .iter()
        .zip(
            world
                .package
                .checker_record()
                .probabilistic_facts()
                .claims(),
        )
        .find(|(claim, _)| claim.name() == "Probe")
        .map(|(claim, facts)| fsl_replay::ClaimRef::new(claim, facts))
        .ok_or(TimedIdleError::ClaimNotChecked)?;
    let sampler = DefinitionRef::new("agent-ix", "filament.simulation.sampler/v1")
        .map_err(TimedIdleError::SamplerIdentity)?;
    check_statistical(
        StatisticalRequest {
            workers: 1,
            audit_samples: None,
            subject: world.subject(),
            claim,
            method: StatisticalMethod::Okamoto,
            seed: 7,
            sampler,
            limits: StatisticalLimits::default(),
            max_witnesses: 0,
            symmetry: Vec::new(),
            timed_sampling: fsl_replay::statistical::TimedSampling::default(),
        },
        &mut exec,
    )
    .map_err(TimedIdleError::Statistical)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay::statistical::{
        Decision, IdleTailReason, StatisticalStop, StatisticalUnsupported,
    };
    use ix_trace_rs::trace;

    #[test]
    fn timed_idle_errors_display_the_text_the_string_errors_carried() {
        assert_eq!(
            TimedIdleError::ClaimNotChecked.to_string(),
            "Probe claim is not checked"
        );
        let invalid = DefinitionRef::new("", "x").expect_err("empty authority is invalid");
        assert_eq!(
            TimedIdleError::SamplerIdentity(invalid).to_string(),
            "sampler identity: Authority"
        );
    }

    /// FR-254-AC-7: every dense-tail completion agrees for this flat formula
    /// even though its interval bounds create more than twelve pieces.
    #[trace("FR-254-AC-7")]
    #[test]
    fn flat_invariant_dense_tail_formula_is_decided_above_piece_cap() {
        let parser = fsl_cst::ParserContext::new();
        let formula = invariant_flat_formula(14).expect("fourteen pieces is even");
        let world = flat_dense_tail_world(&formula, &parser).expect("model builds");
        let outcome = run_flat_dense_tail(&world).expect("request runs");
        let StatisticalOutcome::Completed(verdict) = outcome else {
            panic!("the invariant formula should complete");
        };
        assert_eq!(verdict.decision, Decision::Accepted);
    }

    /// FR-254-AC-8: a tail insertion can change this flat formula's result,
    /// so the in-cap case is unsupported and the >12-piece case keeps its
    /// existing typed incomplete outcome.
    #[trace("FR-254-AC-8")]
    #[test]
    fn varying_flat_dense_tail_formula_keeps_typed_outcomes() {
        let parser = fsl_cst::ParserContext::new();
        let formula = invariant_flat_formula(4)
            .expect("four pieces is even")
            .replacen("always[3 ms, 4 ms]", "eventually[3 ms, 4 ms]", 1);
        let world = flat_dense_tail_world(&formula, &parser).expect("model builds");
        let outcome = run_flat_dense_tail(&world).expect("request runs");
        assert!(matches!(
            outcome,
            StatisticalOutcome::Unsupported {
                cause: StatisticalUnsupported::NotStochasticIdleTail { .. },
                ..
            }
        ));

        let formula = invariant_flat_formula(14)
            .expect("fourteen pieces is even")
            .replacen("always[3 ms, 4 ms]", "eventually[3 ms, 4 ms]", 1);
        let world = flat_dense_tail_world(&formula, &parser).expect("model builds");
        let outcome = run_flat_dense_tail(&world).expect("request runs");
        let StatisticalOutcome::Stopped {
            stop: StatisticalStop::IdleTailUndecided(stopped),
            partial,
            ..
        } = outcome
        else {
            panic!("the varying formula should keep its typed stop");
        };
        assert_eq!(stopped.reason, IdleTailReason::TimedFormula);
        assert_eq!(partial.samples, 0);
    }
}
