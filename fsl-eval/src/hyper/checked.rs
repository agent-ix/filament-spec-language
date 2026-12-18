// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-487 "The clause seams": the production [`StepMatch`] of a checked hyper
//! clause, which evaluates each conjunct of `match` through the one clause
//! evaluator (FR-107).

use filament_checked::model::hyper::CheckedHyperClause;
use filament_eval::CallFailure;
use filament_exact::Meter;
use filament_semantic_value::catalog::CatalogCode;
use fsl_package_base::CheckedPackage;

use crate::hyper::{
    MatchIncomplete, MatchPart, MatchReading, ParameterBinding, StepLabel, StepMatch,
};
use crate::simulation::model::ModelEvaluator;
use crate::simulation::model::{verdict, ClauseEvaluationVerdict, ClauseOutcome};

/// The `match` conjuncts of one checked hyper clause, evaluated over the
/// labels of a joint step.
///
/// The conjuncts of a part are evaluated in index order, each once, sharing
/// the one `meter`, and the first that is not `Completed(true)` ends the
/// reading: a conjunct after it is neither evaluated nor charged, as FR-107
/// skips the right operand of a decided `and`. A step label is a transition
/// identity, so a conjunct reads no state and the instance is not read
/// (ADR-023 HS-5).
pub struct CheckedStepMatch<'s> {
    package: &'s dyn ModelEvaluator,
    clause: &'s CheckedHyperClause,
}

impl<'s> CheckedStepMatch<'s> {
    /// The `match` of `clause`, evaluated through `package`.
    pub fn new(package: &'s CheckedPackage, clause: &'s CheckedHyperClause) -> Self {
        Self::for_evaluator(package, clause)
    }

    /// Evaluate matches through the authenticated source or package evaluator.
    pub fn for_evaluator(package: &'s dyn ModelEvaluator, clause: &'s CheckedHyperClause) -> Self {
        Self { package, clause }
    }

    fn read(
        &self,
        part: MatchPart,
        labels: &[StepLabel<'_>],
        meter: &mut Meter,
    ) -> Result<MatchReading, MatchIncomplete> {
        // A clause holds its conjuncts either source-checked or read from a
        // package, never both: each is evaluated by its own index.
        let steps = self.clause.package_steps();
        let (checked, packaged) = match part {
            MatchPart::Universal => (self.clause.mu_universal(), steps.mu_universal()),
            MatchPart::Existential => (self.clause.mu_existential(), steps.mu_existential()),
        };
        let conjuncts: Vec<&[String]> = checked
            .iter()
            .map(|draft| draft.variables())
            .chain(packaged.iter().map(|draft| draft.variables()))
            .collect();
        // A conjunct that reads a component whose closed trace has ended is not
        // evaluated at this joint step (FR-173 "Event-position form").
        let ended: Vec<&str> = self
            .clause
            .quantifiers()
            .iter()
            .zip(labels)
            .filter(|(_, label)| matches!(label, StepLabel::Ended))
            .map(|(quantifier, _)| quantifier.variable())
            .collect();
        for (conjunct, variables) in conjuncts.iter().enumerate() {
            if variables
                .iter()
                .any(|variable| ended.contains(&variable.as_str()))
            {
                continue;
            }
            let evaluation =
                match self
                    .package
                    .evaluate_hyper_match(self.clause, part, conjunct, labels, meter)
                {
                    Ok(evaluation) => evaluation,
                    Err(CallFailure::Fault(_)) => {
                        return Ok(MatchReading::RuntimeInvariant(CatalogCode::new(
                            "runtime_invariant",
                            "established-invariant-broken",
                        )))
                    }
                    Err(_) => {
                        return Ok(MatchReading::RuntimeInvariant(CatalogCode::new(
                            "runtime_invariant",
                            "established-invariant-broken",
                        )))
                    }
                };
            match verdict(evaluation.outcome, evaluation.location.as_ref()) {
                ClauseEvaluationVerdict::True => {}
                ClauseEvaluationVerdict::False => return Ok(MatchReading::Fails),
                ClauseEvaluationVerdict::Undecided(outcome) => {
                    if let Some(cause) = outcome.undefined_cause() {
                        return Ok(MatchReading::Undefined { conjunct, cause });
                    }
                    return match outcome {
                        ClauseOutcome::Incomplete(incomplete) => Err(MatchIncomplete {
                            conjunct,
                            incomplete,
                        }),
                        outcome => Ok(MatchReading::Refused { conjunct, outcome }),
                    };
                }
            }
        }
        Ok(MatchReading::Holds)
    }
}

impl StepMatch for CheckedStepMatch<'_> {
    fn universal(
        &self,
        _instance: &[ParameterBinding],
        steps: &[StepLabel<'_>],
        meter: &mut Meter,
    ) -> Result<MatchReading, MatchIncomplete> {
        self.read(MatchPart::Universal, steps, meter)
    }

    fn existential(
        &self,
        _instance: &[ParameterBinding],
        steps: &[StepLabel<'_>],
        meter: &mut Meter,
    ) -> Result<MatchReading, MatchIncomplete> {
        self.read(MatchPart::Existential, steps, meter)
    }
}

/// Whether `clause` has a `match` conjunct that reads universal variables
/// only, source-checked or read from a package (ADR-023 HM-3).
pub fn has_universal_match(clause: &CheckedHyperClause) -> bool {
    !clause.mu_universal().is_empty() || !clause.package_steps().mu_universal().is_empty()
}

/// Whether `clause` has a `match` conjunct that reads an existential
/// variable, source-checked or read from a package (ADR-023 HM-3).
pub fn has_existential_match(clause: &CheckedHyperClause) -> bool {
    !clause.mu_existential().is_empty() || !clause.package_steps().mu_existential().is_empty()
}
