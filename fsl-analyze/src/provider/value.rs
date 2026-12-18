// SPDX-License-Identifier: AGPL-3.0-or-later
//! Replay and settle one native value-validity answer.

use super::induction::{Candidate, Evidence};
use super::{process_failure, EngineReport, ProviderReport, ProviderVerdict, Refusal, ValueReport};
use super::{
    ProviderRequest, ProviderTarget, RequestIndex, ScalarQuerySelection,
    ScalarQuerySelectionRefusal,
};
use crate::value_check::{confirm_reported, ValueOutcome, ValueRefusal};
use filament_exact::{Cancel, NodeKey, Value};
use filament_semantic_value::catalog::InternalFault;
use fsl_foundation::budget::BudgetStop;
use fsl_replay::outcome::Stop;
use fsl_replay::value_check::ValueTarget;
use ix_trace_rs::implements;

/// Confirm an assignment supplied by a provider through the one native
/// value-validity path shared by scalar and linked backends.
pub(super) fn confirm_candidate(
    target: &ValueTarget<'_>,
    reported: &[Value],
    cancel: &Cancel,
    budget: u64,
) -> Result<ValueReport, ValueRefusal> {
    let parameters = target.parameters().iter().map(|p| p.wire()).collect();
    let claim = target.claim().clone();
    confirm_reported(target, reported, cancel, budget)
        .map(|(outcome, _)| ValueReport::Found(outcome, parameters, claim))
}

/// The provider's verdict as the arm's report: a counterexample is replayed
/// before it is anything but a candidate.
#[implements("FR-968-AC-6", "FSpec-FR-347-AC-3")]
pub(super) fn report(
    target: &ValueTarget<'_>,
    verdict: ProviderVerdict,
    evidence: Option<Evidence>,
    cancel: &Cancel,
    budget: u64,
) -> EngineReport {
    if let Some(evidence) = evidence {
        return match evidence.candidate {
            Candidate::Proof => {
                let report = if cancel.cause().is_none() && target.check_induction_proof() {
                    ProviderReport::Proved
                } else {
                    ProviderReport::Unknown
                };
                EngineReport::Provider(Box::new(report))
            }
            Candidate::Refutation(assignments) => {
                replay_induction(target, &assignments, cancel, budget)
            }
        };
    }
    let counterexample = match verdict {
        ProviderVerdict::Proved if target.induction().is_some() => {
            return EngineReport::Provider(Box::new(ProviderReport::Unknown));
        }
        ProviderVerdict::Refuted { .. } if target.induction().is_some() => {
            return EngineReport::Provider(Box::new(ProviderReport::ReplayParity));
        }
        ProviderVerdict::Proved => return EngineReport::Provider(Box::new(ProviderReport::Proved)),
        // An interface mismatch answers a `composition` item, whose target
        // is never a value target.
        ProviderVerdict::Mismatch(_) => {
            return EngineReport::Refused(crate::analyze::invalid_input());
        }
        ProviderVerdict::Unknown => {
            return EngineReport::Provider(Box::new(ProviderReport::Unknown));
        }
        ProviderVerdict::Failed { limit, cause } => {
            if !limit.matches(cause) {
                return EngineReport::Refused(Refusal::Failed(
                    InternalFault::new("external-provider", "limit-cause-mismatch").catalog_code(),
                ));
            }
            return EngineReport::Provider(Box::new(ProviderReport::Failed(cause)));
        }
        ProviderVerdict::ProcessFailed { cause } => return process_failure(cause),
        ProviderVerdict::ToolFailed { cause } => {
            return EngineReport::Provider(Box::new(ProviderReport::Failed(cause)));
        }
        ProviderVerdict::TimedOut => {
            return EngineReport::Provider(Box::new(ProviderReport::TimedOut));
        }
        ProviderVerdict::Refuted { counterexample } => counterexample,
        // A contract counterexample answers no value item.
        ProviderVerdict::RefutedContract { .. } => {
            return EngineReport::Provider(Box::new(ProviderReport::ReplayParity));
        }
        // FR-290: an unusable counterexample is settled without replay.
        ProviderVerdict::RefutedUnusable { reason } => {
            return EngineReport::Provider(Box::new(ProviderReport::Unusable(reason)));
        }
    };
    let report = |report| EngineReport::Provider(Box::new(ProviderReport::Replayed(report)));
    match confirm_candidate(target, &counterexample, cancel, budget) {
        Ok(outcome) => report(outcome),
        Err(ValueRefusal::Unsupported(form, reason)) => {
            report(ValueReport::Unsupported(form, reason))
        }
        Err(ValueRefusal::Fault(fault)) => {
            EngineReport::Refused(Refusal::Failed(fault.catalog_code()))
        }
        // `confirm_reported` replays at the reported integers and never
        // asks for a bound.
        Err(ValueRefusal::RequiresBound) => EngineReport::Refused(Refusal::Failed(
            InternalFault::new("external-provider", "replay-needs-no-bound").catalog_code(),
        )),
    }
}

#[implements("FSpec-FR-347-AC-3")]
fn replay_induction(
    target: &ValueTarget<'_>,
    assignments: &[(NodeKey, Value)],
    cancel: &Cancel,
    budget: u64,
) -> EngineReport {
    let Some(obligation) = target.induction() else {
        return EngineReport::Provider(Box::new(ProviderReport::ReplayParity));
    };
    let mut parameters = Vec::new();
    let outcome = match target.replay_induction(assignments, cancel, budget) {
        Ok((Err(BudgetStop::Cancelled(cause)), _, _)) => {
            ValueOutcome::Stopped(Stop::Cancelled(cause))
        }
        Ok((Err(BudgetStop::Limit(limit)), _, _)) => ValueOutcome::Stopped(Stop::Limit(limit)),
        Ok((Err(BudgetStop::Accounting(cause)), _, _)) => ValueOutcome::Stopped(Stop::Meter(cause)),
        Ok((Err(BudgetStop::NotHeld(_)), _, _)) => {
            return EngineReport::Refused(Refusal::Failed(
                InternalFault::new("external-provider", "induction-replay-held-budget")
                    .catalog_code(),
            ))
        }
        Ok((Ok(_), _, true)) => ValueOutcome::MaxCases(budget),
        Ok((Ok(None), _, false)) => ValueOutcome::ReplayParity,
        Ok((Ok(Some(found)), _, false)) => {
            let declared = if found.assignment().len() == 1 {
                obligation.base_parameters()
            } else {
                obligation.step_parameters()
            };
            parameters.extend(declared.iter().map(|parameter| parameter.wire()));
            ValueOutcome::Refuted(Box::new(found))
        }
        Err(fault) => return EngineReport::Refused(Refusal::Failed(fault.catalog_code())),
    };
    EngineReport::Provider(Box::new(ProviderReport::Replayed(ValueReport::Found(
        outcome,
        parameters,
        target.claim().clone(),
    ))))
}
impl<'r> ProviderRequest<'r> {
    /// Select one value-validity item together with the exact target paired
    /// with it by this admitted request.
    ///
    /// # Errors
    /// Returns a typed refusal when `index` is absent, ambiguous, paired to a
    /// non-value target, or does not match the target's exact occurrence.
    #[implements("FR-1065-AC-1", "FR-1065-AC-6")]
    pub fn scalar_query_selection(
        &self,
        index: RequestIndex,
    ) -> Result<ScalarQuerySelection<'_, 'r>, ScalarQuerySelectionRefusal> {
        let mut matches = self
            .items
            .iter()
            .enumerate()
            .filter(|(_, item)| item.index() == index);
        let Some((position, item)) = matches.next() else {
            return Err(ScalarQuerySelectionRefusal::MissingItem);
        };
        if matches.next().is_some() {
            return Err(ScalarQuerySelectionRefusal::DuplicateItem);
        }
        let target = match self.targets.get(position) {
            Some(ProviderTarget::Value(target)) => *target,
            Some(ProviderTarget::Contract(_) | ProviderTarget::Composition(_)) => {
                return Err(ScalarQuerySelectionRefusal::NonValueTarget);
            }
            None => return Err(ScalarQuerySelectionRefusal::MissingTarget),
        };
        if target.claim() != item.occurrence() {
            return Err(ScalarQuerySelectionRefusal::MismatchedOccurrence);
        }
        Ok(ScalarQuerySelection {
            request: self,
            position,
            target,
        })
    }
}
