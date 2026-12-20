// SPDX-License-Identifier: AGPL-3.0-or-later
//! Distinguish a fully reproduced but unrelated observation from a stale step.

use super::{
    pay, poll, protocol_send_record_wire, protocol_transition_wire, Formula, MemoryModel,
    ProtocolSystem, ProtocolTransition, ReplayFault, ReplayVerdict, SuppliedStep,
};
use fsl_eval::simulation::{protocol::ProtocolState, SubjectSystem};
use ix_trace_rs::implements;

#[cfg(feature = "test-support")]
fn diagnostic_event(ledger: &super::PlanLedger, event: fn(u64) -> super::Event) {
    let used = ledger
        .meter()
        .consumed(filament_exact::LimitKind::WorkUnits);
    super::visit(event(used));
}

impl SuppliedStep {
    #[implements("FR-731-AC-3", "FR-941-AC-3")]
    pub(super) fn matches_transition(&self, transition: &ProtocolTransition) -> bool {
        protocol_transition_wire(transition).as_ref() == Some(&self.transition)
            && transition.send_record().and_then(protocol_send_record_wire) == self.send_record
            && transition.finished_recovery_summary() == self.recovery_summary.as_deref()
    }
}

#[implements("FR-731-AC-3", "FSpec-FR-051-AC-9", "FR-941-AC-3", "FR-941-AC-16")]
pub(super) fn stale_step<S, M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    state: &ProtocolState<M>,
    step: &SuppliedStep,
    position: usize,
    formula: &Formula<'_, '_>,
) -> Result<ReplayVerdict, ReplayFault<S>> {
    let mut related = None;
    if let Some(node) = step.transition.get("node").and_then(|value| value.as_str()) {
        let mut attempted = false;
        let failure = system.rejected_relationship(
            state,
            node,
            || {
                attempted = true;
                #[cfg(feature = "test-support")]
                diagnostic_event(formula.ledger, super::Event::Diagnosing);
                pay(formula.ledger, 1, 0)?;
                #[cfg(feature = "test-support")]
                super::visit(super::Event::Enumerating);
                Ok(())
            },
            |candidate, post| {
                #[cfg(feature = "test-support")]
                diagnostic_event(formula.ledger, super::Event::Matching);
                pay(formula.ledger, 1, 0)?;
                if !step.matches_transition(candidate) {
                    return Ok(false);
                }
                let key = system
                    .canonical_state_key(post)
                    .map_err(ReplayFault::Identity)?;
                Ok(step.post_state.key() == &key)
            },
            (
                |stop, cancelled| match cancelled {
                    Some(cause) => {
                        #[cfg(feature = "test-support")]
                        super::visit(super::Event::CandidateCancelled);
                        ReplayFault::Cancelled(cause)
                    }
                    None => ReplayFault::expansion(stop, formula),
                },
                ReplayFault::Accounting,
            ),
        );
        // The evaluator retains the original denial before lowering it to
        // an expansion stop. Neither that denial nor a failed observer charge
        // may be displaced by cancellation at the next poll.
        if let Some(stop) = system.model().finite_replay_stop() {
            return Err(ReplayFault::Accounting(stop.clone()));
        }
        #[cfg(feature = "test-support")]
        if matches!(&failure, Err(ReplayFault::Accounting(_))) {
            diagnostic_event(formula.ledger, super::Event::DiagnosticDenied);
        }
        let failure = failure?;
        if attempted {
            poll(formula.ledger)?;
        }
        if let Some((name, clause)) = failure {
            pay(formula.ledger, 2, name.len().saturating_add(clause.len()))?;
            related = Some((name.to_owned(), clause.to_owned()));
        }
    }
    Ok(ReplayVerdict::StaleStep { position, related })
}

/// Prefer the longest matching prefix. At the same position, a reproduced
/// observation gives more information than an unrelated instance's mismatch.
#[implements("FR-731-AC-3")]
pub(super) fn retain_stale(held: &mut ReplayVerdict, candidate: ReplayVerdict) {
    let rank = |verdict: &ReplayVerdict| match verdict {
        ReplayVerdict::StaleStep { position, related } => Some((*position, related.is_some())),
        _ => None,
    };
    if rank(&candidate) > rank(held) {
        *held = candidate;
    }
}

#[cfg(test)]
mod tests {
    use super::{retain_stale, ReplayVerdict};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FSpec-FR-051-AC-9")]
    fn a_shorter_instance_cannot_attribute_a_later_stale_step() {
        let stale = |position, related| ReplayVerdict::StaleStep { position, related };
        let rejected = || stale(0, Some(("Main/Placed".into(), "Owns".into())));
        let mut best = ReplayVerdict::NoInitialState;
        retain_stale(&mut best, stale(0, None));
        retain_stale(&mut best, rejected());
        retain_stale(&mut best, stale(0, None));
        assert!(
            matches!(&best, ReplayVerdict::StaleStep { position: 0, related: Some((node, alias)) }
            if node == "Main/Placed" && alias == "Owns")
        );
        retain_stale(&mut best, stale(1, None));
        retain_stale(&mut best, rejected());
        assert!(matches!(
            best,
            ReplayVerdict::StaleStep {
                position: 1,
                related: None
            }
        ));
    }
}
