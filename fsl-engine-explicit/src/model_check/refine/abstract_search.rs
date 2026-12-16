// SPDX-License-Identifier: AGPL-3.0-or-later
//! Initial and successor judgements use the same product-owned search controls.
use super::{
    check_initial, check_protocol_initial_with_transition_limit,
    check_protocol_step_with_transition_limit, check_step_for_model, widen, ConcreteStep, End,
    ModelCheckLimit, ModelSimState, Run, StepResult, StepVerdict,
};
use fsl_replay_engine::contract_execution::refinement_kernel::ClosureSearch;
use ix_trace_rs::implements;

impl Run<'_, '_> {
    #[implements("FR-148-AC-15", "FR-126-AC-33", "FR-126-AC-35")]
    pub(super) fn abstract_initial(
        &mut self,
        index: usize,
        state: &ModelSimState,
    ) -> Result<StepVerdict, End> {
        let verdict = match self.abstract_protocol {
            Some(protocol) => {
                let checked = check_protocol_initial_with_transition_limit(
                    self.refinement,
                    self.concrete,
                    self.abstract_system,
                    protocol,
                    index,
                    state.state(),
                    widen(self.limits.limits.max_transitions),
                    widen(self.transitions),
                    Some(&self.retained),
                    ClosureSearch::new(
                        &self.resident,
                        self.spill_memory_ceiling_bytes,
                        self.fingerprint,
                        &mut self.fingerprint_key_inputs,
                        self.accounting.as_deref_mut(),
                    ),
                )?;
                self.transitions = self.transitions.saturating_add(
                    usize::try_from(checked.abstract_successors).unwrap_or(usize::MAX),
                );
                if self.transitions > self.limits.limits.max_transitions {
                    return Err(Self::stopped(
                        ModelCheckLimit::MaxTransitions,
                        widen(self.limits.limits.max_transitions),
                    ));
                }
                checked.verdict
            }
            None => check_initial(
                self.refinement,
                self.concrete,
                self.abstract_system,
                index,
                state.state(),
            ),
        };
        Ok(verdict)
    }

    #[implements("FR-148-AC-15", "FR-126-AC-33", "FR-126-AC-35")]
    pub(super) fn abstract_step(
        &mut self,
        at: usize,
        step: &ConcreteStep<'_>,
    ) -> Result<StepResult, End> {
        match self.abstract_protocol {
            Some(protocol) => Ok(check_protocol_step_with_transition_limit(
                self.refinement,
                self.concrete,
                self.abstract_system,
                protocol,
                &self.nodes[at].position,
                step,
                widen(self.limits.limits.max_transitions),
                widen(self.transitions),
                Some(&self.retained),
                ClosureSearch::new(
                    &self.resident,
                    self.spill_memory_ceiling_bytes,
                    self.fingerprint,
                    &mut self.fingerprint_key_inputs,
                    self.accounting.as_deref_mut(),
                ),
            )?),
            None => Ok(check_step_for_model(
                self.refinement,
                self.concrete,
                self.abstract_system,
                &self.nodes[at].position,
                step,
            )),
        }
    }
}
