// SPDX-License-Identifier: AGPL-3.0-or-later
//! Initial and successor judgements use the same product-owned search controls.
use super::{
    check_protocol_initial_with_transition_limit,
    check_protocol_step_with_transition_limit, widen, ConcreteStep, End, ModelCheckLimit,
    ModelSimState, Run, StepResult, StepVerdict,
};
use crate::model_check::refinement_protocol::step::ClosureSearch;
use fsl_engine_kernel::model_check::refinement_kernel::step::{
    check_initial_with_failure_image, check_step_with_failure_image, StepProduct,
};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::ModelSystem;
use fsl_replay_base::refinement::read::vocabulary::RefinementRead;
use fsl_replay_base::refinement::step::vocabulary::RefinementPosition;
use fsl_semantics::model::state::ModelState;
use ix_trace_rs::implements;

/// FR-142: check a step in the untimed explicit-state model checker.
///
/// Equal hidden abstract states are one candidate in this product. Candidate
/// step rows still retain every source-to-target path. Timed refinement uses
/// the shared step check so equal states with distinct clock blocks remain separate.
#[implements("FR-141-AC-1")]
fn check_step_for_model(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    pre: &RefinementPosition,
    step: &ConcreteStep<'_>,
    failed_image: &mut Option<ModelState>,
    ctx: &mut EvalContext<'_>,
) -> StepResult {
    check_step_with_failure_image(
        refinement,
        concrete_system,
        abstract_system,
        pre,
        step,
        StepProduct {
            allow_protocol_node: false,
            merge_candidate_states: true,
        },
        failed_image,
        ctx,
    )
}

impl Run<'_, '_> {
    #[implements("FR-148-AC-15", "FR-126-AC-33", "FR-126-AC-35")]
    pub(super) fn abstract_initial(
        &mut self,
        index: usize,
        state: &ModelSimState,
        failed_image: &mut Option<ModelState>,
        ctx: &mut EvalContext<'_>,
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
                    ctx,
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
            None => check_initial_with_failure_image(
                self.refinement,
                self.concrete,
                self.abstract_system,
                index,
                state.state(),
                failed_image,
                ctx,
            ),
        };
        Ok(verdict)
    }

    #[implements("FR-148-AC-15", "FR-126-AC-33", "FR-126-AC-35")]
    pub(super) fn abstract_step(
        &mut self,
        at: usize,
        step: &ConcreteStep<'_>,
        failed_image: &mut Option<ModelState>,
        ctx: &mut EvalContext<'_>,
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
                ctx,
            )?),
            None => Ok(check_step_for_model(
                self.refinement,
                self.concrete,
                self.abstract_system,
                &self.nodes[at].position,
                step,
                failed_image,
                ctx,
            )),
        }
    }
}
