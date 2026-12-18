// SPDX-License-Identifier: AGPL-3.0-or-later
//! Initial and successor judgements use the same product-owned search controls.
use super::{
    check_protocol_initial_with_transition_limit, check_protocol_step_with_transition_limit, widen,
    ConcreteStep, End, ModelCheckLimit, ModelSimState, Run, StepResult, StepVerdict,
};
use crate::model_check::refinement_protocol::step::ClosureSearch;
use fsl_engine_kernel::model_check::refinement_kernel::step::{
    check_initial_with_admission, check_step_inner_with_admission, StepProduct,
};
use fsl_replay_base::refinement::read::vocabulary::RefinementRead;
use fsl_replay_base::refinement::step::vocabulary::RefinementPosition;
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
                        self.output_owner,
                        self.cancel,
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
            None => {
                let output_owner = &mut *self.output_owner;
                let retained = &self.retained;
                let cancel = self.cancel;
                let mut admit_work = || {
                    if cancel.poll() {
                        if let Some(source) = cancel.cause() {
                            return Err(StepVerdict::Cancelled(source));
                        }
                    }
                    match output_owner.admit_work(1) {
                        Ok(()) => Ok(()),
                        Err(fsl_foundation::budget::OutputAdmissionFailure::Work {
                            limit, ..
                        }) => Err(StepVerdict::Stopped(
                            fsl_replay_base::result::terminal_data::ReachedLimit {
                                limit: ModelCheckLimit::EvaluationMeter {
                                    counter: filament_exact::LimitKind::WorkUnits,
                                },
                                value: limit,
                            },
                        )),
                        Err(fsl_foundation::budget::OutputAdmissionFailure::OutputBytes {
                            ..
                        }) => Err(StepVerdict::Fault(
                            filament_semantic_value::catalog::InternalFault::new(
                                "refinement-check",
                                "initial-mapping-admission-is-work",
                            ),
                        )),
                    }
                };
                let mut admit_retained = |bytes: u64| match retained
                    .charge(fsl_foundation::Setting::AnalysisRetainedBytes, bytes)
                {
                    Ok(()) => Ok(()),
                    Err(fsl_foundation::budget::BudgetStop::Limit(limit)) => {
                        Err(StepVerdict::Stopped(
                            fsl_replay_base::result::terminal_data::ReachedLimit {
                                limit: ModelCheckLimit::AnalysisRetainedBytes,
                                value: limit.configured_bound(),
                            },
                        ))
                    }
                    Err(fsl_foundation::budget::BudgetStop::Cancelled(source)) => {
                        Err(StepVerdict::Cancelled(source))
                    }
                    Err(
                        fsl_foundation::budget::BudgetStop::Accounting(_)
                        | fsl_foundation::budget::BudgetStop::NotHeld(_),
                    ) => Err(StepVerdict::Fault(
                        filament_semantic_value::catalog::InternalFault::new(
                            "refinement-check",
                            "initial-mapping-retained-budget-is-held",
                        ),
                    )),
                };
                check_initial_with_admission(
                    self.refinement,
                    self.concrete,
                    self.abstract_system,
                    index,
                    state.state(),
                    &mut admit_work,
                    &mut admit_retained,
                )
            }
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
                    self.output_owner,
                    self.cancel,
                ),
            )?),
            None => {
                let output_owner = &mut *self.output_owner;
                let cancel = self.cancel;
                let mut admit_work = || {
                    if cancel.poll() {
                        if let Some(source) = cancel.cause() {
                            return Err(StepVerdict::Cancelled(source));
                        }
                    }
                    match output_owner.admit_work(1) {
                        Ok(()) => Ok(()),
                        Err(fsl_foundation::budget::OutputAdmissionFailure::Work {
                            limit, ..
                        }) => Err(StepVerdict::Stopped(
                            fsl_replay_base::result::terminal_data::ReachedLimit {
                                limit: ModelCheckLimit::EvaluationMeter {
                                    counter: filament_exact::LimitKind::WorkUnits,
                                },
                                value: limit,
                            },
                        )),
                        Err(fsl_foundation::budget::OutputAdmissionFailure::OutputBytes {
                            ..
                        }) => Err(StepVerdict::Fault(
                            filament_semantic_value::catalog::InternalFault::new(
                                "refinement-check",
                                "nested-work-admission-is-work",
                            ),
                        )),
                    }
                };
                Ok(check_step_inner_with_admission(
                    self.refinement,
                    self.concrete,
                    self.abstract_system,
                    &self.nodes[at].position,
                    step,
                    StepProduct {
                        allow_protocol_node: false,
                        merge_candidate_states: true,
                    },
                    &mut admit_work,
                ))
            }
        }
    }
}
