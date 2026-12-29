// SPDX-License-Identifier: AGPL-3.0-or-later
//! Analyzer-owned graph settlement orchestration.
use super::{ModelCheckRefusal, StateGraphRun};
use fsl_eval::context::EvalContext;
use fsl_foundation::budget::OutputAdmission;
use fsl_replay::outcome::accounting::{AccountingError, ItemAccounting};
use fsl_replay::{StateGraphInstanceOutcome, StateGraphRecord};
use ix_trace_rs::implements;

test_support_public!(pub(crate),
/// A state-graph run and the FR-169 settlement record for each claim instance.
#[derive(Debug)]
struct SettledStateGraphRun {
    /// The explored graph and per-instance evidence produced by FR-168.
    #[cfg(feature = "test-support")]
    pub run: StateGraphRun,
    #[cfg(not(feature = "test-support"))]
    pub(crate) run: StateGraphRun,
    /// FR-169 records in item and instance order, aligned with `run.items`.
    pub records: Vec<Vec<StateGraphRecord>>,
}
);

test_support_public!(pub(crate),
/// Why the combined state-graph check and settlement could not run.
#[derive(Debug, thiserror::Error)]
enum StateGraphPipelineRefusal<S> {
    /// The engine refused before producing a run.
    #[error(transparent)]
    Engine(#[from] ModelCheckRefusal),
    /// Settlement retains its original native stop or rejected certificate and owner denial.
    #[error("state-graph settlement refused: {refusal}")]
    Settlement {
        /// The untouched failing native instance.
        original: StateGraphInstanceOutcome,
        /// The actual provider refusal, without synthesized budget or allocation data.
        refusal: S,
        /// The original replay allocation diagnostic, when replay produced one.
        allocation: Option<Box<fsl_semantics::model::observation::AdmissionRecord>>,
    },
    /// A replay produced an allocation diagnostic after retaining its instance.
    #[error("state-graph replay allocation failed")]
    ReplayAllocation {
        /// The original native instance.
        original: StateGraphInstanceOutcome,
        /// The original allocation diagnostic.
        record: Box<fsl_semantics::model::observation::AdmissionRecord>,
    },
    /// The request horizon cannot be represented in FR-169's `u64` record.
    #[error("the state-graph search horizon is outside the terminal record range")]
    HorizonOutOfRange,
    /// Evidence acquisition must align exactly with the original native run.
    #[error("graph acquisition does not align with the native run")]
    AcquisitionShape,
}
);

// The engine ends at its native run. These records and request data belong to
// the analyzer, which owns the independent replay and settlement dependencies.

test_support_public!(pub(crate),
/// Original graph selection and witness acquisition, aligned with the run.
struct GraphRunSettlementRequest<'a, 's, 'p> {
    /// The run's original method and resources.
    pub method: fsl_replay::StateGraphMethod,
    /// Original model owner, binding and proof bounds.
    pub subject: fsl_replay::CheckedSubject<'s>,
    /// Original checked claims, in item order.
    pub claims: Vec<&'a filament_checked::model::state_graph::CheckedStateGraphClaim>,
    /// Original clock selections.
    pub clocks: Vec<fsl_package_base::TemporalClockSelection>,
    /// Raw evidence transport for each original instance.
    pub replay: Vec<Vec<Result<fsl_replay::GraphReplayData<'p>, fsl_replay::ReplayRefusal>>>,
}
);

/// Settle each native instance by executing the independent checker itself.
///
/// # Errors
/// Retains the failing native instance and its original settlement refusal.
#[allow(
    clippy::result_large_err,
    reason = "retain the original native instance on refusal"
)]
#[implements("FR-1051-AC-42", "FR-1051-AC-43")]
pub fn settle_state_graph_run(
    run: StateGraphRun,
    request: GraphRunSettlementRequest<'_, '_, '_>,
    owner: &mut OutputAdmission,
    exec: &mut EvalContext<'_>,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
) -> Result<SettledStateGraphRun, StateGraphPipelineRefusal<fsl_replay::ModelCheckSettlementError>>
{
    if request.claims.len() != run.items.len()
        || request.replay.len() != run.items.len()
        || request
            .replay
            .iter()
            .zip(&run.items)
            .any(|(data, instances)| data.len() != instances.len())
    {
        return Err(StateGraphPipelineRefusal::AcquisitionShape);
    }
    let mut acquisitions = request.replay.into_iter().flatten();
    settle_graph_instances(run, owner, exec, accounting, |item, instance, owner, exec| {
        fsl_replay::settle_state_graph(
            instance,
            fsl_replay::GraphSettlementRequest {
                context: fsl_replay::StateGraphSettlementContext::new(
                    &request.method,
                    &request.subject,
                    request.claims[item],
                    &request.clocks,
                ),
                replay: acquisitions.next().expect("graph acquisition is aligned"),
            },
            owner,
            exec,
        )
    })
}

/// Settle the same ordered native graph instances without verifier inputs.
#[allow(clippy::result_large_err, reason = "retain the original native instance on refusal")]
pub(crate) fn settle_state_graph_run_unchecked(
    run: StateGraphRun,
    method: &fsl_replay::StateGraphMethod,
    initial: usize,
    owner: &mut OutputAdmission,
    exec: &mut EvalContext<'_>,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
) -> Result<SettledStateGraphRun, StateGraphPipelineRefusal<fsl_replay::ModelCheckSettlementError>> {
    settle_graph_instances(run, owner, exec, accounting, |_, instance, owner, exec| {
        fsl_replay::settle_state_graph_unchecked(instance, method, initial, owner, exec)
    })
}

#[allow(clippy::result_large_err, reason = "retain the original native instance on refusal")]
fn settle_graph_instances(
    mut run: StateGraphRun,
    owner: &mut OutputAdmission,
    exec: &mut EvalContext<'_>,
    mut accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    mut settle: impl FnMut(
        usize,
        StateGraphInstanceOutcome,
        &mut OutputAdmission,
        &mut EvalContext<'_>,
    ) -> Result<
        (StateGraphRecord, StateGraphInstanceOutcome),
        (StateGraphInstanceOutcome, fsl_replay::ModelCheckSettlementError),
    >,
) -> Result<SettledStateGraphRun, StateGraphPipelineRefusal<fsl_replay::ModelCheckSettlementError>> {
    let mut records = Vec::new();
    for (item, instances) in run.items.iter_mut().enumerate() {
        let mut settled = Vec::new();
        for index in 0..instances.len() {
            let original_last = instances.len() - 1;
            let instance = instances.swap_remove(index);
            let record = settle(item, instance, owner, exec);
            let record = match record {
                Ok((record, original)) => {
                    instances.push(original);
                    instances.swap(index, original_last);
                    record
                }
                Err((original, refusal)) => {
                    // Acquisition may already carry the native admission
                    // record. Move it intact rather than rebuilding its code,
                    // fields or pointer from a byte count.
                    let refusal = match refusal {
                        fsl_replay::ModelCheckSettlementError::ReplayMaterialization(refusal) => {
                            match *refusal {
                                fsl_replay::ReplayRefusal::Admission(
                                    fsl_semantics::model::observation::AdmissionFailure::Incomplete(
                                        record,
                                    ),
                                ) if record.catalog
                                    == fsl_foundation::diagnostic::ALLOCATION_FAILED =>
                                {
                                    return Err(StateGraphPipelineRefusal::ReplayAllocation {
                                        original,
                                        record,
                                    });
                                }
                                refusal => {
                                    fsl_replay::ModelCheckSettlementError::ReplayMaterialization(
                                        Box::new(refusal),
                                    )
                                }
                            }
                        }
                        refusal => refusal,
                    };
                    return Err(StateGraphPipelineRefusal::Settlement {
                        original,
                        refusal,
                        allocation: None,
                    });
                }
            };
            if let Some(accounting) = accounting.as_deref_mut() {
                crate::analyze::accounting::update(accounting, |core| {
                    crate::analyze::accounting::reached(core, record.stop().cloned())?;
                    core.set_method(
                        fsl_replay::outcome::accounting::AccountingMethod::Exploration,
                        record.max_depth(),
                    )
                });
            }
            settled.push(record);
        }
        records.push(settled);
    }
    Ok(SettledStateGraphRun { run, records })
}
