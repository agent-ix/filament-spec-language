// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-286's mapping from operation-contract outcomes to terminal records.

use crate::settling::refuted_record;
use crate::TerminalRecord;
use filament_exact::Stop;
use fsl_engine_arms::contract_check::ContractReport;
use fsl_eval::simulation::{ExpansionFailure, ExpansionLimit};
use fsl_foundation::exec::Exec;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay_base::contract_check::vocabulary::ContractRefusal;
use fsl_replay_base::outcome::engine::ContractOutcome;
use fsl_replay_base::proof_result::InconclusiveCause;
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use fsl_replay_certificate_check::contract_check::{
    ContractCheckUnsupported, ContractForm, ReproducedContractViolation,
};
use fsl_replay_certificate_check::contract_check::{ContractCounterexample, ReadDocument};
use ix_trace_rs::implements;

/// The original checked report when its owner refuses context retention.
pub struct ContractRecordRefusal<'r, 'p> {
    /// The original checked report, returned unchanged.
    pub original: ContractReport<'r, 'p>,
    /// The output owner's refusal to retain the transfer context.
    pub failure: filament_exact::Stop,
}

/// A settled contract report: its terminal record, the reproduced
/// counterexample and its wire, and the refusal the report carried.
pub type ContractSettled = (
    TerminalRecord,
    Option<(ContractCounterexample, ContractWire)>,
    Option<fsl_replay_base::contract_check::vocabulary::ContractRefusal>,
);

impl std::fmt::Debug for ContractRecordRefusal<'_, '_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ContractRecordRefusal")
            .field("failure", &self.failure)
            .finish_non_exhaustive()
    }
}

/// Consume only a completion issued by the actual native contract execution.
/// Its original checked selection, rather than a result-taking caller, earns
/// the operation-contract custody used by refinement rows and hypotheses.
#[implements("FR-289-AC-3", "FR-146-AC-3", "FR-146-AC-8", "FR-1030-AC-13")]
pub fn settle_contract_report<'r, 'p>(
    index: RequestIndex,
    backend: BackendId,
    report: ContractReport<'r, 'p>,
    exec: &fsl_foundation::exec::Exec<'_>,
) -> Result<ContractSettled, Box<ContractRecordRefusal<'r, 'p>>> {
    use fsl_replay_base::certificate::subject::vocabulary::SubjectPackage;
    use fsl_replay_base::proof_result::transfer_context::TransferOwner;
    let request = report.request();
    let package = match request.subject.package {
        SubjectPackage::Source { package, .. } => package.checked().package_name(),
        SubjectPackage::Package(owner) => owner.package().package().name(),
    };
    let storage = match crate::settling::reserve_transfer_context(
        package,
        &request.claim,
        &request.subject.binding,
        Some(&request.abstract_initial),
        exec.storage().budget(),
    ) {
        Ok(storage) => storage,
        Err(failure) => {
            return Err(Box::new(ContractRecordRefusal {
                original: report,
                failure,
            }))
        }
    };
    let (outcome, request, selected, part) = report.into_parts();
    let outcome = match outcome {
        Err(ContractRefusal::Unsupported(form, reason)) => {
            Ok(ContractOutcome::Unsupported { form, reason })
        }
        Err(ContractRefusal::CrossModelState(form, models)) => {
            Ok(ContractOutcome::CrossModelState { form, models })
        }
        other => other,
    };
    let settled = outcome.and_then(|outcome| {
        settle_contract_outcome(index, backend.clone(), outcome, exec)
            .map_err(ContractRefusal::Expansion)
    });
    let (mut terminal, witness, original_refusal) = match settled {
        Ok((record, witness)) => (record, witness, None),
        Err(original) => {
            let record = match &original {
                ContractRefusal::OutputAdmission(failure) => {
                    let (code, cause) =
                        fsl_replay_base::shared_wire::diagnostic::output_admission_catalog(failure);
                    TerminalRecord::failed_with(
                        index,
                        backend,
                        filament_semantic_value::catalog::CatalogCode::new(code.as_str(), cause),
                    )
                }
                ContractRefusal::Expansion(stop) => match stop {
                    ExpansionFailure::Stopped(record) => TerminalRecord::incomplete(
                        index,
                        backend,
                        IncompleteCause::Stopped {
                            stop: Box::new(record.clone()),
                        },
                    ),
                    ExpansionFailure::Allocation { requested_bytes } => {
                        TerminalRecord::allocation_failed_with_location(
                            index,
                            backend,
                            *requested_bytes,
                            None,
                        )
                    }
                    ExpansionFailure::Fault(_) | ExpansionFailure::NativePredicateProvider(_) => {
                        TerminalRecord::failed_with(index, backend, stop.catalog_code())
                    }
                },
                ContractRefusal::Admission => TerminalRecord::failed_with(
                    index,
                    backend,
                    filament_semantic_value::catalog::CatalogCode::new(
                        "invalid_runtime_input",
                        "invalid-value",
                    ),
                ),
                ContractRefusal::Fault(fault) => {
                    TerminalRecord::failed_with(index, backend, fault.catalog_code())
                }
                ContractRefusal::Unsupported(_, _) | ContractRefusal::CrossModelState(_, _) => {
                    unreachable!("native structured refusals retain their ordinary cause above")
                }
            };
            (record, None, Some(original))
        }
    };
    let owner = match request.subject.package {
        SubjectPackage::Source { package, .. } => TransferOwner::Source(package.shared_graph()),
        SubjectPackage::Package(owner) => TransferOwner::Admitted {
            binding: owner.package().package().admission_binding(),
            package: owner.package().package().name().to_owned(),
        },
    };
    let context = crate::settling::transfer_context(
        owner,
        crate::settling::TransferSubject {
            claim: &request.claim,
            binding: &request.subject.binding,
            abstract_initial: Some(&request.abstract_initial),
            stutter_closure: false,
        },
        terminal.value(),
        filament_checked::model::capability::Capability::OperationContract,
        Some(selected),
        part,
        storage,
    );
    terminal = crate::settling::retain_transfer_context(terminal, Some(context));
    Ok((terminal, witness, original_refusal))
}

type ContractWire =
    Result<serde_json::Value, fsl_replay_base::outcome::counterexample::CounterexampleWireError>;
type ContractRow = (
    TerminalRecord,
    Option<(ContractCounterexample, ContractWire)>,
);
type ContractOutcomeInput = ContractOutcome<
    Box<ReproducedContractViolation>,
    Box<ContractWire>,
    ContractForm,
    ContractCheckUnsupported,
    filament_exact::CancelCause,
    ExpansionFailure,
    filament_exact::ValueLimits,
>;

/// FSpec FR-483: a `refuted` record whose `contract-counterexample` the
/// native replay reproduced. The token is the only evidence accepted.
fn refuted_by_contract(
    request_index: RequestIndex,
    backend: BackendId,
    _reproduced: &fsl_replay_certificate_check::contract_check::ReproducedContractViolation,
) -> TerminalRecord {
    refuted_record(request_index, backend, None)
}

fn contract_stop_cause(stop: &ExpansionFailure, exec: &Exec<'_>) -> Option<IncompleteCause> {
    let _ = exec;
    match stop {
        ExpansionFailure::Stopped(record) => Some(IncompleteCause::Stopped {
            stop: Box::new(record.clone()),
        }),
        ExpansionFailure::Allocation { .. }
        | ExpansionFailure::Fault(_)
        | ExpansionFailure::NativePredicateProvider(_) => None,
    }
}

/// Settle one operation-contract outcome as its FR-331 terminal record.
#[implements("FR-1051-AC-37", "FSpec-FR-483-AC-2")]
pub(super) fn settle_contract_outcome(
    index: fsl_foundation::RequestIndex,
    backend: fsl_foundation::BackendId,
    outcome: ContractOutcomeInput,
    exec: &Exec<'_>,
) -> Result<ContractRow, ExpansionFailure> {
    let incomplete = |cause| {
        (
            TerminalRecord::incomplete(index, backend.clone(), cause),
            None,
        )
    };
    Ok(match outcome {
        ContractOutcome::ReplayRefused => (
            TerminalRecord::inconclusive(
                index,
                backend,
                InconclusiveCause::ReplayRefused(fsl_foundation::Code::UnsupportedProjection),
            ),
            None,
        ),
        ContractOutcome::Proved { .. } => (TerminalRecord::exhaustive(index, backend), None),
        ContractOutcome::Refuted(reproduced, wire) => (
            refuted_by_contract(index, backend, &reproduced),
            Some((reproduced.into_counterexample(), *wire)),
        ),
        ContractOutcome::ReplayParity => (
            TerminalRecord::inconclusive(
                index,
                backend,
                ReadDocument::NotReproduced(None)
                    .inconclusive_cause()
                    .unwrap_or(InconclusiveCause::MappingUndetermined),
            ),
            None,
        ),
        ContractOutcome::Vacuous => (
            TerminalRecord::inconclusive(index, backend, InconclusiveCause::KaniVacuousProof),
            None,
        ),
        ContractOutcome::Undecided => (
            TerminalRecord::inconclusive(
                index,
                backend,
                InconclusiveCause::SolverInconclusive {
                    trace: None,
                    replay: None,
                },
            ),
            None,
        ),
        ContractOutcome::MaxCases(value) => incomplete(IncompleteCause::Stopped {
            stop: Box::new(ModelCheckLimit::ContractCheckMaxCases.stop_record(value, None)),
        }),
        ContractOutcome::Cancelled(source) => incomplete(IncompleteCause::Stopped {
            stop: Box::new(crate::settling::cancellation_stop(source)),
        }),
        ContractOutcome::Stopped { stop, .. } => match stop {
            ExpansionFailure::Stopped(record) => incomplete(IncompleteCause::Stopped {
                stop: Box::new(record),
            }),
            ExpansionFailure::Allocation { .. } | ExpansionFailure::NativePredicateProvider(_) => {
                return Err(stop)
            }
            ExpansionFailure::Fault(code) => {
                return Ok((TerminalRecord::failed_with(index, backend, code), None))
            }
        },
        ContractOutcome::Unsupported { form, reason } => (
            TerminalRecord::unsupported(
                index,
                backend,
                fsl_replay_base::proof_result::UnavailabilityCause::ContractCheck { form, reason },
            ),
            None,
        ),
        ContractOutcome::CrossModelState { form, models } => (
            TerminalRecord::unsupported(
                index,
                backend,
                fsl_replay_base::proof_result::UnavailabilityCause::ContractCrossModelState {
                    form,
                    models,
                },
            ),
            None,
        ),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-1051-AC-37", "FSpec-FR-483-AC-2")]
    #[test]
    fn a_vacuous_contract_is_native_inconclusive_without_certification() {
        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        let exec = fixture.exec();
        let (record, counterexample) = settle_contract_outcome(
            RequestIndex::new(0),
            BackendId::new("operation-contract"),
            ContractOutcome::Vacuous,
            &exec,
        )
        .expect("vacuity settles a contract row");
        assert!(
            matches!(
                record.value(),
                fsl_replay_base::proof_result::TerminalValue::Inconclusive(
                    InconclusiveCause::KaniVacuousProof
                )
            ),
            "{:?}",
            record.value()
        );
        assert!(counterexample.is_none());
    }
}
