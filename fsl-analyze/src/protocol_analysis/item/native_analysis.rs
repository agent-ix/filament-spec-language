// SPDX-License-Identifier: AGPL-3.0-or-later
//! Analyzer adapters for the original-request protocol issuance operations.

use filament_checked::model::capability::{Capability, DeclarationFamily};
use filament_contract_model::CheckedPackageV2;
use filament_exact::{Cancel, ValueLimits};
use filament_semantic_value::catalog::CatalogCode;
use fsl_engine_protocol::protocol_analysis::realize::RealizabilityRoutePreparation;
use fsl_engine_protocol::protocol_analysis::{RunBudget, RunLimit};
use fsl_eval::simulation::protocol::ProtocolRefusal;
use fsl_foundation::budget::OutputAdmission;
use fsl_foundation::{Code, RequestIndex};
use fsl_replay::settle::protocol_analysis::{
    settle_protocol_projection, settle_protocol_realizability, ProtocolAnalysisArtifact,
};
use fsl_replay::{DeclineCode, IncompleteCause, ProofRefusalCause};
use fsl_route::Mode;
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;

struct AnalyzerRoutePreparation;

impl RealizabilityRoutePreparation for AnalyzerRoutePreparation {
    fn premises(
        &self,
        package: &CheckedPackageV2,
        protocol: &filament_contract_model::CheckedNodeId,
    ) -> Result<
        fsl_replay_base::proof_result::protocol_key::ProtocolPremises,
        fsl_replay_base::protocol_analysis::vocabulary::PremiseRefusal,
    > {
        fsl_replay::spine::protocol_premises_from_view(package, protocol)
    }

    fn arena_names(
        &self,
        package: &CheckedPackageV2,
        protocol: &filament_contract_model::CheckedNodeId,
        premises: &fsl_replay_base::proof_result::protocol_key::ProtocolPremises,
    ) -> Result<
        fsl_replay_base::protocol_analysis::arena::vocabulary::ArenaNames,
        fsl_package::protocol_view::ViewRefusal,
    > {
        fsl_replay::spine::arena_names(package, protocol, premises)
    }
}

use crate::analyze::{AnalyzeItem, AnalyzeRecord, AnalyzeRefusal, Engine, EngineReport, Refusal};
use crate::protocol_analysis::manifest::BACKEND_ID;
use crate::protocol_analysis::{
    ProjectionRefusal, ProjectionRequest, RealizabilityRefusal, RealizabilityRequest,
};

fn invalid(cause: &'static str) -> EngineReport {
    EngineReport::Refused(Refusal::Declined(
        ProofRefusalCause::InvalidInput,
        DeclineCode::Fsl(Code::InvalidRuntimeInput),
        CatalogCode::new("invalid_runtime_input", cause),
    ))
}

fn invariant_report() -> EngineReport {
    EngineReport::Refused(Refusal::Failed(CatalogCode::new(
        "runtime_invariant",
        "established-invariant-broken",
    )))
}

#[implements("FR-621-AC-37", "FR-621-AC-38")]
fn accounting(
    index: RequestIndex,
    (budget, reached): (Option<RunBudget>, Option<RunLimit>),
) -> Result<
    fsl_replay::outcome::accounting::ItemAccounting,
    fsl_replay::outcome::accounting::AccountingError,
> {
    use fsl_replay::outcome::accounting::{AccountingSettlement, ItemAccounting};
    let mut accounting = ItemAccounting::new(index, AccountingSettlement::Result);
    if let Some(budget) = budget {
        crate::analyze::accounting::update(&mut accounting, |record| {
            record.set_limit("max_states", budget.max_states)?;
            record.set_limit("max_transitions", budget.max_transitions)
        });
    }
    if let Some(reached) = reached {
        crate::analyze::accounting::update(&mut accounting, |record| {
            record.set_limit(reached.limit.as_str(), reached.value)?;
            record.mark_reached(reached.limit.as_str())
        });
    }
    accounting
}

#[implements("FR-621-AC-37")]
fn finished(
    index: RequestIndex,
    engine: &Engine,
    terminal: fsl_replay::TerminalRecord,
    artifact: Option<ProtocolAnalysisArtifact>,
    controls: (Option<RunBudget>, Option<RunLimit>),
    output: &mut OutputAdmission,
    ctx: &fsl_eval::context::EvalContext<'_>,
) -> EngineReport {
    crate::analyze::finish_protocol_analysis(
        index,
        engine,
        terminal,
        artifact,
        accounting(index, controls),
        output,
        ctx,
    )
}

#[implements("FR-276-AC-7", "FR-289-AC-3")]
fn projection(
    index: RequestIndex,
    engine: &Engine,
    package: &CheckedPackageV2,
    request: &ProjectionRequest,
    cancel: &Cancel,
    output: &mut OutputAdmission,
) -> Result<EngineReport, AnalyzeRefusal> {
    let premises = fsl_replay::spine::protocol_premises_from_view(package, &request.protocol);
    let root = crate::analyze::RouteRoot::new(fsl_foundation::default_value_limits(), cancel);
    let exec = root.exec();
    let wire = fsl_foundation::identity_text::WireLimits::new(exec.bounds(), exec.builder());
    let (completed, budget) = fsl_engine_protocol::protocol_analysis::project::project_native(
        package, request, premises, cancel, &wire,
    );
    let (result, controls) =
        settle_protocol_projection(index, engine.id().clone(), completed, budget, &exec);
    let report = match result {
        Ok((terminal, artifact)) => {
            return Ok(finished(
                index, engine, terminal, artifact, controls, output, &exec,
            ))
        }
        Err((_observations, ProjectionRefusal::Retention(error))) => {
            return Err(AnalyzeRefusal::ProtocolComparison(
                fsl_replay::ReplayRefusal::ValueMaterialization(error),
            ))
        }
        Err((_observations, ProjectionRefusal::Cancelled(source))) => {
            EngineReport::Refused(Refusal::Incomplete(IncompleteCause::Cancelled { source }))
        }
        Err((_observations, ProjectionRefusal::Missing(_))) => invalid("missing-member"),
        Err((
            _observations,
            ProjectionRefusal::InvalidProfile(_)
            | ProjectionRefusal::UnknownRole(_)
            | ProjectionRefusal::Binding(_),
        )) => invalid("invalid-value"),
        Err((
            _observations,
            ProjectionRefusal::View(_)
            | ProjectionRefusal::Premises(_)
            | ProjectionRefusal::Inconsistent(_)
            | ProjectionRefusal::Structure(_),
        )) => invariant_report(),
    };
    Ok(report.with_accounting(accounting(index, controls)))
}

#[implements("FR-276-AC-7", "FR-289-AC-3")]
fn realizability<'p>(
    index: RequestIndex,
    engine: &Engine,
    package: &'p CheckedPackageV2,
    request: &RealizabilityRequest<'p>,
    (value, cancel): (ValueLimits, &Cancel),
    output: &mut OutputAdmission,
) -> Result<EngineReport, AnalyzeRefusal> {
    let root = crate::analyze::RouteRoot::new(value, cancel);
    let mut exec = root.exec();
    let (completed, budget) = fsl_engine_protocol::protocol_analysis::realize::realize_native(
        package,
        request,
        &AnalyzerRoutePreparation,
        output,
        &mut exec,
    );
    let (result, controls) =
        settle_protocol_realizability(index, engine.id().clone(), completed, budget, &exec);
    let report = match result {
        Ok((terminal, artifact)) => {
            return Ok(finished(
                index, engine, terminal, artifact, controls, output, &exec,
            ))
        }
        Err((_observations, RealizabilityRefusal::Comparison(error))) => {
            return Err(AnalyzeRefusal::ProtocolComparison(error))
        }
        Err((_observations, RealizabilityRefusal::Cancelled(source))) => {
            EngineReport::Refused(Refusal::Incomplete(IncompleteCause::Cancelled { source }))
        }
        Err((_observations, RealizabilityRefusal::Missing(_))) => invalid("missing-member"),
        Err((
            _observations,
            RealizabilityRefusal::InvalidProfile(_)
            | RealizabilityRefusal::PremiseFact(_)
            | RealizabilityRefusal::Binding(_),
        )) => invalid("invalid-value"),
        Err((
            _observations,
            RealizabilityRefusal::Protocol(ProtocolRefusal::Capacity(refusal)),
        )) => invalid(refusal.cause()),
        Err((
            _observations,
            RealizabilityRefusal::Stopped(stop)
            | RealizabilityRefusal::Protocol(ProtocolRefusal::InitialStop(stop)),
        )) => EngineReport::Refused(crate::analyze::items::native_construction(stop)),
        Err((_observations, RealizabilityRefusal::Admission(failure)))
            if matches!(*failure, AdmissionFailure::Stopped(_)) =>
        {
            let AdmissionFailure::Stopped(stop) = *failure else {
                return Ok(invariant_report());
            };
            EngineReport::Refused(crate::analyze::items::kernel_stop_refusal(stop))
        }
        Err((
            _observations,
            RealizabilityRefusal::View(_)
            | RealizabilityRefusal::Premises(_)
            | RealizabilityRefusal::Admission(_)
            | RealizabilityRefusal::Protocol(_)
            | RealizabilityRefusal::UnnamedNode(_),
        )) => invariant_report(),
    };
    Ok(report.with_accounting(accounting(index, controls)))
}

/// Analyze the original checked projection under the invocation's output owner.
#[implements("FR-276-AC-7")]
pub fn projection_item<'a>(
    index: RequestIndex,
    package: &'a CheckedPackageV2,
    request: ProjectionRequest,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::LocalProjection,
        Some(DeclarationFamily::Protocol),
        Mode::Unbounded,
        BACKEND_ID,
        move |cancel, engine, _claim, _diagnostic, output| {
            projection(index, engine, package, &request, cancel, output)
        },
    )
}

#[implements("FR-276-AC-7")]
pub(crate) fn projection_item_owned<'a>(
    index: RequestIndex,
    package: Box<CheckedPackageV2>,
    request: ProjectionRequest,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::LocalProjection,
        Some(DeclarationFamily::Protocol),
        Mode::Unbounded,
        BACKEND_ID,
        move |cancel, engine, _claim, _diagnostic, output| {
            projection(index, engine, &package, &request, cancel, output)
        },
    )
}

/// Analyze one native strategy search, retaining its original request and output owner.
/// The search runs under the request's `value` limits and the item's cancel handle.
#[implements("FR-276-AC-7")]
pub fn realizability_item<'a>(
    index: RequestIndex,
    package: &'a CheckedPackageV2,
    request: RealizabilityRequest<'a>,
    value: ValueLimits,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::Realizability,
        Some(DeclarationFamily::Protocol),
        Mode::Unbounded,
        BACKEND_ID,
        move |cancel, engine, _claim, _diagnostic, output| {
            realizability(index, engine, package, &request, (value, cancel), output)
        },
    )
}

#[implements("FR-276-AC-7")]
pub(crate) fn realizability_item_owned<'a>(
    index: RequestIndex,
    package: Box<CheckedPackageV2>,
    request: RealizabilityRequest<'a>,
    value: ValueLimits,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::Realizability,
        Some(DeclarationFamily::Protocol),
        Mode::Unbounded,
        BACKEND_ID,
        move |cancel, engine, _claim, _diagnostic, output| {
            realizability(index, engine, &package, &request, (value, cancel), output)
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay::outcome::accounting::AccountingError;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-621-AC-37", "FR-621-AC-38")]
    fn native_protocol_accounting_retains_exact_stops_and_first_error() {
        let budget = RunBudget {
            max_states: 17,
            max_transitions: 23,
        };
        for (limit, value) in [
            (fsl_replay::ModelCheckLimit::MaxStates, 17),
            (fsl_replay::ModelCheckLimit::MaxTransitions, 23),
        ] {
            let held = accounting(
                RequestIndex::new(3),
                (Some(budget), Some(RunLimit { limit, value })),
            )
            .unwrap();
            assert_eq!(held.configured_limit("max_states"), Some(17));
            assert_eq!(held.configured_limit("max_transitions"), Some(23));
            assert_eq!(held.configured_limit(limit.as_str()), Some(value));
            assert_eq!(held.reached().unwrap(), [limit.as_str()]);
        }
        let earlier = accounting(
            RequestIndex::new(3),
            (
                Some(RunBudget {
                    max_states: u64::MAX,
                    max_transitions: 23,
                }),
                Some(RunLimit {
                    limit: fsl_replay::ModelCheckLimit::MaxTransitions,
                    value: 0,
                }),
            ),
        );
        assert!(
            matches!(earlier, Err(AccountingError::UnsafeCount)),
            "later reached/conflicting-limit work cannot replace the original count refusal"
        );
    }
}
