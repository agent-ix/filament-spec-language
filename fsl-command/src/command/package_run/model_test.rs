// SPDX-License-Identifier: AGPL-3.0-or-later
//! The direct model-test adapter over admitted package inputs.

use super::*;
use fsl_eval::simulation::model::{
    BoundedCoverageClosure, BoundedCoverageError, BoundedCoverageStop, GuidedModelSuite,
    GuidedSuiteRequest, GuidedSuiteStop, ModelBasedTestInput, ModelBasedTestRequest,
    ModelBasedTestSubject, PackageModelInput,
};
use fsl_package::AnalysisView;
use ix_trace_rs::implements;

pub(super) struct Work {
    selection: super::super::model_based_test::Request,
    directory: std::path::PathBuf,
    remaining: usize,
    additional_files: usize,
    dependent_bytes: usize,
    limits: fsl_analyze::analyze::AnalyzeLimits,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
}

#[implements("FR-1039-AC-20")]
pub(super) fn prepare(
    directory: &Path,
    request: &wire::Request,
    package: &wire::RunPackageSelection,
    dependent_bytes: usize,
    overrides: &super::super::RequestOverrides<'_>,
    cache: Option<&AdmissionCache>,
    cancel: &filament_exact::Cancel,
) -> Result<PreparedPackageRun> {
    let member = request
        .model_based_test
        .as_ref()
        .ok_or_else(|| invalid("model_based_test", "a model test is selected"))?;
    let evidence_mode = super::super::analyze::read_evidence_mode(request.evidence.clone())?;
    if request.call.is_some()
        || request.clause.is_some()
        || request.tl_lowering.is_some()
        || request.verification_plan.is_some()
    {
        return Err(invalid(
            "model_based_test",
            "model_based_test cannot be combined with another run selection",
        ));
    }
    let stage = overrides.spine_limits();
    let bounds = super::route_bounds(
        overrides.value_limits_over(fsl_replay_base::limits::default_value_limits()),
        cancel,
    );
    let route =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let selection = super::super::model_based_test::decode(member, route.bounds(), route.builder())
        .map_err(|error| match error {
            super::super::model_based_test::DecodeError::Request(cause) => cause,
            super::super::model_based_test::DecodeError::Stop(stop) => {
                super::route_stop(&route, stop)
            }
        })?;
    let (admitted, budget, intake) = admit_core_cached(
        directory,
        request,
        package,
        dependent_bytes,
        usize::from(selection.initial.is_some()),
        &stage,
        cache,
        cancel,
    )?;
    let limits = super::super::overrides::analyze_limits(
        fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        ),
        overrides,
    );
    let certification = CertificationPolicy::for_assurance_selections(
        super::super::analyze::read_certification_override(request.require_certified.clone())?,
        &admitted.package.lock().profile_selections,
    );
    Ok(PreparedPackageRun {
        deadline: None,
        package: admitted.package,
        package_bytes: admitted.package_bytes,
        dependencies: admitted.dependencies,
        identities: admitted.identities,
        equality: admitted.equality,
        budget,
        definition_catalog: admitted.definition_catalog,
        packages: admitted.packages,
        model_limits: stage.model,
        read_limits: stage.imports,
        emit_output_bytes: super::super::overrides::stated_emit(overrides)
            .unwrap_or_else(|| fsl_replay::spine::PackageEmissionLimits::default().output_bytes),
        work: super::Work::ModelTest(Box::new(Work {
            selection,
            directory: directory.to_owned(),
            remaining: intake.remaining,
            additional_files: intake.additional_files,
            dependent_bytes,
            limits,
            evidence_mode,
        })),
        certification,
        item_limits: limits,
        selection: admitted.selection,
        models: admitted.models,
        sources: admitted.sources,
    })
}

#[implements("FR-1039-AC-20", "FR-752-AC-25", "FR-752-AC-26", "FR-1074-AC-5")]
pub(super) fn execute(
    bare: &fsl_package::BarePackage<'_>,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
    mut budget: fsl_eval::simulation::model::ReferenceExecution,
    work: Work,
    cancel: &filament_exact::Cancel,
) -> Result<RunResult> {
    let bounds = fsl_replay_spine::route::route_bounds(work.limits.value, cancel);
    let route =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let model = PackageModelInput::of_item_inputs_cancellable(
        bare,
        None,
        &[],
        packages,
        normalization,
        route.bounds(),
        route.builder(),
    )
    .map_err(|cause| {
        super::super::analyze::package_input_refusal(cause, bare.package().name(), |stop| {
            super::route_stop(&route, stop)
        })
    })?;
    let model = model.with_reference_budget(
        std::sync::Arc::new(fsl_eval::simulation::model::ReferenceExecution::new(
            route.bounds(),
            route.builder(),
        )),
        filament_semantic_value::identity_limits::IdentityLimits {
            input_bytes: work
                .limits
                .engines
                .get(fsl_foundation::Setting::IdentityInputBytes)
                .unwrap_or_else(|| {
                    fsl_foundation::Setting::IdentityInputBytes
                        .default_bound()
                        .expect("published identity bound")
                }),
        },
    );
    let identity = match &work.selection.clause {
        super::super::model_based_test::ClauseSelector::Identity(identity) => identity.clone(),
        super::super::model_based_test::ClauseSelector::Name(name) => {
            if let Some(clause) = model.state_clauses().iter().find(|clause| {
                clause.name == *name && clause.identity.package() == bare.package().name()
            }) {
                clause.identity.clone()
            } else if let Some(row) = bare
                .clause_names()
                .iter()
                .find(|row| row.name.as_ref() == name)
            {
                bare.node_key(&row.declaration, route.bounds(), route.builder())
                    .map_err(|stop| super::route_stop(&route, stop))?
                    .ok_or_else(|| {
                        super::super::model_based_test::refuse("clause", "unknown-member")
                    })?
            } else if let Some(function) = bare.value_function(name) {
                bare.node_key(&function.node, route.bounds(), route.builder())
                    .map_err(|stop| super::route_stop(&route, stop))?
                    .ok_or_else(|| {
                        super::super::model_based_test::refuse("clause", "unknown-member")
                    })?
            } else {
                return Err(super::super::model_based_test::refuse(
                    "clause",
                    "unknown-member",
                ));
            }
        }
    };
    let mut owner_node = None;
    for owner in std::iter::once(bare).chain(bare.dependency_views()) {
        for node in &owner.package().resolved_graph().nodes {
            if owner
                .node_key(&node.node_id, route.bounds(), route.builder())
                .map_err(|stop| super::route_stop(&route, stop))?
                .as_ref()
                == Some(&identity)
            {
                owner_node = Some((owner, node));
                break;
            }
        }
        if owner_node.is_some() {
            break;
        }
    }
    let (owner, node) = owner_node
        .ok_or_else(|| super::super::model_based_test::refuse("clause", "invalid-value"))?;
    let is_value = matches!(
        owner.package().node_kind(&node.node_id),
        Some(filament_contract_model::CheckedNodeKind::Function(
            filament_contract_model::FunctionForm::PureFunction
                | filament_contract_model::FunctionForm::Predicate
        ))
    );
    let is_state = model.state_clause_at(&identity).is_some()
        || owner
            .clause_names()
            .iter()
            .any(|row| row.declaration == node.node_id)
        || owner.package().node_kind(&node.node_id)
            == Some(filament_contract_model::CheckedNodeKind::State(
                filament_contract_model::StateForm::Frame,
            ));
    if !is_value && !is_state {
        return Err(super::super::model_based_test::refuse(
            "clause",
            "invalid-value",
        ));
    }
    if !is_value && work.selection.max_trace_length.is_none() {
        return Err(super::super::model_based_test::refuse(
            "max_trace_length",
            "missing-member",
        ));
    }
    if is_value && work.selection.initial.is_some() {
        return Err(super::super::model_based_test::refuse(
            "initial",
            "unknown-member",
        ));
    }
    if !is_value && work.selection.initial.is_none() {
        return Err(super::super::model_based_test::refuse(
            "initial",
            "missing-member",
        ));
    }
    let mut intake = super::super::intake_with_bytes(
        &work.directory,
        FileCounts {
            programs: 0,
            models: 0,
            observations: 0,
            extensions: 0,
        },
        work.dependent_bytes,
    )?;
    intake.remaining = work.remaining;
    intake.additional_files = work.additional_files;
    let initial_bytes = work
        .selection
        .initial
        .as_deref()
        .map(|file| intake.file(file, intake.remaining))
        .transpose()?;
    let initial = initial_bytes
        .as_ref()
        .map(|bytes| {
            fsl_replay::spine::SuppliedObservation::from_document(
                "model_based_test.initial",
                bytes.clone(),
            )
            .map_err(|error| invalid(&error.at, error.reason))
        })
        .transpose()?;
    let documents = initial
        .as_ref()
        .map(|initial| {
            std::collections::BTreeMap::from([(initial.reference.clone(), initial.bytes.clone())])
        })
        .unwrap_or_default();
    let selection = super::super::model_based_test::initial_subject(
        initial.as_ref().map(|initial| &initial.reference),
    );
    selection
        .check_universes(&documents)
        .map_err(RunCause::AnalyzeUniverse)?;
    let binding = selection
        .binding_with_source_packages(packages, &documents, model.input().source_packages)
        .map_err(|error| invalid("initial", error.to_string()))?;
    let sampler = filament_semantic_value::selection::DefinitionRef::new(
        "agent-ix",
        "filament.simulation.sampler/v1",
    )
    .map_err(|error| invalid("model_based_test", format!("{error:?}")))?;
    let request = ModelBasedTestRequest {
        clause: Some(identity),
        profile: sampler,
        seed: work.selection.seed,
        max_cases: work.selection.max_cases,
        max_trace_length: work.selection.max_trace_length,
        max_steps: work.limits.simulation.max_steps,
        max_value_bits: work.selection.max_value_bits.map(u64::from),
        subject: initial.as_ref().map(|_| ModelBasedTestSubject {
            packages,
            snapshots: &documents,
            initial: binding.initial.clone(),
            universes: binding.universes.clone(),
        }),
        expansion: work.limits.subject.expansion,
        normalization,
        observation: work.limits.subject.observation,
        emit: work.limits.subject.emit,
        exploration: fsl_eval::simulation::ExplorationLimits::default(),
        position_limit: work.limits.position_limit,
    };
    // The model test is its own route root: the request's value limits over
    // the caller's cancellation handle, which carries the route deadline.
    let bounds = fsl_replay_spine::route::route_bounds(work.limits.value, cancel);
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    model
        .prepare_model_based_target(&request, ctx.bounds(), ctx.builder())
        .map_err(|error| super::super::model_based_test::model_input_error(error, &ctx))?;
    let guided_request = super::super::model_based_test::effective_guided_request(
        &request,
        work.selection.guided.as_ref(),
    )?;
    let (record, guided) = if let Some(guided) = guided_request.as_ref() {
        let candidate_cases = usize::try_from(work.selection.max_cases)
            .map_err(|_| invalid("max_cases", "invalid-value"))?;
        let (record, suite) = fsl_eval::simulation::model::run_model_based_test_with_guided(
            ModelBasedTestInput::Package(&model),
            &request,
            work.evidence_mode,
            &fsl_eval::simulation::model::NativeAdmission,
            GuidedSuiteRequest {
                sampler: &request.profile,
                seed: request.seed,
                candidate_cases,
                window_cases: guided.window_cases,
                walk_horizon: guided.walk_horizon,
                coverage: guided.coverage,
            },
            &mut ctx,
        )
        .map_err(|error| super::super::model_based_test::model_input_error(error, &ctx))?;
        let result = suite.map(|suite| match suite {
            Ok(suite) => guided_result(&suite),
            Err(error) => guided_error_result(&error, guided.coverage.horizon),
        });
        (record, result)
    } else {
        let record = fsl_eval::simulation::model::run_model_based_test_with_evidence_mode(
            ModelBasedTestInput::Package(&model),
            &request,
            work.evidence_mode,
            &fsl_eval::simulation::model::NativeAdmission,
            &mut ctx,
        )
        .map_err(|error| super::super::model_based_test::model_input_error(error, &ctx))?;
        (record, None)
    };
    // The record is written after the run has stopped, so it runs under the
    // published value limits, not the reached bound.
    let render_bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay_base::limits::default_value_limits(),
        cancel,
    );
    let ctx =
        fsl_replay_spine::route::route_ctx(&render_bounds, filament_eval::StorageLimits::default());
    let mut result =
        super::super::model_based_test::result_record(&record, bare.package().name(), &ctx)?;
    let exit_code = guided_exit_code(record.exit_code(), guided.as_ref());
    result.guided = guided;
    let mut projected = super::output_owner();
    Ok(RunResult {
        exit_code,
        value: super::super::NativeResult::model_based_test_document(
            &wire::ModelBasedTestDocument {
                format: fsl_replay::spine::Label::new(),
                model_based_test: result,
            },
            &ctx,
            &mut projected,
        )?,
        outcome: None,
        requirements: None,
        sources: crate::Sources::default(),
    })
}

#[implements("FR-1074-AC-5")]
pub(crate) fn guided_exit_code(
    current: u8,
    guided: Option<&wire::model_based_test_result::GuidedSuiteResult>,
) -> u8 {
    use wire::model_based_test_result::GuidedSuiteStatus;

    if current != filament_semantic_value::catalog::Category::Success.exit_code() {
        return current;
    }

    match guided.map(|result| result.status) {
        None | Some(GuidedSuiteStatus::Bounded) => current,
        Some(GuidedSuiteStatus::Incomplete | GuidedSuiteStatus::Stopped) => {
            filament_semantic_value::catalog::Category::Incomplete.exit_code()
        }
    }
}

#[implements("FR-1074-AC-6")]
pub(crate) fn guided_result(
    suite: &GuidedModelSuite,
) -> wire::model_based_test_result::GuidedSuiteResult {
    use wire::model_based_test_result::{
        GuidedCoverageResult, GuidedSuiteCause, GuidedSuiteResult, GuidedSuiteStatus,
    };

    let (status, cause) = match suite.stopped.as_ref() {
        None => match &suite.coverage.closure {
            BoundedCoverageClosure::ClosedWithinBound => (GuidedSuiteStatus::Bounded, None),
            BoundedCoverageClosure::Undetermined(refusal) => (
                GuidedSuiteStatus::Incomplete,
                Some(match refusal {
                    BoundedCoverageStop::ContextLimit(_) => GuidedSuiteCause::ClosureContextLimit,
                    BoundedCoverageStop::TransitionLimit(_) => {
                        GuidedSuiteCause::ClosureTransitionLimit
                    }
                    BoundedCoverageStop::ReportBytes(_) => GuidedSuiteCause::ReportByteLimit,
                    BoundedCoverageStop::Cancelled(_) => GuidedSuiteCause::Cancelled,
                    BoundedCoverageStop::Initial(_)
                    | BoundedCoverageStop::Ordering(_)
                    | BoundedCoverageStop::Expansion(_) => GuidedSuiteCause::NativeExpansionFailure,
                }),
            ),
        },
        Some(GuidedSuiteStop::Denominator) => (
            GuidedSuiteStatus::Incomplete,
            Some(match &suite.coverage.closure {
                BoundedCoverageClosure::Undetermined(BoundedCoverageStop::ContextLimit(_)) => {
                    GuidedSuiteCause::ClosureContextLimit
                }
                BoundedCoverageClosure::Undetermined(BoundedCoverageStop::TransitionLimit(_)) => {
                    GuidedSuiteCause::ClosureTransitionLimit
                }
                BoundedCoverageClosure::Undetermined(BoundedCoverageStop::ReportBytes(_)) => {
                    GuidedSuiteCause::ReportByteLimit
                }
                BoundedCoverageClosure::Undetermined(BoundedCoverageStop::Cancelled(_)) => {
                    GuidedSuiteCause::Cancelled
                }
                _ => GuidedSuiteCause::NativeExpansionFailure,
            }),
        ),
        Some(GuidedSuiteStop::Cancelled(_)) => (
            GuidedSuiteStatus::Stopped,
            Some(GuidedSuiteCause::Cancelled),
        ),
        Some(GuidedSuiteStop::ReportBytes(_)) => (
            GuidedSuiteStatus::Incomplete,
            Some(GuidedSuiteCause::ReportByteLimit),
        ),
        Some(GuidedSuiteStop::StoppedWalk { .. } | GuidedSuiteStop::Replay { .. }) => (
            GuidedSuiteStatus::Stopped,
            Some(GuidedSuiteCause::NativeExpansionFailure),
        ),
        Some(GuidedSuiteStop::InconsistentCase(_) | GuidedSuiteStop::WalkProbe) => (
            GuidedSuiteStatus::Incomplete,
            Some(GuidedSuiteCause::NativeExpansionFailure),
        ),
    };
    GuidedSuiteResult {
        status,
        cause,
        selected_ordinals: suite
            .selected
            .iter()
            .map(|case| case.ordinal.to_string())
            .collect(),
        coverage: GuidedCoverageResult {
            horizon: suite.coverage.horizon,
            feasible_edges: suite.coverage.feasible_edges.len().to_string(),
            observed_edges: suite.coverage.observed_edges.len().to_string(),
            feasible_pairs: suite.coverage.feasible_pairs.len().to_string(),
            observed_pairs: suite.coverage.observed_pairs.len().to_string(),
        },
    }
}

#[implements("FR-1074-AC-6")]
pub(crate) fn guided_error_result(
    error: &BoundedCoverageError,
    horizon: usize,
) -> wire::model_based_test_result::GuidedSuiteResult {
    use wire::model_based_test_result::{
        GuidedCoverageResult, GuidedSuiteCause, GuidedSuiteResult, GuidedSuiteStatus,
    };

    let cause = match error {
        BoundedCoverageError::SuitePathLimit => GuidedSuiteCause::SuitePathLimit,
        BoundedCoverageError::SuiteStepLimit => GuidedSuiteCause::SuiteStepLimit,
        BoundedCoverageError::ObservedBytes(_) => GuidedSuiteCause::ReportByteLimit,
        BoundedCoverageError::UnsupportedSubject
        | BoundedCoverageError::Admission(_)
        | BoundedCoverageError::Replay { .. }
        | BoundedCoverageError::Coordinate(_)
        | BoundedCoverageError::ClosureInconsistent => GuidedSuiteCause::NativeExpansionFailure,
    };
    GuidedSuiteResult {
        status: GuidedSuiteStatus::Incomplete,
        cause: Some(cause),
        selected_ordinals: Vec::new(),
        coverage: GuidedCoverageResult {
            horizon,
            feasible_edges: "0".to_owned(),
            observed_edges: "0".to_owned(),
            feasible_pairs: "0".to_owned(),
            observed_pairs: "0".to_owned(),
        },
    }
}
