// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1039, FR-330: a temporal clause a checked package carries, run over a
//! trace of snapshots or a model-arm behaviour.
//!
//! The package route reads the clause from the package's own nodes and
//! evaluates its atoms through the package's evaluator
//! ([`fsl_eval::simulation::model::ModelEvaluator`]); everything else is the
//! source route's: the snapshots are admitted as FR-106 admits them, the
//! clause's `over` object is resolved in the first, a behaviour is
//! re-executed by the same replay, and the verdict, counterexample and usage
//! are built as [`super::run_temporal`] builds them. A package holds no
//! source text, so a refused condition names no region.

use fsl_replay_base::result::TemporalDecisiveExt as _;
use fsl_replay_spine::replay_model_input::PackageModelCheckInputExt as _;
use fsl_replay_spine::spine::trace_input::TraceInputExt as _;
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::temporal::CheckedTemporalClause;
use filament_checked::model::temporal::FormulaNode;
use filament_checked::node::NodeKind;
use filament_exact::{NodeKey, ValueLimits, ValueType};
use filament_semantic_value::value_path::ObservationIdentity;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ExpansionLimits, ModelSimulationRequest, ModelSystem};
use fsl_eval::temporal::{
    evaluate_package_positions_decisive_for_use, DecisiveAtom, PackagePositions,
};
use fsl_eval::value::{CheckedPackageEvaluation, HoldsAtom, HoldsBinders};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{
    admit_trace_snapshot, AdmissionUsage, DocumentProvision, ModelSelections, ObservationLimits,
};
use ix_trace_rs::implements;

use super::super::model_trace::{
    behaviour_payload, claim_instances, expansion_stop, replay_refusal, universes,
};
use super::super::trace_refusal::{PackageClauseSite, TraceSite};
use super::super::{ClauseDisposition, ClauseRunReport, ClauseRunUsage, TemporalVerdict};
use super::{
    complete_population_over_failure_from_resolution, refused, resolve_over_in,
    with_counterexample, OverObject, TraceInput,
};
use fsl_replay_certificate_check::model_check::replay::{ModelTraceEnd, ModelTraceRun};
use fsl_replay_engine::model_check::trace_engine::evaluate_model_trace;
use fsl_replay_engine::package_finite_subject::PackageSubjectContext;

pub use fsl_replay_engine::package_finite_subject::PackageSelectionNotRead;

/// FR-330: one temporal clause a checked package carries, run over snapshots
/// of its model world.
pub struct PackageSnapshotRequest<'a, 'p> {
    /// Caller-admitted sources used only to render regions and atom labels.
    pub sources: &'a [fsl_foundation::Source],
    /// The existing covered-position limit for this whole run's ledger.
    pub progress_capacity: u64,
    /// The package whose nodes carry the clause.
    pub package: &'a fsl_package::BarePackage<'p>,
    /// The package's model-check input, which holds its evaluator, its types
    /// and its model selections.
    pub input: &'a fsl_replay_spine::replay_model_input::PackageModelCheckInput<'a>,
    /// The temporal clause's declared name.
    pub name: &'a str,
    /// The package form of the clause and its node's key; `None` when the
    /// package declares no clause of that name.
    pub clause: Option<(&'a CheckedTemporalClause, &'a NodeKey)>,
    /// The domain packages the package selects.
    pub packages: &'a ModelPackageInput,
    /// The limits admission re-normalizes the domain packages under.
    pub model_limits: ModelNormalizationLimits,
    /// The snapshot documents the trace names.
    pub snapshots: &'a DocumentProvision,
    /// FR-106's observation limits.
    pub observation_limits: ObservationLimits,
    /// The evaluation meter's accounting limits.
    pub accounting: ValueLimits,
    /// The trace: a finite or lasso trace of snapshots, or a model-arm
    /// behaviour.
    pub trace: &'a TraceInput,
    /// The object the clause's `over` parameter names.
    pub over: &'a OverObject,
    /// The progress ledger the request carries, which only a trace that
    /// asserts progress accepts.
    pub ledger: Option<&'a super::ProgressLedger>,
    /// The ceiling on the bytes of each package emission the run makes
    /// (`emit.output_bytes`).
    pub emit: fsl_package_base::EmitLimits,
    /// Cancellation inherited from the owning route.
    pub cancel: &'a filament_exact::Cancel,
}

fn report(disposition: ClauseDisposition, usage: ClauseRunUsage) -> ClauseRunReport {
    *super::disposition_report(disposition, usage)
}

/// The declaration identities of the populations the clause's `holds` atoms
/// and guard name (FR-391), ascending and each once: each is required in every
/// snapshot of the trace (FR-106 check 7). Read from the projected conditions;
/// one that does not project is read as naming none, and the evaluation
/// reports its failure.
#[implements("FR-531-AC-65", "FR-531-AC-69")]
fn named_populations(
    context: &PackageSubjectContext<'_, '_>,
    clause: &CheckedTemporalClause,
    ctx: &EvalContext<'_>,
) -> Result<Vec<String>, PackageSelectionNotRead> {
    let mut named = BTreeSet::new();
    let mut collect = |projection: &fsl_package::ReaderProtocolProjection| {
        let mut index = 0;
        while let Some(kind) = projection.kind(index) {
            if let NodeKind::NamedPopulation { population, .. } = kind {
                named.insert(population.node.clone());
            }
            index += 1;
        }
    };
    for (index, node) in clause.formula().nodes().iter().enumerate() {
        if matches!(node, FormulaNode::Holds) {
            let term = context.project_holds(index, ctx)?;
            collect(term.projection());
        }
    }
    if let Some(term) = context.project_guard(ctx)? {
        collect(term.projection());
    }
    Ok(named.into_iter().collect())
}

/// FR-330 "Admit" and "Evaluate" for a package clause over snapshots.
///
/// # Errors
///
/// [`PackageSelectionNotRead`] for a trace the package route does not read,
/// and for a violation, whose decisive atom a package cannot report.
#[implements("FR-267-AC-42", "FR-276-AC-7")]
pub fn run_package_snapshots(
    request: &PackageSnapshotRequest<'_, '_>,
) -> Result<ClauseRunReport, PackageSelectionNotRead> {
    let bounds = fsl_replay_spine::route::route_bounds(request.accounting, request.cancel);
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let mut report = evaluate_snapshots(request, &mut ctx)?;
    // Cancellation is already the typed outcome of this route. Binding the
    // report would perform more bounded work through the same cancelled
    // context and turn that outcome into a top-level stop.
    if matches!(
        &report.disposition,
        ClauseDisposition::Temporal(TemporalVerdict::Cancelled(_))
    ) {
        return Ok(report);
    }
    super::bind_admitted(
        &mut report,
        request.package.package(),
        request.name,
        request.clause.map(|(_, key)| key),
        &ctx,
    )?;
    Ok(report)
}

#[implements("FR-330-AC-3", "FR-350-AC-35")]
fn evaluate_snapshots(
    request: &PackageSnapshotRequest<'_, '_>,
    ctx: &mut EvalContext<'_>,
) -> Result<ClauseRunReport, PackageSelectionNotRead> {
    let PackageSnapshotRequest {
        package,
        input,
        name,
        clause,
        packages,
        model_limits,
        snapshots,
        observation_limits,
        accounting: _,
        trace,
        over,
        ledger,
        sources,
        progress_capacity,
        emit: _,
        cancel,
    } = *request;
    let input = input.as_inner();
    let early = |disposition| Ok(report(disposition, ClauseRunUsage::default()));
    if let Some(cause) = cancel.cause() {
        return early(ClauseDisposition::Temporal(TemporalVerdict::Cancelled(
            cause,
        )));
    }
    let Some((clause, key)) = clause else {
        return early(ClauseDisposition::MissingName {
            name: name.to_owned(),
        });
    };
    let site = PackageClauseSite { clause };
    // FR-645: a trace kind the clause's profile does not read refuses at stage
    // `admit` before any position is admitted.
    if !super::super::trace_refusal::profile_reads(clause.profile()).contains(&trace.kind()) {
        return early(ClauseDisposition::TraceRefused(Box::new(
            site.kind_mismatch(trace.kind()),
        )));
    }
    let authenticated =
        match super::authenticate_bare_trace(package.package(), name, trace, false, ctx) {
            Ok(selection) => selection,
            Err(disposition) => return early(*disposition),
        };
    let screened = match super::package_window::screen(clause, trace) {
        Ok(screened) => screened,
        Err(disposition) => return early(*disposition),
    };
    let trace = screened
        .as_ref()
        .and_then(|screened| screened.trace.as_ref())
        .unwrap_or(trace);
    if let Some(disposition) = ledger_progress_refusal(&site, ledger, trace) {
        return early(disposition);
    }
    let (_, over_type) = clause.over();
    let ValueType::Reference(type_identity) = over_type else {
        return early(refused(
            "invalid-value",
            BTreeMap::from([("member", "over".to_owned())]),
        ));
    };
    if let TraceInput::Model { .. } = trace {
        return run_model(request, clause, key, ctx);
    }
    let Some(shape) = trace.shape() else {
        return early(refused("invalid-value", BTreeMap::new()));
    };
    // FR-645: a trace with no position, or a lasso with no loop position, has
    // no observation to evaluate over.
    let empty = super::empty_trace_refusal(&site, trace);
    if let Some(refusal) = empty {
        return early(ClauseDisposition::TraceRefused(Box::new(refusal)));
    }

    let progressed = super::package_window::progressed(clause, trace, ctx);
    if let Some(cause) = cancel.tripped() {
        return early(ClauseDisposition::Temporal(TemporalVerdict::Cancelled(
            cause,
        )));
    }
    let progressed = match progressed {
        Ok(progressed) => progressed,
        Err(disposition) => return early(*disposition),
    };
    let native_join_budget = input
        .reference_budget()
        .map(|(budget, _)| std::sync::Arc::clone(budget));
    let context = PackageSubjectContext::new(
        fsl_replay_engine::package_finite_subject::PackageSubjectSelection {
            package,
            evaluator: input.evaluator,
            clause,
            key,
            name,
            sources,
            native_join_budget,
        },
        ctx,
    )?;
    let named = named_populations(&context, clause, ctx)?;
    let mut admitted = AdmissionUsage::default();
    let mut environments = Vec::new();
    let mut admitted_over = None;
    for (position, document) in trace.documents().enumerate() {
        if let Some(cause) = cancel.cause() {
            return Ok(finished(
                ClauseDisposition::Temporal(TemporalVerdict::Cancelled(cause)),
                admitted,
                None,
                Some(u64::try_from(position).unwrap_or(u64::MAX)),
            ));
        }
        match admit_trace_snapshot(
            ModelSelections::new(input.model_selections, input.source_packages),
            input.types,
            packages,
            model_limits,
            snapshots,
            document,
            observation_limits,
            &named,
            ctx.bounds(),
            ctx.builder(),
        ) {
            Ok((environment, usage)) => {
                admitted.document_bytes =
                    admitted.document_bytes.saturating_add(usage.document_bytes);
                admitted.objects = admitted.objects.saturating_add(usage.objects);
                admitted.values = admitted.values.saturating_add(usage.values);
                if position == 0 {
                    admitted_over = Some(resolve_over_in(
                        ModelSelections::new(input.model_selections, input.source_packages),
                        packages,
                        model_limits,
                        type_identity,
                        over,
                        Some(&environment),
                        ctx,
                    ));
                } else if matches!(admitted_over.as_ref(), Some(Ok(_))) {
                    if let Some(failure) = complete_population_over_failure_from_resolution(
                        resolve_over_in(
                            ModelSelections::new(input.model_selections, input.source_packages),
                            packages,
                            model_limits,
                            type_identity,
                            over,
                            Some(&environment),
                            ctx,
                        ),
                        over,
                        &environment,
                    ) {
                        let mut result = report(
                            ClauseDisposition::Admit(failure),
                            ClauseRunUsage {
                                admission_consumed: admitted,
                                ..ClauseRunUsage::default()
                            },
                        );
                        result.refused_at = Some(u64::try_from(position).unwrap_or(u64::MAX));
                        return Ok(result);
                    }
                }
                environments.push(environment);
            }
            Err(failure) => {
                let mut result = report(
                    ClauseDisposition::Admit(failure),
                    ClauseRunUsage {
                        admission_consumed: admitted,
                        ..ClauseRunUsage::default()
                    },
                );
                result.refused_at = Some(u64::try_from(position).unwrap_or(u64::MAX));
                return Ok(result);
            }
        }
    }
    if let Some(cause) = cancel.cause() {
        return Ok(finished(
            ClauseDisposition::Temporal(TemporalVerdict::Cancelled(cause)),
            admitted,
            None,
            None,
        ));
    }
    let resolved = match admitted_over.unwrap_or_else(|| {
        resolve_over_in(
            ModelSelections::new(input.model_selections, input.source_packages),
            packages,
            model_limits,
            type_identity,
            over,
            environments.first(),
            ctx,
        )
    }) {
        Ok(reference) => reference,
        Err(miss) => {
            return Ok(report(
                miss.disposition(over),
                ClauseRunUsage {
                    admission_consumed: admitted,
                    ..ClauseRunUsage::default()
                },
            ));
        }
    };
    let positions = PackagePositions::Objects {
        environments: &environments,
        over: &resolved,
    };
    if trace.carries_progress() {
        let result = super::package_window::run(
            &context,
            positions,
            trace,
            screened.as_ref(),
            progressed.as_ref(),
            ledger,
            progress_capacity,
            admitted,
            ctx,
        );
        if let Some(cause) = cancel.tripped() {
            return Ok(finished(
                ClauseDisposition::Temporal(TemporalVerdict::Cancelled(cause)),
                admitted,
                None,
                None,
            ));
        }
        let mut finished = result?;
        finished.authenticated_temporal_selection = authenticated;
        return Ok(finished);
    }
    let observed = if let TraceInput::Timed {
        prefix,
        repeat,
        period,
        through,
        ..
    } = trace
    {
        let evaluator_clause = clause;
        let timing =
            match super::timed_timing(prefix, repeat, period.as_ref(), through.as_ref(), 0, ctx) {
                Ok(timing) => timing,
                Err(stop) => {
                    return Ok(finished(
                        super::carried_stop(ctx, stop),
                        admitted,
                        None,
                        None,
                    ));
                }
            };
        match context.native_join_budget.as_ref() {
            Some(_) => fsl_eval::temporal::evaluate_package_timed_for_use(
                input.evaluator,
                evaluator_clause,
                key,
                positions,
                timing,
                ctx,
                fsl_eval::temporal::PackageUseContext {
                    claim: &context.claim,
                    package: context.package.package(),
                },
            ),
            None => fsl_eval::temporal::evaluate_package_timed(
                input.evaluator,
                evaluator_clause,
                key,
                positions,
                timing,
                ctx,
            ),
        }
    } else {
        let evaluator_clause = clause;
        match context.native_join_budget.as_ref() {
            Some(_) => evaluate_package_positions_decisive_for_use(
                fsl_eval::temporal::PackagePositionsInput {
                    evaluator: input.evaluator,
                    clause: evaluator_clause,
                    key,
                    positions,
                    trace: shape,
                    ctx: &mut *ctx,
                },
                fsl_eval::temporal::PackageUseContext {
                    claim: &context.claim,
                    package: context.package.package(),
                },
            ),
            None => fsl_eval::temporal::evaluate_package_positions_decisive(
                input.evaluator,
                evaluator_clause,
                key,
                positions,
                shape,
                ctx,
            ),
        }
    };
    if let Some(cause) = cancel.tripped() {
        return Ok(finished(
            ClauseDisposition::Temporal(TemporalVerdict::Cancelled(cause)),
            admitted,
            None,
            None,
        ));
    }
    let inactive = observed.inactive;
    // FR-330 Outputs: a violation carries the decisive record of the atom the
    // search found; the package reads a search that found none, and a search
    // that stopped, as the source route does.
    let decisive = observed.decisive;
    let (disposition, refused_at) = match observed.stopped {
        Some(fsl_eval::temporal::HoldsStop::Use(reason)) => return Err(context.use_failure(reason)),
        Some(fsl_eval::temporal::HoldsStop::Refused { at, evaluation }) => (
            context
                .refused(evaluation, ctx)
                .map(ClauseDisposition::Evaluate)?,
            Some(at.index()),
        ),
        Some(fsl_eval::temporal::HoldsStop::RefusedUse {
            at,
            evaluation,
            slot,
        }) => (
            context
                .refused_at_slot(evaluation, &slot, ctx)
                .map(ClauseDisposition::Evaluate)?,
            Some(at.index()),
        ),
        Some(fsl_eval::temporal::HoldsStop::UseAt { failure, slot }) => {
            return Err(context.use_failure_at_slot(failure, &slot));
        }
        stopped => super::package_disposition(stopped, observed.result, inactive, ctx),
    };
    let violated = matches!(
        disposition,
        ClauseDisposition::Temporal(TemporalVerdict::Violated { .. })
    );
    let (disposition, counterexample) =
        with_counterexample(clause, trace, disposition, observed.undefined);
    let mut use_failure = None;
    let (disposition, counterexample, decisive) = super::with_decisive_by(
        violated.then_some(decisive).flatten(),
        disposition,
        counterexample,
        |atom, ctx| {
            let slot = usize::try_from(atom.position.index())
                .ok()
                .and_then(|at| super::observation_slot(trace, at))
                .ok_or_else(|| decisive_fault("decisive-position-has-an-observation"))?;
            let document = trace
                .documents()
                .nth(slot)
                .ok_or_else(|| decisive_fault("decisive-position-has-a-document"))?;
            let objects = environments
                .get(slot)
                .ok_or_else(|| decisive_fault("decisive-position-has-an-environment"))?;
            retain_decisive_use(
                decisive_over(
                    &context,
                    atom,
                    &resolved,
                    objects,
                    ObservationIdentity {
                        authority: document.authority.clone(),
                        identity: document.identity.clone(),
                    },
                    ctx,
                ),
                &mut use_failure,
            )
        },
        ctx,
    );
    if let Some(failure) = use_failure {
        return Err(failure);
    }
    let mut finished = finished(disposition, admitted, counterexample, refused_at);
    finished.decisive = decisive;
    finished.authenticated_temporal_selection = authenticated;
    Ok(finished)
}

fn ledger_progress_refusal(
    site: &PackageClauseSite<'_>,
    ledger: Option<&super::ProgressLedger>,
    trace: &TraceInput,
) -> Option<ClauseDisposition> {
    // A ledger retains progress; a trace that asserts none has nothing to
    // retain (FR-502 Behavior).
    (ledger.is_some() && !trace.carries_progress())
        .then(|| ClauseDisposition::TraceRefused(Box::new(site.ledger_without_progress())))
}

fn finished(
    disposition: ClauseDisposition,
    admitted: AdmissionUsage,
    counterexample: Option<
        fsl_replay_base::model_check::counterexample::ObservedTemporalCounterexample,
    >,
    refused_at: Option<u64>,
) -> ClauseRunReport {
    let mut finished = report(disposition, ClauseRunUsage::from_admission(admitted));
    finished.counterexample = counterexample.map(Into::into);
    finished.refused_at = refused_at;
    finished
}

/// FR-330 "Admit" and "Evaluate" for `TraceInput::Model` over a package: the
/// behaviour is re-executed over the model system the package and the
/// universe snapshots define, and the clause evaluated over the reconstructed
/// states through the package's evaluator.
#[implements("FR-330-AC-20")]
fn run_model(
    request: &PackageSnapshotRequest<'_, '_>,
    clause: &CheckedTemporalClause,
    key: &NodeKey,
    ctx: &mut EvalContext<'_>,
) -> Result<ClauseRunReport, PackageSelectionNotRead> {
    let PackageSnapshotRequest {
        input,
        packages,
        model_limits,
        snapshots,
        observation_limits,
        trace,
        over,
        emit,
        ..
    } = *request;
    let input = input.as_inner();
    let context = PackageSubjectContext::new(
        fsl_replay_engine::package_finite_subject::PackageSubjectSelection {
            package: request.package,
            evaluator: input.evaluator,
            clause,
            key,
            name: request.name,
            sources: request.sources,
            native_join_budget: input
                .reference_budget()
                .map(|(budget, _)| std::sync::Arc::clone(budget)),
        },
        ctx,
    )?;
    let TraceInput::Model {
        initial,
        universes: universe_documents,
        prefix,
        repeat,
        terminal_stutter,
        max_candidates,
    } = trace
    else {
        return Err(PackageSelectionNotRead::selection(
            "clause.selection.trace",
            "a model trace is required",
        ));
    };
    let mut admitted = AdmissionUsage::default();
    let stopped = |disposition, admitted| {
        Ok(report(
            disposition,
            ClauseRunUsage {
                admission_consumed: admitted,
                ..ClauseRunUsage::default()
            },
        ))
    };
    if let Some(cause) = ctx.bounds().cancel().cause() {
        return stopped(
            ClauseDisposition::Temporal(TemporalVerdict::Cancelled(cause)),
            admitted,
        );
    }
    // FR-645: a model behaviour whose loop holds no step is refused, as a
    // lasso with an empty loop is (FR-329-AC-3).
    if repeat.is_empty() && !*terminal_stutter {
        return stopped(
            ClauseDisposition::TraceRefused(Box::new(PackageClauseSite { clause }.empty_loop())),
            admitted,
        );
    }
    // FR-330: the universe snapshots are observations of the trace, admitted
    // by FR-106 before the behaviour is simulated over their populations.
    for document in universe_documents {
        if let Some(cause) = ctx.bounds().cancel().cause() {
            return stopped(
                ClauseDisposition::Temporal(TemporalVerdict::Cancelled(cause)),
                admitted,
            );
        }
        match admit_trace_snapshot(
            ModelSelections::new(input.model_selections, input.source_packages),
            input.types,
            packages,
            model_limits,
            snapshots,
            document,
            observation_limits,
            &[],
            ctx.bounds(),
            ctx.builder(),
        ) {
            Ok((_, usage)) => {
                admitted.document_bytes =
                    admitted.document_bytes.saturating_add(usage.document_bytes);
                admitted.objects = admitted.objects.saturating_add(usage.objects);
                admitted.values = admitted.values.saturating_add(usage.values);
            }
            Err(failure) => return stopped(ClauseDisposition::Admit(failure), admitted),
        }
    }
    let fault = |invariant: &'static str| {
        Ok(report(
            ClauseDisposition::EvaluateFault(filament_semantic_value::catalog::InternalFault::new(
                "temporal", invariant,
            )),
            ClauseRunUsage::default(),
        ))
    };
    let Some(universes) = universes(snapshots, universe_documents) else {
        return fault("admitted-universe-snapshot-reads");
    };
    let built = ModelSystem::new(
        ModelSimulationRequest {
            input: input.clone(),
            packages,
            snapshots,
            initial: vec![initial.clone()],
            universes,
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: model_limits,
                observation: observation_limits,
                expansion: ExpansionLimits {
                    max_candidates: *max_candidates,
                },
                emit,
            },
        },
        ctx,
    );
    let system = match (ctx.bounds().cancel().cause(), built) {
        (Some(cause), _) => {
            return stopped(
                ClauseDisposition::Temporal(TemporalVerdict::Cancelled(cause)),
                admitted,
            );
        }
        (None, Ok(system)) => system,
        (None, Err(failure)) => return stopped(ClauseDisposition::Admit(failure), admitted),
    };
    let instances = match claim_instances(&system, &clause.over().1, ctx) {
        Ok(instances) => instances,
        Err(disposition) => return stopped(*disposition, admitted),
    };
    let Some(instance) = instances
        .as_slice()
        .iter()
        .find(|instance| instance.key == over.key)
        .cloned()
    else {
        return stopped(
            refused(
                "wrong-role-mapping",
                BTreeMap::from([
                    ("population", over.population.to_string()),
                    ("object", over.key.clone()),
                ]),
            ),
            admitted,
        );
    };
    let prepared_letters = match context.native_join_budget.as_ref() {
        Some(_) => system.package_clause_letters_for_use(clause, &context.claim, ctx),
        None => system.package_clause_letters(clause, key, ctx),
    };
    let letters = match prepared_letters {
        Ok(letters) => letters,
        Err(fsl_eval::simulation::model::LettersRefusal::ReferenceBindingsAdmission(failure)) => {
            return stopped(ClauseDisposition::Admit(failure), admitted);
        }
        Err(fsl_eval::simulation::model::LettersRefusal::Stopped(stop)) => {
            return stopped(
                ClauseDisposition::Temporal(TemporalVerdict::Incomplete(Box::new(stop))),
                admitted,
            );
        }
        Err(_) => return fault("model-clause-has-letters"),
    };
    let payload = match behaviour_payload(prefix, repeat, *terminal_stutter, instance, ctx) {
        Ok(payload) => payload,
        Err(stop) => return stopped(super::carried_stop(ctx, stop), admitted),
    };
    let evaluator_clause = clause;
    let evaluated = match evaluate_model_trace(&system, &payload, evaluator_clause, &letters, ctx) {
        Ok(ModelTraceEnd::Evaluated(evaluated)) => *evaluated,
        Ok(ModelTraceEnd::Stopped(stop)) => {
            return stopped(expansion_stop(stop), admitted);
        }
        Err(refusal) => return stopped(replay_refusal(refusal, ctx), admitted),
    };
    let ModelTraceRun {
        bound_over,
        terminal_state,
        call_failure,
        use_failure: projection_failure,
        outcome,
        decisive,
        observation,
        undefined,
        ..
    } = evaluated;
    if let Some(failure) = projection_failure {
        return Err(context.use_failure(failure));
    }
    if let Some(failure) = call_failure {
        return Ok(finished(
            super::package_call_disposition(failure, ctx),
            admitted,
            None,
            None,
        ));
    }
    let undefined = super::super::model_trace::undefined_evaluation(&outcome, undefined);
    let (disposition, _) = super::package_disposition(None, outcome, false, ctx);
    let violated = matches!(
        disposition,
        ClauseDisposition::Temporal(TemporalVerdict::Violated { .. })
    );
    let mut use_failure = None;
    let (disposition, _, decisive) = super::with_decisive_by(
        violated.then_some(decisive).flatten(),
        disposition,
        None::<fsl_replay_base::model_check::counterexample::ObservedTemporalCounterexample>,
        |atom, ctx| {
            // A state with no object conforming to the parameter under the key
            // gives no reference to read the atom over, so there is no
            // decisive record, as on the source route.
            let Some(observed) = observation.as_ref() else {
                return Ok(None);
            };
            retain_decisive_use(
                decisive_over(
                    &context,
                    atom,
                    &observed.over,
                    &observed.environment,
                    ObservationIdentity {
                        authority: observed.identity.authority.clone(),
                        identity: observed.identity.identity.clone(),
                    },
                    ctx,
                ),
                &mut use_failure,
            )
        },
        ctx,
    );
    if let Some(failure) = use_failure {
        return Err(failure);
    }
    let (disposition, counterexample) = super::super::model_trace::model_counterexample(
        clause,
        disposition,
        payload,
        bound_over,
        terminal_state,
        undefined,
    );
    let mut report = finished(disposition, admitted, None, None);
    report.counterexample = counterexample
        .map(Box::new)
        .map(fsl_replay_base::model_check::counterexample::ClauseRunCounterexample::Model);
    report.decisive = decisive;
    Ok(report)
}

fn decisive_fault(invariant: &'static str) -> Box<ClauseDisposition> {
    Box::new(ClauseDisposition::EvaluateFault(
        filament_semantic_value::catalog::InternalFault::new("temporal", invariant),
    ))
}

/// Re-evaluate the selected false atom with the witness channel, then follow
/// the actual short-circuit decisions through its admitted expression.
#[allow(clippy::too_many_arguments)]
#[deny(clippy::wildcard_enum_match_arm)]
#[implements("FR-063-AC-7", "FR-531-AC-65", "FR-531-AC-69")]
pub(super) fn decisive_over(
    context: &PackageSubjectContext<'_, '_>,
    atom: DecisiveAtom,
    over: &filament_exact::ObjectReference,
    objects: &fsl_semantics::model::object_environment::ObjectEnvironment,
    observation: ObservationIdentity,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<fsl_replay_base::result::TemporalDecisive>, DecisiveUseRefusal> {
    use filament_eval::FamilyOutcome;
    use filament_exact::{Outcome, Value};
    if !matches!(
        context.clause.formula().nodes().get(atom.atom.index()),
        Some(FormulaNode::Holds)
    ) {
        return Ok(None);
    }
    let named = HoldsAtom {
        clause: context.key.clone(),
        position: atom.atom.index(),
    };
    let mut evaluation = if context.native_join_budget.is_some() {
        context
            .package
            .evaluate_holds_traced_for_use(
                &named,
                HoldsBinders {
                    over,
                    captures: &[],
                },
                objects,
                observation,
                ctx,
                &context.claim,
            )
            .map_err(|failure| match failure {
                fsl_eval::value::TemporalUseFailure::Call(failure) => {
                    DecisiveUseRefusal::Disposition(Box::new(super::package_call_disposition(
                        failure, ctx,
                    )))
                }
                fsl_eval::value::TemporalUseFailure::Use(reason) => {
                    DecisiveUseRefusal::Attribution(context.attribution(atom.atom.index(), reason))
                }
            })?
    } else {
        context
            .package
            .evaluate_holds_traced(
                &named,
                HoldsBinders {
                    over,
                    captures: &[],
                },
                objects,
                observation,
                ctx,
            )
            .map_err(|failure| {
                DecisiveUseRefusal::Disposition(Box::new(super::package_call_disposition(
                    failure, ctx,
                )))
            })?
    };
    match &evaluation.evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(false))) => {}
        // The evaluator's stop is carried with its own record of where it
        // stopped; a cancellation stays the run's cancellation.
        FamilyOutcome::Evaluated(Outcome::Stopped(stop)) => {
            let disposition = match stop {
                filament_exact::Stop::Cancelled { cause } => {
                    ClauseDisposition::Temporal(TemporalVerdict::Cancelled(*cause))
                }
                stop @ (filament_exact::Stop::ValueLimit { .. }
                | filament_exact::Stop::Semantic(_)
                | filament_exact::Stop::Physical(_)) => {
                    match ctx.portable_stop_of(&evaluation.evaluation) {
                        Some(record) => {
                            ClauseDisposition::Temporal(TemporalVerdict::Incomplete(record))
                        }
                        None => super::carried_stop(ctx, stop.clone()),
                    }
                }
            };
            return Err(Box::new(disposition).into());
        }
        FamilyOutcome::Evaluated(_) | FamilyOutcome::FamilyEvaluated(_) => {
            return Err(decisive_fault("decisive-atom-reads-false-again").into());
        }
    }
    let term = context.project_holds(atom.atom.index(), ctx)?;
    // The run owns the evaluation, so the deciding report and the root path
    // move out of it rather than being copied.
    let at = fsl_replay_engine::model_check::derivation::decisive_package_stop_at(
        term.projection(),
        &evaluation,
    )
    .map_err(|internal| Box::new(ClauseDisposition::EvaluateFault(internal)))?;
    let decisive = match at.and_then(|at| evaluation.take_stop(at)) {
        Some(report) => fsl_replay_base::result::TemporalDecisive::from_stop(report),
        None => fsl_replay_base::result::TemporalDecisive::undecided(
            evaluation
                .take_receiver_path()
                .ok_or_else(|| decisive_fault("decisive-atom-has-a-root-path"))?,
        ),
    };
    Ok(Some(decisive.at_position(atom.position.index())))
}

pub(super) enum DecisiveUseRefusal {
    Disposition(Box<ClauseDisposition>),
    Attribution(PackageSelectionNotRead),
}
impl From<Box<ClauseDisposition>> for DecisiveUseRefusal {
    fn from(disposition: Box<ClauseDisposition>) -> Self {
        Self::Disposition(disposition)
    }
}
impl From<PackageSelectionNotRead> for DecisiveUseRefusal {
    fn from(refusal: PackageSelectionNotRead) -> Self {
        Self::Attribution(refusal)
    }
}

/// Keep the original typed attribution outside the semantic witness callback;
/// its caller returns the refusal before publishing any witness result.
pub(super) fn retain_decisive_use(
    result: Result<Option<fsl_replay_base::result::TemporalDecisive>, DecisiveUseRefusal>,
    failure: &mut Option<PackageSelectionNotRead>,
) -> Result<Option<fsl_replay_base::result::TemporalDecisive>, Box<ClauseDisposition>> {
    match result {
        Ok(decisive) => Ok(decisive),
        Err(DecisiveUseRefusal::Disposition(disposition)) => Err(disposition),
        Err(DecisiveUseRefusal::Attribution(refusal)) => {
            *failure = Some(refusal);
            Ok(None)
        }
    }
}

#[cfg(test)]
mod located_reason_tests {
    use super::PackageSelectionNotRead;
    use ix_trace_rs::trace;

    #[test]
    #[trace("TC-3306", "FR-1067-AC-6")]
    fn a_package_selection_refusal_keeps_its_member_and_reason() {
        let PackageSelectionNotRead::Selection(located) = PackageSelectionNotRead::selection(
            "clause.selection.trace",
            "a model trace is required",
        ) else {
            panic!("a selection refusal");
        };
        assert_eq!(located.at, "clause.selection.trace");
        assert_eq!(located.reason, "a model trace is required");
    }
}
