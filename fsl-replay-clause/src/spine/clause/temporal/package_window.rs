// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-283/501/504: package window evaluation and caller-source rendering.

use fsl_replay_spine::spine::temporal_verdict::SharedWindowEvaluationExt as _;
use fsl_replay_spine::spine::trace_input::{
    TimestampedObservationSourceRef, TimestampedReadView, TraceInputExt as _,
};
use std::collections::BTreeMap;

use filament_checked::model::temporal::CheckedTemporalClause;
use filament_checked::model::temporal::FormulaNode;
use filament_checked::model::temporal::FormulaNodeId;
use fsl_eval::context::EvalContext;
use fsl_eval::temporal::{HoldsStop, PackagePositions, TimestampedTrace};
use fsl_package::occurrence_source::OccurrenceSourceRefusal;
use ix_trace_rs::implements;

use super::package_selection::PackageSelectionNotRead;
use super::{ClauseDisposition, TemporalVerdict, TraceInput, WindowRun};

use fsl_replay_engine::package_finite_subject::PackageSubjectContext as Context;

#[implements("FR-531-AC-65", "FR-531-AC-69", "FR-531-AC-70", "FR-531-AC-78")]
fn evaluate(
    context: &Context<'_, '_>,
    positions: PackagePositions<'_>,
    trace: &TimestampedTrace,
    absent: &[(u64, u64)],
    silent_from: Option<u64>,
    classes: &[usize],
    ctx: &mut EvalContext<'_>,
) -> Result<WindowRun, PackageSelectionNotRead> {
    let window_input = fsl_eval::temporal::PackageFiniteWindowInput {
        evaluator: context.evaluator,
        clause: context.clause,
        key: context.key,
        positions,
        trace,
        valuations: fsl_eval::temporal::WindowValuations {
            max_window_values: fsl_eval::temporal::DEFAULT_MAX_WINDOW_VALUES,
            absent,
            classes,
            silent_from,
        },
        ctx: &mut *ctx,
    };
    let observed = if !context.clause.aggregates().is_empty() {
        fsl_eval::temporal::evaluate_package_window_with_aggregates(
            window_input,
            &fsl_eval::temporal::PackageAggregateFacts {
                facts: context.clause.aggregates(),
            },
            context.native_join_budget.as_ref().map(|budget| {
                fsl_eval::temporal::PackageUseContext {
                    claim: &context.claim,
                    package: context.package.package(),
                }
            }),
        )
    } else if context.native_join_budget.is_some() {
        fsl_eval::temporal::evaluate_package_finite_window_for_use(
            window_input,
            fsl_eval::temporal::PackageUseContext {
                claim: &context.claim,
                package: context.package.package(),
            },
        )
    } else {
        fsl_eval::temporal::evaluate_package_finite_window(window_input)
    };
    let undefined = observed.undefined;
    if let Some(stop) = observed.stopped {
        return match stop {
            HoldsStop::Refused { at, evaluation } => Ok(WindowRun {
                refused_at: Some(at.index()),
                ..WindowRun::stopped(
                    context
                        .refused(evaluation, ctx)
                        .map(ClauseDisposition::Evaluate)?,
                )
            }),
            HoldsStop::RefusedUse {
                at,
                evaluation,
                slot,
            } => Ok(WindowRun {
                refused_at: Some(at.index()),
                ..WindowRun::stopped(
                    context
                        .refused_at_slot(evaluation, &slot, ctx)
                        .map(ClauseDisposition::Evaluate)?,
                )
            }),
            HoldsStop::Failed(failure) => Ok(WindowRun::stopped(super::package_call_disposition(
                failure, ctx,
            ))),
            HoldsStop::FailedUse { failure, .. } => Ok(WindowRun::stopped(
                super::package_call_disposition(failure, ctx),
            )),
            HoldsStop::Use(reason) => Err(context.use_failure(reason)),
            HoldsStop::UseAt { failure, slot } => Err(context.use_failure_at_slot(failure, &slot)),
        };
    }
    let evaluation = match observed.result {
        Ok(evaluation) => evaluation,
        Err(fsl_eval::temporal::TemporalRefusal::Fault(fault)) => {
            return Ok(WindowRun::stopped(ClauseDisposition::EvaluateFault(fault)));
        }
        Err(refusal) => {
            return Ok(WindowRun::stopped(ClauseDisposition::TemporalRefusal(
                super::trace_refusal(refusal),
            )));
        }
    };
    let mut requested: Vec<FormulaNodeId> =
        evaluation.support.iter().map(|pair| pair.atom).collect();
    let mut named_atom = None;
    if let fsl_eval::temporal::WindowVerdict::Indeterminate {
        reason:
            fsl_eval::temporal::IndeterminateReason::MissingValuation { atom, .. }
            | fsl_eval::temporal::IndeterminateReason::ConflictingValuation { atom, .. },
        ..
    } = &evaluation.verdict
    {
        let atom = *atom;
        named_atom = Some(atom);
        requested.push(atom)
    }
    if let fsl_eval::temporal::WindowVerdict::Undefined(fsl_eval::temporal::UndefinedEvaluation {
        cause: fsl_eval::temporal::UndefinedCause::InsufficientData(_),
        ..
    }) = &evaluation.verdict
    {
        if let Some(atom) = evaluation.undefined_atom {
            named_atom = Some(atom);
            requested.push(atom);
        }
    }
    let mut labels = BTreeMap::new();
    let mut regions = BTreeMap::new();
    for atom in requested {
        if labels.contains_key(&atom) {
            continue;
        }
        match context.render_atom(atom, ctx) {
            Ok(rendered) => {
                regions.insert(atom, rendered.region);
                labels.insert(atom, rendered.name);
            }
            Err(mut failure) => {
                if let PackageSelectionNotRead::Attribution(attribution) = &mut failure {
                    attribution.original_window = Some(Box::new(evaluation.into()));
                }
                return Err(failure);
            }
        }
    }
    let names = |atom: FormulaNodeId| {
        labels.get(&atom).cloned().ok_or_else(|| {
            context.attribution(atom.index(), OccurrenceSourceRefusal::UnknownOccurrence)
        })
    };
    let guard = context.project_guard(ctx)?.and_then(|term| {
        term.projection()
            .location(term.projection().root())
            .cloned()
    });
    let evaluation = match evaluation {
        fsl_eval::temporal::WindowEvaluationView::Owned(evaluation) => evaluation,
        fsl_eval::temporal::WindowEvaluationView::Shared(evaluation) => {
            let Some(verdict) = super::shared_window_verdict(&evaluation, &names, guard)? else {
                return Ok(WindowRun::stopped(ClauseDisposition::EvaluateFault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "temporal",
                        "named-window-evaluation-retains-its-attribution",
                    ),
                )));
            };
            let key = node_text(context.key, ctx)?;
            let named_atom_region = named_atom.and_then(|atom| regions.get(&atom).cloned());
            return Ok(WindowRun {
                disposition: ClauseDisposition::Temporal(verdict),
                visits: evaluation.visits,
                report: Some(super::FiniteWindowReportView::Shared(
                    super::SharedFiniteWindowReport {
                        evaluation: super::SharedWindowEvaluation::from_arc(evaluation),
                        atom_names: labels,
                        atom_regions: regions,
                        named_atom_region,
                        late: None,
                        admitted_late: Vec::new(),
                        unmatched_admissions: Vec::new(),
                        correction: None,
                        key: fsl_replay_spine::spine::evidence_ledger::EvidenceKey::new(
                            context.package.package().name().to_owned(),
                            key,
                            context.claim.origin().role().as_str().to_owned(),
                            context.claim.origin().ordinal(),
                        ),
                    },
                )),
                undefined,
                refused_at: None,
            });
        }
    };
    let Some(verdict) =
        super::window_verdict(evaluation.verdict, &names, guard, evaluation.undefined_atom)?
    else {
        return Ok(WindowRun::stopped(ClauseDisposition::EvaluateFault(
            filament_semantic_value::catalog::InternalFault::new(
                "temporal",
                "named-window-evaluation-retains-its-attribution",
            ),
        )));
    };
    let key = node_text(context.key, ctx)?;
    let mut report = super::finite_window_report_named(
        (
            evaluation.basis,
            evaluation.support,
            evaluation.premises,
            evaluation.identity,
        ),
        fsl_replay_spine::spine::evidence_ledger::EvidenceKey::new(
            context.package.package().name().to_owned(),
            key,
            context.claim.origin().role().as_str().to_owned(),
            context.claim.origin().ordinal(),
        ),
        &names,
    )?;
    report.named_atom_region = named_atom.and_then(|atom| regions.get(&atom).cloned());
    report.atom_regions = regions;
    Ok(WindowRun {
        disposition: ClauseDisposition::Temporal(verdict),
        visits: evaluation.visits,
        report: Some(super::FiniteWindowReportView::Owned(report)),
        undefined,
        refused_at: None,
    })
}

/// The canonical text of the clause node `key`, its bytes reserved before
/// they are copied; the route's stop while it is spelled is carried.
fn node_text(
    key: &filament_exact::NodeKey,
    ctx: &EvalContext<'_>,
) -> Result<String, PackageSelectionNotRead> {
    fsl_foundation::node_wire::node_key_to_text(key, ctx.bounds(), ctx.builder())
        .and_then(|text| super::owned_text(text.as_str()))
        .map_err(|stop| match ctx.portable_stop(stop, None) {
            Ok(record) => PackageSelectionNotRead::Stopped(*record),
            Err(fsl_foundation::stop_record::NotAStop(stop)) => PackageSelectionNotRead::Run(
                Box::new(fsl_replay_spine::spine::RunRefusal::KernelStop(stop)),
            ),
        })
}

pub(super) fn screen(
    clause: &CheckedTemporalClause,
    trace: &TraceInput,
) -> Result<Option<super::super::late_data::Screened>, Box<ClauseDisposition>> {
    let TraceInput::Timestamped {
        observations,
        progress,
        window,
    } = trace
    else {
        return Ok(None);
    };
    if observations.is_empty()
        || window.missing_valuations.iter().any(|missing| {
            usize::try_from(missing.position)
                .ok()
                .is_none_or(|position| position >= observations.len())
                || usize::try_from(missing.atom).ok().is_none_or(|atom| {
                    !matches!(
                        clause.formula().nodes().get(atom),
                        Some(FormulaNode::Holds | FormulaNode::Aggregate)
                    )
                })
        })
    {
        return Err(Box::new(super::refused("invalid-value", BTreeMap::new())));
    }
    super::super::late_data::admit_intervals(observations, &window.late)
        .map_err(|refusal| Box::new(*refusal))?;
    super::super::late_data::screen(observations, *progress, window)
        .map_err(|refusal| Box::new(*refusal))
}

pub(super) fn progressed(
    clause: &CheckedTemporalClause,
    trace: &TraceInput,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<TimestampedTrace>, Box<ClauseDisposition>> {
    let TraceInput::Progressed {
        trace,
        progress,
        lower_boundary,
        ..
    } = trace
    else {
        return Ok(None);
    };
    let assertion = fsl_eval::temporal::SampleProgress {
        watermark: progress.watermark,
        completeness: progress.completeness,
        scope: progress.scope,
        execution: progress.execution,
        lower_boundary: match lower_boundary {
            super::ProgressLowerBoundary::AuthoritativeOrigin => {
                fsl_eval::temporal::LowerBoundary::AuthoritativeOrigin
            }
            super::ProgressLowerBoundary::HistoryCutoff => {
                fsl_eval::temporal::LowerBoundary::HistoryCutoff
            }
        },
    };
    let evaluator_clause = clause;
    let facts = fsl_eval::temporal::evidence::ClauseFacts::of_checked(
        evaluator_clause,
        ctx.bounds(),
        ctx.builder(),
    )
    .map_err(|stop| Box::new(super::carried_stop(ctx, stop)))?;
    if trace.is_empty()
        && progress.scope == fsl_foundation::progress::ProgressClosure::Open
        && fsl_eval::temporal::observed_root_atom(clause).is_some()
    {
        return Ok(Some(TimestampedTrace::empty_observed_prefix(
            &facts, assertion,
        )));
    }
    match TimestampedTrace::admit_progressed(
        &facts,
        trace.iter().map(super::observation_identity).collect(),
        assertion,
        ctx,
    ) {
        Ok(Ok(trace)) => Ok(Some(trace)),
        Ok(Err(fsl_eval::temporal::ProgressedRefusal::Incomplete(incomplete))) => Err(Box::new(
            ClauseDisposition::Temporal(TemporalVerdict::Incomplete(incomplete)),
        )),
        Ok(Err(refusal)) => Err(Box::new(super::refused(
            "invalid-value",
            BTreeMap::from([(
                "member",
                match refusal {
                    fsl_eval::temporal::ProgressedRefusal::WatermarkBelowLastPosition => {
                        "watermark"
                    }
                    fsl_eval::temporal::ProgressedRefusal::CompletenessBelowLastPosition => {
                        "completeness"
                    }
                    fsl_eval::temporal::ProgressedRefusal::NotSampleProfile { .. } => "profile",
                    fsl_eval::temporal::ProgressedRefusal::Incomplete(incomplete) => {
                        return Err(Box::new(ClauseDisposition::Temporal(
                            TemporalVerdict::Incomplete(incomplete),
                        )));
                    }
                }
                .to_owned(),
            )]),
        ))),
        Err(refusal) => Err(Box::new(ClauseDisposition::TemporalRefusal(
            super::trace_refusal(refusal),
        ))),
    }
}

/// Settle the existing window evaluator's report and shared progress ledger.
#[allow(clippy::too_many_arguments)]
#[implements("FR-531-AC-70", "FR-531-AC-78")]
pub(super) fn run(
    context: &Context<'_, '_>,
    positions: PackagePositions<'_>,
    trace: &TraceInput,
    screened: Option<&super::super::late_data::Screened>,
    progressed: Option<&TimestampedTrace>,
    ledger: Option<&super::ProgressLedger>,
    capacity: u64,
    admitted: fsl_semantics::model::observation::AdmissionUsage,
    ctx: &mut EvalContext<'_>,
) -> Result<super::ClauseRunReport, PackageSelectionNotRead> {
    let classes = context.classes(ctx)?;
    let ledger_positions;
    let accepted_ledger;
    let fresh = super::ProgressLedger::new();
    {
        let current = ledger.unwrap_or(&fresh);
        let Some((assertion, positions)) = trace.progress() else {
            return Ok(*super::disposition_report(
                super::refused("invalid-value", BTreeMap::new()),
                super::ClauseRunUsage::from_admission(admitted),
            ));
        };
        ledger_positions = positions.len();
        let binding = fsl_foundation::progress::LedgerBinding {
            package: context.declaration.source().identity().to_owned(),
            clause: context.key.clone(),
            occurrence: context.claim.origin().ordinal(),
            clock: context.clause.clock().to_owned(),
            profile: context.clause.profile().identity().to_owned(),
        };
        match super::admit_progress(current, &binding, assertion, &positions, capacity) {
            Ok(updated) => accepted_ledger = Some(updated),
            Err(disposition) => {
                let mut report = super::disposition_report(
                    *disposition,
                    super::ClauseRunUsage::from_admission(admitted),
                );
                report.ledger = ledger.cloned();
                return Ok(*report);
            }
        }
    }
    let mut trace_positions = 0;
    let mut window = if let Some(progressed) = progressed {
        trace_positions = trace.listed();
        evaluate(
            context,
            positions,
            progressed,
            &[],
            Some(u64::try_from(progressed.observed()).unwrap_or(u64::MAX)),
            &classes,
            ctx,
        )?
    } else if let TraceInput::Timestamped {
        observations,
        progress,
        window,
    } = trace
    {
        let timestamped_view = TimestampedReadView {
            source: TimestampedObservationSourceRef::Slice(observations.as_slice()),
            progress: *progress,
            validated_prefix: 0,
            window,
            source_indices: None,
            effective_arrivals: None,
        };
        super::run_finite_window_core(
            (context.clause, context.key),
            (&timestamped_view, screened),
            &classes,
            None,
            (0, 0),
            &mut trace_positions,
            ctx,
            |trace, absent, ctx| evaluate(context, positions, trace, absent, None, &classes, ctx),
        )?
    } else {
        return Err(PackageSelectionNotRead::selection(
            "clause.selection.trace",
            "the window route reads a progressed or timestamped trace",
        ));
    };
    let (mut disposition, mut counterexample) =
        super::with_counterexample(context.clause, trace, window.disposition, window.undefined);
    let mut decisive = None;
    if progressed.is_some()
        && matches!(
            disposition,
            ClauseDisposition::Temporal(TemporalVerdict::Violated { .. })
        )
    {
        if let PackagePositions::Objects { environments, over } = positions {
            let shape = trace.shape().ok_or_else(|| {
                PackageSelectionNotRead::selection(
                    "clause.selection.trace",
                    "the progressed trace has a finite shape",
                )
            })?;
            let mut observed = if context.native_join_budget.is_some() {
                fsl_eval::temporal::evaluate_package_positions_decisive_for_use(
                    fsl_eval::temporal::PackagePositionsInput {
                        evaluator: context.evaluator,
                        clause: context.clause,
                        key: context.key,
                        positions,
                        trace: shape,
                        ctx: &mut *ctx,
                    },
                    fsl_eval::temporal::PackageUseContext {
                        claim: &context.claim,
                        package: context.package.package(),
                    },
                )
            } else {
                fsl_eval::temporal::evaluate_package_positions_decisive(
                    context.evaluator,
                    context.clause,
                    context.key,
                    positions,
                    shape,
                    ctx,
                )
            };
            let search = match observed.stopped.take() {
                Some(HoldsStop::Use(reason)) => return Err(context.use_failure(reason)),
                Some(HoldsStop::UseAt { failure, slot }) => {
                    return Err(context.use_failure_at_slot(failure, &slot))
                }
                Some(HoldsStop::RefusedUse {
                    evaluation, slot, ..
                }) => {
                    disposition = context
                        .refused_at_slot(evaluation, &slot, ctx)
                        .map(ClauseDisposition::Evaluate)?;
                    counterexample = None;
                    None
                }
                Some(HoldsStop::FailedUse { failure, .. }) => {
                    disposition = super::package_call_disposition(failure, ctx);
                    counterexample = None;
                    None
                }
                stopped => {
                    observed.stopped = stopped;
                    Some(super::progressed_search(observed))
                }
            };
            let mut use_failure = None;
            (disposition, counterexample, decisive) = super::with_decisive_by(
                search,
                disposition,
                counterexample,
                |atom, ctx| {
                    let slot = usize::try_from(atom.position.index())
                        .ok()
                        .and_then(|at| super::observation_slot(trace, at));
                    let Some((objects, document)) = slot
                        .and_then(|slot| environments.get(slot).zip(trace.documents().nth(slot)))
                    else {
                        return Ok(None);
                    };
                    super::package_selection::retain_decisive_use(
                        super::package_selection::decisive_over(
                            context,
                            atom,
                            over,
                            objects,
                            filament_semantic_value::value_path::ObservationIdentity {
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
        }
    }
    let accepted = !matches!(
        disposition.category(),
        filament_semantic_value::catalog::Category::Refusal
            | filament_semantic_value::catalog::Category::InternalFailure
    );
    let mut usage = super::ClauseRunUsage::from_admission(admitted);
    usage.temporal_visits = window.visits;
    usage.trace_positions = u64::try_from(trace_positions).unwrap_or(u64::MAX);
    usage.ledger_positions = u64::try_from(ledger_positions).unwrap_or(u64::MAX);
    let mut report = super::disposition_report(disposition, usage);
    report.finite_window = window.report.take();
    report.counterexample = counterexample.map(Into::into);
    report.decisive = decisive;
    if let Some(atom) = fsl_eval::temporal::observed_root_atom(context.clause) {
        if let ClauseDisposition::Temporal(TemporalVerdict::Violated { .. }) = report.disposition {
            if let Some(super::FiniteWindowReportView::Owned(window)) = &report.finite_window {
                if let Some(at) = window.support.first().map(|entry| entry.position) {
                    super::super::trace_subject::observed_root_decisive_at(
                        context.key,
                        atom,
                        &mut report,
                        at,
                        ctx,
                    );
                }
            }
        }
    }
    report.refused_at = window.refused_at;
    report.ledger = if accepted {
        accepted_ledger.or_else(|| ledger.cloned())
    } else {
        ledger.cloned()
    };
    Ok(*report)
}
