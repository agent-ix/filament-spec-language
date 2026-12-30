// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admitted package selection and native finite record-sample execution.

use filament_exact::{Bounds, NodeKey, Origin, Role, Stop, StorageBudget, Value};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_eval::temporal::ProgressLedger;
use fsl_foundation::source::provenance::{RawSourceRef, SourceRegion};
use fsl_package::occurrence_source::{OccurrenceSourceRefusal, UseSourceRefusal};
use fsl_replay_base::shared_wire::LocatedReason;
use fsl_replay_spine::replay_model_input::PackageEvaluatorExt as _;
use fsl_replay_spine::spine::call::RunRefusal;
use fsl_replay_spine::spine::trace_input::TraceInput;
mod context;
pub use context::{PackageSubjectContext, PackageSubjectSelection};
use fsl_replay_spine::spine::PackageAtomAttributionFailure;
use ix_trace_rs::implements;

/// FR-330: one temporal clause a checked package carries, read over a trace of
/// record samples through the package's own evaluator.
pub struct PackageSampledRequest<'a> {
    /// The owning admitted package and its retained dependency views.
    pub package: &'a fsl_package::BarePackage<'a>,
    /// Caller-admitted sources, without file intake or compilation.
    pub sources: &'a [fsl_foundation::Source],
    /// The caller's progress ledger, if the trace asserts progress.
    pub ledger: Option<&'a ProgressLedger>,
    /// The existing covered-position limit for the whole ledger admission.
    pub progress_capacity: u64,
    /// The evaluator selected for this package's checked forms.
    pub evaluator: fsl_replay_spine::replay_model_input::PackageEvaluator<'a>,
    /// The temporal clause's declared name.
    pub name: &'a str,
    /// The package form of the clause and its node's key; `None` when the
    /// package declares no clause of that name.
    pub clause: Option<(
        &'a filament_checked::model::temporal::CheckedTemporalClause,
        &'a filament_exact::NodeKey,
    )>,
    /// The package's type environment, which types each sample.
    pub types: &'a filament_semantic_value::declaration::TypeEnvironment,
    /// The record samples as canonical value text in the selected finite,
    /// lasso, timed, progressed or timestamped trace.
    pub trace: &'a TraceInput,
    /// The admitted package timed clocks authenticate against; `None` is
    /// `package`'s own.
    pub authenticated: Option<&'a filament_contract_model::CheckedPackageV2>,
    /// The invocation's retained native join ledger, if the run charges one.
    pub native_join_budget: Option<std::sync::Arc<fsl_eval::simulation::model::ReferenceExecution>>,
}

/// A run the package route reads no verdict for, and why.
#[derive(Debug)]
pub enum PackageSelectionNotRead {
    /// A selection the package adapter cannot read.
    Selection(LocatedReason),
    /// The package holds no projection of an operation the clause names, so
    /// the package route cannot run it (`unknown_required_feature` /
    /// `unsupported-feature`).
    UnsupportedOperation {
        /// The operation's identity.
        operation: String,
        /// The strict reader's refusal.
        reason: String,
    },
    /// The original run refusal, retaining its call stage and source identity.
    Run(Box<RunRefusal>),
    /// Attribution is unavailable beside the original evaluated result.
    Attribution(Box<fsl_replay_spine::spine::PackageAtomAttributionFailure>),
    /// The route stopped on a bound or an interruption while the selection
    /// or its attribution was read: no finding about the package.
    Stopped(fsl_foundation::stop_record::StopRecord),
}

pub(super) fn selection_stop(stop: Stop) -> PackageSelectionNotRead {
    match fsl_foundation::stop_record::StopRecord::from_kernel(
        stop,
        fsl_replay_spine::route::BUILDER_BYTES_SETTING,
    ) {
        Ok(record) => PackageSelectionNotRead::Stopped(record),
        Err(filament_exact::NotAStop(stop)) => PackageSelectionNotRead::Run(Box::new(
            fsl_replay_spine::spine::RunRefusal::KernelStop(stop),
        )),
    }
}

fn selection_stop_record(stop: Stop) -> Option<fsl_foundation::stop_record::StopRecord> {
    match fsl_foundation::stop_record::StopRecord::from_kernel(
        stop,
        fsl_replay_spine::route::BUILDER_BYTES_SETTING,
    ) {
        Ok(record) => Some(record),
        Err(filament_exact::NotAStop(_)) => None,
    }
}

impl PackageSelectionNotRead {
    /// A selection member refused for `reason`.
    pub fn selection(member: &str, reason: impl Into<String>) -> Self {
        Self::Selection(LocatedReason::new(member, reason))
    }
}

/// Retain the original admitted clause occurrence and declaration region,
/// read under the caller's bounds; a stop is carried.
#[implements("FR-531-AC-65", "FR-531-AC-70")]
pub fn package_subject_binding(
    package: &fsl_package::BarePackage<'_>,
    key: &NodeKey,
    name: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(OccurrenceKey, SourceRegion), PackageSelectionNotRead> {
    let row = package
        .package()
        .temporal_clause_names()
        .unwrap_or_default()
        .iter()
        .find(|row| row.name.as_ref() == name)
        .ok_or_else(|| {
            PackageSelectionNotRead::selection(
                "clause.selection.name",
                "the selected clause has no admitted name row",
            )
        })?;
    let role = Role::construct("claim".to_owned(), bounds, storage).map_err(selection_stop)?;
    let origin =
        Origin::construct(role, row.occurrence, bounds, storage).map_err(selection_stop)?;
    let selected = OccurrenceKey::new(key.clone(), origin);
    let declaration_node =
        package
            .temporal_clause_node(key, bounds, storage)
            .map_err(|refusal| match refusal {
                fsl_package::BareClauseRefusal::Stopped(stop) => selection_stop(stop),
                _ => package_attribution_failure(
                    &selected,
                    None,
                    OccurrenceSourceRefusal::UnknownNode,
                    "/request/package/temporal_clause_names".to_owned(),
                ),
            })?;
    if row.declaration != *declaration_node {
        return Err(package_attribution_failure(
            &selected,
            None,
            OccurrenceSourceRefusal::UnknownOccurrence,
            "/request/package/temporal_clause_names".to_owned(),
        ));
    }
    let region = &row.declaration_region;
    let source = RawSourceRef::new(
        region.source.authority.as_ref(),
        region.source.identity.as_ref(),
    )
    .map_err(|_| {
        package_attribution_failure(
            &selected,
            None,
            OccurrenceSourceRefusal::MissingRegion,
            "/request/package/temporal_clause_names".to_owned(),
        )
    })?;
    let declaration = SourceRegion::new(source, region.start, region.end).map_err(|_| {
        package_attribution_failure(
            &selected,
            None,
            OccurrenceSourceRefusal::MissingRegion,
            "/request/package/temporal_clause_names".to_owned(),
        )
    })?;
    Ok((selected, declaration))
}

/// Preserve the original package attribution failure and selected occurrence.
/// A stop of the read the reason carries is the route's, carried as
/// [`PackageSelectionNotRead::Stopped`].
pub fn package_attribution_failure(
    claim: &OccurrenceKey,
    atom: Option<usize>,
    reason: impl Into<UseSourceRefusal>,
    pointer: String,
) -> PackageSelectionNotRead {
    let reason = reason.into();
    if let Some(stop) = reason.stop() {
        return selection_stop(stop.clone());
    }
    PackageSelectionNotRead::Attribution(Box::new(PackageAtomAttributionFailure {
        selector: claim.clone(),
        atom,
        slot: None,
        reason,
        pointer,
        budget_context: None,
        original_window: None,
        original_refusal: None,
        original_evaluation: None,
    }))
}

/// The route's stop a package selection `failure` carries, if any.
fn selection_stop_record_from_failure(
    failure: &fsl_package::BareSelectionFailure,
) -> Option<fsl_foundation::stop_record::StopRecord> {
    match failure {
        fsl_package::BareSelectionFailure::Slot(fsl_package::SlotSelectionFailure::Stopped(
            stop,
        )) => selection_stop_record(stop.clone()),
        fsl_package::BareSelectionFailure::NativeJoin(join) => {
            join.stop().cloned().and_then(selection_stop_record)
        }
        _ => None,
    }
}

/// Retain the original admitted report binding after evaluation and diagnostics.
#[implements("FR-267-AC-42")]
pub fn admitted_binding(
    package: &filament_contract_model::CheckedPackageV2,
    name: &str,
    driven: Option<&NodeKey>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Box<crate::run_binding::RunBinding>, PackageSelectionNotRead> {
    let mut binding = crate::run_binding::RunBinding::of_admitted(package, name, bounds, storage)
        .map_err(selection_stop)?
        .ok_or_else(|| {
            PackageSelectionNotRead::selection(
                "clause.selection",
                "an admitted clause node has a key",
            )
        })?;
    binding.claim = binding.claim.filter(|claim| driven == Some(claim.node()));
    Ok(Box::new(binding))
}

/// A finite input stopped before condition evaluation, with its native payload.
#[derive(Debug)]
pub enum PackageFiniteSubjectRefusal {
    /// No selected clause was supplied by the original package selection.
    MissingName,
    /// The existing profile or finite-trace shape refused the input.
    Trace(Box<crate::trace_refusal::TraceRefusal>),
    /// The original typed sample admission refused.
    Admission(fsl_semantics::model::observation::AdmissionRecord),
    /// The original sampled-run invariant failed.
    Fault(filament_semantic_value::catalog::InternalFault),
    /// The original package selection or attribution refused.
    Selection(PackageSelectionNotRead),
    /// The route stopped on a bound or an interruption while a sample was
    /// admitted: no evaluation ran.
    Stopped(fsl_foundation::stop_record::StopRecord),
}

/// One native finite evaluation, retaining its original samples through reporting.
pub struct PackageFiniteSubjectRun<'request, 'package> {
    /// The original selected package clause and attribution owner.
    pub context: PackageSubjectContext<'request, 'package>,
    /// The original evaluator observations and typed stop.
    pub observed: fsl_eval::temporal::ObservedRun,
    /// The original admitted values, retained until the report is finished.
    pub samples: Vec<Value>,
}

/// Admit the original record documents in their supplied order, under the
/// caller's bounds; a refused document's record names its position.
///
/// # Errors
///
/// The first document's refusal, or the stop of an admission, carried.
pub fn admit_package_samples(
    types: &filament_semantic_value::declaration::TypeEnvironment,
    record: &NodeKey,
    trace: &TraceInput,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<Value>, fsl_semantics::model::observation::RecordFailure> {
    use fsl_semantics::model::observation::RecordFailure;
    let mut samples = Vec::new();
    for (index, document) in trace.documents().enumerate() {
        match fsl_semantics::model::observation::admit_record_sample(
            types,
            record,
            document.identity.as_bytes(),
            bounds,
            storage,
        ) {
            Ok(sample) => samples.push(sample),
            Err(RecordFailure::Record(mut record)) => {
                record.fields.insert("position", index.to_string());
                return Err(RecordFailure::Record(record));
            }
            Err(RecordFailure::Stopped(stop)) => return Err(RecordFailure::Stopped(stop)),
        }
    }
    Ok(samples)
}

/// Run the package's original finite samples through its own native evaluator,
/// under the caller's route context.
/// Progress, timed and lasso orchestration remains with its existing adapters.
///
/// # Errors
///
/// A refusal of the selection, the trace or a sample, or the route's stop
/// while a sample is admitted.
#[implements("FR-895-AC-67", "FR-895-AC-72", "FR-895-AC-73")]
pub fn run_package_finite_subject<'request, 'package>(
    request: &'request PackageSampledRequest<'package>,
    ctx: &mut EvalContext<'_>,
) -> Result<PackageFiniteSubjectRun<'request, 'package>, PackageFiniteSubjectRefusal> {
    run_finite_subject(request, ctx, false)
}

/// Run the ordinary package finite subject using its exact admitted selection.
///
/// # Errors
///
/// Refusals of the checked selection, trace and admitted samples.
pub fn run_ordinary_package_finite_subject<'request, 'package>(
    request: &'request PackageSampledRequest<'package>,
    ctx: &mut EvalContext<'_>,
) -> Result<PackageFiniteSubjectRun<'request, 'package>, PackageFiniteSubjectRefusal> {
    run_finite_subject(request, ctx, true)
}

fn run_finite_subject<'request, 'package>(
    request: &'request PackageSampledRequest<'package>,
    ctx: &mut EvalContext<'_>,
    ordinary_temporal: bool,
) -> Result<PackageFiniteSubjectRun<'request, 'package>, PackageFiniteSubjectRefusal> {
    use crate::trace_refusal::{PackageClauseSite, TraceSite};
    use fsl_replay_spine::spine::trace_input::TraceInputExt as _;
    use fsl_semantics::model::observation::RecordFailure;
    use PackageFiniteSubjectRefusal as Refusal;

    let native_join_budget = request.native_join_budget.clone();
    let Some((clause, key)) = request.clause else {
        return Err(Refusal::MissingName);
    };
    let site = PackageClauseSite { clause };
    if !crate::source_finite_subject::profile_reads(clause.profile())
        .contains(&request.trace.kind())
    {
        return Err(Refusal::Trace(Box::new(
            site.kind_mismatch(request.trace.kind()),
        )));
    }
    let TraceInput::Finite(documents) = request.trace else {
        return Err(Refusal::Selection(PackageSelectionNotRead::selection(
            "clause.selection.trace",
            "the native finite subject reads a finite trace",
        )));
    };
    if request.ledger.is_some() {
        return Err(Refusal::Trace(Box::new(site.ledger_without_progress())));
    }
    if documents.is_empty() {
        return Err(Refusal::Trace(Box::new(site.empty_trace("finite"))));
    }
    let (filament_exact::ValueType::Composite(record), Some(shape)) =
        (&clause.over().1, request.trace.shape())
    else {
        return Err(Refusal::Fault(
            filament_semantic_value::catalog::InternalFault::new(
                "temporal",
                "package-sampled-run-reads-a-record-trace",
            ),
        ));
    };
    let samples = admit_package_samples(
        request.types,
        record,
        request.trace,
        ctx.bounds(),
        ctx.builder(),
    )
    .map_err(|failure| match failure {
        RecordFailure::Record(record) => Refusal::Admission(record),
        RecordFailure::Stopped(stop) => match ctx.route().stop_record(stop) {
            Ok(record) => Refusal::Stopped(*record),
            Err(filament_exact::NotAStop(stop)) => Refusal::Selection(
                PackageSelectionNotRead::Run(Box::new(RunRefusal::KernelStop(stop))),
            ),
        },
    })?;
    let context = PackageSubjectContext::new(
        PackageSubjectSelection {
            package: request.package,
            evaluator: request.evaluator.as_inner(),
            clause,
            key,
            name: request.name,
            sources: request.sources,
            native_join_budget,
        },
        ctx,
    )
    .map_err(Refusal::Selection)?;
    let positions = fsl_eval::temporal::PackagePositionsInput {
        evaluator: request.evaluator.as_inner(),
        clause,
        key,
        positions: fsl_eval::temporal::PackagePositions::Samples(&samples),
        trace: shape,
        ctx,
    };
    // The consuming claim remains optional independently of which evaluator
    // the original ordinary request selects.
    let consuming = context.native_join_budget.as_ref().map(|_| {
        fsl_eval::temporal::PackageUseContext {
            claim: &context.claim,
            package: context.package.package(),
        }
    });
    let observed = if !clause.aggregates().is_empty() {
        fsl_eval::temporal::evaluate_package_positions_with_aggregates(
            positions,
            &fsl_eval::temporal::PackagePositionAggregates {
                facts: clause.aggregates(),
                max_window_values: fsl_eval::temporal::DEFAULT_MAX_WINDOW_VALUES,
            },
            consuming,
        )
    } else if ordinary_temporal {
        fsl_eval::temporal::evaluate_ordinary_package_sample(positions, consuming)
    } else if let Some(consuming) = consuming {
        fsl_eval::temporal::evaluate_package_positions_for_use(positions, consuming)
    } else {
        fsl_eval::temporal::evaluate_package_positions(
            request.evaluator.as_inner(),
            clause,
            key,
            &samples,
            shape,
            positions.ctx,
        )
    };
    Ok(PackageFiniteSubjectRun {
        context,
        observed,
        samples,
    })
}
