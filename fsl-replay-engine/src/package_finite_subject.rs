// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admitted package selection and native finite record-sample execution.

use filament_exact::{NodeKey, Origin, Role, Stop};
use fsl_foundation::exec::Exec;
use fsl_foundation::stop_record::StopRecord;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::temporal::ProgressLedger;
use fsl_foundation::source::provenance::{RawSourceRef, SourceRegion};
use fsl_package::occurrence_source::{OccurrenceSourceRefusal, UseSourceRefusal};
use fsl_replay_base::shared_wire::LocatedReason;
use fsl_replay_spine::replay_model_input::PackageEvaluatorExt as _;
use fsl_replay_spine::spine::call::RunRefusal;
use fsl_replay_spine::spine::trace_input::TraceInput;
mod context;
pub use context::PackageSubjectContext;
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
    pub native_join_budget: Option<std::sync::Arc<std::sync::Mutex<fsl_package::NativeJoinBudget>>>,
    /// The caller's cancellation handle, which the run's context carries.
    pub cancel: &'a filament_exact::Cancel,
    /// The value limits of the run's context.
    pub accounting: filament_exact::ValueLimits,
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
    /// A bound, storage, deadline or cancellation stop ended the selection.
    /// It names no refusal of the package.
    Stopped(Box<StopRecord>),
}

impl PackageSelectionNotRead {
    /// A selection member refused for `reason`.
    pub fn selection(member: &str, reason: impl Into<String>) -> Self {
        Self::Selection(LocatedReason::new(member, reason))
    }
}

/// The selection stop of a kernel construction `stop`: a bound, storage,
/// deadline or cancellation stop is the run's stop, never a selection refusal.
fn construction_stop(stop: Stop, exec: &Exec) -> PackageSelectionNotRead {
    match exec.stop_record(stop) {
        Ok(record) => PackageSelectionNotRead::Stopped(record),
        Err(_) => PackageSelectionNotRead::selection(
            "clause.selection",
            "a physical stop has no stop record",
        ),
    }
}

/// Retain the original admitted clause occurrence and declaration region.
#[implements("FR-531-AC-65", "FR-531-AC-70")]
pub fn package_subject_binding(
    package: &fsl_package::BarePackage<'_>,
    key: &NodeKey,
    name: &str,
    exec: &Exec,
) -> Result<(OccurrenceKey, SourceRegion), PackageSelectionNotRead> {
    let claim = |ordinal| -> Result<OccurrenceKey, PackageSelectionNotRead> {
        let (bounds, storage) = (exec.bounds(), exec.storage().budget());
        let role = Role::construct("claim".to_owned(), bounds, storage)
            .map_err(|stop| construction_stop(stop, exec))?;
        let origin = Origin::construct(role, ordinal, bounds, storage)
            .map_err(|stop| construction_stop(stop, exec))?;
        Ok(OccurrenceKey::new(key.clone(), origin))
    };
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
    let selected = claim(row.occurrence)?;
    let declaration_node = package.temporal_clause_node(key).map_err(|_| {
        package_attribution_failure(
            &selected,
            None,
            OccurrenceSourceRefusal::UnknownNode,
            "/request/package/temporal_clause_names".to_owned(),
        )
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
pub fn package_attribution_failure(
    claim: &OccurrenceKey,
    atom: Option<usize>,
    reason: impl Into<UseSourceRefusal>,
    pointer: String,
) -> PackageSelectionNotRead {
    PackageSelectionNotRead::Attribution(Box::new(PackageAtomAttributionFailure {
        selector: claim.clone(),
        atom,
        slot: None,
        reason: reason.into(),
        pointer,
        budget_context: None,
        original_window: None,
        original_refusal: None,
        original_evaluation: None,
    }))
}

/// Retain the original admitted report binding after evaluation and diagnostics.
#[implements("FR-267-AC-42")]
pub fn admitted_binding(
    package: &filament_contract_model::CheckedPackageV2,
    name: &str,
    driven: Option<&NodeKey>,
    exec: &Exec,
) -> Result<Box<crate::run_binding::RunBinding>, PackageSelectionNotRead> {
    let mut binding = crate::run_binding::RunBinding::of_admitted(package, name, exec)
        .map_err(|stop| construction_stop(stop, exec))?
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
    Trace(crate::trace_refusal::TraceRefusal),
    /// The original typed sample admission refused.
    Admission(fsl_semantics::model::observation::AdmissionRecord),
    /// The original sampled-run invariant failed.
    Fault(filament_semantic_value::catalog::InternalFault),
    /// The original package selection or attribution refused.
    Selection(PackageSelectionNotRead),
}

/// One native finite evaluation, retaining its original samples through reporting.
pub struct PackageFiniteSubjectRun<'request, 'package> {
    /// The original selected package clause and attribution owner.
    pub context: PackageSubjectContext<'request, 'package>,
    /// The original evaluator observations and typed stop.
    pub observed: fsl_eval::temporal::ObservedRun,
    /// The original admitted values, retained until the report is finished.
    pub samples: Vec<filament_exact::Value>,
}

/// Admit the original record documents in their supplied order.
pub fn admit_package_samples(
    types: &filament_semantic_value::declaration::TypeEnvironment,
    record: &NodeKey,
    trace: &TraceInput,
) -> Result<Vec<filament_exact::Value>, fsl_semantics::model::observation::AdmissionRecord> {
    use fsl_replay_spine::spine::trace_input::TraceInputExt as _;
    let mut samples = Vec::new();
    for (index, document) in trace.documents().enumerate() {
        match fsl_semantics::model::observation::admit_record_sample(
            types,
            record,
            document.identity.as_bytes(),
        ) {
            Ok(sample) => samples.push(sample),
            Err(mut record) => {
                record.fields.insert("position", index.to_string());
                return Err(record);
            }
        }
    }
    Ok(samples)
}

/// Run the package's original finite samples through its own native evaluator.
/// Progress, timed and lasso orchestration remains with its existing adapters.
#[implements("FR-895-AC-67", "FR-895-AC-72", "FR-895-AC-73")]
pub fn run_package_finite_subject<'request, 'package>(
    request: &'request PackageSampledRequest<'package>,
    exec: &Exec,
) -> Result<PackageFiniteSubjectRun<'request, 'package>, PackageFiniteSubjectRefusal> {
    use crate::trace_refusal::{PackageClauseSite, TraceSite};
    use fsl_replay_spine::spine::trace_input::TraceInputExt as _;
    use PackageFiniteSubjectRefusal as Refusal;

    let native_join_budget = request.native_join_budget.clone();
    let Some((clause, key)) = request.clause else {
        return Err(Refusal::MissingName);
    };
    let site = PackageClauseSite { clause };
    if !crate::source_finite_subject::profile_reads(clause.profile())
        .contains(&request.trace.kind())
    {
        return Err(Refusal::Trace(site.kind_mismatch(request.trace.kind())));
    }
    let TraceInput::Finite(documents) = request.trace else {
        return Err(Refusal::Selection(PackageSelectionNotRead::selection(
            "clause.selection.trace",
            "the native finite subject reads a finite trace",
        )));
    };
    if request.ledger.is_some() {
        return Err(Refusal::Trace(site.ledger_without_progress()));
    }
    if documents.is_empty() {
        return Err(Refusal::Trace(site.empty_trace("finite")));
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
    let samples =
        admit_package_samples(request.types, record, request.trace).map_err(Refusal::Admission)?;
    let context = PackageSubjectContext::new(
        request.package,
        request.evaluator.as_inner(),
        clause,
        key,
        request.name,
        request.sources,
        native_join_budget,
        exec,
    )
    .map_err(Refusal::Selection)?;
    let input = fsl_eval::temporal::PackagePositionsInput {
        evaluator: request.evaluator.as_inner(),
        clause,
        key,
        positions: fsl_eval::temporal::PackagePositions::Samples(&samples),
        trace: shape,
        exec,
    };
    let observed = if !clause.aggregates().is_empty() {
        fsl_eval::temporal::evaluate_package_positions_with_aggregates(
            input,
            &fsl_eval::temporal::PackagePositionAggregates {
                facts: clause.aggregates(),
                max_window_values: fsl_eval::temporal::DEFAULT_MAX_WINDOW_VALUES,
            },
            context.native_join_budget.as_ref().map(|shared| {
                fsl_eval::temporal::PackageUseContext {
                    claim: &context.claim,
                    budget: shared.as_ref(),
                }
            }),
        )
    } else if let Some(shared) = context.native_join_budget.as_ref() {
        fsl_eval::temporal::evaluate_package_positions_for_use(
            input,
            fsl_eval::temporal::PackageUseContext {
                claim: &context.claim,
                budget: shared.as_ref(),
            },
        )
    } else {
        fsl_eval::temporal::evaluate_package_positions(
            request.evaluator.as_inner(),
            clause,
            key,
            &samples,
            shape,
            exec,
        )
    };
    Ok(PackageFiniteSubjectRun {
        context,
        observed,
        samples,
    })
}
