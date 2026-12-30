// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-931 "Cross-evaluation" over a selected checked package: the native
//! valuation of the clause a `{directory}` selection names, read from the
//! package's own nodes and evaluator as the source route reads it from the
//! checked clause.
//!
//! The `trace` form reads record samples, each position's atoms evaluated
//! through the package's slot call; the `initial` form enumerates the
//! behaviours of the model subject the package route builds from the one
//! snapshot, through the same enumerator the source route uses.

use std::collections::BTreeMap;

use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::model::{PackageModelInput, PendingClauseForm, PendingPackageForm};
use fsl_package::BarePackage;
use fsl_replay::spine::{
    ClauseDisposition, ObservedValuation, PackageBehaviours, PackageSampledRequest,
    SuppliedObservation,
};
use fsl_replay::BehaviourValuations;
use fsl_replay_clause::spine::clause::ClauseRunReport;
use fsl_replay_spine::spine::{read_clause_selection, ClauseRunSelection, TraceInput};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::DocumentProvision;
use ix_trace_rs::implements;

use super::{CrossEvaluate, TlLowering};
use crate::command::{wire, Result, RunCause};

/// What a package run reads beyond the package: the domain packages its
/// model selections bind to and the snapshot of an `initial` request.
pub(in crate::command) struct PackageRun<'a> {
    pub(in crate::command) cancel: &'a filament_exact::Cancel,
    /// The route's original mutable evaluator context, used by every
    /// cross-evaluation and to carry stops unchanged.
    pub(in crate::command) context: &'a mut fsl_eval::context::EvalContext<'a>,
    /// Explicit caller sources for any refused condition's source rendering.
    pub(in crate::command) sources: &'a [fsl_foundation::Source],
    /// The domain package documents the request supplied.
    pub(in crate::command) packages: &'a ModelPackageInput,
    /// The limits admission re-normalizes them under.
    pub(in crate::command) model_limits: ModelNormalizationLimits,
    /// The bytes of the `initial` snapshot file.
    pub(in crate::command) snapshot: Option<&'a [u8]>,
    /// The value limits each valuation runs under.
    pub(in crate::command) value_limits: filament_exact::ValueLimits,
    /// The limits the `initial` snapshot is admitted under.
    pub(in crate::command) observation_limits: fsl_semantics::model::observation::ObservationLimits,
}

/// The snapshot a `cross_evaluate.initial` request builds its model subject
/// from, checked as the source route checks it.
pub(in crate::command) struct Initial {
    /// The snapshot, read as an observation named `initial`.
    observation: SuppliedObservation,
    /// The snapshot document, by reference.
    snapshots: DocumentProvision,
    /// The longest behaviour, in steps.
    max_steps: usize,
}

/// The native valuation of a package's clause: the one trace of a `trace`
/// request, or the behaviours of an `initial` request. A request that asks
/// for the clause alone, or whose trace the clause's profile does not read,
/// holds neither.
#[derive(Debug, Default)]
pub(in crate::command) struct Observed {
    /// The valuation of the supplied trace.
    pub(in crate::command) positions: Option<ObservedValuation>,
    /// The valuation of every behaviour of the snapshot's subject.
    pub(in crate::command) behaviours: Option<BehaviourValuations>,
}

/// A run that stopped before it had a valuation: the clause report the source
/// route gives for the same stop, and the selection it echoes.
pub(in crate::command) struct Reported {
    /// The clause report.
    pub(in crate::command) report: Box<ClauseRunReport>,
    /// The selection the report echoes.
    pub(in crate::command) selection: ClauseRunSelection,
}

/// What reading a package's clause came to.
pub(in crate::command) enum Observation {
    /// The valuation the lowering compares with.
    Valued(Observed),
    /// A stop the source route reports as a clause report.
    Reported(Box<Reported>),
}

fn invalid(member: &str, reason: impl Into<String>) -> RunCause {
    RunCause::ClauseRequest {
        member: member.to_owned(),
        reason: reason.into(),
    }
}

/// The `initial` snapshot of `lowering`, when it asks for behaviours: read,
/// and its universes checked, before the clause is resolved, as the source
/// route's `prepare_lowering` does.
pub(in crate::command) fn initial(
    lowering: &TlLowering,
    run: &PackageRun<'_>,
) -> Result<Option<Initial>> {
    let Some(CrossEvaluate::Initial { initial, max_steps }) = &lowering.cross else {
        return Ok(None);
    };
    let bytes = run.snapshot.ok_or_else(|| {
        invalid(
            "tl_lowering.cross_evaluate.initial",
            "expected one snapshot file",
        )
    })?;
    let mut observation = SuppliedObservation::from_document(super::INITIAL_KEY, bytes.to_vec())
        .map_err(|error| invalid(&error.at, error.reason))?;
    observation.path = Some(initial.clone());
    let snapshots: DocumentProvision =
        BTreeMap::from([(observation.reference.clone(), observation.bytes.clone())]);
    let (_, max_steps) = crate::command::initial_subject(&snapshots, *max_steps)?;
    Ok(Some(Initial {
        observation,
        snapshots,
        max_steps,
    }))
}

/// The selection the source route reads `lowering`'s clause run from.
fn clause_selection(
    lowering: &TlLowering,
    initial: Option<&Initial>,
    run: &PackageRun<'_>,
) -> Result<ClauseRunSelection> {
    let selection: wire::ClauseRun = serde_json::from_value(super::selection(lowering))?;
    let parts = selection
        .selection
        .into_parts()
        .map_err(|error| invalid(&error.at, error.reason))?;
    let observations = initial
        .map(|initial| {
            BTreeMap::from([(super::INITIAL_KEY.to_owned(), initial.observation.clone())])
        })
        .unwrap_or_default();
    let exec = fsl_replay_spine::route::route_exec(run.context.bounds());
    read_clause_selection(parts, &observations, None, &exec).map_err(|error| match error {
        fsl_replay_spine::spine::ClauseReadError::Invalid(reason) => {
            invalid(&reason.at, reason.reason)
        }
        fsl_replay_spine::spine::ClauseReadError::Stopped(record) => {
            RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Stopped(record)))
        }
        fsl_replay_spine::spine::ClauseReadError::KernelStop(stop) => {
            RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::KernelStop(stop)))
        }
    })
}

/// The native valuation `lowering`'s `cross_evaluate` asks of the clause
/// declared at `claim`, whose node is `key`.
pub(super) fn observe(
    bare: &BarePackage<'_>,
    claim: &OccurrenceKey,
    key: &filament_exact::NodeKey,
    lowering: &TlLowering,
    run: &mut PackageRun<'_>,
    initial: Option<&Initial>,
) -> Result<Observation> {
    let Some(cross) = &lowering.cross else {
        return Ok(Observation::Valued(Observed::default()));
    };
    let model = PackageModelInput::of_bounded(
        bare,
        run.packages,
        run.model_limits,
        run.context.bounds(),
        run.context.builder(),
    )
    .map_err(|refusal| match refusal.into_stop() {
        Ok(stop) => crate::command::ctx_stop_record(stop),
        Err(refusal) => not_read(&refusal),
    })?;
    let (source_clause, _evaluator_clause) = model
        .temporal_run_clause_with_source(
            claim,
            filament_semantic_value::checking::CheckingLimits::default().nodes(),
            run.context.bounds(),
            run.context.builder(),
        )
        .map_err(|refusal| match refusal.into_stop() {
            Ok(stop) => crate::command::ctx_stop_record(stop),
            Err(refusal) => clause_not_read(&refusal),
        })?;
    let selection = clause_selection(lowering, initial, run)?;
    match cross {
        CrossEvaluate::Trace { .. } => trace(bare, &model, (&source_clause, key), run, selection),
        CrossEvaluate::Initial { .. } => {
            let initial = initial.ok_or_else(|| {
                RunCause::TlFault("an initial request reads its snapshot".to_owned())
            })?;
            behaviours(&model, (&source_clause, key), run, initial, selection)
        }
    }
}

/// The refusal of a package whose model world the package route does not read.
fn not_read(refusal: &PendingPackageForm) -> RunCause {
    invalid("tl_lowering.cross_evaluate", refusal.to_string())
}

/// The refusal of a clause whose package form the route does not read.
fn clause_not_read(refusal: &PendingClauseForm) -> RunCause {
    invalid("tl_lowering.cross_evaluate", refusal.to_string())
}

/// The valuation of the record samples of a `trace` request.
fn trace(
    bare: &BarePackage<'_>,
    model: &PackageModelInput<'_>,
    (clause, key): (
        &filament_checked::model::temporal::CheckedTemporalClause,
        &filament_exact::NodeKey,
    ),
    run: &mut PackageRun<'_>,
    selection: ClauseRunSelection,
) -> Result<Observation> {
    let ClauseRunSelection::SampledTemporal { name, trace, .. } = &selection else {
        return Err(invalid(
            "tl_lowering.cross_evaluate.over",
            "a package run reads record samples, which name no object",
        ));
    };
    let filament_exact::ValueType::Composite(_) = &clause.over().1 else {
        return Err(invalid(
            "tl_lowering.cross_evaluate.trace",
            "the clause reads objects of a model, not record samples",
        ));
    };
    match trace {
        TraceInput::Finite(positions) if positions.is_empty() => {
            return Ok(Observation::Valued(Observed::default()))
        }
        TraceInput::Finite(_) => {}
        TraceInput::Lasso { repeat, .. } => {
            if !fsl_replay::spine::profile_reads(clause.profile()).contains(&"lasso") {
                return Ok(Observation::Valued(Observed::default()));
            }
            if repeat.is_empty() {
                return Err(invalid(
                    "tl_lowering.cross_evaluate.trace",
                    "a lasso's loop holds at least one position",
                ));
            }
        }
        TraceInput::Progressed { .. }
        | TraceInput::Timestamped { .. }
        | TraceInput::Timed { .. }
        | TraceInput::Model { .. } => {
            return Err(invalid(
                "tl_lowering.cross_evaluate.trace",
                "only a finite trace or a lasso is cross-evaluated",
            ))
        }
    }
    let request = PackageSampledRequest {
        package: bare,
        sources: run.sources,
        ledger: None,
        progress_capacity: fsl_replay::spine::SpineLimits::default()
            .progress
            .covered_positions,
        evaluator: bare.into(),
        name,
        clause: Some((clause, key)),
        types: model.input().types,
        trace,
        authenticated: None,
        native_join_budget: None,
    };
    // The valuation's route root: the request's value limits over the
    // caller's cancellation handle.
    match fsl_replay_clause::spine::clause::run_package_valuation(&request, run.context) {
        Ok(positions) => Ok(Observation::Valued(Observed {
            positions: Some(positions),
            behaviours: None,
        })),
        Err(report) => Ok(Observation::Reported(Box::new(Reported {
            report,
            selection,
        }))),
    }
}

/// The valuation of every behaviour of 1 to `max_steps` steps of the model
/// subject the one `initial` snapshot builds.
#[implements("FR-356-AC-14")]
fn behaviours(
    model: &PackageModelInput<'_>,
    (clause, key): (
        &filament_checked::model::temporal::CheckedTemporalClause,
        &filament_exact::NodeKey,
    ),
    run: &mut PackageRun<'_>,
    initial: &Initial,
    selection: ClauseRunSelection,
) -> Result<Observation> {
    let valuations = fsl_replay::spine::run_package_behaviours(PackageBehaviours {
        input: model.input().into(),
        clause,
        key,
        packages: run.packages,
        model_limits: run.model_limits,
        snapshots: &initial.snapshots,
        initial: &initial.observation.reference,
        observation_limits: run.observation_limits,
        accounting: run.value_limits,
        cancel: run.cancel,
        max_steps: initial.max_steps,
        emit: fsl_replay::spine::PackageEmissionLimits::default().emit(),
    });
    match valuations {
        Ok(valuations) => Ok(Observation::Valued(Observed {
            positions: None,
            behaviours: Some(valuations),
        })),
        Err(disposition) => behaviour_failure(*disposition, selection),
    }
}

#[implements("FR-356-AC-14")]
fn behaviour_failure(
    disposition: ClauseDisposition,
    selection: ClauseRunSelection,
) -> Result<Observation> {
    match disposition.into_admission_refusal() {
        Ok(record) => Err(RunCause::TlSubject(record)),
        Err(other) => Ok(Observation::Reported(Box::new(Reported {
            report: fsl_replay::spine::disposition_report(
                other,
                fsl_replay::spine::ClauseRunUsage::default(),
            ),
            selection,
        }))),
    }
}

#[cfg(test)]
mod owned_failure_tests {
    use super::*;
    use filament_semantic_value::catalog::CatalogCode;
    use fsl_semantics::model::observation::{AdmissionFailure, AdmissionRecord, DocumentRef};
    use ix_trace_rs::trace;

    fn selection() -> ClauseRunSelection {
        ClauseRunSelection::Function {
            name: "retained-selection".into(),
            arguments: vec![],
            snapshot: DocumentRef {
                authority: "test".into(),
                identity: "initial".into(),
            },
            snapshot_path: Some("original.snapshot".into()),
        }
    }

    fn record() -> Box<AdmissionRecord> {
        Box::new(AdmissionRecord {
            catalog: CatalogCode::new("invalid_runtime_input", "invalid-value"),
            fields: BTreeMap::from([("original", "retained".into())]).into(),
            path: vec![],
            kernel: None,
        })
    }

    #[test]
    #[trace("FR-356-AC-14")]
    fn direct_subject_refusal_moves_its_original_record_allocation() {
        let record = record();
        let address = record.as_ref() as *const AdmissionRecord;
        let outcome = behaviour_failure(
            ClauseDisposition::Admit(AdmissionFailure::Refused(record)),
            selection(),
        );
        let Err(RunCause::TlSubject(record)) = outcome else {
            panic!("direct refusal remains the request's TL subject refusal");
        };
        assert_eq!(record.as_ref() as *const AdmissionRecord, address);
        assert_eq!(record.fields["original"], "retained");
        assert_eq!(
            record.catalog,
            CatalogCode::new("invalid_runtime_input", "invalid-value")
        );
    }

    #[test]
    #[trace("FR-356-AC-14")]
    fn other_admission_outcomes_keep_the_report_and_selection() {
        let record = record();
        let address = record.as_ref() as *const AdmissionRecord;
        let outcome = behaviour_failure(
            ClauseDisposition::Admit(AdmissionFailure::Incomplete(record)),
            selection(),
        );
        let Ok(Observation::Reported(reported)) = outcome else {
            panic!("incomplete admission remains a reported disposition");
        };
        assert_eq!(reported.selection.clause_name(), "retained-selection");
        let ClauseRunSelection::Function { snapshot_path, .. } = &reported.selection else {
            panic!("selection kind retained");
        };
        assert_eq!(snapshot_path.as_deref(), Some("original.snapshot"));
        let ClauseDisposition::Admit(AdmissionFailure::Incomplete(record)) =
            &reported.report.disposition
        else {
            panic!("original admission variant retained");
        };
        assert_eq!(record.as_ref() as *const AdmissionRecord, address);
        assert_eq!(record.fields["original"], "retained");
    }
}
