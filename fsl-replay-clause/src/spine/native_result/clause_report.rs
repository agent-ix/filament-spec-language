// SPDX-License-Identifier: AGPL-3.0-or-later
//! The clause rank's side of the native writer: what `native-run-result/3`
//! and a monitor item read from a [`ClauseRunReport`].
use super::ClauseDispositionWire;
use fsl_replay_spine::spine::temporal_verdict::SharedWindowEvaluationExt as _;

use fsl_replay_base::outcome::locus::WireLocusExt as _;
#[cfg(test)]
mod tests;

use fsl_foundation::budget::OutputAdmission;
use ix_trace_rs::implements;

use super::wire::{
    AdmissionUsage, AdmittedWire, ClauseRunDocument, CounterUsage, Disposition, FrameWitnessRecord,
    LateWire, RunResultFormat, SupportWire, Usage,
};
use super::{
    run_limits, temporal, ClauseItemSource, ExtractionRecord, ItemRecord, NativeClauseRun,
    NativeRunResultError,
};
use crate::spine::clause::{run_correction, ClauseDisposition, ClauseRunReport};
use fsl_replay_base::result::wire::witness_record::RecordWire;
use fsl_replay_spine::spine::{
    ClauseRunSelection, TemporalIndeterminateReason as Reason, TemporalUndefinedCause,
    TemporalVerdict,
};

impl ClauseItemSource for ClauseRunReport {
    fn item_record(&self) -> Result<ItemRecord, NativeRunResultError> {
        let report = self;
        let witness = match &report.disposition {
            ClauseDisposition::FrameViolation(frame_witness) => {
                let mut witness =
                    serde_json::to_value(FrameWitnessRecord::from(frame_witness.as_ref()))?;
                if let Some((before, after)) = &report.frame_field_values {
                    witness["before"] = serde_json::Value::String(before.clone());
                    witness["after"] = serde_json::Value::String(after.clone());
                }
                Some(witness)
            }
            _ => report
                .state_clause_counterexample
                .as_ref()
                .and_then(|counterexample| counterexample.witness.as_ref())
                .or(report.witness.as_ref())
                .map(|witness| {
                    RecordWire::of(witness).and_then(|wire| Ok(serde_json::to_value(wire)?))
                })
                .transpose()?,
        };
        let base = ItemRecord {
            witness,
            ..ItemRecord::default()
        };
        let ClauseDisposition::Temporal(verdict) = &report.disposition else {
            return Ok(base);
        };
        // FR-266: only a violated temporal run settles a separating witness; a
        // held, pending or undefined verdict has no record to write.
        let base = if matches!(verdict, TemporalVerdict::Violated { .. }) {
            base
        } else {
            ItemRecord {
                witness: None,
                ..base
            }
        };
        let counterexample =
            temporal::item_counterexample(verdict, report.counterexample.as_ref())?;
        Ok(match verdict {
            TemporalVerdict::Violated { at } => ItemRecord {
                position: Some(*at),
                counterexample,
                decisive: report
                    .decisive
                    .as_ref()
                    .map(|decisive| {
                        fsl_replay_base::result::DecisiveWire::of(decisive)
                            .and_then(|wire| Ok(serde_json::to_value(wire)?))
                    })
                    .transpose()?,
                ..base
            },
            TemporalVerdict::Undefined {
                at,
                cause:
                    TemporalUndefinedCause::InsufficientData {
                        count, min_count, ..
                    },
            } => ItemRecord {
                position: Some(*at),
                count: Some(*count),
                min_count: Some(*min_count),
                ..base
            },
            TemporalVerdict::Undefined { at, .. } => ItemRecord {
                position: Some(*at),
                counterexample,
                ..base
            },
            TemporalVerdict::SharedWindowUndefined(evaluation) => {
                let fsl_eval::temporal::WindowVerdict::Undefined(undefined) =
                    &evaluation.as_inner().verdict
                else {
                    return Err(NativeRunResultError::Counterexample);
                };
                ItemRecord {
                    position: Some(undefined.at.index()),
                    counterexample,
                    ..base
                }
            }
            TemporalVerdict::Indeterminate {
                reason:
                    Reason::MissingValuation { position, .. }
                    | Reason::ConflictingValuation { position, .. },
                ..
            } => ItemRecord {
                position: Some(*position),
                ..base
            },
            TemporalVerdict::Indeterminate {
                reason: Reason::IncompleteInput | Reason::MissingHistory | Reason::StraddlesBound,
                ..
            }
            | TemporalVerdict::Inactive
            | TemporalVerdict::Holds
            | TemporalVerdict::Pending
            | TemporalVerdict::PendingWindow { .. }
            | TemporalVerdict::PendingNextEvent { .. }
            | TemporalVerdict::MissingFairnessPremise { .. }
            | TemporalVerdict::Incomplete(_)
            | TemporalVerdict::FamilyIncomplete(_)
            | TemporalVerdict::SharedFamilyIncomplete(_)
            | TemporalVerdict::SharedWindowFamilyIncomplete(_)
            | TemporalVerdict::Cancelled(_)
            | TemporalVerdict::ActivationIncomplete { .. }
            | TemporalVerdict::WindowLimitReached { .. }
            | TemporalVerdict::ProgressLimitReached(_)
            | TemporalVerdict::ExpansionLimitReached(_) => base,
        })
    }
}

impl NativeClauseRun for ClauseRunReport {
    #[implements("FR-267-AC-17")]
    fn write_native(
        &self,
        selection: Option<&ClauseRunSelection>,
        extraction: Option<ExtractionRecord>,
        output_owner: Option<&mut OutputAdmission>,
    ) -> Result<Vec<u8>, NativeRunResultError> {
        check_report(self, selection)?;
        write_document(self, selection, extraction, output_owner)
    }

    #[implements("FR-644-AC-7")]
    fn same_native_disposition(
        &self,
        after: &Self,
        selection: Option<&ClauseRunSelection>,
    ) -> Result<bool, NativeRunResultError> {
        let before = self;
        check_report(before, selection)?;
        check_report(after, selection)?;
        Ok(before.basis == after.basis
            && Disposition::of(
                &before.disposition,
                before.counterexample.as_ref(),
                selection,
                before.refused_at,
                None,
            )? == Disposition::of(
                &after.disposition,
                after.counterexample.as_ref(),
                selection,
                after.refused_at,
                None,
            )?)
    }
}

/// The refusals every writer applies before it writes a clause run: a model
/// counterexample without its model selection, and a basis that does not
/// match the witness or the disposition.
#[implements("FR-267-AC-1")]
fn check_report(
    report: &ClauseRunReport,
    selection: Option<&ClauseRunSelection>,
) -> Result<(), NativeRunResultError> {
    if matches!(
        report.counterexample,
        Some(fsl_replay_base::model_check::counterexample::ClauseRunCounterexample::Model(_))
    ) && !matches!(
        selection,
        Some(ClauseRunSelection::Temporal {
            trace: fsl_replay_spine::spine::TraceInput::Model { .. },
            ..
        })
    ) {
        return Err(NativeRunResultError::ModelSelectionRequired);
    }
    if report.basis.is_decisive() != report.witness.is_some() {
        return Err(NativeRunResultError::BasisWitness);
    }
    if let ClauseDisposition::Temporal(verdict) = &report.disposition {
        if report.basis != verdict.basis() {
            return Err(NativeRunResultError::TemporalBasis);
        }
    } else if !verdict_basis(report) {
        return Err(NativeRunResultError::BasisDisposition);
    }
    Ok(())
}

/// FR-266: a verdict has a decisive or closed settlement, a non-verdict
/// `unavailable`.
fn verdict_basis(report: &ClauseRunReport) -> bool {
    let verdict = matches!(
        report.disposition.category(),
        filament_semantic_value::catalog::Category::Success
            | filament_semantic_value::catalog::Category::Violation
    );
    if verdict {
        matches!(
            report.basis,
            fsl_replay_base::proof_result::SettlementBasis::ClosedScope
                | fsl_replay_base::proof_result::SettlementBasis::DecisiveWitness
                | fsl_replay_base::proof_result::SettlementBasis::DecisiveCounterexample
        )
    } else {
        matches!(
            report.basis,
            fsl_replay_base::proof_result::SettlementBasis::Unavailable
        )
    }
}

#[implements("FR-267-AC-1", "FR-267-AC-38", "FR-267-AC-39")]
#[implements("FR-090-AC-27")]
fn write_document(
    report: &ClauseRunReport,
    selection: Option<&ClauseRunSelection>,
    extraction: Option<ExtractionRecord>,
    mut output_owner: Option<&mut fsl_foundation::budget::OutputAdmission>,
) -> Result<Vec<u8>, NativeRunResultError> {
    let witness = report.witness.as_ref().map(RecordWire::of).transpose()?;
    let ledger = report
        .ledger
        .as_ref()
        .map(|ledger| {
            fsl_replay_spine::spine::write_ledger(ledger).map_err(NativeRunResultError::Ledger)
        })
        .transpose()?;
    let window = report.finite_window.as_ref();
    // FR-526: the result's place in its correction chain, settled from the
    // selection when the report does not already carry it.
    let correction = match selection {
        Some(selection) => run_correction(report, selection, output_owner.as_deref_mut())?,
        None => window
            .and_then(|window| window.correction())
            .map(std::borrow::Cow::Borrowed),
    };
    let correction = correction.as_deref();
    // FR-267 "Run identity wire": a compile-stage disposition names neither
    // a package nor a claim.
    let binding = report.binding.as_deref().filter(|_| {
        !matches!(
            report.disposition.stage(),
            fsl_replay_spine::spine::ClauseRunStage::Compile
        )
    });
    let document = ClauseRunDocument {
        format: RunResultFormat::new(),
        accounting_policy: fsl_replay_spine::spine::AccountingIdentity::new(),
        disposition: Disposition::of(
            &report.disposition,
            report.counterexample.as_ref(),
            selection,
            report.refused_at,
            output_owner.as_deref_mut(),
        )?,
        usage: Usage {
            admission: AdmissionUsage {
                document_bytes: report.usage.admission_consumed.document_bytes,
                objects: report.usage.admission_consumed.objects,
                values: report.usage.admission_consumed.values,
            },
            evaluation_admissions: report.usage.evaluation_admissions,
            evaluation_consumed: report
                .usage
                .evaluation_consumed
                .iter()
                .map(|(kind, consumed)| CounterUsage {
                    kind: kind.as_str().to_owned(),
                    consumed: *consumed,
                })
                .collect(),
        },
        basis: report.basis,
        package_id: binding.map(|binding| binding.package_id.clone()),
        claim: binding
            .and_then(|binding| binding.claim.as_ref())
            .map(fsl_replay_base::outcome::locus::WireLocus::of),
        witness,
        extraction,
        ledger,
        limits: run_limits(selection),
        axes: report.axes(),
        support: window
            .map(|window| -> Result<Vec<SupportWire>, NativeRunResultError> {
                match window {
                    crate::spine::clause::FiniteWindowReportView::Owned(window) => Ok(window
                        .support
                        .iter()
                        .map(|pair| SupportWire {
                            position: pair.position,
                            atom: pair.atom.clone(),
                        })
                        .collect()),
                    crate::spine::clause::FiniteWindowReportView::Shared(window) => {
                        let owner = output_owner
                            .as_deref_mut()
                            .ok_or(fsl_replay_base::result::CauseCodecError::OutputAdmissionUnavailable)?;
                        let evaluation = window.evaluation.as_inner();
                        let bytes = evaluation
                            .support
                            .len()
                            .checked_mul(std::mem::size_of::<SupportWire>())
                            .ok_or(fsl_replay_base::result::CauseCodecError::PathAdmissionSizeOverflow)?;
                        owner
                            .admit_output_materialization(bytes)
                            .map_err(fsl_replay_base::result::CauseCodecError::OutputAdmission)?;
                        let mut support = Vec::with_capacity(evaluation.support.len());
                        for pair in &evaluation.support {
                            owner
                                .admit_work(1)
                                .map_err(fsl_replay_base::result::CauseCodecError::OutputAdmission)?;
                            let atom = window
                                .atom_names
                                .get(&filament_checked::model::temporal::FormulaNodeId::from_arena_index(
                                    pair.atom.index(),
                                ))
                                .ok_or(NativeRunResultError::Counterexample)?;
                            owner
                                .admit_output_materialization(atom.len())
                                .map_err(fsl_replay_base::result::CauseCodecError::OutputAdmission)?;
                            support.push(SupportWire {
                                position: pair.position.index(),
                                atom: atom.clone(),
                            });
                        }
                        Ok(support)
                    }
                }
            })
            .transpose()?,
        late: window.and_then(|window| window.late()).map(|late| {
            late.iter()
                .map(|entry| LateWire {
                    position: entry.position,
                    observation: entry.observation.clone(),
                    stamp: entry.stamp,
                    arrival: entry.arrival,
                    anchors: entry.anchors.clone(),
                })
                .collect()
        }),
        admitted_late: window
            .filter(|window| {
                window.correction().is_some_and(|correction| {
                    matches!(correction.relation, fsl_replay_spine::spine::RunRelation::Superseding(_))
                }) || !window.admitted_late().is_empty()
            })
            .map(|window| {
                window
                    .admitted_late()
                    .iter()
                    .map(|entry| AdmittedWire {
                        position: entry.position,
                        observation: entry.observation.clone(),
                    })
                    .collect()
            }),
        result_identity: correction.map(|correction| correction.result_identity.clone()),
        input_identity: correction.map(|correction| correction.input_identity.clone()),
        relation: correction.map(|correction| correction.relation.wire()),
        lineage: correction.map(|correction| correction.lineage),
        evidence_ledger: correction.map(|correction| correction.ledger.clone()),
    };
    let json = serde_json::to_vec(&document)?;
    if let Some(owner) = output_owner.as_deref_mut() {
        owner
            .admit_output_bytes(json.len())
            .map_err(fsl_replay_base::result::CauseCodecError::OutputAdmission)
            .map_err(NativeRunResultError::Witness)?;
    }
    let parsed = filament_canonical::read(&json, u64::MAX)?;
    let canonical =
        filament_canonical::to_vec(&parsed.root(), filament_canonical::Limits::new(u64::MAX))?;
    if let Some(owner) = output_owner {
        owner
            .admit_output_bytes(canonical.len())
            .map_err(fsl_replay_base::result::CauseCodecError::OutputAdmission)
            .map_err(NativeRunResultError::Witness)?;
    }
    Ok(canonical)
}
