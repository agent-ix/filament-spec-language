// SPDX-License-Identifier: AGPL-3.0-or-later
//! The clause rank's side of the native writer: what `native-run-result/2`
//! and a monitor item read from a [`ClauseRunReport`].
use super::ClauseDispositionWire;
use fsl_replay_spine::spine::temporal_verdict::SharedWindowEvaluationExt as _;

use fsl_replay_base::outcome::locus::WireLocusExt as _;
#[cfg(test)]
mod tests;

use filament_exact::{length_amount, Needed, PhysicalStop, Stop, StorageLease};
use fsl_foundation::budget::OutputAdmission;
use fsl_foundation::identity_text::WireLimits;
use fsl_replay_base::result::{identity_admission::IdentityAdmission, CauseCodecError};
use fsl_replay_spine::spine::native_result::ClauseResultBytes;
use ix_trace_rs::implements;

use super::wire::{
    AdmissionUsage, AdmittedWire, ClauseRunDocument, Disposition, FrameWitnessRecord, LateWire,
    Outcome, RunResultFormat, SupportWire, Usage,
};
use super::{
    run_limits, temporal, ClauseItemSource, ExtractionRecord, ItemRecord, NativeClauseRun,
    NativeRunResultError,
};
use crate::spine::clause::{run_correction, ClauseDisposition, ClauseRunReport};
use fsl_replay_base::result::wire::witness_record::RecordWire;
use fsl_replay_spine::spine::{
    CallOutcome, ClauseRunSelection, RunRefusal, TemporalIndeterminateReason as Reason, TemporalUndefinedCause,
    TemporalVerdict,
};

/// The members a refuted clause with no separating record read, with their
/// observed values.
fn member_reads_item(report: &ClauseRunReport) -> Option<serde_json::Value> {
    if report.member_reads.is_empty() {
        return None;
    }
    let members: Vec<serde_json::Value> = report
        .member_reads
        .iter()
        .map(|(member, value)| serde_json::json!({"member": member, "value": value}))
        .collect();
    Some(serde_json::Value::Array(members))
}

fn monitor_stop(
    disposition: &ClauseDisposition,
) -> Result<Option<Box<serde_json::Value>>, NativeRunResultError> {
    let wire = super::wire_limits();
    let outcome = match disposition.semantic() {
        ClauseDisposition::Temporal(TemporalVerdict::Incomplete(stop)) => {
            Outcome::stopped(stop, &wire)?
        }
        ClauseDisposition::Temporal(TemporalVerdict::ExpansionLimitReached(stop)) => {
            Outcome::stopped(stop, &wire)?
        }
        ClauseDisposition::Evaluate(CallOutcome::Incomplete(incomplete)) => {
            Outcome::stopped(&incomplete.stop, &wire)?
        }
        ClauseDisposition::ArgumentRefusal(refusal) => {
            let RunRefusal::Stopped(stop) = refusal.as_ref() else {
                return Ok(None);
            };
            Outcome::stopped(stop, &wire)?
        }
        _ => return Ok(None),
    };
    let Outcome::Stopped { stop } = outcome else {
        unreachable!("the stop writer produces a stopped outcome");
    };
    Ok(Some(stop))
}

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
                    RecordWire::of(witness, &super::wire_limits())
                        .and_then(|wire| Ok(serde_json::to_value(wire)?))
                })
                .transpose()?,
        };
        let member_reads = if witness.is_none() {
            member_reads_item(report)
        } else {
            None
        };
        let base = ItemRecord {
            witness,
            member_reads,
            stop: monitor_stop(&report.disposition)?,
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
                        fsl_replay_base::result::DecisiveWire::of(decisive, &super::wire_limits())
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
        wire: &WireLimits<'_>,
    ) -> Result<ClauseResultBytes, NativeRunResultError> {
        check_report(self, selection)?;
        write_document(self, selection, extraction, output_owner, wire)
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
                &super::wire_limits(),
            )? == Disposition::of(
                &after.disposition,
                after.counterexample.as_ref(),
                selection,
                after.refused_at,
                None,
                &super::wire_limits(),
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
    wire: &WireLimits<'_>,
) -> Result<ClauseResultBytes, NativeRunResultError> {
    wire.bounds.poll().map_err(super::record_stop)?;
    let witness = report
        .witness
        .as_ref()
        .map(|witness| RecordWire::of(witness, wire))
        .transpose()?;
    let ledger = report
        .ledger
        .as_ref()
        .map(|ledger| {
            fsl_replay_spine::spine::write_ledger(ledger, wire.bounds, wire.storage)
                .map_err(super::record_stop)?
                .map_err(NativeRunResultError::Ledger)
        })
        .transpose()?;
    let window = report.finite_window.as_ref();
    // FR-526: the result's place in its correction chain, settled from the
    // selection when the report does not already carry it.
    let issued = selection
        .map(|selection| run_correction(report, selection, wire))
        .transpose()?
        .flatten();
    let correction = window
        .and_then(|window| window.correction())
        .or(issued.as_deref());
    let mut support_storage = wire.storage.reserve(0).map_err(super::record_stop)?;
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
        disposition: Disposition::of(
            &report.disposition,
            report.counterexample.as_ref(),
            selection,
            report.refused_at,
            output_owner.as_deref_mut(),
            wire,
        )?,
        usage: Usage {
            admission: AdmissionUsage {
                document_bytes: report.usage.admission_consumed.document_bytes,
                objects: report.usage.admission_consumed.objects,
                values: report.usage.admission_consumed.values,
            },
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
                        owner.admit_projected_nodes(length_amount(evaluation.support.len()))
                            .map_err(CauseCodecError::OutputAdmission)?;
                        support_storage.resize(length_amount(bytes)).map_err(super::record_stop)?;
                        let mut support = Vec::new();
                        support.try_reserve_exact(evaluation.support.len()).map_err(|_| {
                            super::record_stop(Stop::Physical(PhysicalStop::Allocation {
                                requested_bytes: bytes,
                            }))
                        })?;
                        for pair in &evaluation.support {
                            wire.bounds.poll().map_err(super::record_stop)?;
                            let atom = window
                                .atom_names
                                .get(&filament_checked::model::temporal::FormulaNodeId::from_arena_index(
                                    pair.atom.index(),
                                ))
                                .ok_or(NativeRunResultError::Counterexample)?;
                            let requested = support_storage.bytes().checked_add(length_amount(atom.len()))
                                .ok_or(CauseCodecError::PathAdmissionSizeOverflow)?;
                            support_storage.resize(requested).map_err(super::record_stop)?;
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
    encode_document(&document, wire)
}

#[implements("FSpec-FR-331-AC-87")]
fn encode_document(
    document: &ClauseRunDocument,
    wire: &WireLimits<'_>,
) -> Result<ClauseResultBytes, NativeRunResultError> {
    let mut json = FundedBytes::new(wire)?;
    let serialized = serde_json::to_writer(&mut json, document);
    json.stopped()?;
    serialized?;

    let mut reader =
        IdentityAdmission::new(wire.bounds, wire.storage).map_err(super::record_stop)?;
    let parsed = filament_canonical::read_with_reservation(
        &json.bytes,
        length_amount(json.bytes.len()),
        &mut reader,
    );
    reader.stopped()?;
    let parsed = parsed?;
    drop(json);

    let mut canonical = FundedBytes::new(wire)?;
    let mut encoder =
        IdentityAdmission::new(wire.bounds, wire.storage).map_err(super::record_stop)?;
    let encoded = filament_canonical::encode_with_reservation(
        &mut canonical,
        &parsed.root(),
        filament_canonical::Limits::new(u64::MAX),
        &mut encoder,
    );
    canonical.stopped()?;
    encoder.stopped()?;
    encoded?;
    Ok(ClauseResultBytes::from_reserved(
        canonical.bytes,
        canonical.storage,
    ))
}

struct FundedBytes<'a> {
    bounds: &'a filament_exact::Bounds,
    bytes: Vec<u8>,
    storage: StorageLease,
    stop: Option<Stop>,
}

impl<'a> FundedBytes<'a> {
    fn new(wire: &WireLimits<'a>) -> Result<Self, NativeRunResultError> {
        Ok(Self {
            bounds: wire.bounds,
            bytes: Vec::new(),
            storage: wire.storage.reserve(0).map_err(super::record_stop)?,
            stop: None,
        })
    }

    fn stopped(&mut self) -> Result<(), NativeRunResultError> {
        self.stop
            .take()
            .map_or(Ok(()), |stop| Err(super::record_stop(stop)))
    }

    fn append(&mut self, bytes: &[u8]) -> Result<(), Stop> {
        self.bounds.poll()?;
        let required = self
            .bytes
            .len()
            .checked_add(bytes.len())
            .ok_or(Stop::Physical(PhysicalStop::Capacity {
                requested: Needed::Unrepresentable,
            }))?;
        if required > self.bytes.capacity() {
            let capacity = required.max(self.bytes.capacity().saturating_mul(2));
            self.storage.resize(length_amount(capacity))?;
            self.bytes
                .try_reserve_exact(capacity - self.bytes.len())
                .map_err(|_| {
                    Stop::Physical(PhysicalStop::Allocation {
                        requested_bytes: capacity,
                    })
                })?;
        }
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }
}

impl std::io::Write for FundedBytes<'_> {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.append(bytes).map_err(|stop| {
            self.stop = Some(stop);
            std::io::Error::other("native result encoding stopped")
        })?;
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

impl filament_canonical::Sink for FundedBytes<'_> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), filament_canonical::Error> {
        self.append(bytes).map_err(|stop| {
            self.stop = Some(stop);
            filament_canonical::Error::ReservationDenied {
                requested: bytes.len(),
            }
        })
    }
}
