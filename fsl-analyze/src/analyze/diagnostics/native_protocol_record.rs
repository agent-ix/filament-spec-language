// SPDX-License-Identifier: AGPL-3.0-or-later
//! Consume the actual finalizer's native owner into the original record holders.

use ix_trace_rs::implements;

use filament_eval::SessionLimits;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::protocol::{
    LoadBufferingDiagnostics, MemoryModel, OwnedDiagnosticStream, ProtocolPreparation,
    ProtocolSystem,
};
use fsl_replay::{
    DiagnosticStreamReservation, DiagnosticWhere, OutcomeItem, OutcomeItemError,
    RecordedDiagnosticStream, TerminalRecord,
};

use super::super::{AnalyzeRecord, ProtocolDiagnosticSource};

/// The original raw record, its pre-H main outcome, its previous diagnostic
/// field and its original unused consuming output reservation, all by move.
/// This alias adds no semantic result or warning list.
#[cfg_attr(not(any(test, feature = "test-support")), allow(unreachable_pub))]
pub type NativeProtocolRecord = (
    AnalyzeRecord<TerminalRecord<OwnedDiagnosticStream<DiagnosticWhere>>>,
    Option<Result<OutcomeItem, OutcomeItemError>>,
    Option<RecordedDiagnosticStream>,
    Option<Result<DiagnosticStreamReservation, fsl_foundation::budget::BudgetStop>>,
);

/// The same native record after its cause codec succeeds. Endpoints and stop
/// remain in the original shared native stream; no Recorded storage is implied.
#[cfg_attr(not(any(test, feature = "test-support")), allow(unreachable_pub))]
pub type NativeCauseProtocolRecord = (
    AnalyzeRecord<
        TerminalRecord<
            fsl_foundation::budget::DiagnosticWarningStream<
                filament_semantic_value::model_transition::ModelTransition,
                fsl_replay::RecordedDiagnosticCause,
            >,
        >,
    >,
    Option<Result<OutcomeItem, OutcomeItemError>>,
    Option<RecordedDiagnosticStream>,
    Option<Result<DiagnosticStreamReservation, fsl_foundation::budget::BudgetStop>>,
);

/// The same record after its original inline/shared output owner accepts it.
/// The original unused token, if any, remains in the tuple; it is never reused.
#[cfg_attr(not(any(test, feature = "test-support")), allow(unreachable_pub))]
pub type RecordedProtocolRecord = (
    AnalyzeRecord<TerminalRecord>,
    Option<Result<OutcomeItem, OutcomeItemError>>,
    Option<RecordedDiagnosticStream>,
    Option<Result<DiagnosticStreamReservation, fsl_foundation::budget::BudgetStop>>,
);

/// Consume only the original diagnostic field through its preserving codec.
/// Main verdict/evidence/identity, prepared outcome, previous field and token
/// move unchanged. No evaluator, grant, budget or new output reservation runs.
///
/// # Errors
/// Returns the original raw generic record with its original stop/prefix/Where
/// and any original native projection error still owned by that same field.
#[allow(
    clippy::result_large_err,
    reason = "Return original records by move after diagnostic refusal"
)]
#[implements(
    "FR-226-AC-13",
    "FR-226-AC-16",
    "FSpec-FR-331-AC-79",
    "FSpec-FR-331-AC-80"
)]
#[cfg_attr(not(any(test, feature = "test-support")), allow(unreachable_pub))]
pub fn try_project_native_protocol_record(
    original: NativeProtocolRecord,
) -> Result<NativeCauseProtocolRecord, NativeProtocolRecord> {
    let (record, outcome, previous, output) = original;
    match record.try_map_terminal(|terminal| {
        terminal.try_map_load_buffering_diagnostics(|original| match original {
            Some(original) => original
                .try_into_projected()
                .map(Some)
                .map_err(|original| (Some(original), ())),
            None => Ok(None),
        })
    }) {
        Ok(record) => Ok((record, outcome, previous, output)),
        Err((record, ())) => Err((record, outcome, previous, output)),
    }
}

/// Move the canonical native field into its original inline owner or consume
/// its actual pre-H reservation ONCE. A missing token returns the same native
/// shared stream in the same generic holders; it cannot erase or replace the
/// native completion/stop/prefix/Where. No new fee/allowance or native work runs.
/// The actual model/terminal reference pair is the one the reservation admits.
///
/// # Errors
/// Returns the same canonical native record when shared storage has no actual
/// token or a preexisting model field would be overwritten. Neither condition
/// changes the diagnostic stop or the independently settled main outcome.
#[allow(
    clippy::result_large_err,
    reason = "Retain canonical native records without post-stop allocation"
)]
#[implements(
    "FR-226-AC-13",
    "FR-226-AC-16",
    "FSpec-FR-331-AC-79",
    "FSpec-FR-331-AC-80"
)]
#[cfg_attr(not(any(test, feature = "test-support")), allow(unreachable_pub))]
pub fn try_record_native_protocol_record(
    original: NativeCauseProtocolRecord,
) -> Result<RecordedProtocolRecord, NativeCauseProtocolRecord> {
    try_record_native_protocol_record_with_inline_denial(original, false)
}

/// Production may retain a fixed inline stop when its shared stream envelope
/// reservation was denied, but never for a recording observation that needs
/// shared ownership. The denied token is otherwise returned unchanged.
#[allow(clippy::result_large_err)]
#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn try_record_native_protocol_record_with_inline_denial(
    original: NativeCauseProtocolRecord,
    allow_inline_denial: bool,
) -> Result<RecordedProtocolRecord, NativeCauseProtocolRecord> {
    // The actual verdict-only finalizer leaves this field absent. Preserve an
    // adverse caller's existing field rather than silently replacing it.
    if original
        .0
        .protocol_check
        .as_ref()
        .is_some_and(|record| record.load_buffering_diagnostics().is_some())
    {
        return Err(original);
    }
    let (record, outcome, previous, mut output) = original;
    if output.as_ref().is_some_and(Result::is_err)
        && (!allow_inline_denial || record.recording_identity.is_some())
    {
        // Early producer exits can skip `prepare_output`; retain its exact
        // denial in this original tuple for the outer failure path.
        return Err((record, outcome, previous, output));
    }
    let mut record = match record.try_map_terminal(|terminal| {
        terminal.try_map_load_buffering_diagnostics(|original| {
            let Some(original) = original else {
                return Ok(None);
            };
            if output.as_ref().is_some_and(|reservation| {
                matches!(reservation, Ok(reserved) if reserved.is_for_recording_observation())
            }) {
                let Some(Ok(reserved)) = output.take() else {
                    unreachable!("marked reservation was checked before consumption")
                };
                return Ok(Some(reserved.finish(original)));
            }
            match RecordedDiagnosticStream::from_inline(original) {
                Ok(inline) => Ok(Some(inline)),
                Err(original) => match output.as_ref() {
                    Some(Err(_)) => Err((Some(original), ())),
                    Some(Ok(_)) => {
                        let Some(Ok(reserved)) = output.take() else {
                            unreachable!("successful reservation was checked before consumption")
                        };
                        Ok(Some(reserved.finish(original)))
                    }
                    None => Err((Some(original), ())),
                },
            }
        })
    }) {
        Ok(record) => record,
        Err((record, ())) => return Err((record, outcome, previous, output)),
    };
    let has_projected = record
        .terminal_holder()
        .and_then(|terminal| terminal.load_buffering_diagnostics())
        .is_some();
    if let Some(model) = record.protocol_check.as_mut() {
        model.replace_diagnostics(has_projected.then_some(ProtocolDiagnosticSource::Terminal));
    }
    Ok((record, outcome, previous, output))
}

/// Complete the native field's two preserving codecs and return it through
/// the ordinary analyze record owner. The already-admitted outcome item moves
/// with the record so the later document writer does not charge output twice.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(in crate::analyze) fn finish_native_protocol_record(
    original: NativeProtocolRecord,
) -> Result<AnalyzeRecord, super::super::AnalyzeRefusal> {
    let projected = try_project_native_protocol_record(original)
        .map_err(|_| super::super::AnalyzeRefusal::NativeProtocolDiagnostic("projection"))?;
    finish_projected_native_protocol_record(projected)
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn finish_projected_native_protocol_record(
    projected: NativeCauseProtocolRecord,
) -> Result<AnalyzeRecord, super::super::AnalyzeRefusal> {
    let (record, outcome, _, _) =
        match try_record_native_protocol_record_with_inline_denial(projected, true) {
            Ok(record) => record,
            Err(original) => {
                let recording = original.0.recording_identity.is_some();
                let denied = original.3.as_ref().is_some_and(Result::is_err);
                let inline = original
                    .0
                    .terminal_holder()
                    .and_then(TerminalRecord::load_buffering_diagnostics)
                    .is_some_and(|stream| match stream {
                        fsl_foundation::budget::DiagnosticWarningStream::Complete {
                            warnings,
                            ..
                        } => warnings.is_empty(),
                        fsl_foundation::budget::DiagnosticWarningStream::Incomplete {
                            warnings,
                            cause,
                            ..
                        } => warnings.is_empty() && cause.is_fixed_storage(),
                    });
                let reason = match (recording, denied, inline) {
                    (true, _, _) => "recording-observation-needs-shared-storage",
                    (false, true, false) => "reservation-denied-and-stream-needs-shared-storage",
                    (false, false, false) => "stream-needs-shared-storage",
                    (false, _, true) => "canonical-recording-refusal",
                };
                return Err(super::super::AnalyzeRefusal::NativeProtocolDiagnostic(
                    reason,
                ));
            }
        };
    let mut record = match record.try_map_terminal(|terminal| {
        Ok::<_, (TerminalRecord, core::convert::Infallible)>(Box::new(terminal))
    }) {
        Ok(record) => record,
        Err((_, never)) => match never {},
    };
    let precomputed_outcome = match outcome {
        Some(Ok(item)) => {
            if record.reference_output_error.is_some() {
                record.precomputed_outcome = Some(Ok(item));
                return Ok(record);
            }
            let mut moved = None;
            record = match record.try_map_terminal(|terminal| {
                let (terminal, item, _) =
                    fsl_replay::outcome::move_load_buffering_diagnostics_to_outcome(
                        *terminal, item,
                    );
                moved = Some(item);
                Ok::<_, (Box<TerminalRecord>, core::convert::Infallible)>(Box::new(terminal))
            }) {
                Ok(record) => record,
                Err((_, never)) => match never {},
            };
            let outcome = moved.map(Ok);
            if outcome
                .as_ref()
                .and_then(|outcome| outcome.as_ref().ok())
                .is_some_and(|item| item.load_buffering_diagnostics().is_some())
            {
                if let Some(protocol) = record.protocol_check.as_mut() {
                    protocol.replace_diagnostics(Some(ProtocolDiagnosticSource::Outcome));
                }
            }
            outcome
        }
        outcome => outcome,
    };
    record.precomputed_outcome = precomputed_outcome;
    Ok(record)
}

/// Main spelling completes while actual Source/Bare context is alive, before
/// independent H. There is no source fallback for the strict-package route.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(in crate::analyze) fn consume_protocol_system<M: MemoryModel>(
    mut record: AnalyzeRecord,
    system: ProtocolSystem<'_, M>,
    identity: IdentityLimits,
    diagnostics: &LoadBufferingDiagnostics<'_>,
    applicable: bool,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> NativeProtocolRecord {
    let session = system.model().native_protocol_session_policy();
    let outcome = record.outcome_item_using(system.model().source_package(), output_owner);
    let mut observation_reservation =
        (record.recording_identity.is_some() && applicable).then(|| {
            DiagnosticStreamReservation::new_for_recording_observation(
                diagnostics.diagnostic_budget(),
            )
        });
    consume_prepared_record(record, outcome, || {
        if applicable {
            let (stream, output) = diagnostics.produce_with_output(
                system,
                identity,
                session,
                &mut DiagnosticWhere::from_native_parts,
                &mut |owner| match observation_reservation.take() {
                    Some(reservation) => reservation,
                    None => DiagnosticStreamReservation::new(owner),
                },
            );
            let output = output.map(Ok).or_else(|| observation_reservation.take());
            (Some(stream), output)
        } else {
            drop(system);
            (None, None)
        }
    })
}

/// Failed native construction lends its actual sealed model/execution product,
/// never a model paired with reconstructed Program, subject or certificate.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(in crate::analyze) fn consume_protocol_preparation(
    mut record: AnalyzeRecord,
    preparation: ProtocolPreparation<'_>,
    max_live_instances: u64,
    identity: IdentityLimits,
    diagnostics: &LoadBufferingDiagnostics<'_>,
    applicable: bool,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> NativeProtocolRecord {
    let session = preparation.model().native_protocol_session_policy();
    let outcome = record.outcome_item_using(preparation.model().source_package(), output_owner);
    let mut observation_reservation =
        (record.recording_identity.is_some() && applicable).then(|| {
            DiagnosticStreamReservation::new_for_recording_observation(
                diagnostics.diagnostic_budget(),
            )
        });
    consume_prepared_record(record, outcome, || {
        if applicable {
            let (stream, output) = diagnostics.produce_preparation_with_output(
                preparation,
                max_live_instances,
                identity,
                session,
                DiagnosticWhere::from_native_parts,
                |owner| match observation_reservation.take() {
                    Some(reservation) => reservation,
                    None => DiagnosticStreamReservation::new(owner),
                },
            );
            let output = output.map(Ok).or_else(|| observation_reservation.take());
            (Some(stream), output)
        } else {
            drop(preparation);
            (None, None)
        }
    })
}

/// The original model-prepared route has no independently pairable Program.
/// Native cache errors remain with that model's actual consuming producer.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(in crate::analyze) fn consume_model_prepared_protocol(
    mut record: AnalyzeRecord,
    model: fsl_eval::simulation::model::ModelSystem<'_>,
    identity: IdentityLimits,
    diagnostics: &LoadBufferingDiagnostics<'_>,
    applicable: bool,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> NativeProtocolRecord {
    let session = model.native_protocol_session_policy();
    let outcome = record.outcome_item_using(model.source_package(), output_owner);
    let observation_reservation = (record.recording_identity.is_some() && applicable).then(|| {
        DiagnosticStreamReservation::new_for_recording_observation(diagnostics.diagnostic_budget())
    });
    consume_prepared_record(record, outcome, || {
        if applicable {
            let stream = diagnostics.produce_unprepared_model_context(model, identity, session);
            (Some(stream), observation_reservation)
        } else {
            drop(model);
            (None, None)
        }
    })
}

/// Only the real unprepared finalizer has no original ModelSystem. Its original
/// main refusal remains separate from the fixed required-context native cause.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(in crate::analyze) fn consume_unprepared_protocol(
    mut record: AnalyzeRecord,
    session: SessionLimits,
    identity: IdentityLimits,
    diagnostics: &LoadBufferingDiagnostics<'_>,
    applicable: bool,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> NativeProtocolRecord {
    let outcome = record.outcome_item_using(None, output_owner);
    let observation_reservation = (record.recording_identity.is_some() && applicable).then(|| {
        DiagnosticStreamReservation::new_for_recording_observation(diagnostics.diagnostic_budget())
    });
    consume_prepared_record(record, outcome, || {
        let stream = applicable.then(|| diagnostics.produce_unavailable_context(identity, session));
        (stream, observation_reservation)
    })
}

/// This private holder continuation only calls the concrete producer entries
/// above. Dispositions invoke none; no callback supplied by an external caller
/// can substitute an evaluator/H result. Native causes and points move inline.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn consume_prepared_record(
    record: AnalyzeRecord,
    outcome: Option<Result<OutcomeItem, OutcomeItemError>>,
    produce: impl FnOnce() -> (
        Option<OwnedDiagnosticStream<DiagnosticWhere>>,
        Option<Result<DiagnosticStreamReservation, fsl_foundation::budget::BudgetStop>>,
    ),
) -> NativeProtocolRecord {
    let mut previous = None;
    let mut output = None;
    let record = match record.try_map_terminal(|terminal| {
        // This actual ordinary Box already existed before H. A native stop
        // never needs a new Box, warning clone or terminal reconstruction.
        let terminal = *terminal;
        let (produced, reserved) = produce();
        output = reserved;
        let terminal = match terminal.try_map_load_buffering_diagnostics(|original| {
            previous = original;
            Ok::<_, (Option<RecordedDiagnosticStream>, core::convert::Infallible)>(produced)
        }) {
            Ok(terminal) => terminal,
            Err((_, never)) => match never {},
        };
        Ok::<_, (Box<TerminalRecord>, core::convert::Infallible)>(terminal)
    }) {
        Ok(record) => record,
        Err((_, never)) => match never {},
    };
    (record, outcome, previous, output)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analyze::AnalysisSettlement;
    use filament_semantic_value::catalog::CatalogCode;
    use fsl_foundation::budget::{DiagnosticStop, DiagnosticUsage, DiagnosticWarningStream};
    use fsl_foundation::RequestIndex;
    use fsl_replay::{IncompleteCause, TerminalValue};
    use fsl_semantics::model::observation::AdmissionRecord;
    use ix_trace_rs::trace;
    use std::collections::BTreeMap;

    #[trace("FR-226-AC-13", "FSpec-FR-331-AC-80")]
    #[test]
    fn cached_observation_admission_stops_keep_the_typed_finalizer_refusal() {
        let index = RequestIndex::new(0);
        let grant = fsl_foundation::budget::DiagnosticGrant {
            retained_bytes: 0,
            scalar_limits: fsl_replay::spine::default_accounting(0),
            max_candidates: 0,
        };
        for incomplete in [false, true] {
            let admission = AdmissionRecord {
                catalog: CatalogCode::new("invalid_runtime_input", "invalid-value"),
                fields: BTreeMap::new(),
                path: Vec::new(),
                kernel: None,
            };
            let stop = if incomplete {
                DiagnosticStop::AdmissionIncomplete(Box::new(admission))
            } else {
                DiagnosticStop::AdmissionRefused(Box::new(admission))
            };
            let cause = fsl_foundation::budget::DiagnosticCause::from_native(stop, None, &grant)
                .expect("the fixture preserves its native admission stop");
            let stream = DiagnosticWarningStream::Incomplete {
                warnings: Vec::new(),
                cause,
                usage: DiagnosticUsage {
                    work_units: 0,
                    retained_bytes: 0,
                },
            };
            let terminal = TerminalRecord::incomplete(
                index,
                fsl_foundation::BackendId::new("en-1"),
                IncompleteCause::CertificateUnchecked,
            );
            let record = AnalyzeRecord::of(index, AnalysisSettlement::Terminal(Box::new(terminal)));
            let original = record
                .try_map_terminal(|terminal| {
                    let terminal = (*terminal)
                        .try_map_load_buffering_diagnostics(|original| {
                            assert!(original.is_none());
                            Ok::<_, (Option<fsl_replay::RecordedDiagnosticStream>, ())>(Some(
                                stream,
                            ))
                        })
                        .expect("the typed cause takes the canonical terminal field");
                    Ok::<_, (Box<_>, core::convert::Infallible)>(terminal)
                })
                .expect("the original terminal keeps its concrete diagnostic cause");
            let refusal = finish_projected_native_protocol_record((original, None, None, None))
                .expect_err("dynamic admission payloads require shared storage");
            assert!(matches!(
                refusal,
                crate::analyze::AnalyzeRefusal::NativeProtocolDiagnostic(
                    "stream-needs-shared-storage"
                )
            ));
        }
    }
}
