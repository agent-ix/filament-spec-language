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
pub type NativeProtocolRecord = (
    AnalyzeRecord<TerminalRecord<OwnedDiagnosticStream<DiagnosticWhere>>>,
    Option<Result<OutcomeItem, OutcomeItemError>>,
    Option<RecordedDiagnosticStream>,
    Option<DiagnosticStreamReservation>,
);

/// The same native record after its cause codec succeeds. Endpoints and stop
/// remain in the original shared native stream; no Recorded storage is implied.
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
    Option<DiagnosticStreamReservation>,
);

/// The same record after its original inline/shared output owner accepts it.
/// The original unused token, if any, remains in the tuple; it is never reused.
pub type RecordedProtocolRecord = (
    AnalyzeRecord<TerminalRecord>,
    Option<Result<OutcomeItem, OutcomeItemError>>,
    Option<RecordedDiagnosticStream>,
    Option<DiagnosticStreamReservation>,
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
pub fn try_record_native_protocol_record(
    original: NativeCauseProtocolRecord,
) -> Result<RecordedProtocolRecord, NativeCauseProtocolRecord> {
    // The actual verdict-only finalizer leaves this field absent. Preserve an
    // adverse caller's existing field rather than silently replacing it.
    if original
        .0
        .protocol_check
        .as_ref()
        .is_some_and(|record| record.load_buffering_diagnostics.is_some())
    {
        return Err(original);
    }
    let (record, outcome, previous, mut output) = original;
    let mut record = match record.try_map_terminal(|terminal| {
        terminal.try_map_load_buffering_diagnostics(|original| {
            let Some(original) = original else {
                return Ok(None);
            };
            match RecordedDiagnosticStream::from_inline(original) {
                Ok(inline) => Ok(Some(inline)),
                Err(original) => match output.take() {
                    Some(reserved) => Ok(Some(reserved.finish(original))),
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
        model.load_buffering_diagnostics =
            has_projected.then_some(ProtocolDiagnosticSource::Terminal);
    }
    Ok((record, outcome, previous, output))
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
    consume_prepared_record(record, outcome, || {
        if applicable {
            let (stream, output) = diagnostics.produce_with_output(
                system,
                identity,
                session,
                &mut DiagnosticWhere::from_native_parts,
                &mut DiagnosticStreamReservation::new,
            );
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
    consume_prepared_record(record, outcome, || {
        if applicable {
            let (stream, output) = diagnostics.produce_preparation_with_output(
                preparation,
                max_live_instances,
                identity,
                session,
                DiagnosticWhere::from_native_parts,
                DiagnosticStreamReservation::new,
            );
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
    consume_prepared_record(record, outcome, || {
        if applicable {
            (
                Some(diagnostics.produce_unprepared_model_context(model, identity, session)),
                None,
            )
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
    consume_prepared_record(record, outcome, || {
        (
            applicable.then(|| diagnostics.produce_unavailable_context(identity, session)),
            None,
        )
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
        Option<DiagnosticStreamReservation>,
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
