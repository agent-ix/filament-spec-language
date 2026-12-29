// SPDX-License-Identifier: AGPL-3.0-or-later
//! Contextual exact first-activation evidence on the original General chain.

use super::*;
use crate::probability_certificate::document::general_long_run::NativeGeneralLongRunControl;

#[implements("FR-196-AC-15", "FR-921-AC-33", "FSpec-FR-725-AC-15")]
pub(super) fn decode_profile_key(
    text: &str,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
    general: bool,
    on_each: bool,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    if !general {
        return decode_key_with(text, limits, on_each);
    }
    let mut admission = ProbabilityKeyAdmission::new(meter, storage, limits.storage_bytes, cancel);
    GeneralLongRunControl::read_key_with_budget(
        text,
        filament_semantic_value::identity_limits::IdentityLimits {
            input_bytes: limits.bytes,
        },
        &admission.meter().ctx(),
    )
    .map_err(|error| admission.refusal(error))
}

#[implements("FR-196-AC-15", "FR-921-AC-33", "FSpec-FR-725-AC-15")]
fn shape(document: &ProbabilityCertificateDocument) -> Result<(), ProbabilityDocumentError> {
    if !document.cyclic_dtmc
        || document.optimization != ProbabilityObjective::Workload
        || document.event.is_some()
        || document.reward.is_some()
        || !document.failures.is_empty()
        || document.policy.is_some()
        || !document.timed.as_ref().is_some_and(|timed| {
            timed.route == TimedProbabilityRoute::Region
                && timed.form == TimedProbabilityForm::Reach
                && timed.chain.is_none()
        })
    {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    Ok(())
}

/// Read cyclic first-activation evidence in its explicit General denominator
/// role. Complete original keys are admitted; this grants no source acceptance.
///
/// # Errors
/// Malformed role members and original key, quota or cancellation refusals.
#[implements("FR-196-AC-15", "FR-921-AC-33", "FSpec-FR-725-AC-15")]
pub fn read_general_activation_probability_certificate(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<ProbabilityCertificateDocument, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    read_general_activation_with_budget(bytes, limits, cancel, meter, &mut 0)
}

#[implements("FR-196-AC-15", "FR-921-AC-33", "FSpec-FR-725-AC-15")]
pub(in crate::probability_certificate) fn read_general_activation_with_budget(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<ProbabilityCertificateDocument, ProbabilityDocumentError> {
    let document = read_document_profile_in_role(
        bytes,
        limits,
        cancel,
        meter,
        false,
        None,
        storage,
        None,
        true,
        RowHints::None,
    )?;
    shape(&document)?;
    Ok(document)
}

/// Write the existing exact timed reachability document in its cyclic General
/// activation role. The ordinary exact reader retains its original boundary.
///
/// # Errors
/// Invalid role members, canonical representation, quota or cancellation errors.
#[implements("FR-196-AC-15", "FR-921-AC-33", "FSpec-FR-725-AC-15")]
pub fn write_general_activation_probability_certificate(
    document: &ProbabilityCertificateDocument,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    shape(document)?;
    let bytes = writer::encode_profile(document, limits, cancel, false)?;
    read_general_activation_probability_certificate(&bytes, limits, cancel)?;
    Ok(bytes)
}
