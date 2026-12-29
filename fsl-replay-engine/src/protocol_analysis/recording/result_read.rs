// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original recording references, checked against the retained typed publication.

use super::RecordingAssessment;
use fsl_replay_base::outcome::recording_vocabulary::{
    ConformanceObligationOutput, PublishedPrefix, PublishedRecording,
};
use fsl_replay_base::outcome::recording_vocabulary::{OutcomeReadError, RecordingResultCause};
use ix_trace_rs::implements;
use serde_json::Value;

fn invalid(pointer: impl Into<String>) -> OutcomeReadError {
    OutcomeReadError::Recording {
        cause: RecordingResultCause::InvalidValue,
        pointer: pointer.into(),
        locus: String::new(),
    }
}
fn field(at: &str, member: &str) -> String {
    format!("{at}/{member}")
}
fn same(value: Option<&Value>, expected: Option<&Value>, at: &str) -> Result<(), OutcomeReadError> {
    if value == expected {
        Ok(())
    } else {
        Err(invalid(at))
    }
}
fn text(value: Option<&Value>, expected: Option<&str>, at: &str) -> Result<(), OutcomeReadError> {
    if value.and_then(Value::as_str) == expected && value.is_some() == expected.is_some() {
        Ok(())
    } else {
        Err(invalid(at))
    }
}
fn strings(value: Option<&Value>, expected: &[String], at: &str) -> Result<(), OutcomeReadError> {
    if expected.is_empty() {
        if value.is_none() {
            return Ok(());
        }
        return Err(invalid(at));
    }
    let Some(values) = value.and_then(Value::as_array) else {
        return Err(invalid(at));
    };
    if values.len() != expected.len() {
        return Err(invalid(at));
    }
    for (index, (value, expected)) in values.iter().zip(expected).enumerate() {
        if value.as_str() != Some(expected) {
            return Err(invalid(format!("{at}/{index}")));
        }
    }
    Ok(())
}

/// This is reference comparison after the shared shape reader, not another row
/// grammar or an evaluator. Expected identities/witnesses/outcomes are the actual
/// original domain projection; no result pair supplies its expected counterpart.
#[implements("FR-621-AC-34", "FR-990-AC-17", "FR-990-AC-18")]
fn row(
    value: &Value,
    expected: &ConformanceObligationOutput,
    at: &str,
) -> Result<(), OutcomeReadError> {
    same(
        value.get("obligation"),
        Some(&expected.obligation),
        &field(at, "obligation"),
    )?;
    text(
        value.get("verdict"),
        Some(&expected.verdict),
        &field(at, "verdict"),
    )?;
    text(
        value.get("cause"),
        expected.cause.as_deref(),
        &field(at, "cause"),
    )?;
    text(
        value.get("basis"),
        Some(&expected.basis),
        &field(at, "basis"),
    )?;
    let witness_at = field(at, "witness");
    match (value.get("witness"), expected.witness.as_ref()) {
        (None, None) => {}
        (Some(Value::Array(actual)), Some(Value::Array(expected))) => {
            if actual.len() != expected.len() {
                return Err(invalid(&witness_at));
            }
            for (index, (actual, expected)) in actual.iter().zip(expected).enumerate() {
                if actual != expected {
                    return Err(invalid(format!("{witness_at}/{index}")));
                }
            }
        }
        _ => return Err(invalid(witness_at)),
    }
    let attempts_at = field(at, "attempt_outcomes");
    match (
        value.get("attempt_outcomes"),
        expected.attempt_outcomes.as_ref(),
    ) {
        (None, None) => {}
        (Some(Value::Array(actual)), Some(expected)) => {
            if actual.len() != expected.len() {
                return Err(invalid(&attempts_at));
            }
            for (index, (actual, expected)) in actual.iter().zip(expected).enumerate() {
                let at = format!("{attempts_at}/{index}");
                if actual.get("observation").and_then(Value::as_u64)
                    != u64::try_from(expected.observation).ok()
                {
                    return Err(invalid(field(&at, "observation")));
                }
                text(
                    actual.get("outcome"),
                    Some(&expected.outcome),
                    &field(&at, "outcome"),
                )?;
            }
        }
        _ => return Err(invalid(attempts_at)),
    }
    strings(
        value.get("violations"),
        &expected.violations,
        &field(at, "violations"),
    )?;
    strings(
        value.get("awaiting"),
        &expected.awaiting,
        &field(at, "awaiting"),
    )
}

fn workflow_key(
    value: &Value,
    expected: &fsl_foundation::WorkflowInstanceKey,
    at: &str,
) -> Result<(), OutcomeReadError> {
    text(
        value.get("authority"),
        Some(expected.authority()),
        &field(at, "authority"),
    )?;
    text(value.get("kind"), Some(expected.kind()), &field(at, "kind"))?;
    let identity_at = field(at, "identity");
    let Some(identity) = value.get("identity").and_then(Value::as_array) else {
        return Err(invalid(identity_at));
    };
    if identity.len() != expected.identity().len() {
        return Err(invalid(identity_at));
    }
    for (index, (actual, expected)) in identity.iter().zip(expected.identity()).enumerate() {
        if actual.as_u64() != Some(u64::from(*expected)) {
            return Err(invalid(format!("{identity_at}/{index}")));
        }
    }
    Ok(())
}

/// Check a wire entry against its original assessment and retained publication owners.
#[implements("FR-621-AC-34", "FR-990-AC-16", "FR-990-AC-17", "FR-990-AC-18")]
pub fn read_original_entry<'p>(
    assessment: &RecordingAssessment,
    publication: PublishedRecording<'p, impl ExactSizeIterator<Item = PublishedPrefix<'p>>>,
    native_prefixes: Option<&[std::sync::Arc<RecordingAssessment>]>,
    counterexample_owner: Option<&super::RecordingCounterexampleOwner>,
    value: &Value,
) -> Result<(), OutcomeReadError> {
    fsl_replay_base::outcome::recording::read_recording_result_entry(value)?;
    let Some(facts) = assessment.native_facts() else {
        return Err(invalid("/instance_recovery"));
    };
    if facts
        .evidence_refusal()
        .is_some_and(|refusal| !refusal.is_lifecycle_evidence())
    {
        return Err(invalid("/diagnostics"));
    }
    let raw = publication.rows;
    let Some(identity) = raw.recording.as_ref() else {
        return Err(invalid("/recording"));
    };
    let recording = value
        .get("recording")
        .ok_or_else(|| invalid("/recording"))?;
    text(
        recording.get("authority"),
        Some(&identity.authority),
        "/recording/authority",
    )?;
    text(
        recording.get("identity"),
        Some(&identity.identity),
        "/recording/identity",
    )?;
    let Some(rows) = value.get("obligations").and_then(Value::as_array) else {
        return Err(invalid("/obligations"));
    };
    if rows.len() != raw.obligations.len() {
        return Err(invalid("/obligations"));
    }
    for (index, (value, expected)) in rows.iter().zip(&raw.obligations).enumerate() {
        row(value, expected, &format!("/obligations/{index}"))?;
    }
    let closure = value.get("closure").ok_or_else(|| invalid("/closure"))?;
    text(
        closure.get("state"),
        Some(&raw.closure.state),
        "/closure/state",
    )?;
    text(
        closure.get("producer"),
        Some(&raw.closure.producer),
        "/closure/producer",
    )?;
    let Some(premises) = closure.get("premises").and_then(Value::as_array) else {
        return Err(invalid("/closure/premises"));
    };
    if premises != &raw.closure.premises {
        return Err(invalid("/closure/premises"));
    }
    match (
        facts.instance_recovery(),
        publication.summaries,
        value.get("instance_recovery"),
    ) {
        (None, None, None) => {}
        (Some(original), Some(published), Some(Value::Array(actual))) if original == published => {
            if actual.len() != original.len() {
                return Err(invalid("/instance_recovery"));
            }
            for (index, (actual, expected)) in actual.iter().zip(original).enumerate() {
                let at = format!("/instance_recovery/{index}");
                workflow_key(
                    actual
                        .get("instance")
                        .ok_or_else(|| invalid(field(&at, "instance")))?,
                    &expected.instance,
                    &field(&at, "instance"),
                )?;
                let outcome = match expected.outcome {
                    fsl_replay_base::outcome::recording_vocabulary::ConformanceRecoveryOutcome::Untriggered => "untriggered",
                    fsl_replay_base::outcome::recording_vocabulary::ConformanceRecoveryOutcome::Pending => "pending",
                    fsl_replay_base::outcome::recording_vocabulary::ConformanceRecoveryOutcome::Recovered => "recovered",
                    fsl_replay_base::outcome::recording_vocabulary::ConformanceRecoveryOutcome::PartiallyRecovered => {
                        "partially-recovered"
                    }
                    fsl_replay_base::outcome::recording_vocabulary::ConformanceRecoveryOutcome::Unrecovered => "unrecovered",
                };
                text(actual.get("outcome"), Some(outcome), &field(&at, "outcome"))?;
            }
        }
        _ => return Err(invalid("/instance_recovery")),
    }
    // Original publication policy is retained independently of raw arithmetic.
    // Complete native facts are necessary even when its policy withheld a proof.
    match (publication.global, value.get("global")) {
        (None, None) => {}
        (Some(published), Some(global)) if facts.instance_recovery().is_some() => {
            text(global.get("label"), Some(published.label), "/global/label")?;
            text(global.get("basis"), Some(published.basis), "/global/basis")?;
            if global.get("complete").and_then(Value::as_bool) != Some(published.complete) {
                return Err(invalid("/global/complete"));
            }
            text(global.get("cause"), published.cause, "/global/cause")?;
        }
        _ => return Err(invalid("/global")),
    }
    if let Some((kept, position, _actual_checked_node, original_record, semantic)) =
        counterexample_owner.map(std::sync::Arc::as_ref)
    {
        if facts.instance_recovery().is_none() || assessment.global.label != "refuted" {
            return Err(invalid("/counterexample"));
        }
        if kept.windows(2).any(|pair| pair[0] >= pair[1])
            || kept
                .iter()
                .any(|index| *index >= facts.original_observation_count())
        {
            return Err(invalid("/counterexample/recording"));
        }
        match (assessment.trace_position, position) {
            (Some(original), Some(compact)) if kept.get(*compact) == Some(&original) => {}
            (None, None) if assessment.absence_is_eligible() => {}
            _ => return Err(invalid("/counterexample/trace_position")),
        }
        if semantic
            .get("observations")
            .and_then(Value::as_array)
            .map(Vec::len)
            != Some(kept.len())
        {
            return Err(invalid("/counterexample/recording"));
        }
        // The actual checked node and typed caller root were borrowed/resolved
        // while the original subject lived and moved into this private owner.
        // Public candidate/facts never construct this tuple. The original bound
        // document comparison checks their funded wire; this pass verifies its
        // explicit original-to-compact association against actual native facts.
        if original_record.trace_position.is_some() != position.is_some() {
            return Err(invalid("/counterexample/separating_witness/trace_position"));
        }
    }
    match (native_prefixes, publication.prefixes, value.get("prefixes")) {
        (None, None, None) => {}
        (Some(owners), Some(published), Some(Value::Array(actual))) => {
            if owners.len() != published.len() || owners.len() != actual.len() {
                return Err(invalid("/prefixes"));
            }
            for (index, ((owner, published), actual)) in
                owners.iter().zip(published).zip(actual).enumerate()
            {
                let at = format!("/prefixes/{index}");
                let original_rows = owner.safe_output().ok_or_else(|| invalid(&at))?;
                if !std::ptr::eq(original_rows.as_ref(), published.rows) {
                    return Err(invalid(&at));
                }
                let original_facts = owner.native_facts().ok_or_else(|| invalid(&at))?;
                let rows_at = field(&at, "obligations");
                let rows = actual
                    .get("obligations")
                    .and_then(Value::as_array)
                    .ok_or_else(|| invalid(&rows_at))?;
                if rows.len() != original_rows.obligations.len() {
                    return Err(invalid(rows_at));
                }
                for (row_index, (actual, expected)) in
                    rows.iter().zip(&original_rows.obligations).enumerate()
                {
                    row(actual, expected, &format!("{rows_at}/{row_index}"))?;
                }
                let expected_label = published.label.map(|label| match label {
                    fsl_replay_base::outcome::label::ItemLabel::Proved => "proved",
                    fsl_replay_base::outcome::label::ItemLabel::Tested => "tested",
                    fsl_replay_base::outcome::label::ItemLabel::Refuted => "refuted",
                    fsl_replay_base::outcome::label::ItemLabel::Declined => "declined",
                    fsl_replay_base::outcome::label::ItemLabel::Unsupported => "unsupported",
                    fsl_replay_base::outcome::label::ItemLabel::Incomplete => "incomplete",
                    fsl_replay_base::outcome::label::ItemLabel::Inconclusive => "inconclusive",
                    fsl_replay_base::outcome::label::ItemLabel::Failed => "failed",
                    fsl_replay_base::outcome::label::ItemLabel::Measured => "measured",
                    fsl_replay_base::outcome::label::ItemLabel::Computed => "computed",
                    fsl_replay_base::outcome::label::ItemLabel::Pending => "pending",
                    fsl_replay_base::outcome::label::ItemLabel::Indeterminate => "indeterminate",
                    fsl_replay_base::outcome::label::ItemLabel::Undefined => "undefined",
                });
                text(actual.get("label"), expected_label, &field(&at, "label"))?;
                match (
                    original_facts.instance_recovery(),
                    actual.get("instance_recovery"),
                ) {
                    (None, None) => {}
                    (Some(expected), Some(Value::Array(actual)))
                        if expected.len() == actual.len() =>
                    {
                        for (summary_index, (actual, expected)) in
                            actual.iter().zip(expected).enumerate()
                        {
                            let at = format!("{at}/instance_recovery/{summary_index}");
                            workflow_key(
                                actual
                                    .get("instance")
                                    .ok_or_else(|| invalid(field(&at, "instance")))?,
                                &expected.instance,
                                &field(&at, "instance"),
                            )?;
                            text(
                                actual.get("outcome"),
                                Some(match expected.outcome {
                                    fsl_replay_base::outcome::recording_vocabulary::ConformanceRecoveryOutcome::Untriggered => {
                                        "untriggered"
                                    }
                                    fsl_replay_base::outcome::recording_vocabulary::ConformanceRecoveryOutcome::Pending => "pending",
                                    fsl_replay_base::outcome::recording_vocabulary::ConformanceRecoveryOutcome::Recovered => {
                                        "recovered"
                                    }
                                    fsl_replay_base::outcome::recording_vocabulary::ConformanceRecoveryOutcome::PartiallyRecovered => {
                                        "partially-recovered"
                                    }
                                    fsl_replay_base::outcome::recording_vocabulary::ConformanceRecoveryOutcome::Unrecovered => {
                                        "unrecovered"
                                    }
                                }),
                                &field(&at, "outcome"),
                            )?;
                        }
                    }
                    _ => return Err(invalid(field(&at, "instance_recovery"))),
                }
            }
        }
        _ => return Err(invalid("/prefixes")),
    }
    Ok(())
}
