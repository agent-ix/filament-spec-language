// SPDX-License-Identifier: AGPL-3.0-or-later
//! The shared canonical body of a deterministic or randomized scheduler entry.

use super::timed::{charge_work, reserve_storage};
use super::*;
use crate::ProbabilisticSchedulerChoice;
use ix_trace_rs::implements;

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Randomized {
    #[serde(rename = "type")]
    pub(super) kind: String,
    pub(super) choices: Vec<Alternative>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Alternative {
    pub(super) choice: Box<serde_json::value::RawValue>,
    pub(super) probability: WireRational,
}

/// Read one bounded canonical action or exact randomized action body.
/// This checks syntax and probability mass, not enabledness or progress.
///
/// # Errors
/// Noncanonical or malformed syntax, scalar/work/storage limits, or cancellation.
#[implements(
    "FR-201-AC-81",
    "FR-201-AC-82",
    "FSpec-FR-412-AC-29",
    "FSpec-FR-412-AC-43",
    "FSpec-FR-413-AC-21"
)]
pub(crate) fn read_scheduler_choice(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    accounting: (&ProbabilityCheck<'_>, &mut u64),
) -> Result<ProbabilisticSchedulerChoice, ProbabilityDocumentError> {
    let meter = accounting.0;
    read_using(
        bytes,
        limits,
        cancel,
        accounting,
        move |bytes, _| match crate::ProductAction::parse(bytes, meter.bounds(), meter.storage()) {
            Ok(Ok(action)) => Ok(action),
            Ok(Err(_)) => Err(ProbabilityDocumentError::MalformedMember("policy")),
            Err(stop) => Err(meter.stop_error(stop)),
        },
    )
}

#[implements("FSpec-FR-412-AC-29")]
pub(super) fn read_using(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    accounting: (&ProbabilityCheck<'_>, &mut u64),
    action: impl Fn(
        &[u8],
        ProbabilityDocumentLimits,
    ) -> Result<crate::ProductAction, ProbabilityDocumentError>,
) -> Result<ProbabilisticSchedulerChoice, ProbabilityDocumentError> {
    let (meter, storage) = accounting;
    charge_work(meter, cancel, 1)?;
    reserve_storage(storage, bytes.len(), limits)?;
    let parsed = filament_canonical::read_bounded(bytes, limits.bytes, limits.storage_bytes)
        .map_err(|_| ProbabilityDocumentError::MalformedMember("policy"))?;
    if filament_canonical::to_vec(&parsed, filament_canonical::Limits::new(limits.bytes))
        .map_err(|_| ProbabilityDocumentError::MalformedMember("policy"))?
        != bytes
    {
        return Err(ProbabilityDocumentError::Noncanonical);
    }
    if !matches!(
        parsed.root().get("type").map(|node| node.node()),
        Some(filament_canonical::Node::String("randomized"))
    ) {
        return action(bytes, limits).map(ProbabilisticSchedulerChoice::Deterministic);
    }
    let wire: Randomized = serde_json::from_slice(bytes)
        .map_err(|_| ProbabilityDocumentError::MalformedMember("policy"))?;
    if wire.kind != "randomized" || wire.choices.len() < 2 {
        return Err(ProbabilityDocumentError::MalformedMember("policy"));
    }
    reserve_storage(
        storage,
        wire.choices
            .len()
            .saturating_mul(std::mem::size_of::<(crate::ProductAction, Rational)>()),
        limits,
    )?;
    let mut choices = Vec::with_capacity(wire.choices.len());
    let mut seen = std::collections::BTreeSet::new();
    let mut total = meter.integer(0)?;
    for row in wire.choices {
        charge_work(meter, cancel, 1)?;
        let action = action(row.choice.get().as_bytes(), limits)?;
        let weight = ratio(row.probability, limits.scalar_bits, meter, cancel)?;
        reserve_storage(
            storage,
            row.choice
                .get()
                .len()
                .saturating_add(std::mem::size_of::<Vec<u8>>()),
            limits,
        )?;
        if weight.is_zero()
            || weight.numerator().is_negative()
            || !seen.insert(row.choice.get().as_bytes().to_vec())
        {
            return Err(ProbabilityDocumentError::MalformedMember("policy"));
        }
        total = arithmetic(
            filament_exact::RationalArithmetic::Add(&total, &weight),
            meter,
            cancel,
        )?;
        check_scalar(&total, limits)?;
        choices.push((action, weight));
    }
    if total != meter.integer(1)? {
        return Err(ProbabilityDocumentError::MalformedMember("policy"));
    }
    poll(cancel)?;
    Ok(ProbabilisticSchedulerChoice::Randomized(choices))
}

/// Write the shared scheduler choice body, without accepting its policy.
///
/// # Errors
/// Invalid actions or probabilities, limits, or cancellation.
#[implements(
    "FR-201-AC-81",
    "FSpec-FR-412-AC-29",
    "FSpec-FR-412-AC-43",
    "FSpec-FR-413-AC-21"
)]
pub fn write_scheduler_choice(
    choice: &ProbabilisticSchedulerChoice,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let bytes = write_using(choice, limits, meter, |action, _| {
        action
            .to_bytes()
            .map_err(|_| ProbabilityDocumentError::MalformedMember("policy"))
    })?;
    read_scheduler_choice(&bytes, limits, cancel, (meter, &mut 0))?;
    Ok(bytes)
}

#[implements("FSpec-FR-412-AC-29")]
pub(super) fn write_using(
    choice: &ProbabilisticSchedulerChoice,
    limits: ProbabilityDocumentLimits,
    meter: &ProbabilityCheck<'_>,
    action_bytes: impl Fn(
        &crate::ProductAction,
        ProbabilityDocumentLimits,
    ) -> Result<Vec<u8>, ProbabilityDocumentError>,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    meter.poll()?;
    let bytes = match choice {
        ProbabilisticSchedulerChoice::Deterministic(action) => action_bytes(action, limits)?,
        ProbabilisticSchedulerChoice::Randomized(distribution) => {
            let mut choices = Vec::with_capacity(distribution.len());
            for (action, weight) in distribution {
                meter.poll()?;
                let action = action_bytes(action, limits)?;
                let action = String::from_utf8(action)
                    .map_err(|_| ProbabilityDocumentError::MalformedMember("policy"))?;
                choices.push(Alternative {
                    choice: serde_json::value::RawValue::from_string(action)
                        .map_err(|_| ProbabilityDocumentError::MalformedMember("policy"))?,
                    probability: WireRational {
                        numerator: meter.integer_text(weight.numerator())?.as_str().to_owned(),
                        denominator: meter
                            .integer_text(weight.denominator())?
                            .as_str()
                            .to_owned(),
                    },
                });
            }
            canonical(
                &Randomized {
                    kind: "randomized".to_owned(),
                    choices,
                },
                limits.bytes,
            )?
        }
    };
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-201-AC-81", "FR-201-AC-82", "FR-202-AC-3")]
    #[test]
    fn geometric_scheduler_body_is_closed_bounded_and_canonical() {
        let limits = super::super::tests::limits();
        let cancel = Cancel::new();
        let offered = crate::ProbabilisticSchedulerChoice::Randomized(vec![
            (
                crate::ProductAction::IdleDelay,
                Rational::new(3_i64.into(), 4_i64.into()).unwrap(),
            ),
            (
                crate::ProductAction::IdleObserve,
                Rational::new(1_i64.into(), 4_i64.into()).unwrap(),
            ),
        ]);
        let bytes = write_scheduler_choice(&offered, limits, &cancel).unwrap();
        let read = |bytes: &[u8], limits: ProbabilityDocumentLimits, cancel: &Cancel| {
            let bounds = ProbabilityBounds::new(&limits, cancel);
            let meter = ProbabilityCheck::start(&bounds);
            read_scheduler_choice(bytes, limits, cancel, (&meter, &mut 0))
        };
        assert_eq!(read(&bytes, limits, &cancel).unwrap(), offered);
        let mut unknown: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        unknown["untrusted"] = serde_json::json!(true);
        let unknown = canonical(&unknown, limits.bytes).unwrap();
        assert!(matches!(
            read(&unknown, limits, &cancel),
            Err(ProbabilityDocumentError::MalformedMember("policy"))
        ));
        let mut wrong_mass: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        wrong_mass["choices"][1]["probability"]["numerator"] = serde_json::json!("3");
        let wrong_mass = canonical(&wrong_mass, limits.bytes).unwrap();
        assert!(matches!(
            read(&wrong_mass, limits, &cancel),
            Err(ProbabilityDocumentError::MalformedMember("policy"))
        ));
        let tight = ProbabilityDocumentLimits {
            storage_bytes: 0,
            ..limits
        };
        assert!(matches!(
            read(&bytes, tight, &cancel),
            Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes,
                ..
            })
        ));
        let cancelled = Cancel::new();
        cancelled.cancel(filament_exact::CancelCause::Requested);
        assert!(matches!(
            read(&bytes, limits, &cancelled),
            Err(ProbabilityDocumentError::Cancelled(
                filament_exact::CancelCause::Requested
            ))
        ));
    }
}
