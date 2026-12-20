// SPDX-License-Identifier: AGPL-3.0-or-later
//! The existing General envelope in its exact conditional-reset proof role.

use super::super::super::scheduler_choice::{read_scheduler_choice, Alternative, Randomized};
use super::*;
use crate::probability_certificate::{ProbabilityBounds, ProbabilityCheck};

#[derive(Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "lowercase", deny_unknown_fields)]
enum ResetChoice {
    Reset,
}

#[implements("FSpec-FR-725-AC-15")]
fn is_reset_choice(bytes: &[u8]) -> bool {
    bytes.first() == Some(&b'{') && serde_json::from_slice::<ResetChoice>(bytes).is_ok()
}

pub(super) fn at_member(
    error: ProbabilityDocumentError,
    member: &'static str,
) -> ProbabilityDocumentError {
    match error {
        ProbabilityDocumentError::Malformed
        | ProbabilityDocumentError::Unsupported
        | ProbabilityDocumentError::Noncanonical => {
            ProbabilityDocumentError::MalformedMember(member)
        }
        other => other,
    }
}

#[implements("FSpec-FR-725-AC-15")]
pub(super) fn check_members<O, V, R, P, C>(
    wire: &Envelope<O, V, R, P, C>,
) -> Result<(), ProbabilityDocumentError> {
    if wire.kind != "exact" {
        return Err(ProbabilityDocumentError::MalformedMember("kind"));
    }
    for (present, member) in [
        (wire.ranking.is_some(), "ranking"),
        (wire.policy.is_some(), "policy"),
    ] {
        if !present {
            return Err(ProbabilityDocumentError::MissingMember(member));
        }
    }
    for (present, member) in [
        (wire.components.is_some(), "components"),
        (wire.realization.is_some(), "realization"),
        (wire.conditional.is_some(), "conditional"),
    ] {
        if present {
            return Err(ProbabilityDocumentError::MalformedMember(member));
        }
    }
    Ok(())
}

/// Read an exact General reset part under its original number of initial roots.
/// This admits the wire role; reconstruction and numerical validation remain independent.
#[implements(
    "FR-196-AC-18",
    "FSpec-FR-412-AC-40",
    "FSpec-FR-412-AC-41",
    "FSpec-FR-725-AC-15"
)]
pub fn read_general_long_run_reset_probability_certificate(
    bytes: &[u8],
    root_count: usize,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<GeneralLongRunDocument, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    read_reset_with_budget(bytes, root_count, limits, cancel, meter, &mut 0)
}

pub(in super::super::super) fn read_reset_with_budget(
    bytes: &[u8],
    root_count: usize,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<GeneralLongRunDocument, ProbabilityDocumentError> {
    if root_count == 0 {
        return Err(ProbabilityDocumentError::MalformedMember("values"));
    }
    read_role(
        bytes,
        limits,
        cancel,
        meter,
        storage,
        Some(root_count),
        |_, _, _, _, _| Ok(()),
    )
}

/// Write an exact General reset part using the same typed envelope as its reader.
#[implements(
    "FR-196-AC-18",
    "FSpec-FR-412-AC-35",
    "FSpec-FR-412-AC-41",
    "FSpec-FR-725-AC-15"
)]
pub fn write_general_long_run_reset_probability_certificate(
    document: &GeneralLongRunDocument,
    root_count: usize,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    if root_count == 0 {
        return Err(ProbabilityDocumentError::MalformedMember("values"));
    }
    write_role(document, limits, cancel, Some(root_count))
}

#[implements("FSpec-FR-725-AC-15")]
fn atom(bytes: &[u8], cx: &mut Context<'_, '_>) -> Result<ProductAction, ProbabilityDocumentError> {
    cx.work(bytes.len())?;
    if is_reset_choice(bytes) {
        return Ok(ProductAction::Reset);
    }
    let action = match read_scheduler_choice(bytes, cx.limits, cx.cancel, (cx.meter, cx.storage))
        .map_err(|error| at_member(error, "policy"))?
    {
        crate::ProbabilisticSchedulerChoice::Deterministic(action) => action,
        crate::ProbabilisticSchedulerChoice::Randomized(_) => {
            return Err(ProbabilityDocumentError::MalformedMember("policy"));
        }
    };
    admit_action(&action, cx)?;
    Ok(action)
}

#[implements("FSpec-FR-725-AC-15")]
pub(super) fn read_choice(
    bytes: &[u8],
    cx: &mut Context<'_, '_>,
) -> Result<LongRunPolicyChoice, ProbabilityDocumentError> {
    cx.work(bytes.len())?;
    if bytes.first() == Some(&b'[') || is_reset_choice(bytes) {
        let action = atom(bytes, cx)?;
        return Ok(LongRunPolicyChoice::Deterministic(action));
    }
    let wire: Randomized = serde_json::from_slice(bytes)
        .map_err(|_| ProbabilityDocumentError::MalformedMember("policy"))?;
    if !cx.reset_fair || wire.kind != "randomized" || wire.choices.len() < 2 {
        return Err(ProbabilityDocumentError::MalformedMember("policy"));
    }
    cx.rows(wire.choices.len())?;
    cx.reserve(wire.choices.len().saturating_mul(256))?;
    let mut seen = std::collections::BTreeSet::new();
    let mut total = cx.meter.integer(0)?;
    let mut choices = Vec::with_capacity(wire.choices.len());
    for row in wire.choices {
        let action = atom(row.choice.get().as_bytes(), cx)?;
        let probability = cx.value(row.probability, true)?;
        cx.reserve(row.choice.get().len())?;
        if !crate::probability_certificate::positive(&probability)
            || !seen.insert(row.choice.get().as_bytes().to_vec())
        {
            return Err(ProbabilityDocumentError::MalformedMember("policy"));
        }
        total = super::super::super::arithmetic(
            filament_exact::RationalArithmetic::Add(&total, &probability),
            cx.meter,
            cx.cancel,
        )?;
        check_scalar(&total, cx.limits)?;
        choices.push((action, probability));
    }
    if total != cx.meter.integer(1)? {
        return Err(ProbabilityDocumentError::MalformedMember("policy"));
    }
    Ok(LongRunPolicyChoice::Randomized(choices))
}

fn raw(bytes: Vec<u8>) -> Result<Box<RawValue>, ProbabilityDocumentError> {
    let text = String::from_utf8(bytes)
        .map_err(|_| ProbabilityDocumentError::MalformedMember("policy"))?;
    RawValue::from_string(text).map_err(|_| ProbabilityDocumentError::MalformedMember("policy"))
}

#[implements("FSpec-FR-725-AC-15")]
fn atom_bytes(
    action: &ProductAction,
    cx: &mut Context<'_, '_>,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    match action {
        ProductAction::Reset => canonical(&ResetChoice::Reset, cx.limits.bytes),
        action => {
            admit_action(action, cx)?;
            action
                .to_bytes()
                .map_err(|_| ProbabilityDocumentError::MalformedMember("policy"))
        }
    }
}

#[implements("FSpec-FR-725-AC-15")]
pub(super) fn wire_policy(
    rows: &[LongRunPolicyRow],
    cx: &mut Context<'_, '_>,
) -> Result<Vec<long_run::WirePolicy>, ProbabilityDocumentError> {
    cx.rows(rows.len())?;
    let mut result = Vec::with_capacity(rows.len());
    for row in rows {
        cx.work(1)?;
        let bytes = match &row.choice {
            LongRunPolicyChoice::Deterministic(action) => atom_bytes(action, cx)?,
            LongRunPolicyChoice::Randomized(distribution) => {
                cx.rows(distribution.len())?;
                cx.reserve(distribution.len().saturating_mul(256))?;
                let mut choices = Vec::with_capacity(distribution.len());
                for (action, probability) in distribution {
                    choices.push(Alternative {
                        choice: raw(atom_bytes(action, cx)?)?,
                        probability: wire_ratio(probability, cx.meter)?,
                    });
                }
                canonical(
                    &Randomized {
                        kind: "randomized".into(),
                        choices,
                    },
                    cx.limits.bytes,
                )?
            }
        };
        if matches!(row.choice, LongRunPolicyChoice::Randomized(_)) {
            read_choice(&bytes, cx)?;
        }
        cx.reserve(bytes.len())?;
        result.push(long_run::WirePolicy {
            state: URL_SAFE_NO_PAD.encode(row.state.as_bytes()),
            choice: raw(bytes)?,
        });
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    #[trace("FR-921-AC-33", "FSpec-FR-725-AC-15")]
    #[test]
    fn non_reset_actions_keep_the_original_canonical_storage_ledger() {
        let limits = crate::probability_certificate::document::tests::limits();
        let cancel = Cancel::new();
        let bytes = ProductAction::IdleDelay.to_bytes().unwrap();
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 11;
        let mut cx = Context {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
            reset_roots: Some(1),
            reset_fair: true,
        };
        cx.work(7).unwrap();
        for index in 1..=2 {
            assert_eq!(atom(&bytes, &mut cx).unwrap(), ProductAction::IdleDelay);
            assert_eq!(*cx.storage, 11 + index * bytes.len() as u64);
        }
        let noncanonical = format!(" {}", std::str::from_utf8(&bytes).unwrap());
        assert!(matches!(
            atom(noncanonical.as_bytes(), &mut cx),
            Err(ProbabilityDocumentError::MalformedMember("policy"))
        ));
    }

    #[trace("FR-921-AC-33", "FSpec-FR-725-AC-15", "FR-276-AC-7")]
    #[test]
    fn non_reset_actions_preserve_original_denials_and_cancellation_prefixes() {
        let bytes = ProductAction::IdleDelay.to_bytes().unwrap();
        for storage_denial in [false, true] {
            let mut limits = crate::probability_certificate::document::tests::limits();
            if storage_denial {
                limits.storage_bytes = 11 + bytes.len() as u64 - 1;
            } else {
                limits.state_edge_visits = 7 + bytes.len() as u64;
            }
            let cancel = Cancel::new();
            let own_bounds = ProbabilityBounds::new(&limits, &cancel);
            let own_check = ProbabilityCheck::start(&own_bounds);
            let meter = &own_check;
            let mut storage = 11;
            let mut cx = Context {
                limits,
                cancel: &cancel,
                meter,
                storage: &mut storage,
                reset_roots: Some(1),
                reset_fair: true,
            };
            cx.work(7).unwrap();
            let error = atom(&bytes, &mut cx).unwrap_err();
            if storage_denial {
                assert!(
                    matches!(
                        error,
                        ProbabilityDocumentError::Limit {
                            limit: ProbabilityDocumentLimit::StorageBytes,
                            ..
                        }
                    ),
                    "{error:?}"
                );
            } else {
                assert!(
                    matches!(error, ProbabilityDocumentError::Stopped(_)),
                    "{error:?}"
                );
            }
            assert_eq!(*cx.storage, 11);
        }
        for cause in [
            filament_exact::CancelCause::Requested,
            filament_exact::CancelCause::Deadline,
        ] {
            let limits = crate::probability_certificate::document::tests::limits();
            let cancel = Cancel::new();
            let own_bounds = ProbabilityBounds::new(&limits, &cancel);
            let own_check = ProbabilityCheck::start(&own_bounds);
            let meter = &own_check;
            let mut storage = 11;
            let mut cx = Context {
                limits,
                cancel: &cancel,
                meter,
                storage: &mut storage,
                reset_roots: Some(1),
                reset_fair: true,
            };
            cx.work(7).unwrap();
            cancel.cancel(cause);
            assert!(
                matches!(atom(&bytes, &mut cx), Err(ProbabilityDocumentError::Cancelled(actual)) if actual == cause)
            );
            assert_eq!(*cx.storage, 11);
            assert_eq!(cancel.tripped(), Some(cause));
        }
    }

    #[trace("FSpec-FR-412-AC-43", "FSpec-FR-725-AC-15")]
    #[test]
    fn fair_reset_policy_round_trips_original_and_reset_action_support() {
        let limits = crate::probability_certificate::document::tests::limits();
        let cancel = Cancel::new();
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let mut cx = Context {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
            reset_roots: Some(1),
            reset_fair: true,
        };
        let half = fsl_replay_base::test_support::fixture_rational(1, 2);
        for choice in [
            LongRunPolicyChoice::Randomized(vec![
                (ProductAction::IdleDelay, half.fixture_copy()),
                (ProductAction::IdleObserve, half.fixture_copy()),
            ]),
            LongRunPolicyChoice::Randomized(vec![
                (ProductAction::Reset, half.fixture_copy()),
                (ProductAction::IdleDelay, half.fixture_copy()),
            ]),
        ] {
            let rows = vec![LongRunPolicyRow {
                state: ProbabilityProductKey::from_canonical_bytes(b"[]".to_vec()),
                choice: crate::probability_certificate::document::long_run::copy_choice(
                    &choice, meter,
                )
                .unwrap(),
            }];
            let wire = wire_policy(&rows, &mut cx).unwrap();
            assert_eq!(
                read_choice(wire[0].choice.get().as_bytes(), &mut cx).unwrap(),
                choice
            );
            cx.reset_fair = false;
            assert!(matches!(
                read_choice(wire[0].choice.get().as_bytes(), &mut cx),
                Err(ProbabilityDocumentError::MalformedMember("policy"))
            ));
            assert!(matches!(
                wire_policy(&rows, &mut cx),
                Err(ProbabilityDocumentError::MalformedMember("policy"))
            ));
            cx.reset_fair = true;
        }
    }

    #[trace("FR-920-AC-12", "FSpec-FR-725-AC-13", "FSpec-FR-725-AC-15")]
    #[test]
    fn general_roles_refuse_ordinary_reset_action_aliases() {
        let limits = crate::probability_certificate::document::tests::limits();
        let cancel = Cancel::new();
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let mut cx = Context {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
            reset_roots: Some(1),
            reset_fair: true,
        };
        let half = fsl_replay_base::test_support::fixture_rational(1, 2);
        for choice in [
            LongRunPolicyChoice::Deterministic(ProductAction::Reset),
            LongRunPolicyChoice::Randomized(vec![
                (ProductAction::Reset, half.fixture_copy()),
                (ProductAction::IdleObserve, half.fixture_copy()),
            ]),
        ] {
            let rows = [LongRunPolicyRow {
                state: ProbabilityProductKey::from_canonical_bytes(b"[]".to_vec()),
                choice,
            }];
            assert!(matches!(
                super::super::wire_policy(&rows, &mut cx),
                Err(ProbabilityDocumentError::MalformedMember("policy"))
            ));
            let wire = wire_policy(&rows, &mut cx).unwrap();
            assert_eq!(
                read_choice(wire[0].choice.get().as_bytes(), &mut cx).unwrap(),
                rows[0].choice
            );
            let source_alias = ProductAction::Reset.to_bytes().unwrap();
            assert!(matches!(
                read_choice(&source_alias, &mut cx),
                Err(ProbabilityDocumentError::MalformedMember("policy"))
            ));
            let mut value: serde_json::Value = serde_json::from_str(wire[0].choice.get()).unwrap();
            if value["type"] == "randomized" {
                value["choices"][0]["choice"] = serde_json::json!(["reset"]);
                let alias = canonical(&value, limits.bytes).unwrap();
                assert!(matches!(
                    read_choice(&alias, &mut cx),
                    Err(ProbabilityDocumentError::MalformedMember("policy"))
                ));
            } else {
                assert_eq!(value, serde_json::json!({"type":"reset"}));
            }
        }
    }
}
