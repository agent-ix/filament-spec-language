// SPDX-License-Identifier: AGPL-3.0-or-later
//! The existing General envelope in its exact conditional-reset proof role.

use super::super::super::long_run::LongRunResetAction;
use super::super::super::scheduler_choice::{Alternative, Randomized};
use super::*;

#[derive(Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "lowercase", deny_unknown_fields)]
enum ResetChoice {
    Reset,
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
    let mut meter = limits.accounting_meter(cancel);
    read_reset_with_budget(bytes, root_count, limits, cancel, &mut meter, &mut 0)
}

pub(in super::super::super) fn read_reset_with_budget(
    bytes: &[u8],
    root_count: usize,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &mut Meter,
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

fn atom(
    bytes: &[u8],
    cx: &mut Context<'_>,
) -> Result<LongRunResetAction, ProbabilityDocumentError> {
    cx.work(bytes.len())?;
    if serde_json::from_slice::<ResetChoice>(bytes).is_ok() {
        return Ok(LongRunResetAction::Reset);
    }
    let action = ProductAction::parse(bytes)
        .map_err(|_| ProbabilityDocumentError::MalformedMember("policy"))?;
    admit_action(&action, cx)?;
    Ok(LongRunResetAction::Action(action))
}

#[implements("FSpec-FR-725-AC-15")]
pub(super) fn read_choice(
    bytes: &[u8],
    cx: &mut Context<'_>,
) -> Result<LongRunPolicyChoice, ProbabilityDocumentError> {
    cx.work(bytes.len())?;
    if bytes.first() == Some(&b'[') || serde_json::from_slice::<ResetChoice>(bytes).is_ok() {
        let action = atom(bytes, cx)?;
        return Ok(match action {
            LongRunResetAction::Action(action) => LongRunPolicyChoice::Deterministic(action),
            LongRunResetAction::Reset => LongRunPolicyChoice::Reset,
        });
    }
    let wire: Randomized = serde_json::from_slice(bytes)
        .map_err(|_| ProbabilityDocumentError::MalformedMember("policy"))?;
    if !cx.reset_fair || wire.kind != "randomized" || wire.choices.len() < 2 {
        return Err(ProbabilityDocumentError::MalformedMember("policy"));
    }
    cx.rows(wire.choices.len())?;
    cx.reserve(wire.choices.len().saturating_mul(256))?;
    let mut seen = std::collections::BTreeSet::new();
    let mut total = super::super::super::rational(0);
    let mut choices = Vec::with_capacity(wire.choices.len());
    for row in wire.choices {
        let action = atom(row.choice.get().as_bytes(), cx)?;
        let probability = cx.value(row.probability, true)?;
        cx.reserve(row.choice.get().len())?;
        if probability <= super::super::super::rational(0)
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
    if total != super::super::super::rational(1) {
        return Err(ProbabilityDocumentError::MalformedMember("policy"));
    }
    if choices
        .iter()
        .any(|(action, _)| matches!(action, LongRunResetAction::Reset))
    {
        Ok(LongRunPolicyChoice::RandomizedReset(choices))
    } else {
        let ordinary = choices
            .into_iter()
            .map(|(action, probability)| match action {
                LongRunResetAction::Action(action) => Ok((action, probability)),
                LongRunResetAction::Reset => {
                    Err(ProbabilityDocumentError::MalformedMember("policy"))
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(LongRunPolicyChoice::Randomized(ordinary))
    }
}

fn raw(bytes: Vec<u8>) -> Result<Box<RawValue>, ProbabilityDocumentError> {
    let text = String::from_utf8(bytes)
        .map_err(|_| ProbabilityDocumentError::MalformedMember("policy"))?;
    RawValue::from_string(text).map_err(|_| ProbabilityDocumentError::MalformedMember("policy"))
}

#[implements("FSpec-FR-725-AC-15")]
fn atom_bytes(
    action: &LongRunResetAction,
    cx: &mut Context<'_>,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    match action {
        LongRunResetAction::Reset => canonical(&ResetChoice::Reset, cx.limits.bytes),
        LongRunResetAction::Action(action) => {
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
    cx: &mut Context<'_>,
) -> Result<Vec<long_run::WirePolicy>, ProbabilityDocumentError> {
    cx.rows(rows.len())?;
    let mut result = Vec::with_capacity(rows.len());
    for row in rows {
        cx.work(1)?;
        let bytes = match &row.choice {
            LongRunPolicyChoice::Reset => canonical(&ResetChoice::Reset, cx.limits.bytes)?,
            LongRunPolicyChoice::RandomizedReset(distribution) => {
                if !distribution
                    .iter()
                    .any(|(action, _)| matches!(action, LongRunResetAction::Reset))
                {
                    return Err(ProbabilityDocumentError::MalformedMember("policy"));
                }
                cx.rows(distribution.len())?;
                cx.reserve(distribution.len().saturating_mul(256))?;
                let mut choices = Vec::with_capacity(distribution.len());
                for (action, probability) in distribution {
                    choices.push(Alternative {
                        choice: raw(atom_bytes(action, cx)?)?,
                        probability: wire_ratio(probability),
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
            LongRunPolicyChoice::Deterministic(action) => {
                admit_action(action, cx)?;
                crate::ProbabilisticSchedulerChoice::Deterministic(action.clone())
                    .to_bytes(cx.limits, cx.cancel)?
            }
            LongRunPolicyChoice::Randomized(distribution) => {
                for (action, _) in distribution {
                    admit_action(action, cx)?;
                }
                crate::ProbabilisticSchedulerChoice::Randomized(distribution.clone())
                    .to_bytes(cx.limits, cx.cancel)?
            }
        };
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
    use ix_trace_rs::trace;

    #[trace("FSpec-FR-412-AC-43", "FSpec-FR-725-AC-15")]
    #[test]
    fn fair_reset_policy_keeps_ordinary_and_reset_mixtures_distinct() {
        let limits = crate::probability_certificate::document::tests::limits();
        let cancel = Cancel::new();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut cx = Context {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
            reset_roots: Some(1),
            reset_fair: true,
        };
        let half = filament_exact::Rational::new(1_u64.into(), 2_u64.into()).unwrap();
        for choice in [
            LongRunPolicyChoice::Randomized(vec![
                (ProductAction::IdleDelay, half.clone()),
                (ProductAction::IdleObserve, half.clone()),
            ]),
            LongRunPolicyChoice::RandomizedReset(vec![
                (LongRunResetAction::Reset, half.clone()),
                (LongRunResetAction::Action(ProductAction::IdleDelay), half),
            ]),
        ] {
            let rows = vec![LongRunPolicyRow {
                state: ProbabilityProductKey::from_canonical_bytes(b"[]".to_vec()),
                choice: choice.clone(),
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
            cx.reset_fair = true;
        }
    }

    #[trace("FR-920-AC-12", "FSpec-FR-725-AC-13", "FSpec-FR-725-AC-15")]
    #[test]
    fn general_roles_refuse_ordinary_reset_action_aliases() {
        let limits = crate::probability_certificate::document::tests::limits();
        let cancel = Cancel::new();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut cx = Context {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
            reset_roots: Some(1),
            reset_fair: true,
        };
        let half = filament_exact::Rational::new(1_u64.into(), 2_u64.into()).unwrap();
        for choice in [
            LongRunPolicyChoice::Deterministic(ProductAction::Reset),
            LongRunPolicyChoice::Randomized(vec![
                (ProductAction::Reset, half.clone()),
                (ProductAction::IdleObserve, half.clone()),
            ]),
            LongRunPolicyChoice::RandomizedReset(vec![
                (LongRunResetAction::Reset, half.clone()),
                (LongRunResetAction::Action(ProductAction::Reset), half),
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
            assert!(matches!(
                wire_policy(&rows, &mut cx),
                Err(ProbabilityDocumentError::MalformedMember("policy"))
            ));
        }
    }
}
