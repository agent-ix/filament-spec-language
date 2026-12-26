// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrow the admitted clock; retain its exact IR rational only after payment.

use filament_contract_model::{
    CheckedMonitorClock, CheckedPackageV2, CheckedRational, CheckedTerm, LiteralKind,
};
use filament_observation::authority::progress;

use super::{admission::SelectionBudget, PlanAuthorityRefusal, ProgressSelectionRefusalCode};

pub(super) fn checked_period(
    package: &CheckedPackageV2,
    clock: CheckedMonitorClock<'_>,
    row: &progress::AssociationRow,
    selection_budget: &mut SelectionBudget<'_>,
) -> Result<Option<CheckedRational>, PlanAuthorityRefusal> {
    // emit_plan_root retains the same combined CheckedUnit passed to
    // emit. CheckedTimedModel::from_checked_time_source writes this
    // source's numerator/denominator directly into the period literal; the
    // monitor writer only rekeys references and generated record fields.
    // PlanRoot's private source/emission fields cannot be replaced. The
    // caller reached this clock through that emission's exact original
    // claim, so these canonical components are the original checked period,
    // without formatting or copying the kernel integer to compare it again.
    let CheckedMonitorClock::ModelTime { source, .. } = clock else {
        return Err(PlanAuthorityRefusal::FinalEmission);
    };
    selection_budget.poll()?;
    let Some(CheckedTerm::Aggregate { members, .. }) = package.term(source) else {
        return Err(PlanAuthorityRefusal::FinalEmission);
    };
    // The strict reader admitted the closed dense/tick member order. Inspect
    // that actual term without constructing a second wire model or literal reader.
    selection_budget.poll()?;
    let Some(CheckedTerm::Binding { value: kind, .. }) = members.first() else {
        return Err(PlanAuthorityRefusal::FinalEmission);
    };
    selection_budget.poll()?;
    let CheckedTerm::Literal {
        value_kind: LiteralKind::Text,
        value,
        ..
    } = kind.as_ref()
    else {
        return Err(PlanAuthorityRefusal::FinalEmission);
    };
    let kind = value.as_str().ok_or(PlanAuthorityRefusal::FinalEmission)?;
    match &row.source {
        progress::TimeSource::Dense if selection_budget.text(kind, "dense")? => Ok(None),
        progress::TimeSource::Tick {
            period_numerator,
            period_denominator,
            ..
        } if selection_budget.text(kind, "tick")? => {
            selection_budget.poll()?;
            let Some(CheckedTerm::Binding { value, .. }) = members.get(4) else {
                return Err(PlanAuthorityRefusal::FinalEmission);
            };
            selection_budget.poll()?;
            let CheckedTerm::Literal {
                value_kind: LiteralKind::Rational,
                value,
                ..
            } = value.as_ref()
            else {
                return Err(PlanAuthorityRefusal::FinalEmission);
            };
            let text = value.as_str().ok_or(PlanAuthorityRefusal::FinalEmission)?;
            let mut bytes = text.bytes();
            let mut offset = 0;
            let slash = loop {
                selection_budget.poll()?;
                match bytes.next() {
                    Some(b'/') => break Some(offset),
                    Some(_) => offset += 1,
                    None => break None,
                }
            };
            // An absent denominator is exactly the admitted IR rational grammar.
            let (numerator, denominator) =
                slash.map_or((text, "1"), |at| (&text[..at], &text[at + 1..]));
            if !selection_budget.text(numerator, period_numerator)?
                || !selection_budget.text(denominator, period_denominator)?
            {
                return Err(ProgressSelectionRefusalCode::TimeSource.into());
            }
            copy_period(numerator, denominator, selection_budget).map(Some)
        }
        _ => Err(ProgressSelectionRefusalCode::TimeSource.into()),
    }
}

fn copy_period(
    numerator: &str,
    denominator: &str,
    selection_budget: &mut SelectionBudget<'_>,
) -> Result<CheckedRational, PlanAuthorityRefusal> {
    // The two owned components' copied bytes are reserved before either
    // allocation or copy.
    selection_budget.storage(numerator.len().saturating_add(denominator.len()))?;
    Ok(CheckedRational {
        numerator: numerator.into(),
        denominator: denominator.into(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{StorageBudget, StorageClass};
    use ix_trace_rs::trace;

    #[test]
    #[trace("TC-1081", "FR-251-AC-50")]
    fn exact_ir_period_copy_is_paid_before_both_owned_components() {
        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        let copy = |bound: u64| {
            let owner = StorageBudget::new(StorageClass::Workspace, bound);
            let mut selection_budget = SelectionBudget::new(exec.bounds(), &owner);
            let value = copy_period("3", "2", &mut selection_budget);
            let live = owner.live();
            (value, live)
        };
        let (value, live) = copy(2);
        let value: CheckedRational = value.unwrap();
        assert_eq!(value.numerator.as_ref(), "3");
        assert_eq!(value.denominator.as_ref(), "2");
        assert_eq!(live, 2);
        let (short, live) = copy(1);
        assert!(matches!(
            short,
            Err(PlanAuthorityRefusal::Stopped(_))
        ));
        assert_eq!(live, 0);
    }
}
