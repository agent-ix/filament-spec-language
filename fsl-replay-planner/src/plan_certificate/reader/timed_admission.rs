// SPDX-License-Identifier: AGPL-3.0-or-later
//! Check the selected timed plan forms under the existing model allowance.

use filament_checked::model::temporal::{
    BinaryTemporal, CheckedInterval, CheckedTemporalClause, FormulaNode, TimeSourceKind,
    UnaryTemporal,
};
use filament_exact::{Charge, ChargePoint, Meter};
use fsl_eval::automaton::{
    grow_policy_storage, Atom, AutomatonError, PolicyStateError, TimedClaim,
};

use crate::plan_certificate::RuleStop;

pub(super) fn admit_timed_policy(
    clause: &CheckedTemporalClause,
    clock: &TimeSourceKind,
    meter: &mut Meter,
) -> Result<Option<TimedClaim>, RuleStop> {
    match clock {
        TimeSourceKind::Dense => Ok(Some(
            TimedClaim::prepare_plan_negation(clause, meter).map_err(PolicyStateError::from)?,
        )),
        TimeSourceKind::Tick { .. } => {
            sampled_shape(clause, meter)?;
            Ok(None)
        }
    }
}

fn sampled_shape(clause: &CheckedTemporalClause, meter: &mut Meter) -> Result<(), RuleStop> {
    let nodes = clause.formula().nodes();
    let mut only_past = Vec::new();
    grow_policy_storage(&mut only_past, nodes.len(), meter)?;
    meter
        .charge(
            Charge::new(ChargePoint::ModelCandidate)
                .work(filament_exact::Integer::from(nodes.len())),
        )
        .map_err(PolicyStateError::Accounting)?;
    only_past.resize(nodes.len(), false);
    let mut atoms = 0;
    for (index, node) in nodes.iter().enumerate().rev() {
        meter
            .charge(Charge::new(ChargePoint::TemporalVisit))
            .map_err(PolicyStateError::Accounting)?;
        let (future, past, interval) = match node {
            FormulaNode::Holds => {
                Atom::new(atoms)?;
                atoms += 1;
                (false, false, None)
            }
            FormulaNode::Aggregate => {
                return Err(AutomatonError::ProfileNotTranslated {
                    profile: clause.profile(),
                }
                .into())
            }
            FormulaNode::Unary {
                operator, interval, ..
            } => {
                let future = matches!(operator, UnaryTemporal::Eventually | UnaryTemporal::Always);
                (future, !future, interval.as_ref())
            }
            FormulaNode::Binary {
                operator, interval, ..
            } => {
                let future = matches!(operator, BinaryTemporal::Until | BinaryTemporal::Release);
                (future, !future, interval.as_ref())
            }
            _ => (false, false, None),
        };
        if matches!(interval, Some(CheckedInterval::Steps(_))) {
            return Err(AutomatonError::ProfileNotTranslated {
                profile: clause.profile(),
            }
            .into());
        }
        let past_operands = node.operands().all(|child| only_past[child.index()]);
        if past && !past_operands {
            return Err(AutomatonError::PastOverFuture.into());
        }
        only_past[index] = !future && past_operands;
    }
    Ok(())
}
