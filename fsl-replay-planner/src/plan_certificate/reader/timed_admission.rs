// SPDX-License-Identifier: AGPL-3.0-or-later
//! Check the selected timed plan forms under the checker's visit bound.

use filament_checked::model::temporal::{
    BinaryTemporal, CheckedInterval, CheckedTemporalClause, FormulaNode, TimeSourceKind,
    UnaryTemporal,
};
use fsl_eval::context::EvalContext;
use fsl_eval::automaton::{
    grow_policy_storage, Atom, AutomatonError, PolicyStateError, TimedClaim,
};

use super::admit_visit;
use crate::plan_certificate::RuleStop;

/// Admit one selected timed clause: its dense negation program, or for a
/// sampled clock only its shape. Formula and operand scans poll the caller's
/// route.
pub(super) fn admit_timed_policy(
    clause: &CheckedTemporalClause,
    clock: &TimeSourceKind,
    exec: &EvalContext<'_>,
) -> Result<Option<TimedClaim>, RuleStop> {
    match clock {
        TimeSourceKind::Dense => Ok(Some(
            TimedClaim::prepare_plan_negation(clause, exec.bounds(), exec.builder())
                .map_err(PolicyStateError::from)?,
        )),
        TimeSourceKind::Tick { .. } => {
            sampled_shape(clause, exec)?;
            Ok(None)
        }
    }
}

fn sampled_shape(
    clause: &CheckedTemporalClause,
    exec: &EvalContext<'_>,
) -> Result<(), RuleStop> {
    let nodes = clause.formula().nodes();
    let mut only_past = Vec::new();
    grow_policy_storage(&mut only_past, nodes.len(), exec)?;
    only_past.resize(nodes.len(), false);
    let mut atoms = 0;
    for (index, node) in nodes.iter().enumerate().rev() {
        admit_visit(exec)?;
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
        let mut past_operands = true;
        for child in node.operands() {
            admit_visit(exec)?;
            past_operands &= only_past[child.index()];
        }
        if past && !past_operands {
            return Err(AutomatonError::PastOverFuture.into());
        }
        only_past[index] = !future && past_operands;
    }
    Ok(())
}
