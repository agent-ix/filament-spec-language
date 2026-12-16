// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checker's own reading of an expansion's first undefined finding
//! (FR-1051-AC-2).
//!
//! The finding that counts is chosen by `fsl_eval::simulation::model`'s
//! `guard_stop`, the one classifier of an expansion's findings in the B-6
//! trusted base. Replay maps that choice to the undefined site it compares
//! with the counterexample's claim here, apart from the producer's writers.

use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{guard_stop, GuardSite, GuardStop, ModelFinding};
use fsl_eval::temporal::UndefinedCause;

use crate::model_check::counterexample::UndefinedLocus;

/// ADR-018 UE-6 and ADR-027 TS-4: the first finding of an expansion that
/// evaluated undefined: a contract conjunction with the transition its guard
/// was evaluated for, or a protocol step's constraint by its node. `None`
/// when no finding is undefined, a refused conjunction included.
pub(super) fn first_undefined(
    findings: &[ModelFinding],
) -> Option<(UndefinedLocus, Option<ModelTransition>, UndefinedCause)> {
    let Some(GuardStop::Undefined(site)) = guard_stop(findings) else {
        return None;
    };
    Some(match site {
        GuardSite::Contract(contract) => (
            UndefinedLocus::Contract(contract.clause),
            contract.guard_of,
            contract.cause,
        ),
        GuardSite::Protocol { node, cause } => (UndefinedLocus::Protocol(node), None, cause),
    })
}

#[cfg(test)]
mod tests {
    use filament_canonical::Limits;
    use filament_exact::Undefined;
    use fsl_eval::simulation::model::{ClauseOutcome, SharedClauseOutcome};
    use std::sync::Arc;

    use super::*;

    fn contract(clause: &str, evaluation: ClauseOutcome) -> ModelFinding {
        ModelFinding::ContractUndetermined {
            transition: ModelTransition::new(
                "\"inc\"".to_owned(),
                None,
                Vec::new(),
                Limits::new(1 << 16),
            )
            .expect("canonical identity"),
            candidate: None,
            clause: clause.to_owned(),
            evaluation: SharedClauseOutcome::from_shared(clause.to_owned(), Arc::new(evaluation)),
        }
    }

    /// Hand-derived: the first undefined finding in expansion order is named,
    /// a refused conjunction before it is passed over, a contract before a
    /// later protocol expression wins, and a refused finding alone names no
    /// undefined site.
    #[test]
    fn the_first_undefined_finding_in_expansion_order_is_the_site() {
        let undefined = |clause| {
            contract(
                clause,
                ClauseOutcome::KernelUndefined(Undefined::DivisionByZero),
            )
        };
        let refused = contract("R", ClauseOutcome::NotBoolean);
        let protocol = ModelFinding::ProtocolExpressionUndetermined {
            node: "n".to_owned(),
            evaluation: Arc::new(ClauseOutcome::KernelUndefined(Undefined::DivisionByZero)),
        };
        assert!(first_undefined(&[]).is_none());
        assert!(first_undefined(std::slice::from_ref(&refused)).is_none());
        let found = first_undefined(&[refused.clone(), undefined("U1"), undefined("U2")]);
        assert!(matches!(
            found,
            Some((UndefinedLocus::Contract(clause), Some(_), UndefinedCause::Kernel(_)))
                if clause == "U1"
        ));
        let found = first_undefined(&[protocol.clone(), undefined("U1")]);
        assert!(matches!(
            found,
            Some((UndefinedLocus::Protocol(node), None, UndefinedCause::Kernel(_))) if node == "n"
        ));
    }
}
