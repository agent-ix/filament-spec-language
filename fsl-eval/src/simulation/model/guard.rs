// SPDX-License-Identifier: AGPL-3.0-or-later
//! The one classifier of an expansion's findings into undefined, refused or
//! defined (ADR-018 UE-6 over V-6, ADR-023 HV-8).
//!
//! A contract conjunction or a protocol expression that evaluated undefined
//! refutes; one that was refused leaves the successors unknown and is
//! undecided. Undefined takes precedence over refused wherever both occur.
//! Every route that reads an expansion's findings reads them through
//! [`guard_stop`], so the precedence is written once. The module is inside
//! the FR-1051 B-6 trusted base (`fsl_eval::simulation::model`): a producer
//! and a checker may both name it.

use ix_trace_rs::implements;

use super::{ModelFinding, UndefinedContract};
use crate::temporal::UndefinedCause;

/// The first undefined finding of an expansion.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum GuardSite {
    /// A contract conjunction with no value, with its clause, the transition
    /// it guards (a precondition) and its cause.
    Contract(UndefinedContract),
    /// A protocol step's expression with no value (ADR-027 TS-4).
    Protocol {
        /// The node's static declaration path.
        node: String,
        /// The undefined value's cause.
        cause: UndefinedCause,
    },
}

impl ModelFinding {
    /// Whether this finding leaves the expanded state's successors unknown: a
    /// contract clause or a protocol expression that could not be decided. A
    /// reader of the successor list neither proves over it nor treats the
    /// state as terminal.
    #[must_use]
    pub fn leaves_successors_undecided(&self) -> bool {
        matches!(
            self,
            Self::ContractUndetermined { .. } | Self::ProtocolExpressionUndetermined { .. }
        )
    }
}

/// How an expansion's findings stop a reader.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum GuardStop {
    /// A conjunction or expression has no value: the route refutes (UE-6).
    Undefined(GuardSite),
    /// A conjunction was refused and none is undefined: the successors are
    /// unknown and the route is undecided (V-6).
    Refused,
}

/// The first finding, in the order the expansion records them, that
/// evaluated undefined (a contract conjunction first within a finding, then
/// a protocol expression); else [`GuardStop::Refused`] when any finding is a
/// refused conjunction or expression; else `None`.
#[implements("FR-187-AC-7", "FR-187-AC-8")]
pub fn guard_stop(findings: &[ModelFinding]) -> Option<GuardStop> {
    let undefined = findings.iter().find_map(|finding| {
        if let Some(contract) = finding.undefined_contract() {
            return Some(GuardSite::Contract(contract));
        }
        finding
            .undefined_protocol_expression()
            .map(|(node, cause)| GuardSite::Protocol { node, cause })
    });
    match undefined {
        Some(site) => Some(GuardStop::Undefined(site)),
        None => findings
            .iter()
            .any(ModelFinding::is_refused_contract)
            .then_some(GuardStop::Refused),
    }
}

#[cfg(test)]
mod tests {
    use filament_canonical::Limits;
    use filament_exact::Undefined;
    use filament_semantic_value::model_transition::ModelTransition;

    use ix_trace_rs::trace;

    use super::*;
    use crate::simulation::model::{ClauseOutcome, SharedClauseOutcome};

    fn transition() -> ModelTransition {
        ModelTransition::new("\"inc\"".to_owned(), None, Vec::new(), Limits::new(1 << 16))
            .expect("canonical identity")
    }

    fn contract(clause: &str, evaluation: ClauseOutcome) -> ModelFinding {
        ModelFinding::ContractUndetermined {
            transition: transition(),
            candidate: None,
            clause: clause.to_owned(),
            evaluation: SharedClauseOutcome::single(clause.to_owned(), evaluation),
        }
    }

    fn protocol(node: &str, evaluation: ClauseOutcome) -> ModelFinding {
        ModelFinding::ProtocolExpressionUndetermined {
            node: node.to_owned(),
            evaluation: std::sync::Arc::new(evaluation),
        }
    }

    const DIVISION: Undefined = Undefined::DivisionByZero;

    fn undefined_clause(clause: &str) -> ModelFinding {
        contract(clause, ClauseOutcome::KernelUndefined(DIVISION))
    }

    fn refused_clause(clause: &str) -> ModelFinding {
        contract(clause, ClauseOutcome::NotBoolean)
    }

    fn named(stop: Option<GuardStop>) -> Option<String> {
        match stop? {
            GuardStop::Undefined(GuardSite::Contract(contract)) => Some(contract.clause),
            GuardStop::Undefined(GuardSite::Protocol { node, .. }) => Some(node),
            GuardStop::Refused => None,
        }
    }

    /// No finding, and a finding that is neither undefined nor refused,
    /// classify as none.
    #[trace("FR-187-AC-8")]
    #[test]
    fn no_finding_is_no_stop() {
        assert_eq!(guard_stop(&[]), None);
    }

    /// Only a refused conjunction is `Refused`.
    #[trace("FR-187-AC-8")]
    #[test]
    fn a_refused_conjunction_alone_is_refused() {
        assert_eq!(guard_stop(&[refused_clause("A")]), Some(GuardStop::Refused));
    }

    /// Only an undefined conjunction is `Undefined`, naming its clause, the
    /// transition (a precondition) and the cause.
    #[trace("FR-187-AC-7")]
    #[test]
    fn an_undefined_conjunction_alone_is_undefined() {
        assert_eq!(
            guard_stop(&[undefined_clause("A")]),
            Some(GuardStop::Undefined(GuardSite::Contract(
                UndefinedContract {
                    clause: "A".to_owned(),
                    guard_of: Some(transition()),
                    cause: UndefinedCause::Kernel(DIVISION),
                }
            )))
        );
    }

    /// Undefined takes precedence over refused in either order, and the
    /// first undefined one is named.
    #[trace("FR-187-AC-7")]
    #[test]
    fn undefined_beats_refused_in_either_order() {
        for findings in [
            vec![
                refused_clause("R"),
                undefined_clause("U1"),
                undefined_clause("U2"),
            ],
            vec![
                undefined_clause("U1"),
                refused_clause("R"),
                undefined_clause("U2"),
            ],
            vec![
                undefined_clause("U1"),
                undefined_clause("U2"),
                refused_clause("R"),
            ],
        ] {
            assert_eq!(named(guard_stop(&findings)), Some("U1".to_owned()));
        }
    }

    /// A protocol expression with no value is `Undefined(Protocol)`, a
    /// refused one `Refused`; the order of the findings decides which
    /// undefined one is first.
    #[trace("FR-187-AC-7", "FR-187-AC-8")]
    #[test]
    fn protocol_expressions_classify_like_contracts() {
        let undefined = protocol("n", ClauseOutcome::KernelUndefined(DIVISION));
        let refused = protocol("m", ClauseOutcome::NotBoolean);
        assert_eq!(
            guard_stop(&[refused.clone(), undefined.clone()]),
            Some(GuardStop::Undefined(GuardSite::Protocol {
                node: "n".to_owned(),
                cause: UndefinedCause::Kernel(DIVISION),
            }))
        );
        assert_eq!(guard_stop(&[refused]), Some(GuardStop::Refused));
        assert_eq!(
            named(guard_stop(&[undefined, undefined_clause("U")])),
            Some("n".to_owned())
        );
        assert_eq!(
            named(guard_stop(&[
                undefined_clause("U"),
                protocol("n", ClauseOutcome::KernelUndefined(DIVISION))
            ])),
            Some("U".to_owned())
        );
    }
}
