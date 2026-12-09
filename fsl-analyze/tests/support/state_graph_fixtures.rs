// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixtures of the state_graph tests that other binaries use. A binary that does not hold those tests loads this file as `crate::state_graph`.

use fsl_replay::IncompleteCause;
use fsl_replay::TerminalValue;

// These assertions inspect native fields; they do not supply Eq on runtime carriers.
pub(crate) fn assert_incomplete_fields(
    actual: &IncompleteCause,
    expected: &IncompleteCause,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    if let (Some(actual), Some(expected)) = (actual.semantic_cause(), expected.semantic_cause()) {
        assert!(
            fsl_foundation::runtime_value_path::semantic_incomplete_equal_with_funding(
                actual, expected, owner
            )
            .expect("the same request funds typed cause comparison")
        );
        return;
    }
    match (actual, expected) {
        (IncompleteCause::TimedOut, IncompleteCause::TimedOut)
        | (IncompleteCause::ResourceExhausted, IncompleteCause::ResourceExhausted)
        | (IncompleteCause::UnresolvedDynamics, IncompleteCause::UnresolvedDynamics)
        | (IncompleteCause::CertificateUnchecked, IncompleteCause::CertificateUnchecked)
        | (
            IncompleteCause::RouteUnavailableRegionMdp,
            IncompleteCause::RouteUnavailableRegionMdp,
        ) => {}
        (
            IncompleteCause::Cancelled { source: actual },
            IncompleteCause::Cancelled { source: expected },
        ) => assert_eq!(actual, expected),
        (
            IncompleteCause::LimitReached {
                limit: al,
                value: av,
                required: ar,
            },
            IncompleteCause::LimitReached {
                limit: el,
                value: ev,
                required: er,
            },
        ) => {
            assert_eq!(al, el);
            assert_eq!(av, ev);
            assert_eq!(ar, er);
        }
        (
            IncompleteCause::PrecisionBudget {
                lower: al,
                upper: au,
            },
            IncompleteCause::PrecisionBudget {
                lower: el,
                upper: eu,
            },
        ) => {
            assert_eq!(
                al.value()
                    .compare_with_funding(el.value(), &mut |charge| owner
                        .admit_value_funding(charge))
                    .expect("the parent owner admits exact endpoint comparison"),
                std::cmp::Ordering::Equal
            );
            assert_eq!(
                au.value()
                    .compare_with_funding(eu.value(), &mut |charge| owner
                        .admit_value_funding(charge))
                    .expect("the parent owner admits exact endpoint comparison"),
                std::cmp::Ordering::Equal
            );
        }
        (
            IncompleteCause::IdleTailUndecided(actual),
            IncompleteCause::IdleTailUndecided(expected),
        ) => {
            assert_eq!(actual.state, expected.state);
            assert_eq!(actual.reason, expected.reason);
        }
        _ => panic!("the native incomplete variants must match"),
    }
}

pub(crate) fn assert_terminal_fields(
    actual: &TerminalValue,
    expected: &TerminalValue,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    use fsl_replay::InconclusiveCause as Cause;
    match (actual.incomplete_cause(), expected.incomplete_cause()) {
        (Some(actual), Some(expected)) => {
            assert_incomplete_fields(actual, expected, owner);
            return;
        }
        (Some(_), None) | (None, Some(_)) => {
            panic!("only an incomplete value may carry an incomplete cause")
        }
        (None, None) => {}
    }
    match (actual.native_value(), expected.native_value()) {
        (
            TerminalValue::Proved {
                basis: ab,
                certification: ac,
            },
            TerminalValue::Proved {
                basis: eb,
                certification: ec,
            },
        ) => {
            assert_eq!(ab, eb);
            assert_eq!(ac, ec);
        }
        (TerminalValue::Refuted, TerminalValue::Refuted)
        | (TerminalValue::Failed, TerminalValue::Failed)
        | (TerminalValue::Tested, TerminalValue::Tested) => {}
        (TerminalValue::Inconclusive(actual), TerminalValue::Inconclusive(expected)) => {
            match (actual, expected) {
                (Cause::NoInitialState, Cause::NoInitialState)
                | (Cause::NoInstance, Cause::NoInstance)
                | (Cause::UndecidedSuccessor, Cause::UndecidedSuccessor) => {}
                (
                    Cause::BoundReached { depth: actual },
                    Cause::BoundReached { depth: expected },
                ) => assert_eq!(actual, expected),
                (
                    Cause::ConstraintReached {
                        boundary_states: actual,
                    },
                    Cause::ConstraintReached {
                        boundary_states: expected,
                    },
                ) => assert_eq!(actual, expected),
                (
                    Cause::WellDefinednessUnchecked { sources: actual },
                    Cause::WellDefinednessUnchecked { sources: expected },
                ) => assert_eq!(actual, expected),
                (
                    Cause::StateGraphReductionNotPreserving {
                        reduction: ar,
                        form: af,
                    },
                    Cause::StateGraphReductionNotPreserving {
                        reduction: er,
                        form: ef,
                    },
                ) => {
                    assert_eq!(ar, er);
                    assert_eq!(af, ef);
                }
                (
                    Cause::CertificateRejected { rule: ar, at: aa },
                    Cause::CertificateRejected { rule: er, at: ea },
                ) => {
                    assert_eq!(ar, er);
                    assert_graph_locus_fields(aa.as_locus(), ea.as_locus());
                }
                _ => panic!("the native inconclusive fields must match the authored control"),
            }
        }
        _ => panic!("the native terminal variant must match the authored control"),
    }
}

pub(crate) fn assert_graph_locus_fields(
    actual: &fsl_replay::CertificateLocus,
    expected: &fsl_replay::CertificateLocus,
) {
    use fsl_replay::CertificateLocus as Locus;
    match (actual, expected) {
        (Locus::ModelKey(actual), Locus::ModelKey(expected))
        | (Locus::ModelState(actual), Locus::ModelState(expected)) => assert_eq!(actual, expected),
        (Locus::Entry { index: actual }, Locus::Entry { index: expected }) => {
            assert_eq!(actual, expected)
        }
        (Locus::Query { part: actual }, Locus::Query { part: expected }) => {
            assert_eq!(actual, expected)
        }
        _ => panic!("the graph certificate rule must retain its complete typed locus"),
    }
}
