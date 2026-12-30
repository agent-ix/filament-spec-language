// SPDX-License-Identifier: AGPL-3.0-or-later
//! TL execution for a checked closed origin over one admitted sample.

use filament_checked::model::temporal::{
    Activation, CheckedInterval, CheckedTemporalClause, FormulaNode, TemporalProfile, UnaryTemporal,
};
use filament_semantic_value::bound::TemporalUpper;
use tl_syntax::{Formula, Interval, Node, NodeId, NodeKind, PropositionId, SemanticProfile};

use crate::context::EvalContext;

use super::engine::{self, PositionReader, PositionStop, Stop, Tri};
use super::{TemporalLetters, TemporalOutcome, TemporalPosition, TemporalRefusal, TemporalTrace};

#[cfg(feature = "test-support")]
std::thread_local! {
    static TL_DISCONNECTED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Disconnect the selected closed-sample TL producer for one test invocation.
#[cfg(feature = "test-support")]
pub fn with_closed_sample_tl_disconnected<R>(call: impl FnOnce() -> R) -> R {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            TL_DISCONNECTED.set(self.0);
        }
    }
    let _restore = Restore(TL_DISCONNECTED.replace(true));
    call()
}

/// Lower a checked bounded unary temporal operator for production and comparison.
pub fn lower_bounded_unary(
    operator: UnaryTemporal,
    interval: Interval,
    operand: NodeId,
) -> NodeKind {
    match operator {
        UnaryTemporal::Eventually => NodeKind::Future { interval, operand },
        UnaryTemporal::Always => NodeKind::Globally { interval, operand },
        UnaryTemporal::Once => NodeKind::Once { interval, operand },
        UnaryTemporal::Historically => NodeKind::Historically { interval, operand },
    }
}

/// Evaluate the closed one-sample producer. `None` means the request is
/// outside this producer's class, before any observation is read.
pub fn evaluate_closed_sample_origin(
    clause: &CheckedTemporalClause,
    trace: TemporalTrace,
    letters: &mut impl TemporalLetters,
    ctx: &mut EvalContext<'_>,
) -> Option<Result<TemporalOutcome, TemporalRefusal>> {
    if !matches!(trace, TemporalTrace::Finite { len: 1 })
        || clause.profile() != TemporalProfile::EventPositionFalseExtension
        || clause.activation() != Activation::Origin
        || !clause.captures().is_empty()
        || !clause.fairness().is_empty()
        || !clause.aggregates().is_empty()
        || !matches!(clause.over().1, filament_exact::ValueType::Composite(_))
    {
        return None;
    }
    let formula = clause.formula();
    if formula.nodes().len() != 2 {
        return None;
    }
    let Some(FormulaNode::Unary {
        operator: UnaryTemporal::Eventually,
        interval: Some(CheckedInterval::Steps(interval)),
        operand,
    }) = formula.nodes().get(formula.root().index())
    else {
        return None;
    };
    if interval.lower() != 0
        || !matches!(interval.upper(), TemporalUpper::Finite(0))
        || !matches!(
            formula.nodes().get(operand.index()),
            Some(FormulaNode::Holds)
        )
    {
        return None;
    }
    #[cfg(feature = "test-support")]
    if TL_DISCONNECTED.get() {
        return Some(Err(TemporalRefusal::Fault(super::plan::fault(
            "closed-sample-tl-unavailable",
        ))));
    }
    let at = TemporalPosition::new(0);
    let read = PositionReader {
        formula,
        atoms: &[operand.index()],
        guarded: false,
        captured: filament_checked::model::temporal::CaptureSite::Never,
        deferred: &[],
    };
    Some(engine::settle((|| {
        let letter = read.read(letters, at, at, ctx)?;
        match letter.stop {
            Some(PositionStop::Undefined(cause)) => return Ok(TemporalOutcome::Undefined(cause)),
            Some(PositionStop::Refused(at)) => return Err(Stop::ConditionRefused(at)),
            Some(PositionStop::PopulationRefused(at, refusal)) => {
                return Err(Stop::PopulationRefused(at, refusal));
            }
            None => {}
        }
        if let Some(insufficient) = letter.insufficient {
            return Ok(TemporalOutcome::InsufficientData(insufficient));
        }
        let proposition = PropositionId(0);
        let atoms = match letter.atoms.as_slice() {
            [(_, Tri::True)] => vec![proposition],
            [(_, Tri::False)] => Vec::new(),
            _ => {
                return Err(Stop::Fault(super::plan::fault(
                    "closed-sample-has-one-reading",
                )))
            }
        };
        let nodes = [
            Node::new(NodeKind::Proposition { proposition }),
            Node::new(lower_bounded_unary(
                UnaryTemporal::Eventually,
                Interval::new(0, 0).expect("equal temporal bounds are ordered"),
                NodeId(0),
            )),
        ];
        let formula = Formula::new(SemanticProfile::ClosedTraceV1, NodeId(1), &nodes)
            .map_err(|_| Stop::Fault(super::plan::fault("closed-sample-tl-graph-is-valid")))?;
        let result = tl_mltl::evaluate_closed(
            formula,
            clause.name(),
            &[atoms],
            "admitted-origin-sample",
            tl_mltl::EvaluationLimits::default(),
        )
        .map_err(|_| Stop::Fault(super::plan::fault("closed-sample-tl-evaluation")))?;
        super::visit::poll(ctx)?;
        match result.verdict {
            tl_mltl::TruthValue::True => Ok(TemporalOutcome::Holds),
            tl_mltl::TruthValue::False => Ok(TemporalOutcome::Violated { at }),
            tl_mltl::TruthValue::Pending => Err(Stop::Fault(super::plan::fault(
                "closed-sample-cannot-be-pending",
            ))),
        }
    })()))
}
