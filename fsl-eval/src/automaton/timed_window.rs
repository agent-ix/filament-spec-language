// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL adapters from temporal letters and outcomes to the source-free window automaton.

use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_checked::model::temporal::TimedPropertyForm;
use filament_checked::model::temporal::{CheckedFormula, FormulaNodeId};
use filament_exact::Rational;
use ix_trace_rs::implements;

use crate::context::EvalContext;
use crate::temporal::{
    AtomReading, InsufficientDataEvaluation, TemporalOutcome, TemporalPosition, UndefinedCause,
    UndefinedEvaluation,
};

use fsl_eval_kernel::automaton::timed_window::WindowValue;
pub use fsl_eval_kernel::automaton::timed_window::{Stamp, WindowFault, WindowRefusal};
/// A window read that stopped with an undefined atom.
pub type Undefined = fsl_eval_kernel::automaton::timed_window::Undefined<UndefinedCause>;
/// FSL-instantiated source-free window automaton.
pub type WindowClaim = fsl_eval_kernel::automaton::timed_window::WindowClaim<UndefinedCause>;
/// Why the FSL adapter could not read an atom.
pub type WindowAtomStop =
    fsl_eval_kernel::automaton::timed_window::WindowAtomStop<crate::model_subject::AtomStop>;
/// Result of one source-free window-automaton transition.
pub type Read = fsl_eval_kernel::automaton::timed_window::Read<WindowAtomStop>;
/// FSL atom reader supplied to the window automaton.
pub type Atoms<'f> = dyn FnMut(usize, FormulaNodeId) -> Result<AtomReading, WindowAtomStop> + 'f;

impl fsl_eval_kernel::automaton::IntoWindowAtomReading<UndefinedCause> for AtomReading {
    fn into_window_atom_reading(
        self,
    ) -> fsl_eval_kernel::automaton::WindowAtomReading<UndefinedCause> {
        use fsl_eval_kernel::automaton::WindowAtomReading;

        match self {
            AtomReading::True => WindowAtomReading::True,
            AtomReading::False => WindowAtomReading::False,
            AtomReading::Undefined(UndefinedCause::InsufficientData(_)) => {
                WindowAtomReading::Insufficient
            }
            AtomReading::Undefined(cause) => WindowAtomReading::Undefined(cause),
        }
    }
}

/// Read a checked TT-2 clause through its source-free window automaton.
#[doc(hidden)]
pub fn bounded_window_verdict(
    node: &CheckedTemporalClauseNode,
    stamps: &[Rational],
    atoms: &mut dyn FnMut(FormulaNodeId, usize) -> AtomReading,
    ctx: &EvalContext<'_>,
) -> Result<TemporalOutcome, WindowRefusal> {
    if !matches!(
        node.clause().timed_form(),
        Some(TimedPropertyForm::BoundedWindow { .. })
    ) {
        return Err(WindowRefusal::UnsupportedForm);
    }
    bounded_formula_verdict(node.clause().formula(), stamps, atoms, ctx)
}

/// Read FR-254's timed statistical event over one sampled trace.
#[implements("FR-254-AC-1")]
pub fn bounded_formula_verdict(
    formula: &CheckedFormula,
    stamps: &[Rational],
    atoms: &mut dyn FnMut(FormulaNodeId, usize) -> AtomReading,
    ctx: &EvalContext<'_>,
) -> Result<TemporalOutcome, WindowRefusal> {
    use fsl_eval_kernel::automaton::WindowAtomReading;

    let mut window = WindowClaim::new(formula, 1, None, u64::MAX, ctx.bounds(), ctx.builder())?;
    let mut q = None;
    let mut undefined = None;
    let mut insufficient = None;
    for (position, stamp) in stamps.iter().enumerate() {
        let at = TemporalPosition::new(u64::try_from(position).unwrap_or(u64::MAX));
        let mut read = |_: usize, atom: FormulaNodeId| {
            let reading = atoms(atom, position);
            if let AtomReading::Undefined(UndefinedCause::InsufficientData(data)) = &reading {
                if insufficient.is_none() {
                    insufficient = Some(InsufficientDataEvaluation {
                        at,
                        atom,
                        data: *data,
                    });
                }
            }
            Ok(match reading {
                AtomReading::True => WindowAtomReading::True,
                AtomReading::False => WindowAtomReading::False,
                AtomReading::Undefined(UndefinedCause::InsufficientData(_)) => {
                    WindowAtomReading::Insufficient
                }
                AtomReading::Undefined(cause) => WindowAtomReading::Undefined(cause),
            })
        };
        let read = match q {
            None => window.initial(&mut read, ctx.bounds(), ctx.builder()),
            Some(from) => window.step(
                from,
                Stamp::At(stamp),
                false,
                &mut read,
                ctx.bounds(),
                ctx.builder(),
            ),
        };
        q = Some(match read {
            Read::State(next) => next,
            Read::Fault(fault) => return Err(WindowRefusal::Broken(fault)),
            Read::Stopped(stop) => return Err(WindowRefusal::Stopped(stop)),
            Read::Atom(_) | Read::AutomatonStates => {
                return Err(WindowRefusal::Broken(WindowFault::UnboundedReadStopped))
            }
        });
        if let Some(found) = q.and_then(|q| window.undefined(q)) {
            undefined.get_or_insert_with(|| UndefinedEvaluation {
                at,
                cause: found.cause.clone(),
            });
            break;
        }
    }
    let Some(q) = q else {
        return Ok(TemporalOutcome::Pending);
    };
    if let Some(undefined) = undefined {
        return Ok(TemporalOutcome::Undefined(undefined));
    }
    Ok(match (window.value(q, 0), insufficient) {
        (_, Some(insufficient)) => TemporalOutcome::InsufficientData(insufficient),
        (Some(WindowValue::False), None) => TemporalOutcome::Violated {
            at: TemporalPosition::new(0),
        },
        (Some(WindowValue::True), None) => TemporalOutcome::Holds,
        (Some(WindowValue::Unknown) | None, None) => TemporalOutcome::Pending,
    })
}
