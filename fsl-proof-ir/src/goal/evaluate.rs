// SPDX-License-Identifier: AGPL-3.0-or-later
//! Evaluate the sealed instruction order for the selected assertion.

use filament_exact::{SemanticStop, Stop, Value};
use ix_trace_rs::implements;

use crate::law::Law;
use crate::term::storage as memory;
use crate::term::{Cause, Diagnostic, DiagnosticCode, Eval, Op, ProofRefusal, Site, SiteId};

use super::{Goal, GoalValue};

impl<'program, 'source> Goal<'program, 'source> {
    /// Evaluate the selected assertion by executing its sealed Program.
    ///
    /// The caller supplies values only at actual original read instructions.
    /// Completion and truth use the same evaluation and goal projection.
    #[implements("FSpec-FR-840-AC-6")]
    pub fn evaluate(
        self,
        mut read: impl FnMut(SiteId, &Site<'source>) -> Eval<Value, ()>,
    ) -> Result<Eval<GoalValue, ()>, ProofRefusal<'source>> {
        let program = self.program();
        let at = |code| Diagnostic::at(code, program.original());
        let invalid = || at(DiagnosticCode::InvalidProgram);
        let (bounds, storage) = program
            .evaluation
            .ok_or_else(|| at(DiagnosticCode::MissingMember))?;
        bounds.poll()?;
        let count = program.slot_count();
        let mut allowance = storage.reserve(0)?;
        let mut slots: Vec<Option<Value>> = Vec::new();
        memory::reserve(&mut slots, count, &mut allowance, storage)?;
        slots.resize_with(count, || None);
        let block = &program.blocks()[program.entry().ordinal() as usize];
        for instruction in block.body() {
            bounds.poll()?;
            let value = match instruction.operation() {
                Op::Read => {
                    let active = instruction.site();
                    let site = program.site(active).ok_or_else(invalid)?;
                    let reached = |reported| {
                        if reported == active {
                            Ok(())
                        } else {
                            Err(at(DiagnosticCode::ForeignOwner))
                        }
                    };
                    match read(active, site) {
                        Eval::Val(value, ()) => value,
                        Eval::Undefined(site, cause) => {
                            reached(site)?;
                            return self.reify(self.evidence(), Eval::Undefined(site, cause));
                        }
                        Eval::Refused(site, cause) => {
                            reached(site)?;
                            return self.reify(self.evidence(), Eval::Refused(site, cause));
                        }
                        Eval::Incomplete(site, cause) => {
                            reached(site)?;
                            return self.reify(self.evidence(), Eval::Incomplete(site, cause));
                        }
                        Eval::Stop(stop) => return Ok(Eval::Stop(stop)),
                    }
                }
                Op::Const(constant) => program
                    .constant(*constant)
                    .ok_or_else(invalid)?
                    .checked_copy(bounds, storage)?,
                Op::Apply(law_id) => {
                    let Some(Law::Catalog(law)) = program.law(*law_id) else {
                        return Err(invalid().into());
                    };
                    let Some(evaluator) = law.exact_application() else {
                        return Ok(Eval::Incomplete(instruction.site(), Cause::Unsupported));
                    };
                    let target = program.site(instruction.site()).ok_or_else(invalid)?;
                    let domain = target.read().domain();
                    let borrow = |slot: &crate::term::Slot| {
                        slots[slot.ordinal() as usize].as_ref().ok_or_else(invalid)
                    };
                    let value = match instruction.inputs() {
                        [one] => evaluator.evaluate(&[borrow(one)?], domain, bounds, storage),
                        [left, right] => evaluator.evaluate(
                            &[borrow(left)?, borrow(right)?],
                            domain,
                            bounds,
                            storage,
                        ),
                        _ => return Err(invalid().into()),
                    };
                    match value {
                        Ok(value) => value.ok_or_else(invalid)?,
                        Err(Stop::Semantic(SemanticStop::Undefined(_))) => {
                            let cause = Cause::Domain(*law_id);
                            return self.reify(
                                self.evidence(),
                                Eval::Undefined(instruction.site(), cause),
                            );
                        }
                        Err(Stop::Semantic(SemanticStop::Refused(_))) => {
                            let cause = Cause::Domain(*law_id);
                            return self
                                .reify(self.evidence(), Eval::Refused(instruction.site(), cause));
                        }
                        Err(stop) => return Err(stop.into()),
                    }
                }
                Op::Assert(goal) if *goal == self.evidence().goal() => {
                    let result = slots[self.condition().ordinal() as usize]
                        .take()
                        .ok_or_else(invalid)?;
                    return self.reify(self.evidence(), Eval::Val(result, ()));
                }
                Op::Construct(_)
                | Op::Select(_)
                | Op::Branch
                | Op::Switch(_)
                | Op::Iterate(_)
                | Op::Call(_)
                | Op::Observe(_)
                | Op::Require
                | Op::Cover
                | Op::Assert(_)
                | Op::Return
                | Op::Undefined(_)
                | Op::Refused(_)
                | Op::RunProduct(_) => {
                    return Ok(Eval::Incomplete(instruction.site(), Cause::Unsupported));
                }
            };
            let [(output, _)] = instruction.outputs() else {
                return Err(invalid().into());
            };
            let site = output
                .site()
                .and_then(|site| program.site(site))
                .ok_or_else(invalid)?;
            if !site.read().domain().admits(&value, bounds, storage)? {
                return Err(invalid().into());
            }
            slots[output.ordinal() as usize] = Some(value);
        }
        Err(at(DiagnosticCode::MissingMember).into())
    }
}
