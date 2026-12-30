// SPDX-License-Identifier: AGPL-3.0-or-later
//! Toolchain-independent, checked activation for generated direct calls.

use crate::executor_data::{FrameArgumentData, OperandMeta, OperandRecord};
use crate::{BlockId, CallKind, FunctionId, Rep, Repr, Terminator};

use super::{ExecutionHalt, RuntimePlan, RuntimeState};

/// Register arguments owned by the shared executor for a single active call.
pub struct CallFrame(i64);

impl CallFrame {
    /// Copy the canonical register word for the selected callee parameter.
    pub fn argument(
        &self,
        state: &RuntimeState<'_, '_>,
        index: usize,
    ) -> Result<i64, ExecutionHalt> {
        state
            .frame_word(self.0, index)
            .ok_or(ExecutionHalt::Fault("aot-call-argument-index"))
    }
}

impl RuntimePlan<'_> {
    /// Invoke the compiled Rust callee at a direct call terminator.
    /// The checked caller and block determine the call site, callee identity, and operand representations.
    pub fn invoke_function(
        &self,
        state: &mut RuntimeState<'_, '_>,
        caller: FunctionId,
        block: BlockId,
        arguments: &[i64],
        body: impl FnOnce(
            FunctionId,
            &Self,
            &mut RuntimeState<'_, '_>,
            &CallFrame,
        ) -> Result<i64, ExecutionHalt>,
    ) -> Result<i64, ExecutionHalt> {
        let caller = self
            .projection
            .functions()
            .get(caller.0)
            .ok_or(ExecutionHalt::Fault("aot-caller-index"))?;
        let Some(Terminator::Call {
            callee,
            args,
            kind: CallKind::Native,
            location,
            ..
        }) = caller.blocks.get(block.0).map(|block| &block.end)
        else {
            return Err(ExecutionHalt::Fault("aot-direct-call-terminator"));
        };
        let target = &self.projection.functions()[callee.0];
        let identity = self.identities[callee.0]
            .as_ref()
            .ok_or(ExecutionHalt::Fault("aot-callee-identity"))?;
        if arguments.len() != args.len() || arguments.len() != target.params.len() {
            return Err(ExecutionHalt::Fault("aot-call-arity"));
        }
        let meta = OperandMeta {
            operands: [Repr::Handle; 2],
            location: location.clone(),
            sites: [None, None],
        };
        let frame = state.invoke_aot(&meta, (0, 0), |state, _location| {
            state.run_frame_start(identity)
        })?;
        for (index, ((source, target_slot), word)) in
            args.iter().zip(&target.params).zip(arguments).enumerate()
        {
            let source = caller.slots[source.0];
            let target = target_slot.map_or(Rep::Handle, |slot| target.slots[slot.0]);
            let operand = OperandRecord {
                meta: OperandMeta {
                    operands: [
                        Repr::Handle,
                        if source == Rep::Handle {
                            Repr::Handle
                        } else {
                            Repr::Register
                        },
                    ],
                    location: location.clone(),
                    sites: [None, None],
                },
                data: FrameArgumentData {
                    boolean: source == Rep::Boolean,
                    integer: matches!(source, Rep::Int { .. }),
                    target_boolean: target == Rep::Boolean,
                    target_integer: matches!(target, Rep::Int { .. }),
                    count_occurrence: true,
                },
            };
            state.invoke_aot(&operand.meta, (frame, *word), |state, _location| {
                state.run_frame_argument(&operand, frame, *word)
            })?;
            if let Rep::Int { low, high } = target {
                let converted = CallFrame(frame).argument(state, index)?;
                if !(low..=high).contains(&converted) {
                    return Err(ExecutionHalt::Fault("aot-call-argument-range"));
                }
            }
        }
        state.invoke_aot(&meta, (frame, 0), |state, _location| {
            if state.run_frame_words(frame)?.len() != arguments.len() {
                return Err(crate::Halt::Fault("aot-call-frame-arity"));
            }
            Ok(0)
        })?;
        state.invoke_aot(&meta, (frame, 0), |state, _location| {
            state.enter_frame(frame)
        })?;
        let result = body(*callee, self, state, &CallFrame(frame))?;
        state.invoke_aot(&meta, (frame, 0), |state, _location| {
            state.leave_frame(frame)
        })?;
        Ok(result)
    }
}
