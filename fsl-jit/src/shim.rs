// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private ABI operations and entry metadata for the JIT.

use crate::exec::Signature;
use cranelift_module::FuncId;
use filament_exact::{NodeKey, ValueType};
use fsl_plan::{KernelOp as OpKind, Rep};

/// Calling convention operations that only the JIT's shim executes.
pub(crate) enum FrameOp {
    /// Open the argument frame of a call to `callee`.
    FrameStart {
        callee: NodeKey,
    },
    FrameArgument {
        boolean: bool,
        integer: bool,
        target_boolean: bool,
        target_integer: bool,
        count_occurrence: bool,
    },
    FrameEnter,
    FrameAddress,
    ContinuationStart,
    ContinuationStore {
        slot: usize,
    },
    ContinuationLoad {
        slot: usize,
    },
    ContinuationRelease,
    FrameLeave,
    /// Report an `if` condition without advancing the operation dispatch.
    ObserveDecision,
}

pub(crate) use fsl_plan::executor_data::*;

pub(crate) enum ShimOp<'g> {
    Kernel(OpKind<'g>),
    Frame(FrameOp),
}

impl<'g> From<OpKind<'g>> for ShimOp<'g> {
    fn from(op: OpKind<'g>) -> Self {
        Self::Kernel(op)
    }
}

impl From<FrameOp> for ShimOp<'_> {
    fn from(op: FrameOp) -> Self {
        Self::Frame(op)
    }
}

pub(crate) type Op<'g> = fsl_plan::Operation<ShimOp<'g>>;

/// What an entry was translated to.
pub(crate) struct Translated {
    /// The `extern "C" fn(*const EntryFrame) -> u32` trampoline of the entry.
    pub(crate) id: FuncId,
    pub(crate) result_is_boolean: bool,
    pub(crate) result_is_integer: bool,
    /// The signature the translator declared for the trampoline.
    pub(crate) signature: Signature,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RegisterKind {
    Boolean,
    Integer,
    ExactValue,
}

pub(crate) fn register_kind(value_type: &ValueType) -> Option<RegisterKind> {
    Some(match Rep::for_type(value_type)? {
        Rep::Boolean => RegisterKind::Boolean,
        Rep::Int { .. } => RegisterKind::Integer,
        Rep::Handle => RegisterKind::ExactValue,
    })
}
