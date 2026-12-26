// SPDX-License-Identifier: AGPL-3.0-or-later
//! Target-independent decisions for lowering checked FSL functions.

pub mod analysis;
mod blocks;
mod body;
mod builder;
mod calls;
mod coverage;
mod operation;

pub use blocks::{
    Block, BlockId, Edge, Function, FunctionId, Instr, Machine, OpId, Rep, SlotId, Terminator,
};
pub use body::{lower_body, BodyFailure, CallTarget};
pub use calls::{CallGraph, CallKind};
pub use coverage::coverage;
pub use operation::{KernelOp, NativeArithmetic, Operation, Repr};

/// A closed set of lowered functions with one operation table for all of them.
pub struct Plan<'g> {
    /// Functions in function identifier order.
    pub functions: Vec<Function>,
    /// Kernel operations in operation identifier order.
    pub ops: Vec<Operation<KernelOp<'g>>>,
}
