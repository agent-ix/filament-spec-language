// SPDX-License-Identifier: AGPL-3.0-or-later
//! Target-independent decisions for lowering checked FSL functions.

pub mod analysis;
pub mod aot;
mod blocks;
mod body;
mod builder;
mod calls;
mod coverage;
pub mod executor;
pub mod executor_data;
pub mod executor_report;
mod lower;
mod operation;
mod projected_sum;
mod sum;

pub use blocks::{
    Block, BlockId, Edge, Function, FunctionId, Instr, Machine, OpId, Rep, SlotId, Terminator,
};
pub use body::{lower_body, BodyFailure, CallTarget};
pub use calls::{CallGraph, CallKind};
pub use coverage::coverage;
pub use executor::{Executor, Halt};
pub use executor_report::ExecutorObserver;
pub use lower::{lower, lower_with_signed_order_literals, Lowered, Root};
pub use operation::{KernelOp, NativeArithmetic, Operation, Repr};
pub use projected_sum::lower_named_integer_sum;

/// A closed set of lowered functions with one operation table for all of them.
pub struct Plan<'g> {
    /// Functions in function identifier order.
    pub functions: Vec<Function>,
    /// Callee identities in function order. Clause bodies have no identity.
    pub identities: Vec<Option<filament_exact::NodeKey>>,
    /// Kernel operations in operation identifier order.
    pub ops: Vec<Operation<KernelOp<'g>>>,
}
