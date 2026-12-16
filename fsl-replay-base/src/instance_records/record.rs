// SPDX-License-Identifier: AGPL-3.0-or-later
//! The existing producer instance-fold's read-only record interface.

use crate::proof_result::{TerminalStorage, TerminalValue};

/// A record whose terminal value participates in FR-621 instance selection.
pub trait InstanceRecord {
    /// The terminal value settled for this instance.
    fn terminal_value(&self) -> &TerminalValue;

    /// Whether the instance's proof run used a state constraint.
    fn state_constraint(&self) -> bool {
        false
    }
}

impl<A> InstanceRecord for TerminalStorage<A> {
    fn terminal_value(&self) -> &TerminalValue {
        self.value()
    }
}

impl<T: InstanceRecord + ?Sized> InstanceRecord for &T {
    fn terminal_value(&self) -> &TerminalValue {
        (*self).terminal_value()
    }
    fn state_constraint(&self) -> bool {
        (*self).state_constraint()
    }
}
