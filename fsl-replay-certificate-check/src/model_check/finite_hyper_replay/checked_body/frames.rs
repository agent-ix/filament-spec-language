// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned local slots and nested frames over the caller's live context.

use ix_trace_rs::implements;

use filament_eval::Exec;
use filament_eval::LiveContext;
use filament_exact::{evaluate_integer_arithmetic, Integer, IntegerArithmetic, Outcome, Value};
use filament_semantic_value::catalog::InternalFault;

use super::stop::poll_kernel;

/// Storage for one expression or function activation on the checker's task stack.
pub(super) struct Frame {
    locals: Vec<Option<Value>>,
    provenance: Vec<bool>,
    live_slot: Option<u64>,
}

fn fault(invariant: &'static str) -> InternalFault {
    InternalFault::new("S6a", invariant)
}

impl Frame {
    /// The root activation already admitted by the caller's expression session.
    /// It opens no call of its own.
    pub(super) fn expression(slots: usize, arguments: Vec<Value>) -> Self {
        let mut locals: Vec<_> = arguments.into_iter().map(Some).collect();
        locals.resize_with(slots.max(locals.len()), || None);
        Self {
            provenance: vec![false; locals.len()],
            locals,
            live_slot: None,
        }
    }

    /// Open a nested activation, polling the route's context once before
    /// admitting its live occurrences in the original session context.
    #[implements("FR-898-AC-6", "FR-403-AC-12")]
    pub(super) fn call(
        slots: usize,
        arguments: Vec<Value>,
        exec: &Exec<'_>,
        live: &mut LiveContext,
    ) -> Outcome<Self> {
        if let Err(stop) = poll_kernel(exec) {
            return Outcome::Stopped(stop);
        }
        Self::guard(slots, arguments, exec, live)
    }

    /// A selected dispatch precondition opens a frame without making the
    /// selected body call.
    pub(super) fn guard(
        slots: usize,
        arguments: Vec<Value>,
        exec: &Exec<'_>,
        live: &mut LiveContext,
    ) -> Outcome<Self> {
        let (bounds, storage) = (exec.bounds(), exec.builder());
        let mut occurrences = Integer::one();
        for value in &arguments {
            let held = match value.occ(bounds, storage) {
                Ok(held) => held,
                Err(stop) => return Outcome::Stopped(stop),
            };
            occurrences = match evaluate_integer_arithmetic(
                IntegerArithmetic::Add(&occurrences, &held),
                None,
                bounds,
                storage,
            ) {
                Outcome::Completed(total) => total,
                Outcome::Stopped(stop) => return Outcome::Stopped(stop),
            };
        }
        let opened = match live.open(&occurrences) {
            Ok(opened) => opened,
            Err(stop) => return Outcome::Stopped(stop),
        };
        let mut frame = Self::expression(slots, arguments);
        frame.live_slot = Some(opened);
        Outcome::Completed(frame)
    }

    /// The value held by a checked local slot.
    pub(super) fn read(&self, slot: usize) -> Result<&Value, InternalFault> {
        self.locals
            .get(slot)
            .and_then(Option::as_ref)
            .ok_or_else(|| fault("evaluation-local-slot-unresolved"))
    }

    /// Bind a checked slot and retain its previous value for the continuation.
    pub(super) fn bind(
        &mut self,
        slot: usize,
        value: Value,
    ) -> Result<Option<Value>, InternalFault> {
        let held = self
            .locals
            .get_mut(slot)
            .ok_or_else(|| fault("evaluation-local-slot-unresolved"))?;
        self.provenance[slot] = false;
        Ok(held.replace(value))
    }

    /// The absent-parameter provenance of a native local value.
    pub(super) fn is_absent(&self, slot: usize) -> Result<bool, InternalFault> {
        self.provenance
            .get(slot)
            .copied()
            .ok_or_else(|| fault("evaluation-local-slot-unresolved"))
    }

    /// Root and helper frames retain flags only for the actual supplied values.
    pub(super) fn with_provenance(mut self, flags: Vec<bool>) -> Self {
        for (slot, flag) in self.provenance.iter_mut().zip(flags) {
            *slot = flag;
        }
        self
    }

    pub(super) fn bind_forwarded(
        &mut self,
        slot: usize,
        value: Value,
        flag: bool,
    ) -> Result<(), InternalFault> {
        self.bind(slot, value)?;
        self.provenance[slot] = flag;
        Ok(())
    }

    /// Close this activation in the same live context that admitted it.
    pub(super) fn close(self, live: &mut LiveContext) {
        if let Some(opened) = self.live_slot {
            live.close(opened);
        }
    }
}
