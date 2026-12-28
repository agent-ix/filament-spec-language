// SPDX-License-Identifier: AGPL-3.0-or-later
//! The typed function result over the existing PL-3 exchange.

use std::io::{Read, Write};

use crate::identity_text::WireLimits;
use filament_canonical::{FixedShape, NodeRef};
use filament_eval::result_wire::{self, ResultOwners, ResultWireError, RetainedResult};
use filament_eval::{CallFailure, Evaluation};
use ix_trace_rs::implements;

use super::framing::{self, Binding, FrameBudget, FrameError, Kind};

/// A refusal of the native exchange, before a semantic result is published.
#[derive(Debug, thiserror::Error)]
pub enum NativeCallWireError {
    /// Frame admission, correlation, cancellation, or I/O failed.
    #[error(transparent)]
    Frame(#[from] FrameError),
    /// The result member failed its owning typed codec.
    #[error(transparent)]
    Result(#[from] ResultWireError),
}

/// The exact value, cause, and identity owners admitted for one native call.
pub struct NativeCallCodec<'a, O> {
    owners: &'a O,
    wire: WireLimits<'a>,
}

impl<'a, O: ResultOwners> NativeCallCodec<'a, O> {
    /// Bind the result codec to the caller's admitted owners and limits.
    pub const fn new(owners: &'a O, wire: WireLimits<'a>) -> Self {
        Self { owners, wire }
    }

    /// Run a bound function request and emit its owning native result.
    ///
    /// An evaluated call failure is a result member. Frame and codec failures
    /// remain outside that result and prevent publication.
    ///
    /// # Errors
    /// A request, frame or result-codec refusal.
    #[implements("FR-1059-AC-3", "FR-1059-AC-6")]
    pub fn serve<D>(
        &self,
        reader: &mut impl Read,
        writer: &mut impl Write,
        budget: &mut FrameBudget,
        expected: &Binding,
        execute: impl for<'d> FnOnce(
            Kind,
            NodeRef<'d>,
            NodeRef<'d>,
            NodeRef<'d>,
        )
            -> Result<(Result<Evaluation, CallFailure>, D), FrameError>,
    ) -> Result<(), NativeCallWireError>
    where
        D: FixedShape,
    {
        let (id, result) = framing::read_native_request(
            reader,
            budget,
            expected,
            &self.wire,
            |kind, inputs, limits, state| {
                if !matches!(kind, Kind::Call | Kind::Evaluate) {
                    return Err(FrameError::Identity);
                }
                execute(kind, inputs, limits, state)
            },
        )?;
        let (result, diagnostics) = result?;
        framing::write_native_response(
            writer,
            budget,
            id,
            expected,
            &self.wire,
            |writer| result_wire::write_result(&result, self.owners, writer),
            |writer| Ok(writer.serialize(&diagnostics)?),
        )??;
        Ok(())
    }

    /// Read and retain a child result after the reply's identity and EOF agree.
    ///
    /// The returned Eval guard owns both the semantic result and its decoded
    /// metadata reservation. The caller can borrow the result for publication
    /// after the frame and its arena have been dropped.
    ///
    /// # Errors
    /// A transport, correlation, limit, cancellation or result-codec refusal.
    #[implements("FR-1059-AC-3", "FR-1059-AC-4", "FR-1059-AC-6")]
    pub fn receive(
        &self,
        reader: &mut impl Read,
        budget: &mut FrameBudget,
        request_id: u64,
        expected: &Binding,
    ) -> Result<RetainedResult, NativeCallWireError> {
        Ok(framing::read_native_response(
            reader,
            budget,
            request_id,
            expected,
            &self.wire,
            |node| result_wire::read_result(node, self.owners, self.wire.bounds, self.wire.storage),
        )??)
    }
}

#[cfg(test)]
#[path = "gateway_tests.rs"]
mod gateway_tests;
