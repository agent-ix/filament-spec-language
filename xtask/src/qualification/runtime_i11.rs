// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native I11 capability supplied by the real integration facade.

use std::fmt::Display;
use std::path::Path;

use filament_exact::Cancel;
use serde::Serialize;

/// A registered real isolated caller, with its original owner types.
///
/// The integration owner defines the concrete input, observation, persistence
/// and limits contracts. This port implements no authorization or transport.
pub trait NativeI11Caller {
    /// Original bounded native preparation, retaining its complete references.
    type PreparedInput;
    /// Original native descriptor/preparation error; never a policy refusal.
    type InputError: Display;
    /// Original native semantic success, including retained execution facts.
    type Success;
    /// Original native policy refusal and its retained execution facts.
    type Refusal;
    /// Original operational/resource/cancellation fault, separate from policy.
    type Fault: Display;
    /// Complete owner-defined observation; no consumer output DTO is supplied.
    type Observation: Serialize;
    /// An unavailable complete observation cannot settle as a semantic result.
    type ProjectionError: Display;

    /// Decode only original bytes, checking native bounds/cancellation.
    /// This performs no filesystem I/O, persistence, transport or other effect.
    fn prepare(
        &self,
        original: &[u8],
        cancel: &Cancel,
    ) -> Result<Self::PreparedInput, Self::InputError>;

    /// Enumerate every input read, relative to the descriptor directory.
    /// Nested references must already be complete before shared staging.
    fn references<'a>(&self, input: &'a Self::PreparedInput) -> &'a [String];

    /// Invoke only after complete listed-input admission, using a distinct
    /// fresh owned output root for actual native persistence and restart.
    /// Neither root grants permission for unlisted or escaping input reads.
    fn invoke(
        &self,
        input: &Self::PreparedInput,
        admitted_input_root: &Path,
        owned_history_root: &Path,
        cancel: &Cancel,
    ) -> Result<Result<Self::Success, Self::Refusal>, Self::Fault>;

    /// Observe the complete original semantic result. Operational faults never
    /// enter this method; incomplete projection is a tool failure.
    fn observation(
        &self,
        result: &Result<Self::Success, Self::Refusal>,
    ) -> Result<Self::Observation, Self::ProjectionError>;
}
