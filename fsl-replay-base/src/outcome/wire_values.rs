// SPDX-License-Identifier: AGPL-3.0-or-later
//! Outcome-specific constructors for shared wire values.

use crate::model_check::counterexample::CounterexampleWireError;
use ix_trace_rs::implements;
pub use crate::shared_wire::{StateGraphInstance, TaskTransitionWire};

impl StateGraphInstance {
    /// The binding of the claim parameter to its typed canonical object.
    ///
    /// # Errors
    /// Returns the counterexample wire error when a reference has no spelling.
    #[implements("FR-628-AC-4")]
    pub fn new(
        parameter: Option<&str>,
        over: Option<&filament_exact::ObjectReference>,
    ) -> Result<Self, CounterexampleWireError> {
        let key = match over {
            Some(reference) => Some(
                crate::reference_codec::typed_reference(reference)
                    .ok_or(CounterexampleWireError::Unspelled("object reference"))?,
            ),
            None => None,
        };
        Ok(Self {
            kind: crate::shared_wire::wire_values::InstanceTag::Instance,
            parameter: parameter.map(str::to_owned),
            key,
        })
    }
}
