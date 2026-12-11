// SPDX-License-Identifier: AGPL-3.0-or-later
//! The cause data of `InconclusiveCause::ScalarAgrees` (FR-357). The claim and
//! the outcome are scalar replay types above the envelopes, so the envelope
//! holds them behind its own trait, which the scalar replay implements
//! (ADR-039).

use std::any::Any;
use std::fmt;

/// The agreed claim and outcome that a [`ScalarAgreement`] retains.
///
/// It requires no unwind safety: the claim and outcome types are neither
/// `UnwindSafe` nor `RefUnwindSafe`.
pub(crate) trait AgreedScalar: Any + fmt::Debug + Send + Sync {
    /// Bytes the agreement adds to an encoded record beyond its fixed size.
    fn measured_bytes(&self) -> usize;

    /// An owned copy of the claim and the outcome.
    fn clone_boxed(&self) -> Box<dyn AgreedScalar>;
}

/// The cause data of `InconclusiveCause::ScalarAgrees`: the claim, and the
/// outcome both the exact evaluation and the generated code reached, so the
/// falsified harness item does not reproduce. It holds no predicate
/// verdict.
pub struct ScalarAgreement {
    agreed: Box<dyn AgreedScalar>,
}

impl ScalarAgreement {
    pub(crate) fn retaining(agreed: impl AgreedScalar) -> Self {
        Self {
            agreed: Box::new(agreed),
        }
    }

    /// The retained value, for the scalar replay to read back.
    pub(crate) fn agreed(&self) -> &dyn Any {
        self.agreed.as_ref()
    }

    /// Bytes this agreement adds to an encoded record beyond its fixed
    /// size: its operands and ranges, or its bindings, and its outcome.
    pub(crate) fn measured_bytes(&self) -> usize {
        self.agreed.measured_bytes()
    }
}

impl Clone for ScalarAgreement {
    fn clone(&self) -> Self {
        Self {
            agreed: self.agreed.clone_boxed(),
        }
    }
}

impl fmt::Debug for ScalarAgreement {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.agreed, formatter)
    }
}
