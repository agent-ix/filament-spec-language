// SPDX-License-Identifier: AGPL-3.0-or-later
//! Facade for the source-free state-key types and canonical helpers.

pub(crate) use fsl_eval_kernel::{canonical_bytes, canonical_state_key, plain_digest, state_key};
pub use fsl_eval_kernel::{
    IdentityMap, IdentitySet, StateKey, StateKeyError, StateKeyMap, StateKeySet,
};

impl From<StateKeyError> for crate::simulation::NotSimulated {
    /// An encoding refusal stays a key-encoding refusal; a kernel stop stays
    /// a stop.
    fn from(error: StateKeyError) -> Self {
        match error {
            StateKeyError::Encoding(refusal) => Self::KeyEncoding(refusal),
            StateKeyError::Stopped(stop) => Self::Stopped(stop),
            StateKeyError::NotAStop(stop) => {
                Self::KernelFailure(crate::simulation::ExpansionFailure::from_stop(stop.0))
            }
        }
    }
}

impl From<StateKeyError> for crate::simulation::protocol::ReachRefusal {
    /// An encoding refusal stays one; a kernel stop ends the search as an
    /// expansion stop.
    fn from(error: StateKeyError) -> Self {
        match error {
            StateKeyError::Encoding(refusal) => Self::Encoding(refusal),
            StateKeyError::Stopped(stop) => {
                Self::Expansion(crate::simulation::ExpansionFailure::Stopped(stop))
            }
            StateKeyError::NotAStop(stop) => {
                Self::Expansion(crate::simulation::ExpansionFailure::from_stop(stop.0))
            }
        }
    }
}

impl From<StateKeyError> for crate::model_subject::AtomStop {
    /// An encoding refusal stays one; a kernel stop is carried unchanged.
    fn from(error: StateKeyError) -> Self {
        match error {
            StateKeyError::Encoding(refusal) => Self::Encoding(refusal),
            StateKeyError::Stopped(stop) => Self::Stopped(stop),
            StateKeyError::NotAStop(stop) => {
                Self::Unobservable(crate::simulation::ExpansionFailure::from_stop(stop.0))
            }
        }
    }
}

impl From<StateKeyError> for crate::simulation::model::TaskAutomatonRefusal {
    /// An encoding refusal stays one; a kernel stop is carried unchanged.
    fn from(error: StateKeyError) -> Self {
        match error {
            StateKeyError::Encoding(refusal) => Self::Key(refusal),
            StateKeyError::Stopped(stop) => {
                Self::Source(crate::simulation::model::TimedStop::from(stop))
            }
            StateKeyError::NotAStop(stop) => {
                Self::KernelFailure(crate::simulation::ExpansionFailure::from_stop(stop.0))
            }
        }
    }
}

impl From<StateKeyError> for crate::simulation::model::TaskProductStateKeyRefusal {
    /// An encoding refusal stays one; a kernel stop is carried unchanged.
    fn from(error: StateKeyError) -> Self {
        match error {
            StateKeyError::Encoding(refusal) => Self::Source(refusal),
            StateKeyError::Stopped(stop) => Self::Stopped(stop),
            StateKeyError::NotAStop(stop) => {
                match crate::simulation::ExpansionFailure::from_stop(stop.0) {
                    crate::simulation::ExpansionFailure::Stopped(record) => Self::Stopped(record),
                    crate::simulation::ExpansionFailure::Allocation { requested_bytes } => {
                        Self::Allocation { requested_bytes }
                    }
                    failure @ (crate::simulation::ExpansionFailure::Fault(_)
                    | crate::simulation::ExpansionFailure::NativePredicateProvider(_)) => {
                        Self::Fault(failure.catalog_code())
                    }
                }
            }
        }
    }
}

impl From<StateKeyError> for crate::simulation::model::ModelKeyError {
    /// An encoding refusal stays one; a kernel stop is carried unchanged.
    fn from(error: StateKeyError) -> Self {
        match error {
            StateKeyError::Encoding(refusal) => Self::Encoding(refusal),
            StateKeyError::Stopped(stop) => Self::Stopped(stop),
            StateKeyError::NotAStop(stop) => Self::KernelFailure(stop),
        }
    }
}

impl From<StateKeyError> for crate::simulation::model::ModelBasedTestError {
    /// An encoding refusal stays one; a kernel stop uses the canonical
    /// expansion outcome, including its allocation and fault arms.
    fn from(error: StateKeyError) -> Self {
        match error {
            StateKeyError::Encoding(refusal) => Self::Key(refusal),
            StateKeyError::Stopped(stop) => {
                Self::Expansion(crate::simulation::ExpansionFailure::Stopped(stop))
            }
            StateKeyError::NotAStop(stop) => {
                Self::Expansion(crate::simulation::ExpansionFailure::from_stop(stop.0))
            }
        }
    }
}

impl From<StateKeyError> for crate::hyper::ClosedStop {
    /// An encoding refusal stays one; a cancellation is carried unchanged and
    /// any other kernel stop ends the enumeration as an expansion stop.
    fn from(error: StateKeyError) -> Self {
        match error {
            StateKeyError::Encoding(refusal) => Self::Encoding(refusal),
            StateKeyError::Stopped(stop) => {
                Self::Expansion(crate::simulation::ExpansionFailure::Stopped(stop))
            }
            StateKeyError::NotAStop(stop) => {
                Self::Expansion(crate::simulation::ExpansionFailure::from_stop(stop.0))
            }
        }
    }
}

#[cfg(test)]
mod model_tests {
    use filament_semantic_value::identity_limits::IdentityLimits;
    use fsl_foundation::diagnostic::EncodingRefusal;

    #[test]
    fn a_failed_reservation_is_allocation_failed_not_no_encoding() {
        let refusal = EncodingRefusal::of(
            &filament_canonical::Error::Allocation { requested: 4096 },
            IdentityLimits::default(),
        );
        assert_eq!(refusal, EncodingRefusal::Allocation { requested: 4096 });
        let code = crate::simulation::NotSimulated::KeyEncoding(refusal)
            .catalog_code()
            .expect("an allocation failure has a catalog code");
        assert_eq!(code.code(), "resource_exhausted");
        assert_eq!(code.cause(), "allocation-failed");
    }
}
