// SPDX-License-Identifier: AGPL-3.0-or-later
//! Facade for the source-free state-key types and canonical helpers.

pub(crate) use fsl_eval_kernel::{canonical_bytes, canonical_state_key, plain_digest, state_key};
use fsl_foundation::diagnostic::EncodingRefusal;
pub use fsl_eval_kernel::{
    IdentityMap, IdentitySet, StateKey, StateKeyMap, StateKeySet,
};

#[cfg(test)]
mod model_tests {
    use fsl_foundation::diagnostic::EncodingRefusal;
    use filament_semantic_value::identity_limits::IdentityLimits;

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
