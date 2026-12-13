// SPDX-License-Identifier: AGPL-3.0-or-later
mod scc_allocation_tests {
    use super::{lowering_scc_error, SemanticCheckRefusal};

    #[test]
    fn scc_allocation_failure_returns_a_typed_check_fault() {
        let mut allocation_probe = Vec::<u8>::new();
        let allocation = allocation_probe
            .try_reserve_exact(usize::MAX)
            .expect_err("usize::MAX cannot be reserved");
        let refusal = lowering_scc_error(
            super::super::scc::Error::<SemanticCheckRefusal>::Allocation(allocation),
        );

        assert_eq!(
            refusal.cause.code(),
            fsl_foundation::diagnostic::Code::RuntimeInvariant
        );
    }
}
