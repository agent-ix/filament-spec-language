// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original effective-copy work, under the same real construction owner.

use super::values::NativeValues;
use crate::simulation::model::ModelKeyError;
use filament_exact::{Cancel, Value};
use fsl_foundation::budget::{
    admit_effective_copy_work, admit_value_funding_request, DiagnosticBudget,
};
use ix_trace_rs::trace;

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn original_shared_preflight_matches_native_effective_copy_work() {
    super::source_tests::with_fixture(|_, value, _| {
        let Value::Reference(reference) = value else {
            panic!("original Source reference")
        };
        let input = reference.object_type();
        let owner = DiagnosticBudget::new(10_000_000, super::source_tests::LIMITS, &Cancel::new());
        let mut values = NativeValues::new(&owner);
        let mut prefunded = None;
        let mut planned_work = None;
        let result = values.construct_value(
            &mut |_, _, admission| {
                // SAME logical before-copy hook, not a second native initializer.
                admission
                    .retain_effective_input(input)
                    .map_err(|_| crate::simulation::protocol::history::admission::unwound())?;
                let before = owner.usage().work_units;
                admit_effective_copy_work(
                    input,
                    admission,
                    &mut || crate::simulation::protocol::history::admission::unwound(),
                    &mut || ModelKeyError::SizeOverflow,
                )?;
                planned_work = Some(owner.usage().work_units - before);
                prefunded = Some(input.clone());
                Ok(None)
            },
            super::source_tests::SESSION,
        );
        assert!(matches!(result, Ok(None)));
        let copied = prefunded.expect("original native Clone");
        assert_eq!(&copied, input);
        let owner = DiagnosticBudget::new(10_000_000, super::source_tests::LIMITS, &Cancel::new());
        let mut values = NativeValues::new(&owner);
        let mut native = None;
        let mut native_work = None;
        let result = values.construct_value(
            &mut |_, _, admission| {
                let before = owner.usage().work_units;
                // This independent actual funded copy pays its OWN native init
                // events. Do NOT replay the prefunded clone's logical copy input.
                native = Some(input.try_clone_with_funding(&mut |request| {
                    admit_value_funding_request(
                        request,
                        admission,
                        &mut || crate::simulation::protocol::history::admission::unwound(),
                        &mut || ModelKeyError::SizeOverflow,
                    )
                }));
                native_work = Some(owner.usage().work_units - before);
                Ok(None)
            },
            super::source_tests::SESSION,
        );
        assert!(matches!(result, Ok(None)));
        let Some(Ok(native)) = native else {
            panic!("actual original funded native copy")
        };
        assert_eq!(&native, input);
        assert_eq!(
            planned_work, native_work,
            "same native dispatch/owner/text-copy body"
        );
        let bytes: u64 = input
            .owner_chain()
            .iter()
            .map(|part| {
                u64::try_from(part.package().len() + part.node().len())
                    .expect("finite original fixture")
            })
            .sum();
        assert_eq!(
            planned_work,
            Some(1 + u64::try_from(input.owner_chain().len()).unwrap() + bytes)
        );
    });
}
