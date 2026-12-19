// SPDX-License-Identifier: AGPL-3.0-or-later
#[trace("FR-259-AC-6", "FR-259-AC-7", "FR-101-AC-1")]
#[test]
fn transition_identity_memo_readmits_smaller_allowances_without_losing_shared_bytes() {
    use filament_semantic_value::identity_limits::IdentityLimits;
    let world = World::new(&world::link());
    let mut system = world.system();
    let state = initial(&system);
    let expansion = system
        .successors(&state, &mut live_context())
        .expect("successors");
    let transition = &expansion
        .successors
        .first()
        .expect("an enabled transition")
        .0;
    let shared = system
        .shared_transition_key(transition)
        .expect("warm transition memo");
    let exact = u64::try_from(shared.len()).expect("complete transition length");
    for allowance in [exact - 1, 0] {
        let identity = IdentityLimits {
            input_bytes: allowance,
        };
        system = system.with_identity_limits(identity);
        let refused = system
            .shared_transition_key(transition)
            .expect_err("cached bytes re-admitted");
        let error =
            filament_canonical::to_vec(transition, filament_canonical::Limits::new(allowance))
                .expect_err("cold writer denial");
        assert_eq!(
            refused,
            fsl_foundation::diagnostic::EncodingRefusal::of(&error, identity)
        );
    }
    for allowance in [exact, u64::MAX, IdentityLimits::default().input_bytes] {
        system = system.with_identity_limits(IdentityLimits {
            input_bytes: allowance,
        });
        let admitted = system
            .shared_transition_key(transition)
            .expect("fitting memo");
        assert!(std::sync::Arc::ptr_eq(&shared, &admitted));
    }
}
