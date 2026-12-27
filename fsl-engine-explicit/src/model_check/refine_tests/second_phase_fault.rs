// SPDX-License-Identifier: AGPL-3.0-or-later
/// FR-143-AC-7 (TC-548 step 7): an internal fault of the second phase,
/// injected into a refinement whose safety half holds, makes the check
/// return a refusal carrying the fault and no outcome; with the real
/// classes the same request returns its outcome.
#[trace("TC-548", "FR-143-AC-7")]
#[test]
fn a_second_phase_fault_is_a_refusal_carrying_the_fault_and_no_outcome() {
    let world = World::new(&cas_refines_counter());
    fsl_eval::simulation::test_route::with_ctx(|ctx| {
    let outcome = check_with(request(&world), abstract_classes, None, None, ctx)
        .expect("the refinement is checked");
    assert!(matches!(outcome.safety, SafetyOutcome::Holds { .. }));
    assert!(outcome.liveness.is_some());

    let Err(ModelCheckRefusal::Fault(fault)) = check_with(request(&world), failing, None, None, ctx)
    else {
        panic!("the second phase's fault is a refusal");
    };
    assert_eq!(fault, InternalFault::new("refinement-liveness", "injected"));
    });
}
