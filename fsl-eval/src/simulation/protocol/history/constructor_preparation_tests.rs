// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original native constructor products, retained together through refusal.

use ix_trace_rs::trace;

use crate::model_subject::ProtocolSubject;
use crate::simulation::protocol::{
    ProtocolLoopProofKind, ProtocolLoopProofTarget, ProtocolPreparation, ProtocolRefusal,
    ProtocolSystem, Sc,
};

fn late_refusal<'a>(system: ProtocolSystem<'a, Sc>, subject: &'a ProtocolSubject<'a>) {
    // Actual valid system and actual original subject are fixture inputs. The
    // second constructor's supplied target is its genuine non-repeat root.
    let root = system.program.root;
    assert!(system.program.repeat(root).is_err());
    let source = system.protocol.is_some();
    system
        .model
        .precheck_observation(&crate::simulation::test_route::root(
            &crate::simulation::test_route::bounds(),
        ))
        .expect("original first-state generation succeeds")
        .expect("actual admitted first state");
    let model = system.model;
    let target = Some(ProtocolLoopProofTarget {
        repeat: root,
        kind: ProtocolLoopProofKind::Invariant,
    });
    let finish = |result: Result<ProtocolSystem<'a, Sc>, ProtocolRefusal>,
                  recovered: Option<ProtocolPreparation<'a>>| {
        assert!(matches!(result, Err(ProtocolRefusal::Fault(_))));
        let preparation = recovered.expect("actual constructor retains its original model");
        assert!(matches!(
            preparation.model().prepared_precheck_state(),
            Some(Some(_))
        ));
        let execution = preparation
            .execution
            .as_ref()
            .expect("late refusal retains actual Program");
        assert_eq!(execution.program.root, root);
        assert_eq!(execution.protocol.is_some(), source);
        match (
            preparation.model().source_package(),
            subject.model.simulation.source_package(),
        ) {
            (Some(actual), Some(expected)) => assert!(std::ptr::eq(actual, expected)),
            (None, None) => {
                assert!(std::ptr::eq(
                    preparation
                        .model()
                        .input()
                        .admitted_package()
                        .expect("actual Bare input"),
                    subject
                        .model
                        .simulation
                        .admitted_package()
                        .expect("original Bare subject"),
                ));
            }
            _ => panic!("the original source/package owner cannot change"),
        }
        // The model-only compatibility continuation moves exactly this model
        // back out, dropping its own optional execution products first.
        let model = preparation.into_model();
        assert!(matches!(model.prepared_precheck_state(), Some(Some(_))));
    };
    if source {
        {
            let bounds = crate::simulation::test_route::bounds();
            let mut ctx = crate::simulation::test_route::root(&bounds);
            ProtocolSystem::new_with_preparation_recovery(
                model, subject, Sc, target, &mut ctx, finish,
            );
        }
    } else {
        {
            let bounds = crate::simulation::test_route::bounds();
            let mut ctx = crate::simulation::test_route::root(&bounds);
            ProtocolSystem::new_package_with_preparation_recovery(
                model, subject, Sc, target, &mut ctx, finish,
            );
        }
    }
}

#[trace("FR-226-AC-13", "FR-226-AC-16", "FR-125-AC-9")]
#[test]
fn actual_source_and_bare_constructor_keep_their_model_and_reached_program_together() {
    let models = crate::simulation::protocol::history::test_kit::package_input([include_bytes!(
        "../../../../../examples/config-version/model.semantic-ir.json"
    )
    .as_slice()])
    .expect("original fixture model");
    let text = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "example/config-version";
protocol Flow using p over (input: Boolean) on origin {
    role Observer on M::ConfigVersion;
    run sequence Main { check Ready using v { true }; }
    finish End as (finished: Boolean) { true };
}
"#;
    super::over_domain_tests::fixture_source_with_models_and_subjects(
        text,
        &models,
        |source, bare, source_subject, bare_subject| {
            late_refusal(source, source_subject);
            late_refusal(bare, bare_subject);
        },
    );
}
