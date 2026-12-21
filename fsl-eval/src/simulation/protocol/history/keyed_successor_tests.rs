// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compare the pending-delivery journal's retained sort keys to ordinary expansion.

use crate::simulation::model::ModelSystem;
use crate::simulation::protocol::{
    MemoryModel, MemorySelection, ProtocolSystem, Ra, ResolvedMemory, Tso,
};
use crate::simulation::{SubjectSystem, TransitionSystem};
use filament_semantic_value::memory::MemoryModelName;
use ix_trace_rs::trace;

fn compare<M: MemoryModel>(system: ProtocolSystem<'_, M>) {
    use crate::simulation::explore::InitialStream;
    let bounds = crate::simulation::test_route::bounds();
    let mut ctx = crate::simulation::test_route::root(&bounds);
    let system = system.with_cycle_keys(Default::default());
    let mut state = system.initial_iter().next_with(&mut ctx).unwrap().unwrap();
    let mut branched = false;
    for _ in 0..8 {
        let (ordinary, cut) = system.successors_bounded(&state, &mut ctx).unwrap();
        let (keyed, retained_cut) = system
            .successors_with_transition_keys(&state, &mut ctx)
            .unwrap();
        assert_eq!(cut, retained_cut);
        assert_eq!(ordinary.successors.len(), keyed.successors.len());
        branched |= ordinary.successors.len() > 1;
        let mut previous = None;
        for ((transition, post), ((key, retained), next)) in
            ordinary.successors.iter().zip(&keyed.successors)
        {
            assert_eq!(transition, retained);
            assert_eq!(&system.transition_key(transition).unwrap(), key);
            assert!(previous.is_none_or(|earlier| earlier <= key));
            previous = Some(key);
            assert_eq!(
                system.state_key(post, &ctx).unwrap(),
                system.state_key(next, &ctx).unwrap()
            );
        }
        let Some((_, next)) = ordinary.successors.into_iter().next() else {
            break;
        };
        state = next;
    }
    assert!(
        branched,
        "exercise the sort order of multiple admitted successors"
    );
}

#[trace("FR-101-AC-1")]
#[test]
fn keyed_successors_reuse_ordered_transition_bytes_for_sc_tso_and_ra() {
    let models = crate::simulation::protocol::history::test_kit::package_input([include_bytes!(
        "../../../../../examples/config-version/model.semantic-ir.json"
    )
    .as_slice()])
    .unwrap();
    let text = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "example/config-version";
protocol Flow using p over (input: Boolean) on origin {
    role Observer on M::ConfigVersion;
    run parallel Both {
        branch left sequence Left { check A using v { true }; }
        branch right sequence Right { check B using v { true }; }
    } join all [left, right];
    finish End as (finished: Boolean) { true };
}
"#;
    super::over_domain_tests::fixture_source_with_models_and_subjects(
        text,
        &models,
        |source, package, subject, _| {
            let protocol = source
                .model
                .source_package()
                .unwrap()
                .checked()
                .protocol("Flow")
                .unwrap();
            let selected = |model| {
                let parallel = subject.memory.parallels()[0].parallel.clone();
                crate::model_subject::ProtocolSubject {
                    model: crate::model_subject::ModelSubject {
                        simulation: subject.model.simulation.clone(),
                        proof_bounds: crate::simulation::protocol::history::test_kit::proof_bounds(
                            &subject.model.proof_bounds,
                        ),
                    },
                    protocol: subject.protocol.clone(),
                    over: subject.over.clone(),
                    roles: subject.roles.clone(),
                    capacities: subject.capacities.clone(),
                    memory: ResolvedMemory::resolve(
                        protocol,
                        &[MemorySelection { parallel, model }],
                    )
                    .unwrap(),
                }
            };
            let bounds = crate::simulation::test_route::bounds();
            let mut ctx = crate::simulation::test_route::root(&bounds);
            compare({
                let model = ModelSystem::new(subject.model.simulation.clone(), &mut ctx).unwrap();
                ProtocolSystem::new(
                    model,
                    &selected(MemoryModelName::Tso),
                    Tso::new(4),
                    &mut ctx,
                )
                .unwrap()
            });
            compare({
                let model = ModelSystem::new(subject.model.simulation.clone(), &mut ctx).unwrap();
                ProtocolSystem::new(model, &selected(MemoryModelName::Ra), Ra::new(4), &mut ctx)
                    .unwrap()
            });
            compare(source);
            compare(package);
        },
    );
}
