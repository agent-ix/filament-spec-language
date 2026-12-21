// SPDX-License-Identifier: AGPL-3.0-or-later
//! Undefined probabilistic evidence through a multi-post-state draw.

use crate::prob_world::{self, World};
use filament_exact::Cancel;
use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::TransitionSystem;
use fsl_foundation::RequestIndex;
use fsl_replay::{ModelCheckLimits, TerminalValue};
use ix_trace_rs::trace;
use serde_json::json;

/// FR-196-AC-12: an undefined path through a draw with multiple post-states
/// retains the complete selected key, so independent replay can refute the item.
#[trace("TC-641", "FR-196-AC-12", "FR-202-AC-5")]
#[test]
fn an_undefined_draw_with_multiple_post_states_refutes_the_item() {
    let world = World::new(&prob_world::tossed_coin(
        "probabilistic Seen using ev on M over (c: M::Coin) under every scheduler on origin\n\
         { probability >= 0.5 [ always[0,1] holds(c.v = 0) ] }\n",
    ));

    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let initial = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let actions = system
        .actions(&initial, &mut crate::route::TestRoot::new().exec())
        .unwrap()
        .unwrap();
    let toss = actions
        .iter()
        .find(|action| action.identity.operation.contains("toss"))
        .expect("the Coin::toss action is enabled");
    assert!(
        toss.draws.iter().any(|draw| draw.successors.len() >= 2),
        "one Coin::toss draw must have at least two post-states"
    );

    let analysis_request = world.request("Seen", ModelCheckLimits::default());
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let root = crate::route::TestRoot::new();
    let record = analyze_items(
        &Engines::fsl().unwrap(),
        vec![exact_probabilistic_item(
            RequestIndex::new(0),
            analysis_request,
            output_limits.value,
        )],
        root.bounds().cancel(),
        &root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output")
    .remove(0);

    assert!(
        matches!(record.terminal().map(|terminal| terminal.value()), Some(TerminalValue::Refuted)),
        "the scheduler's selected post-state that deletes the coin makes the read undefined; settlement: {:?}",
        record.settlement
    );
    let token = record
        .probabilistic_counterexample
        .expect("replayed undefined evidence accompanies refutation");
    let evidence = token.evidence();
    let undefined = token
        .undefined()
        .expect("the reproduction retains the undefined path");
    let [path] = evidence.paths.as_slice() else {
        panic!("undefined replay retains one path")
    };
    let [step] = path.steps.as_slice() else {
        panic!("the selected deletion is the first step")
    };
    assert_eq!(step.resolved.as_ref(), Some(&step.post_key));

    let replay = world
        .checker()
        .replay_undefined(
            &undefined.path.item,
            undefined,
            &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
            &Cancel::new(),
        )
        .expect("independent undefined replay succeeds");
    let fsl_replay::ProbabilityWitnessReplay::Reproduced(replayed) = replay else {
        panic!("the selected deletion outcome must replay to one model state")
    };
    assert_eq!(
        replayed
            .undefined()
            .expect("replay retains undefined evidence")
            .evaluation
            .site
            .position,
        1,
        "the post-state taken by the scheduler deletes the referenced coin"
    );

    let mut forged_witness =
        crate::exact_probabilistic_item::copy_undefined_with_system(&system, undefined);
    let [forged_path] = forged_witness.path.paths.as_mut_slice() else {
        panic!("forged undefined evidence retains one path")
    };
    let [forged_step] = forged_path.steps.as_mut_slice() else {
        panic!("forged undefined evidence retains one step")
    };
    let mut forged_key: serde_json::Value =
        serde_json::from_slice(forged_step.post_key.as_bytes()).expect("post key is JSON");
    let fields = forged_key.as_array_mut().expect("product key is an array");
    let binding = fields[1]
        .as_object_mut()
        .expect("the checked claim has a model binding");
    let identity = binding
        .get_mut("identity")
        .expect("reference key carries its object identity");
    *identity = json!("forged-object");
    let forged_key = fsl_replay::ProbabilityProductKey::from_canonical_bytes(
        serde_json::to_vec(&forged_key).expect("forged product key remains canonical JSON"),
    );
    forged_step.post_key = forged_key.clone();
    forged_step.resolved = Some(forged_key);

    assert!(matches!(
        world.checker().replay_undefined(
            &forged_witness.path.item,
            &forged_witness,
            &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
            &Cancel::new(),
        ),
        Err(fsl_replay::ProbabilityWitnessError::Refused)
    ));
}
