// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051: the definitional reference runs a whole checked model to a truth
//! value for a state-graph claim. The expected values are ADR-022 section 7's
//! hand-derived verdicts, never the analyzer's.

use filament_exact::Value;
use fsl_definitional_reference::{
    ReferenceFiniteState, ReferenceModel, ReferenceObject, ReferenceOperation,
};
use fsl_replay_base::test_support::{
    fixture_integer_value, fixture_key, fixture_object_reference,
    prelude::{FixtureContext, FixtureNumberExt},
};
use ix_trace_rs::trace;

use crate::graph_world::World;

fn state(object: &str, fields: &[(&str, i64)]) -> ReferenceFiniteState {
    ReferenceFiniteState::new(fields.iter().map(|(field, value)| {
        (
            object.to_owned(),
            (*field).to_owned(),
            Value::Integer(fixture_integer_value(i128::from(*value))),
        )
    }))
    .expect("the hand-written start is a finite valuation")
}

/// The reference's verdict on claim `name` of `world`, whose one object `key`
/// of type `type_name` starts at `start` and which runs `operations`.
fn verdict(
    world: &World,
    key: &str,
    type_name: &str,
    operations: &[&str],
    start: &[(&str, i64)],
    name: &str,
) -> bool {
    let graph = world.package.checker_record();
    let reference = Value::Reference(world.reference(key));
    let objects = [ReferenceObject {
        id: key.to_owned(),
        type_name: type_name.to_owned(),
        reference: Value::Reference(world.reference(key)),
    }];
    let operations: Vec<_> = operations
        .iter()
        .map(|operation| ReferenceOperation {
            operation: (*operation).to_owned(),
            receiver: key.to_owned(),
        })
        .collect();
    let model = ReferenceModel::explore(graph, &objects, &operations, &[state(key, start)])
        .expect("the model is inside the reference fragment");
    model
        .decide_state_graph_claim(graph, world.claim(name), &[reference])
        .expect("the claim is inside the reference fragment")
}

/// ADR-022 7.2: from `Mid` the game can reach `Lost`, from which no operation
/// leaves, so `CanStillWin` is false; with `restart` (`Lost -> Start`) every
/// reachable state still reaches `Won`, so it is true.
#[test]
fn reference_decides_always_possible_by_the_backward_fixpoint() {
    use crate::graph_world::{game_world, CAN_STILL_WIN};
    let claim = "CanStillWin";
    let play = &["play", "win", "lose"];
    let trapped = game_world(false, false, CAN_STILL_WIN);
    assert!(!verdict(
        &trapped,
        "g",
        "Game",
        play,
        &[("phase", 0)],
        claim
    ));
    let restart = game_world(false, true, CAN_STILL_WIN);
    assert!(verdict(
        &restart,
        "g",
        "Game",
        &["play", "win", "lose", "restart"],
        &[("phase", 0)],
        claim
    ));
}

/// `possible` holds when every initial state reaches the target: phase 3 is
/// reachable from `Start`; a phase that is both 2 and 3 is reachable from
/// nowhere.
#[test]
fn reference_decides_possible_from_every_initial_state() {
    use crate::graph_world::game_world;
    let world = game_world(
        false,
        false,
        "possible Wins using v over (x: G::Game) { x.phase = 3 }\n\
         possible Both using v over (x: G::Game) { x.phase = 2 and x.phase = 3 }\n",
    );
    let play = &["play", "win", "lose"];
    assert!(verdict(&world, "g", "Game", play, &[("phase", 0)], "Wins"));
    assert!(!verdict(&world, "g", "Game", play, &[("phase", 0)], "Both"));
}

/// ADR-022 7.3: from `a = 0, b = 0` the steps may come in either order, two
/// distinct paths to `done`; sequencing `stepB` after `stepA` leaves one.
#[test]
fn reference_decides_unique_path_by_counting_edge_sequences() {
    use crate::graph_world::job_world;
    let steps = &["stepA", "stepB", "finish"];
    let start = &[("a", 0), ("b", 0), ("done", 0)];
    assert!(!verdict(
        &job_world(false, false),
        "j",
        "Job",
        steps,
        start,
        "InOneWay"
    ));
    assert!(verdict(
        &job_world(true, false),
        "j",
        "Job",
        steps,
        start,
        "InOneWay"
    ));
}

/// Disjunction and implication in a claim predicate are evaluated, not
/// refused: phase 2 or 3 is reachable; "phase 2 and 3" in either order is not;
/// phase 3 together with "3 implies 2" is not.
#[test]
fn reference_evaluates_disjunction_and_implication_in_claim_predicates() {
    use crate::graph_world::game_world;
    let world = game_world(
        false,
        false,
        "possible Either using v over (x: G::Game) { x.phase = 2 or x.phase = 3 }\n\
         possible Never using v over (x: G::Game) { x.phase = 2 and x.phase = 3 or x.phase = 3 and x.phase = 2 }\n\
         possible Vacuous using v over (x: G::Game) { x.phase = 3 and (x.phase = 3 implies x.phase = 2) }\n",
    );
    let play = &["play", "win", "lose"];
    assert!(verdict(
        &world,
        "g",
        "Game",
        play,
        &[("phase", 0)],
        "Either"
    ));
    assert!(!verdict(
        &world,
        "g",
        "Game",
        play,
        &[("phase", 0)],
        "Never"
    ));
    assert!(!verdict(
        &world,
        "g",
        "Game",
        play,
        &[("phase", 0)],
        "Vacuous"
    ));
}

/// The checked graph of `unit` over the domain package `document`.
fn checked(unit: &str, document: &[u8]) -> fsl_semantics::check::SourceCheckedGraph {
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("reference-model", "frames"),
        "unit.native",
        unit.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the source is within parser limits");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let built = fsl_forms::build_unit(&parsed).expect("the source builds as a unit");
    let fixture = FixtureContext::new();
    let packages = fsl_model_intake::package_input([document], fixture.bounds(), fixture.storage())
        .expect("the model package");
    let models = fsl_semantics::model::intake::admit_unit(
        &built.selections().models,
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the model is admitted");
    fsl_semantics::check::PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "reference-model".to_owned(),
        built,
        models,
        Vec::new(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the unit assembles")
    .check(
        filament_semantic_value::checking::CheckMode::Linked,
        filament_semantic_value::checking::CheckingLimits::default(),
        &fsl_definitional_reference::ReferenceRewardEvaluator,
    )
    .expect("the unit checks")
}

/// A coin with the bits `v` and `w`, whose operation `set` writes `v` and
/// whose postcondition accepts every post-state.
fn framed_coin() -> crate::prob_world::Model {
    let mut model = crate::prob_world::tossed_coin("");
    let bit = model.fields[0].1.clone();
    model.fields.push(("w", bit));
    model.operations[0].name = "set";
    model.operations[0].parameters = Vec::new();
    model.operations[0].modifies = vec!["v"];
    model.operations[0].deletes = false;
    model.body = "post Any using v on M::Coin::set { true }\n".to_owned();
    model
}

/// The post-states the reference accepts for `set` on the coin `c` from the
/// all-zero state, over the bits `c.v`, `d.v` and `c.w`.
fn framed_successors(
    graph: &fsl_semantics::check::SourceCheckedGraph,
) -> Result<Vec<String>, fsl_definitional_reference::ReferenceRefusal> {
    use filament_exact::{EffectiveId, PathSegment, UniverseId};
    let clause = graph
        .checked()
        .state_clause("Any")
        .expect("the postcondition");
    let fixture = FixtureContext::new();
    let owner = clause
        .context()
        .checked_owner_effective_type(fixture.bounds(), fixture.storage())
        .expect("the coin context fits the fixture bounds");
    let context = EffectiveId::construct(
        owner.as_ref(),
        clause.context().original().clone(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the coin context retains its original identity");
    let node = fixture_key("test/tossed", vec![PathSegment::Text("Coin".to_owned())], 0);
    let universe = UniverseId::construct(node, fixture.bounds(), fixture.storage())
        .expect("a receiver identity");
    let receiver = Value::Reference(fixture_object_reference(universe, context, "c"));
    let bits = || {
        vec![
            Value::Integer(fixture_integer_value(i128::from(0_i64))),
            Value::Integer(fixture_integer_value(i128::from(1_i64))),
        ]
    };
    let states = ReferenceFiniteState::enumerate(
        [("c", "v"), ("d", "v"), ("c", "w")]
            .map(|(object, field)| (object.to_owned(), field.to_owned(), bits()))
            .into_iter()
            .collect(),
    )?;
    let transition = fsl_definitional_reference::ReferenceTransitionGraph::from_operation(
        graph,
        "set",
        &[receiver],
        states,
    )?;
    let zero = transition
        .states()
        .iter()
        .position(|state| !state_text(state).contains("=1"))
        .expect("the all-zero state");
    Ok(transition
        .successors(zero)
        .expect("a state of the graph")
        .iter()
        .map(|next| state_text(&transition.states()[*next]))
        .collect())
}

/// The `object.field=value` text of the three framed fields.
fn state_text(state: &ReferenceFiniteState) -> String {
    [("c", "v"), ("c", "w"), ("d", "v")]
        .map(|(object, field)| match state.field(object, field) {
            Some(Value::Integer(value)) => {
                format!("{object}.{field}={}", value.fixture_to_string())
            }
            other => panic!("{object}.{field} is not an integer field: {other:?}"),
        })
        .join(" ")
}

/// FR-1051-AC-19: the reference reads an operation's checked frame: a write
/// of every object's field changes it on each object, a receiver write only on
/// the receiver, and no other field changes; a creation or a deletion refuses.
#[trace("FR-1051-AC-19")]
#[test]
fn reference_reads_the_checked_operation_frame() {
    let model = framed_coin();
    for (document, accepted) in [
        (model.unit_and_document(), 4),
        (model.unit_and_receiver_scoped_document(), 2),
    ] {
        let (unit, document) = document;
        let graph = checked(&unit, &document);
        assert_eq!(
            fsl_definitional_reference::validate_tiny_fragment(&graph),
            Ok(())
        );
        let successors = framed_successors(&graph).expect("a field-writing frame");
        assert_eq!(successors.len(), accepted, "{successors:#?}");
        // `c.w` is outside the frame, so no accepted post-state sets it.
        assert!(
            successors.iter().all(|state| state.contains("c.w=0")),
            "{successors:#?}"
        );
    }

    for member in ["creates", "deletes"] {
        let (unit, document) = model.unit_and_document();
        let mut document: serde_json::Value =
            serde_json::from_slice(&document).expect("the model is JSON");
        for declared in document["types"].as_array_mut().expect("types") {
            if let Some(operations) = declared
                .get_mut("operations")
                .and_then(serde_json::Value::as_array_mut)
            {
                for operation in operations {
                    operation["frame"][member] = serde_json::json!([model.ident("Coin")]);
                }
            }
        }
        let graph = checked(&unit, &serde_json::to_vec(&document).expect("JSON"));
        let refused = [
            fsl_definitional_reference::validate_tiny_fragment(&graph).err(),
            framed_successors(&graph).err(),
        ]
        .map(|refusal| refusal.map(|refusal| refusal.construct));
        assert_eq!(
            refused,
            [(); 2].map(|()| Some("object creation or deletion effect".to_owned())),
            "{member}"
        );
    }
}
