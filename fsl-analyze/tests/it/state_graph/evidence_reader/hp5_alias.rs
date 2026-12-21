// SPDX-License-Identifier: AGPL-3.0-or-later
//! The envelope identifies the complete two-model input. Only the quantified
//! vault contributes transitions to the closed execution.

use crate::hyper_world::{other_document, Vault, World, KEY};
use fsl_replay::{
    GraphEvidenceEnvelope, GraphReplayResult, GraphReplaySettlement, ModelTraceRefusal,
    ModelTraceSubject, ReplayLimits, ReplayRefusal, ReplayResult, ReplaySource, SubjectIdentity,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use fsl_route::deadlock::{ItemObligation, ObligationKind};
use ix_trace_rs::trace;
use serde_json::{json, Value};

fn replay(
    alias: &str,
    atom: bool,
    evidence: &Value,
    omit_other_universe: bool,
) -> Result<GraphReplayResult, ReplayRefusal> {
    // Both vaults start at l = 1. Only V requires l = 0 to take a step.
    let mut world = World::with_second_model(
        Vault::Terminal,
        &[(1, 1)],
        &format!(
            "post OtherStep using v on N::Vault::step {{ self.l = i }}\n\
             hyper Reach using ep over behaviours exists trace a of {alias} \
             {{ eventually [0, 2] holds({atom}) }}"
        ),
    );
    world.extra.other_universe = Some(vec![KEY.to_owned()]);
    let graph = world.package.checker_record();
    let mut clock = fsl_package::temporal_clock_selection(
        graph.source().clone(),
        graph.hyper_clause_facts()[0].span(),
        fsl_package::ClockConfiguration::EventPosition {
            sequence_authority: "test-hyper-events".into(),
        },
    );
    clock.trace = Some("a".into());
    let clocks = [clock];
    let mut wire = crate::model_settle_support::request(
        &world.package,
        &clocks,
        &world.documents.document,
        world.documents.snapshots.iter(),
        world.extra.text.as_bytes(),
    );
    wire.documents
        .push(other_document(&world.documents.document));
    wire.replay_target = Default::default();
    wire.invocation = None;
    wire.source_invocation = None;
    wire.observation = None;
    let occurrence = world.extra.clause.occurrence().expect("Reach occurrence");
    let mut subject = world.subject();
    let trace = ModelTraceSubject {
        timed: None,
        initial: subject.simulation.initial.clone(),
        universes: subject.simulation.universes.clone(),
        expansion: subject.simulation.limits.expansion,
        stutter_closure: false,
    };
    if omit_other_universe {
        subject.simulation.universes.pop().expect("N universe");
    }
    wire.source = std::sync::Arc::new(ReplaySource::ModelGraph(Box::new(
        GraphEvidenceEnvelope::new(
            wire.obligation_identity.clone(),
            ItemObligation {
                subject: SubjectIdentity::of(&subject, fixture_bounds(), fixture_storage())
                    .expect("the fixture identity fits"),
                kind: ObligationKind::Authored(occurrence.clone()),
                reductions: Default::default(),
            },
            occurrence.clone(),
            occurrence.node().clone(),
            Vec::new(),
            wire.value_limits,
            Vec::new(),
            fsl_foundation::BackendId::new("fsl-en-1"),
            super::canonical(evidence),
        ),
    )));
    let ReplayResult::ModelGraph(result) =
        crate::model_intake_support::replay_model_graph_with_temporal_selections(
            wire,
            &world.package,
            &trace,
            &clocks,
            ReplayLimits::default(),
        )?
    else {
        panic!("expected a graph replay")
    };
    Ok(result)
}

#[trace("FR-170-AC-12", "FR-170-AC-11")]
#[test]
fn an_event_position_witness_and_trap_close_only_on_the_quantified_model() {
    let instance = json!({"type":"instance","parameter":null,"key":null});
    let initial = json!({"type":"model-path","initial":"0","steps":[]});
    let witness = json!({
        "type":"graph-evidence", "arm":"witness", "instance":instance,
        "paths":[{"path":initial, "source":{"type":"explored"}}]
    });
    let result = crate::state_graph::preserve_replay_stop(replay("V", true, &witness, false))
        .expect("V is terminal");
    assert!(
        matches!(result.settlement, GraphReplaySettlement::Reproduced),
        "{result:?}"
    );
    let error = crate::state_graph::preserve_replay_stop(replay("N", true, &witness, false))
        .expect_err("N can still step");
    assert!(
        matches!(&error, ReplayRefusal::ModelTrace(reason)
            if matches!(**reason, ModelTraceRefusal::HyperShape { .. })),
        "{error:?}"
    );
    let trap = json!({
        "type":"graph-evidence", "arm":"trap", "instance":instance, "stem":initial
    });
    let result = crate::state_graph::preserve_replay_stop(replay("V", false, &trap, false))
        .expect("V has no continuation");
    assert!(
        matches!(result.settlement, GraphReplaySettlement::Reproduced),
        "{result:?}"
    );
    assert_eq!(result.closure_nodes, Some(1));
    let error = crate::state_graph::preserve_replay_stop(replay("V", true, &witness, true))
        .expect_err("both universes identify the subject");
    assert!(
        matches!(
            error,
            ReplayRefusal::ModelGraphMismatch {
                member: "obligation_identity"
            }
        ),
        "{error:?}"
    );
}
