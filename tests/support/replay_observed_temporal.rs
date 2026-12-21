// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg(test)]
//! Original private observed-temporal source and packet fixtures.
use crate::temporal_fixture::fixture;
use crate::temporal_fixture::{
    counter, document_ref_and_bytes, snapshot, temporal_clock_selections, unit_and_packages,
    TEMPORAL_MOD_UNDEFINED,
};
use crate::temporal_input_fixture::Unit;
use fsl_replay_base::bounds::ReplayLimits;
use fsl_replay_base::result::ReplayResult;
use fsl_replay_certificate_check::execute::recompile::{
    run_spine_with_temporal_selections_and_execution_points, SpineUnit,
};
use fsl_replay_certificate_check::execute::refusal::ReplayRefusal;
use fsl_replay_certificate_check::request::decoder::ReplayRequestWire;
use fsl_replay_engine::execute::{replay, ReplayJob, ReplayRoute};
use fsl_semantics::model::observation::DocumentRef;
use std::collections::BTreeMap;
const OPERATIONS: &[&str] = &["noop"];
pub(crate) enum ObservedReplayExpectation {
    Formula,
    Undefined {
        cause: fsl_eval::temporal::UndefinedCause,
        atom_index: Option<usize>,
    },
}
pub(crate) struct ObservedReplayInput {
    pub(crate) wire: ReplayRequestWire,
    pub(crate) temporal_selections: Vec<fsl_package_base::TemporalClockSelection>,
}

impl std::ops::Deref for ObservedReplayInput {
    type Target = ReplayRequestWire;

    fn deref(&self) -> &Self::Target {
        &self.wire
    }
}

impl std::ops::DerefMut for ObservedReplayInput {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.wire
    }
}

pub(crate) fn replay_observed(
    input: ObservedReplayInput,
    replay_limits: ReplayLimits,
) -> Result<ReplayResult, ReplayRefusal> {
    let ObservedReplayInput {
        wire,
        temporal_selections,
    } = input;
    let packages = crate::replay_packages::package_input_for_wire(&wire);
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
        },
    );
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let mut ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    replay(ReplayJob {
        route: ReplayRoute::Source {
            temporal_selections: &temporal_selections,
        },
        ..ReplayJob::new(
            fsl_replay_certificate_check::request::decoder::decode(wire, replay_limits),
            &packages,
            replay_limits,
            &mut ctx,
            &mut output_owner,
            fixture.storage(),
        )
    })
}
pub(crate) fn observed_replay_request(
    name: &str,
    unit: Unit,
    values: &[i64],
    loop_start: Option<u64>,
    position: u64,
    expectation: ObservedReplayExpectation,
) -> ObservedReplayInput {
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_replay_base::identity::TracePosition;
    use fsl_replay_base::model_check::counterexample::ObservedTemporalStep;
    use fsl_replay_base::result::ReplaySource;
    use fsl_replay_base::target::{ReplayOverBinding, ReplayTarget};
    use fsl_replay_base::witness::{Witness, WitnessEnvelope, WitnessPacket};

    let (base, packages) = unit_and_packages(OPERATIONS);
    let header = "profile v = \"filament.value.complete/v1\";\n";
    let mut text = base.replacen(header, &format!("{header}{}", unit.profile()), 1);
    text.push_str(unit.clauses());
    let mut function_modes = BTreeMap::new();
    if text.contains("temporal_mod_undefined(") {
        text.push_str(TEMPORAL_MOD_UNDEFINED);
        function_modes.insert(
            "temporal_mod_undefined".to_owned(),
            filament_semantic_value::checking::CheckMode::Kernel,
        );
    }
    let source_bytes = text.into_bytes();
    let fixture_context = fsl_replay_base::test_support::FixtureContext::new();
    let exec = fixture_context.exec();
    let source_identity = fsl_foundation::SourceIdentity::new("agent-ix", "clause-run-fixture");
    let path = "counter-temporal.native";
    let temporal_selections = temporal_clock_selections(&source_identity, path, &source_bytes);
    let package_name = fsl_semantics::library::LibraryName::new("fixture").expect("a library name");
    let dependencies = fsl_replay_spine::spine::DependencyInput::default();
    let execution_points = fsl_replay_spine::spine::StateClauseExecutionPoints::new();
    let compiled =
        run_spine_with_temporal_selections_and_execution_points::<fsl_package::UseEmissionBudget>(
            SpineUnit {
                identity: &source_identity,
                package: &package_name,
                path,
                bytes: &source_bytes,
            },
            &packages,
            &dependencies,
            &execution_points,
            &temporal_selections,
            None,
            (!function_modes.is_empty()).then_some(&function_modes),
            fsl_replay_spine::spine::SpineLimits::default(),
            &exec,
        )
        .expect("the temporal fixture compiles with its explicit clock selection");
    let package = compiled.checked.package();
    let (clause_node, clause_facts) = package
        .checked()
        .temporal_clauses()
        .iter()
        .zip(package.checker_record().temporal_clause_facts())
        .find(|(node, _)| node.clause().name() == name)
        .expect("the fixture temporal clause exists");
    let node = clause_node.identity().clone();
    let occurrence = OccurrenceKey::new(node.clone(), clause_node.claim().clone());
    let domain_document = packages.values().next().expect("one model package");
    let documents: Vec<(DocumentRef, Vec<u8>)> = values
        .iter()
        .enumerate()
        .map(|(index, value)| {
            document_ref_and_bytes(&format!("replay-counter-{index}"), |label| {
                snapshot(label, "current", &[counter("c1", *value)])
            })
        })
        .collect();
    let document_refs: Vec<_> = documents
        .iter()
        .map(|(document, _)| ObservedTemporalStep {
            document: document.clone(),
        })
        .collect();
    let target = ReplayTarget::state_clause(
        fsl_foundation::QualifiedName::new(vec![
            fsl_replay_base::test_support::fixture_identifier(name),
        ])
        .expect("qualified name"),
    );
    let mut wire = crate::wire_fixture::request_from_package(
        compiled.emitted.package().bytes(),
        &source_bytes,
        &domain_document.to_json_bytes(),
        &documents,
        target.clone(),
    );
    wire.replay_target.over = Some(ReplayOverBinding {
        population: fsl_semantics::model::key::PopulationKey::decode(fixture::id("counters")),
        key: "c1".to_owned(),
    });
    let kind = match expectation {
        ObservedReplayExpectation::Formula => {
            fsl_replay_base::model_check::counterexample::ObservedTemporalKind::Formula
        }
        ObservedReplayExpectation::Undefined { cause, atom_index } => {
            let locus = match atom_index {
                None => clause_node
                    .clause()
                    .formula()
                    .nodes()
                    .iter()
                    .position(|node| {
                        matches!(node, filament_checked::model::temporal::FormulaNode::Holds)
                    })
                    .and_then(|index| clause_node.clause().formula().node_id(index))
                    .map(|node| {
                        filament_checked::model::temporal::FormulaNodeId::from_arena_index(
                            node.index(),
                        )
                    })
                    .expect("the formula has a holds atom"),
                Some(index) => clause_node
                    .clause()
                    .formula()
                    .node_id(index)
                    .map(|node| {
                        filament_checked::model::temporal::FormulaNodeId::from_arena_index(
                            node.index(),
                        )
                    })
                    .expect("the formula node exists"),
            };
            fsl_replay_base::model_check::counterexample::ObservedTemporalKind::UndefinedEvaluation {
                locus: fsl_eval::temporal::ObservedLocus::Atom(locus),
                cause,
            }
        }
    };
    let payload = fsl_replay_base::model_check::counterexample::ObservedTemporalCounterexample {
        prefix: document_refs,
        loop_start,
        fairness: clause_node.clause().fairness().to_vec(),
        interval: match &kind {
            fsl_replay_base::model_check::counterexample::ObservedTemporalKind::Formula => {
                clause_facts.operators().iter().find_map(|operator| {
                    match operator.interval.as_ref() {
                        Some(filament_checked::model::temporal::CheckedInterval::Steps(
                            interval,
                        )) => Some(*interval),
                        _ => None,
                    }
                })
            }
            fsl_replay_base::model_check::counterexample::ObservedTemporalKind::UndefinedEvaluation { .. } => None,
        },
        kind,
        trace_position: fsl_eval::temporal::TemporalPosition::new(position),
    };
    let packet = WitnessPacket::<
        fsl_replay_base::model_check::counterexample::ObservedTemporalCounterexample,
    > {
        obligation_identity: Some(wire.obligation_identity.clone()),
        occurrence_key: Some(occurrence),
        clause_node: Some(node),
        replay_target: target
            .try_into()
            .expect("the fixture replay target is external"),
        profile_selections: Some(Vec::new()),
        run_limits: Some(wire.value_limits),
        declared_domains: Some(Vec::new()),
        backend: Some("kani-backend-1".to_owned()),
        trace_position: Some(Some(TracePosition::new(position.to_string()))),
        source: Some(fsl_replay_base::witness::EnvelopeSource::Witness(
            Witness::parse("<<<assertion|temporal_harness|temporal|>>>").unwrap(),
        )),
        family_payload: Some(payload),
    };
    let envelope = WitnessEnvelope::reconstruct(
        packet,
        ReplayLimits::default(),
        fixture_context.bounds(),
        fixture_context.storage(),
    )
    .expect("the typed temporal envelope reconstructs");
    wire.source = std::sync::Arc::new(ReplaySource::ObservedTemporal(Box::new(envelope)));
    ObservedReplayInput {
        wire,
        temporal_selections,
    }
}

pub(crate) fn rewrite_observed_payload(
    wire: ObservedReplayInput,
    rewrite: impl FnOnce(
        &mut fsl_replay_base::model_check::counterexample::ObservedTemporalCounterexample,
    ),
) -> ObservedReplayInput {
    rewrite_observed_packet(wire, |packet| {
        rewrite(
            packet
                .family_payload
                .as_mut()
                .expect("the envelope carries its temporal payload"),
        );
    })
}

pub(crate) fn rewrite_observed_packet(
    mut wire: ObservedReplayInput,
    rewrite: impl FnOnce(
        &mut fsl_replay_base::witness::WitnessPacket<
            fsl_replay_base::model_check::counterexample::ObservedTemporalCounterexample,
        >,
    ),
) -> ObservedReplayInput {
    let fsl_replay_base::result::ReplaySource::ObservedTemporal(envelope) = wire.source.as_ref()
    else {
        unreachable!("the helper constructs an observed source");
    };
    let fixture_context = fsl_replay_base::test_support::FixtureContext::new();
    let mut packet = envelope
        .to_packet(fixture_context.bounds(), fixture_context.storage())
        .expect("external target encodes");
    rewrite(&mut packet);
    let envelope = fsl_replay_base::witness::WitnessEnvelope::<
        fsl_replay_base::model_check::counterexample::ObservedTemporalCounterexample,
    >::reconstruct(
        packet,
        ReplayLimits::default(),
        fixture_context.bounds(),
        fixture_context.storage(),
    )
    .expect("the changed payload remains a complete envelope");
    wire.source = std::sync::Arc::new(fsl_replay_base::result::ReplaySource::ObservedTemporal(
        Box::new(envelope),
    ));
    wire
}
