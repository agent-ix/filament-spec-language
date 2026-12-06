// SPDX-License-Identifier: AGPL-3.0-or-later
//! Genuine compiler/package inputs for origin recording lifecycle fixtures.

use fsl_eval::simulation::model::{ModelSystem, PackageModelInput};
use fsl_eval::simulation::protocol::{ProtocolSystem, ResolvedMemory, Sc, StepKind};
use fsl_eval::simulation::{SubjectSystem, TransitionSystem};
use fsl_package::{AnalysisView, BarePackage, BareSupply, EmitLimits, V2ReadLimits};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{package_selection, request_over, Workspace, HANDOFF};

// This supplied runtime identity is independent of all native ordinals.
const EXECUTION_INSTANCE: &[u8] = b"w-1";

const PAY: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile t0 = "filament.temporal.timed/v1";
profile pp = "filament.protocol.finite-global/v1";
model M = "test/fill";
record Attempt { n: Int[0,0]; }
record Recovery { bal: Int[0,1]; }
pre IncPre using v on M::Cell::inc { self.v < 3 }
post IncPost using v on M::Cell::inc { self.v - pre(self.v) = 1 }
pre DecPre using v on M::Cell::dec { self.v >= 1 }
post DecPost using v on M::Cell::dec { pre(self.v) - self.v = 1 }
protocol Pay using pp over (k: M::Cell) on origin {
role w on M::Cell;
compensate Refund for Main::Paid as (fwd: M::Cell)
by w on M::Cell::dec using t0 clock "c" {
activate first (f: Boolean) when { f } { }
within [0,10];
attempts 2 of Attempt;
retry (earlier: Attempt, later: Attempt) { true };
commit never;
recover (r: Recovery) { r.bal = 0 };
}
run sequence Main {
attempt C by w on M::Cell::inc contracts [IncPre, IncPost] as (charged: Boolean) { true };
effect Paid of Main::C as (pd: M::Cell) { true };
event Fail by w as (failed: Boolean) { true };
}
finish Done as (d: Boolean) { d };
}
"#;

fn with_routes(inspect: impl Fn(&ProtocolSystem<'_, Sc>)) {
    let ws = Workspace::new("recording-origin-handoff");
    let mut documents = crate::fill::Documents::new();
    let initial = documents.start("pay-start", &[("c", 0)]);
    let path = request_over(
        &ws,
        PAY,
        &crate::fill::document(),
        &documents.snapshots.values().cloned().collect::<Vec<_>>(),
        json!({"clocks": {"c": {"kind": "timed", "unit": "s"}},
            "subject": {"protocol": {"protocol": "Pay",
                "over": {"reference": {"population": "ix://test/fill/cells", "key": "c"}},
                "roles": {"w": {"type": "model-binding", "selection": "test/fill"}}}},
            "items": [{"claim": "Pay", "kind": "global-conformance",
                "execution_instance": {"authority": "test/workflow", "kind": "workflow-instance",
                    "identity": EXECUTION_INSTANCE}}]}),
    );
    let request: Value = serde_json::from_slice(&std::fs::read(path).expect("source request"))
        .expect("source request JSON");
    let (package_request, package_bytes) = package_selection(&ws, &request["request"]);
    assert!(package_request.get("program").is_none());
    ws.write(
        "package-analyze.json",
        json!({"format": "native-analyze/1", "request": package_request})
            .to_string()
            .as_bytes(),
    );
    let compiled = fsl_command::checked_handoff::compile(&ws.path(HANDOFF))
        .expect("the real compiler handoff recompiles and admits");
    assert_eq!(
        package_bytes,
        std::fs::read(ws.path("handoff/checked-package.json")).expect("emitted package")
    );
    documents.packages = compiled.packages().clone();
    let source = crate::fill::subject(compiled.checked(), &documents, vec![initial], "Pay", "c");
    let source_system = ProtocolSystem::new(
        ModelSystem::new(source.model.simulation.clone()).expect("source model"),
        &source,
        Sc,
    )
    .expect("source protocol");
    inspect(&source_system);

    let emission = fsl_package::emit_checked_with_temporal_selections_for_fixture(
        compiled.checked(),
        compiled.sources().temporal_selections(),
        EmitLimits::fixture(),
    )
    .expect("actual checked source emission");
    let identities = emission
        .identity_rows(
            compiled.admitted(),
            &mut V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("owner-produced identity rows");
    let equality = emission
        .equality_witness(
            compiled.admitted(),
            &mut V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("owner-produced equality witness");
    let bare = BarePackage::new(compiled.admitted())
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("admitted original package supply");
    let input = PackageModelInput::of(
        &bare,
        &documents.packages,
        source.model.simulation.normalization,
    )
    .expect("package model input");
    let mut package = crate::fill::subject(
        compiled.checked(),
        &documents,
        source.model.simulation.initial.clone(),
        "Pay",
        "c",
    );
    package.model.simulation.input = input.input();
    package.memory = ResolvedMemory::resolve_package(
        &bare
            .protocol_execution_named("Pay")
            .expect("package protocol selection")
            .expect("Pay"),
        &[],
    )
    .expect("package memory");
    assert!(package.model.simulation.source_package().is_none());
    std::fs::remove_file(ws.path("program.fsl"))
        .expect("remove original source before package execution");
    std::fs::remove_dir_all(ws.path("handoff/sources"))
        .expect("remove retained source before package execution");
    let package_system = ProtocolSystem::new_package(
        ModelSystem::new(package.model.simulation.clone()).expect("package model"),
        &package,
        Sc,
    )
    .expect("package protocol");
    inspect(&package_system);
}

#[trace("FR-207-AC-1")]
#[test]
fn origin_empty_initial_selector_is_enumerated_on_source_and_package() {
    with_routes(|system| {
        let initials = system
            .initial_iter()
            .enumerate()
            .map(|(selector, state)| (selector, state.expect("authentic initial state")))
            .collect::<Vec<_>>();
        assert_eq!(initials.len(), 1, "one supplied initial model snapshot");
        let (selector, initial) = &initials[0];
        assert_eq!(*selector, 0);
        assert!(
            initial.has_live_instance(),
            "origin activation belongs to the initial state"
        );
        let (expansion, cut) = system
            .successors_bounded(initial)
            .expect("initial successors");
        assert_eq!(
            cut,
            Default::default(),
            "the genuine initial expansion is complete"
        );
        assert!(expansion
            .successors
            .iter()
            .any(|(step, _)| step.kind() == StepKind::Attempt));
        assert!(!expansion
            .successors
            .iter()
            .any(|(step, _)| matches!(step.kind(), StepKind::CAttempt | StepKind::CEnd)));
    });
}

#[trace("FR-207-AC-1")]
#[test]
fn origin_compensation_path_is_enumerated_on_source_and_package() {
    with_routes(|system| {
        let initial = system
            .initial_iter()
            .next()
            .expect("initial selector")
            .expect("initial state");
        let mut states = vec![initial];
        for kind in [
            StepKind::Attempt,
            StepKind::Event,
            StepKind::Event,
            StepKind::CAttempt,
            StepKind::CEnd,
        ] {
            let mut next_states = Vec::new();
            for state in states {
                let (expansion, cut) = system
                    .successors_bounded(&state)
                    .expect("bounded genuine successors");
                assert_eq!(
                    cut,
                    Default::default(),
                    "the fixture must not hide incomplete expansion"
                );
                for (step, next) in expansion.successors {
                    if step.kind() == kind {
                        if kind == StepKind::CAttempt {
                            assert_eq!(step.compensation_outcome(), Some("successful"));
                        }
                        next_states.push(next);
                    }
                }
            }
            assert!(
                !next_states.is_empty(),
                "the authored Pay path has an enabled {kind:?}"
            );
            states = next_states;
        }
    });
}
