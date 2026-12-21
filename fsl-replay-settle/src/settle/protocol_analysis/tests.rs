// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real native completions retain their original stop and publication owners.

mod recording_contracts;

use super::*;
use crate::counter::{self, CounterStarts};
use crate::shared_world::ModelDocuments;
use filament_exact::{Cancel, CancelCause, ObjectReference};
use filament_contract_model::CheckedPackageV2;
use fsl_eval::model_subject::{ModelSubject, ProtocolSubject, RoleBinding};
use fsl_eval::simulation::model::{ModelCheckInput, PackageModelInput};
use fsl_foundation::budget::OutputAdmissionLimits;
use fsl_replay_base::proof_result::protocol_key::{BoundsDraft, ProjectionBoundsDraft};
use fsl_replay_base::proof_result::{Certification, ProofBasis};
use fsl_replay_base::test_support::prelude::FixtureContext;
use fsl_replay_base::protocol_analysis::artifact::vocabulary::AssessedRootDraft;
use fsl_replay_base::protocol_analysis::request::{ProjectionRequest, RealizabilityRequest};
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use ix_trace_rs::trace;

const ALLOWANCE: u64 = 10_000_000;
const PROTOCOL: &str = r#"
record Ack { ok: Boolean; }
protocol Flow using pp over (k: M::Counter) on origin {
    role Left on M::Counter;
    role Right on M::Counter;
    channel Wire from Left to Right carries Ack ordering unordered delivery exactly-once-premise capacity 4 overflow reject;
    run sequence Main {
        send Sent via Wire as (msg: Ack) { true };
        receive Received via Wire of Sent as (received: Ack) { true };
    }
    finish Done as (zz: Boolean) { true };
}
"#;

fn original_output() -> OutputAdmission {
    OutputAdmission::new(OutputAdmissionLimits {
        work_units: ALLOWANCE,
        output_bytes: ALLOWANCE,
    })
}

struct TestRoutePreparation;

impl fsl_engine_protocol::protocol_analysis::realize::RealizabilityRoutePreparation
    for TestRoutePreparation
{
    fn premises(
        &self,
        package: &CheckedPackageV2,
        protocol: &filament_contract_model::CheckedNodeId,
    ) -> Result<
        fsl_replay_base::proof_result::protocol_key::ProtocolPremises,
        fsl_replay_base::protocol_analysis::vocabulary::PremiseRefusal,
    > {
        fsl_replay_engine::spine::protocol_premises::protocol_premises_from_view(package, protocol)
    }

    fn arena_names(
        &self,
        package: &CheckedPackageV2,
        protocol: &filament_contract_model::CheckedNodeId,
        premises: &fsl_replay_base::proof_result::protocol_key::ProtocolPremises,
    ) -> Result<
        fsl_replay_base::protocol_analysis::arena::vocabulary::ArenaNames,
        fsl_package::protocol_view::ViewRefusal,
    > {
        fsl_replay_engine::spine::protocol_structure::arena_names(package, protocol, premises)
    }
}

fn project_native<'r, 'p>(
    package: &'p CheckedPackageV2,
    request: &'r ProjectionRequest,
    cancel: &'r Cancel,
    owner: &mut OutputAdmission,
) -> (
    Result<
        fsl_engine_protocol::protocol_analysis::ProtocolAnalysisResult<
            'r,
            'p,
            fsl_replay_base::protocol_analysis::artifact::vocabulary::ProjectionWitness,
            fsl_replay_base::proof_result::protocol_evidence::ProjectionCounterexample,
        >,
        fsl_engine_protocol::protocol_analysis::project::ProjectionRefusal,
    >,
    Option<fsl_replay_base::protocol_analysis::structure::vocabulary::RunBudget>,
) {
    let premises = fsl_replay_engine::spine::protocol_premises::protocol_premises_from_view(
        package,
        &request.protocol,
    );
    fsl_engine_protocol::protocol_analysis::project::project_native(
        package, request, premises, cancel, owner,
    )
}

fn realize_native<'r, 'p>(
    package: &'p CheckedPackageV2,
    request: &'r RealizabilityRequest<'p>,
    context: &'r mut fsl_eval::context::EvalContext<'r>,
    owner: &mut OutputAdmission,
) -> (
    Result<
        fsl_engine_protocol::protocol_analysis::ProtocolAnalysisResult<
            'r,
            'p,
            fsl_replay_base::protocol_analysis::strategy::RealizabilityWitness,
            fsl_replay_base::protocol_analysis::strategy::RealizabilityCounterexample,
        >,
        fsl_replay_base::protocol_analysis::refusal::RealizabilityRefusal<
            fsl_replay_engine::execute::ReplayRefusal,
        >,
    >,
    Option<fsl_replay_base::protocol_analysis::structure::vocabulary::RunBudget>,
) {
    static ROUTE: TestRoutePreparation = TestRoutePreparation;
    fsl_engine_protocol::protocol_analysis::realize::realize_native(
        package, request, &ROUTE, owner, context,
    )
}

fn settle_protocol_projection<'p>(
    index: RequestIndex,
    backend: BackendId,
    package: &'p CheckedPackageV2,
    request: &ProjectionRequest,
    cancel: &Cancel,
    owner: &mut OutputAdmission,
) -> (
    Result<
        (TerminalRecord, Option<ProtocolAnalysisArtifact>),
        (Option<ProjectionOutcome>, ProjectionRefusal),
    >,
    (Option<RunBudget>, Option<RunLimit>),
) {
    let (completed, budget) = project_native(package, request, cancel, owner);
    super::settle_protocol_projection(index, backend, completed, budget, owner)
}

fn settle_protocol_realizability<'p>(
    index: RequestIndex,
    backend: BackendId,
    package: &'p CheckedPackageV2,
    request: &RealizabilityRequest<'p>,
    cancel: &Cancel,
    owner: &mut OutputAdmission,
) -> (
    Result<
        (TerminalRecord, Option<ProtocolAnalysisArtifact>),
        (
            Option<RealizabilityOutcome>,
            RealizabilityRefusal<fsl_replay_engine::execute::ReplayRefusal>,
        ),
    >,
    (Option<RunBudget>, Option<RunLimit>),
) {
    let fixture = FixtureContext::new().with_cancel(cancel.clone());
    let mut context = fsl_eval::context::EvalContext::route_root(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
        fsl_eval::context::StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.pending_bytes",
        },
    );
    let (completed, budget) = realize_native(package, request, &mut context, owner);
    super::settle_protocol_realizability(index, backend, completed, budget, owner)
}

fn same_subject<'a>(subject: &ProtocolSubject<'a>) -> ProtocolSubject<'a> {
    let fixture = FixtureContext::new();
    ProtocolSubject {
        model: ModelSubject {
            simulation: subject.model.simulation.clone(),
            proof_bounds: subject
                .model
                .proof_bounds
                .iter()
                .map(|bound| {
                    bound
                        .checked_copy(fixture.bounds(), fixture.storage())
                        .expect("fixture proof bound copy is admissible")
                })
                .collect(),
        },
        protocol: subject.protocol.clone(),
        over: subject.over.clone(),
        roles: subject.roles.clone(),
        capacities: subject.capacities.clone(),
        memory: subject.memory.clone(),
    }
}

fn both_routes(check: impl FnMut(&str, &CheckedPackageV2, ProtocolSubject<'_>, &ObjectReference)) {
    both_routes_with(PROTOCOL, check)
}

fn both_routes_with(
    protocol: &str,
    mut check: impl FnMut(&str, &CheckedPackageV2, ProtocolSubject<'_>, &ObjectReference),
) {
    let document = counter::document(false);
    let checked = counter::package_with_profiles(
        &document,
        "profile pp = \"filament.protocol.finite-global/v1\";\n",
        protocol,
    );
    let mut documents = ModelDocuments::new(document);
    let initial = documents.start("protocol-initial", &[("c", 0)]);
    let root = counter::reference(&checked, &documents, "c");
    let emission = fsl_package::emit(
        &checked,
        &fsl_package::EmitRequest::original(fsl_package::EmitLimits::fixture()),
    )
    .expect("the actual checked protocol emits once");
    let read = fsl_package::read_evaluation_emission(
        &checked,
        &emission,
        fsl_semantics::library::LibraryName::new(checked.checked().package_name().to_owned())
            .unwrap(),
        &documents.packages,
        fsl_package::V2ReadLimits::fixture(),
        fsl_package::EmitLimits::fixture(),
        fsl_package::SourceWitnessSupplier::new(&emission),
    )
    .expect("the same emission and original checked source admit together");
    let mut source_input = ModelCheckInput::source(&checked);
    source_input.source_read = Some(fsl_package::SourceRead::new(
        &read,
        &documents.packages,
        &[],
    ));
    let subject = |input| {
        let mut model = counter::subject(
            &checked,
            &documents,
            vec![initial.clone()],
            &["c"],
        );
        model.simulation.input = input;
        ProtocolSubject {
            model,
            protocol: "Flow".to_owned(),
            over: counter::instance("c"),
            roles: ["Left", "Right"]
                .into_iter()
                .map(|role| RoleBinding {
                    role: role.to_owned(),
                    model: counter::PACKAGE.to_owned(),
                })
                .collect(),
            capacities: Vec::new(),
            memory: fsl_eval::simulation::protocol::ResolvedMemory::resolve(
                checked
                    .checked()
                    .protocol("Flow")
                    .expect("the checked protocol exists"),
                &[],
            )
            .expect("the original checked protocol resolves its declared parallel memory"),
        }
    };
    check("source", read.admitted(), subject(source_input), &root);

    let fixture = FixtureContext::new();
    let (bounds, storage) = (fixture.bounds(), fixture.storage());
    let identities = fsl_package::identity_rows(&emission, read.admitted(), bounds, storage)
        .expect("original identity rows");
    let equality = fsl_package::equality_witness(&emission, read.admitted(), bounds, storage)
        .expect("original equality witness");
    let bare = fsl_package::BarePackage::new(read.admitted())
        .with_supply(
            fsl_package::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            bounds,
            storage,
        )
        .expect("native package supply joins under its original acquisition budget");
    let package_input = PackageModelInput::of_bounded(
        &bare,
        &documents.packages,
        Default::default(),
        bounds,
        storage,
    )
    .expect("the actual admitted protocol world prepares in ordinary mode");
    check(
        "package",
        read.admitted(),
        subject(package_input.input()),
        &root,
    );
}

fn selected(package: &CheckedPackageV2, name: &str) -> filament_contract_model::CheckedNodeId {
    package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| {
            node.declaration.as_ref().is_some_and(|declaration| {
                declaration
                    .qualified_name
                    .last()
                    .is_some_and(|held| held.as_ref() == name)
            })
        })
        .expect("the actual checked declaration exists")
        .node_id
        .clone()
}

fn root(object: &ObjectReference) -> AssessedRootDraft {
    AssessedRootDraft {
        observation: Some(ObservationIdentity {
            authority: "fixture".into(),
            identity: "protocol-initial".into(),
        }),
        object: Some(object.clone()),
    }
}

fn projection(
    package: &CheckedPackageV2,
    object: &ObjectReference,
    budget: RunBudget,
) -> ProjectionRequest {
    let protocol = selected(package, "Flow");
    ProjectionRequest {
        definition_key: Some(format!("ix://{}/Flow", protocol.package)),
        protocol,
        role: selected(package, "Right"),
        profile: Some("bounded-static".into()),
        bounds: Some(ProjectionBoundsDraft {
            max_depth: Some(32),
        }),
        assessed_root: Some(root(object)),
        budget,
    }
}

fn realizability<'a>(
    package: &CheckedPackageV2,
    subject: ProtocolSubject<'a>,
    object: &ObjectReference,
    budget: RunBudget,
) -> RealizabilityRequest<'a> {
    let protocol = selected(package, "Flow");
    RealizabilityRequest {
        definition_key: Some(format!("ix://{}/Flow", protocol.package)),
        protocol,
        subject,
        strategy_profile: Some("bounded-static".into()),
        role_knowledge: Some(Some(Default::default())),
        environment: Some(Some(Default::default())),
        bounds: Some(BoundsDraft {
            max_depth: Some(32),
            max_history: Some(32),
        }),
        assessed_root: Some(root(object)),
        budget,
    }
}

fn exhaust_publication(owner: &mut OutputAdmission, bytes: bool) {
    if bytes {
        owner
            .admit_output_materialization((ALLOWANCE - owner.output_bytes()) as usize)
            .unwrap();
    } else {
        owner.admit_work(ALLOWANCE - owner.work_units()).unwrap();
    }
}

fn stop_and_proof_budgets() -> [(RunBudget, Option<ModelCheckLimit>); 3] {
    [
        (
            RunBudget {
                max_states: 0,
                max_transitions: 1_000,
            },
            Some(ModelCheckLimit::MaxStates),
        ),
        (
            RunBudget {
                max_states: 1_000,
                max_transitions: 0,
            },
            Some(ModelCheckLimit::MaxTransitions),
        ),
        (
            RunBudget {
                max_states: 1_000,
                max_transitions: 1_000,
            },
            None,
        ),
    ]
}

fn assert_native_outcome<A: std::fmt::Debug, C: std::fmt::Debug>(
    outcome: &AnalysisOutcome<A, C>,
    expected: Option<ModelCheckLimit>,
    route: &str,
) {
    match (outcome, expected) {
        (AnalysisOutcome::Failed(actual), Some(expected)) => {
            assert_eq!(actual.limit, expected, "{route}");
            assert_eq!(actual.value, 0, "{route}");
        }
        (AnalysisOutcome::Proved(_), None) => {}
        _ => panic!("the genuine {route} run must reach {expected:?}; actual {outcome:?}"),
    }
}

fn assert_cancelled(
    result: (TerminalRecord, Option<ProtocolAnalysisArtifact>),
    controls: (Option<RunBudget>, Option<RunLimit>),
    budget: RunBudget,
    expected: Option<ModelCheckLimit>,
    before: (u64, u64),
    owner: &OutputAdmission,
) {
    assert!(matches!(
        result.0.value().incomplete_cause(),
        Some(IncompleteCause::Cancelled {
            source: CancelCause::Requested
        })
    ));
    assert_eq!(
        result.0.verdict_cancellation().unwrap().cause(),
        Some(CancelCause::Requested)
    );
    assert!(
        result.1.is_none(),
        "cancelled native completion cannot publish an artifact"
    );
    let held = controls
        .0
        .expect("the native search captured its original configured budget");
    assert_eq!(
        (held.max_states, held.max_transitions),
        (budget.max_states, budget.max_transitions)
    );
    assert_eq!(controls.1.as_ref().map(|limit| limit.limit), expected);
    if let Some(reached) = controls.1 {
        assert_eq!(reached.value, 0);
    }
    assert_eq!(
        (owner.work_units(), owner.output_bytes()),
        before,
        "cancel wins before any publication charge"
    );
}

#[test]
#[ignore = "QSL-4939: section 7 removes evaluation meter accounting stops"]
#[trace("FR-289-AC-3", "FR-621-AC-37", "FR-1051-AC-43")]
fn native_protocol_accounting_keeps_original_meter_stop_and_late_cancel_on_both_routes() {
    const METER_PROTOCOL: &str = r#"
record Ack { ok: Boolean; }
function both using v(left: Boolean, right: Boolean): Boolean pure { left and right }
protocol Flow using pp over (k: M::Counter) on origin {
    role Left on M::Counter;
    role Right on M::Counter;
    run sequence Main {
        parallel Both memory sc {
            branch left sequence LeftRun { event L by Left as (l: Ack) { true }; }
            branch right sequence RightRun { event R by Right as (r: Ack) { true }; }
        } join predicate(both) [left, right] outstanding cancel;
    }
    finish Done as (zz: Boolean) { true };
}
"#;
    both_routes_with(METER_PROTOCOL, |route, package, subject, object| {
        let budget = RunBudget {
            max_states: 1_000,
            max_transitions: 1_000,
        };
        let request = |subject| {
            let mut request = realizability(package, subject, object, budget);
            request.strategy_profile = Some("bounded".to_owned());
            request
        };
        let cancel = Cancel::new();
        let mut owner = original_output();
        let request = request(same_subject(&subject));
        let (result, controls) = settle_protocol_realizability(
            RequestIndex::new(19),
            BackendId::new("protocol-analysis"),
            package,
            &request,
            &cancel,
            &mut owner,
        );
        let (_, artifact) = result.expect("the actual native evaluation-meter stop publishes");
        let expected = None;
        assert_native_outcome(
            artifact.as_ref().unwrap().realizability_outcome().unwrap(),
            expected,
            route,
        );
        assert_eq!(controls.1.as_ref().map(|reached| reached.limit), expected);
        assert_eq!(controls.1.unwrap().value, 0);

        let cancel = Cancel::new();
        let mut owner = original_output();
        let fixture = FixtureContext::new().with_cancel(cancel.clone());
        let mut context = fsl_eval::context::EvalContext::route_root(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.pending_bytes",
            },
        );
        let (completed, captured) = realize_native(package, &request, &mut context, &mut owner);
        let completed = completed.expect("the genuine metered search completes with its stop");
        assert_native_outcome(completed.outcome(), expected, route);
        exhaust_publication(&mut owner, false);
        let before = (owner.work_units(), owner.output_bytes());
        cancel.cancel(CancelCause::Requested);
        assert!(cancel.poll());
        let (result, controls) = finish_realizability(
            RequestIndex::new(20),
            BackendId::new("protocol-analysis"),
            completed,
            captured,
            &mut owner,
        );
        assert_cancelled(
            result.expect("original cancellation precedes publication denial"),
            controls,
            budget,
            expected,
            before,
            &owner,
        );
    });
}

#[test]
#[trace("FR-289-AC-3", "FR-621-AC-37", "FR-1051-AC-43")]
fn native_protocol_accounting_keeps_uncancelled_configured_and_reached_limits_on_both_routes() {
    both_routes(|route, package, subject, object| {
        for (budget, expected) in stop_and_proof_budgets().into_iter().take(2) {
            let cancel = Cancel::new();
            let mut owner = original_output();
            let request = projection(package, object, budget);
            let (result, controls) = settle_protocol_projection(
                RequestIndex::new(17),
                BackendId::new("protocol-analysis"),
                package,
                &request,
                &cancel,
                &mut owner,
            );
            let (terminal, artifact) = result.expect("the real limit stop is publishable");
            assert!(terminal.value().proof_view().is_none(), "{route}");
            assert_eq!(terminal.verdict_cancellation().unwrap().cause(), None);
            assert_native_outcome(
                artifact.as_ref().unwrap().projection_outcome().unwrap(),
                expected,
                route,
            );
            let held = controls.0.unwrap();
            assert_eq!(
                (held.max_states, held.max_transitions),
                (budget.max_states, budget.max_transitions)
            );
            let reached = controls.1.unwrap();
            assert_eq!(Some(reached.limit), expected, "{route}");
            assert_eq!(reached.value, 0, "{route}");

            let mut owner = original_output();
            let request = realizability(package, same_subject(&subject), object, budget);
            let (result, controls) = settle_protocol_realizability(
                RequestIndex::new(18),
                BackendId::new("protocol-analysis"),
                package,
                &request,
                &cancel,
                &mut owner,
            );
            let (terminal, artifact) = result.expect("the real strategy limit stop is publishable");
            assert!(terminal.value().proof_view().is_none(), "{route}");
            assert_eq!(terminal.verdict_cancellation().unwrap().cause(), None);
            assert_native_outcome(
                artifact.as_ref().unwrap().realizability_outcome().unwrap(),
                expected,
                route,
            );
            let held = controls.0.unwrap();
            assert_eq!(
                (held.max_states, held.max_transitions),
                (budget.max_states, budget.max_transitions)
            );
            let reached = controls.1.unwrap();
            assert_eq!(Some(reached.limit), expected, "{route}");
            assert_eq!(reached.value, 0, "{route}");
        }
    });
}

#[test]
#[trace("FR-289-AC-3", "FR-621-AC-37", "FR-226-AC-13", "FR-1051-AC-43")]
fn native_protocol_late_cancel_preserves_real_limits_and_skips_publication_on_both_routes() {
    both_routes(|route, package, subject, object| {
        for (budget, expected) in stop_and_proof_budgets() {
            for bytes in [false, true] {
                let cancel = Cancel::new();
                let request = projection(package, object, budget);
                let mut owner = original_output();
                let (completed, captured) = project_native(package, &request, &cancel, &mut owner);
                let completed = completed.expect("the real native projection completed");
                assert_native_outcome(completed.outcome(), expected, route);
                exhaust_publication(&mut owner, bytes);
                let before = (owner.work_units(), owner.output_bytes());
                cancel.cancel(CancelCause::Requested);
                assert!(
                    cancel.poll(),
                    "trip the original token only after native completion"
                );
                let (result, controls) = finish_projection(
                    RequestIndex::new(7),
                    BackendId::new("protocol-analysis"),
                    completed,
                    captured,
                    &mut owner,
                );
                assert_cancelled(
                    result.expect("cancellation precedes publication denial"),
                    controls,
                    budget,
                    expected,
                    before,
                    &owner,
                );

                let cancel = Cancel::new();
                let request = realizability(package, same_subject(&subject), object, budget);
                let mut owner = original_output();
                let fixture = FixtureContext::new().with_cancel(cancel.clone());
                let mut context = fsl_eval::context::EvalContext::route_root(
                    fixture.bounds(),
                    filament_eval::StorageLimits::default(),
                    fsl_eval::context::StorageSettings {
                        builder: "storage.builder_bytes",
                        pending: "storage.pending_bytes",
                    },
                );
                let (completed, captured) =
                    realize_native(package, &request, &mut context, &mut owner);
                let completed = completed.expect("the real native strategy analysis completed");
                assert_native_outcome(completed.outcome(), expected, route);
                exhaust_publication(&mut owner, bytes);
                let before = (owner.work_units(), owner.output_bytes());
                cancel.cancel(CancelCause::Requested);
                assert!(cancel.poll());
                let (result, controls) = finish_realizability(
                    RequestIndex::new(8),
                    BackendId::new("protocol-analysis"),
                    completed,
                    captured,
                    &mut owner,
                );
                assert_cancelled(
                    result.expect("cancellation precedes publication denial"),
                    controls,
                    budget,
                    expected,
                    before,
                    &owner,
                );
            }
        }
    });
}

#[test]
#[trace("FR-289-AC-3", "FR-573-AC-1", "FR-573-AC-7", "FR-1051-AC-43")]
fn native_protocol_issuance_keeps_funded_proofs_and_exact_publication_denials_on_both_routes() {
    both_routes(|route, package, subject, object| {
        let budget = RunBudget {
            max_states: 1_000,
            max_transitions: 1_000,
        };
        let request = projection(package, object, budget);
        let cancel = Cancel::new();
        let mut owner = original_output();
        owner.admit_work(3).unwrap();
        let (result, _) = settle_protocol_projection(
            RequestIndex::new(9),
            BackendId::new("protocol-analysis"),
            package,
            &request,
            &cancel,
            &mut owner,
        );
        let (terminal, artifact) = result.expect("funded original projection publishes");
        assert!(
            matches!(
                terminal.value().proof_view(),
                Some((ProofBasis::Exhaustive, Certification::Uncertified))
            ),
            "{route}"
        );
        let artifact = artifact.expect("completed uncancelled proof retains observations");
        let fixture = FixtureContext::new();
        assert_eq!(terminal.protocol_analysis_key(), Some(artifact.key()));
        assert!(
            artifact
                .record(fixture.bounds(), fixture.storage())
                .is_ok(),
            "actual native readback remains valid"
        );
        assert!(owner.work_units() > 3);

        let request = realizability(package, same_subject(&subject), object, budget);
        let mut owner = original_output();
        owner.admit_work(3).unwrap();
        let (result, _) = settle_protocol_realizability(
            RequestIndex::new(10),
            BackendId::new("protocol-analysis"),
            package,
            &request,
            &cancel,
            &mut owner,
        );
        let (terminal, artifact) = result.expect("funded native strategy search publishes");
        assert!(
            matches!(
                terminal.value().proof_view(),
                Some((ProofBasis::Exhaustive, Certification::Uncertified))
            ),
            "{route}"
        );
        let artifact = artifact.unwrap();
        let fixture = FixtureContext::new();
        assert!(artifact
            .record(fixture.bounds(), fixture.storage())
            .is_ok());
        assert!(owner.work_units() > 3);

        for bytes in [false, true] {
            let request = projection(package, object, budget);
            let mut owner = original_output();
            let (completed, captured) = project_native(package, &request, &cancel, &mut owner);
            let completed = completed.unwrap();
            exhaust_publication(&mut owner, bytes);
            let (result, _) = finish_projection(
                RequestIndex::new(11),
                BackendId::new("protocol-analysis"),
                completed,
                captured,
                &mut owner,
            );
            let (original, ProjectionRefusal::Retention(failure)) = result.unwrap_err()
            else {
                panic!("exact original projection output denial");
            };
            assert!(matches!(original.unwrap().1, AnalysisOutcome::Proved(_)));
            assert!(matches!(failure, filament_exact::Stop::Physical(_)));

            let request = realizability(package, same_subject(&subject), object, budget);
            let mut owner = original_output();
            let fixture = FixtureContext::new().with_cancel(cancel.clone());
            let mut context = fsl_eval::context::EvalContext::route_root(
                fixture.bounds(),
                filament_eval::StorageLimits::default(),
                fsl_eval::context::StorageSettings {
                    builder: "storage.builder_bytes",
                    pending: "storage.pending_bytes",
                },
            );
            let (completed, captured) =
                realize_native(package, &request, &mut context, &mut owner);
            let completed = completed.unwrap();
            exhaust_publication(&mut owner, bytes);
            let (result, _) = finish_realizability(
                RequestIndex::new(12),
                BackendId::new("protocol-analysis"),
                completed,
                captured,
                &mut owner,
            );
            let (
                original,
                RealizabilityRefusal::Comparison(ReplayRefusal::ValueMaterialization(
                    failure,
                )),
            ) = result.unwrap_err()
            else {
                panic!("exact original strategy output denial");
            };
            assert!(matches!(original.unwrap().1, AnalysisOutcome::Proved(_)));
            assert!(matches!(failure, filament_exact::Stop::Physical(_)));
        }
    });
}

fn assert_publication_denial(failure: OutputAdmissionFailure, bytes: bool) {
    if bytes {
        assert_eq!(
            failure,
            OutputAdmissionFailure::OutputBytes {
                limit: ALLOWANCE,
                consumed: ALLOWANCE,
                requested: (std::mem::size_of::<ProtocolAnalysisArtifact>()
                    + std::mem::size_of::<ProtocolAnalysisKey>()
                    + 2 * std::mem::size_of::<usize>()) as u64
            }
        );
    } else {
        assert_eq!(
            failure,
            OutputAdmissionFailure::Work {
                limit: ALLOWANCE,
                consumed: ALLOWANCE,
                requested: 1
            }
        );
    }
}

#[test]
#[trace("FR-289-AC-3", "FR-1051-AC-43")]
fn native_protocol_realizability_binds_original_owner_and_preserves_admission_refusals_on_both_routes(
) {
    let document = counter::document(false);
    let checked = counter::package_with_profiles(
        &document,
        "profile pp = \"filament.protocol.finite-global/v1\";\n",
        PROTOCOL,
    );
    let documents = ModelDocuments::new(document);
    let foreign = fsl_package::read_evaluation_package(
        &checked,
        fsl_semantics::library::LibraryName::new(checked.checked().package_name().to_owned())
            .unwrap(),
        &documents.packages,
        fsl_package::V2ReadLimits::fixture(),
        fsl_package::EmitLimits::fixture(),
    )
    .expect("an independent genuine read of the same declared protocol");
    both_routes(|route, package, subject, object| {
        let budget = RunBudget {
            max_states: 1_000,
            max_transitions: 1_000,
        };
        let request = realizability(package, same_subject(&subject), object, budget);
        assert_eq!(
            selected(foreign.admitted(), "Flow"),
            request.protocol,
            "equal selected node data does not authenticate another read"
        );
        assert!(!package.retains(&foreign.admitted().admission_binding()));
        let cancel = Cancel::new();
        let mut owner = original_output();
        owner.admit_work(3).unwrap();
        let (result, controls) = settle_protocol_realizability(
            RequestIndex::new(19),
            BackendId::new("protocol-analysis"),
            foreign.admitted(),
            &request,
            &cancel,
            &mut owner,
        );
        assert!(
            matches!(
                result,
                Err((
                    None,
                    RealizabilityRefusal::Binding("original protocol owner")
                ))
            ),
            "{route}"
        );
        assert!(controls.0.is_none() && controls.1.is_none());
        assert_eq!((owner.work_units(), owner.output_bytes()), (3, 0));

        let mut request = realizability(package, same_subject(&subject), object, budget);
        request.subject.model.simulation.input.model_selections = &[];
        let (result, _) = settle_protocol_realizability(
            RequestIndex::new(20),
            BackendId::new("protocol-analysis"),
            package,
            &request,
            &cancel,
            &mut owner,
        );
        assert!(
            matches!(
                result,
                Err((
                    None,
                    RealizabilityRefusal::Binding("original protocol owner")
                ))
            ),
            "{route}: a mixed input is not a checked owner"
        );

        let mut request = realizability(package, same_subject(&subject), object, budget);
        request.definition_key = None;
        let (result, _) = settle_protocol_realizability(
            RequestIndex::new(21),
            BackendId::new("protocol-analysis"),
            package,
            &request,
            &cancel,
            &mut owner,
        );
        let Err((None, RealizabilityRefusal::Missing(missing))) = result else {
            panic!("{route}: preserve the original first missing-key refusal");
        };
        assert_eq!(missing.member, "definition_key");

        let mut request = realizability(package, same_subject(&subject), object, budget);
        request.definition_key = Some("ix://foreign/Flow".into());
        let (result, _) = settle_protocol_realizability(
            RequestIndex::new(22),
            BackendId::new("protocol-analysis"),
            package,
            &request,
            &cancel,
            &mut owner,
        );
        assert!(
            matches!(
                result,
                Err((
                    None,
                    RealizabilityRefusal::Binding("selected full protocol definition")
                ))
            ),
            "{route}"
        );

        let mut request = realizability(package, same_subject(&subject), object, budget);
        request.strategy_profile = Some("unsupported-profile".into());
        let (result, _) = settle_protocol_realizability(
            RequestIndex::new(23),
            BackendId::new("protocol-analysis"),
            package,
            &request,
            &cancel,
            &mut owner,
        );
        assert!(
            matches!(result, Err((None, RealizabilityRefusal::InvalidProfile(ref profile))) if profile == "unsupported-profile"),
            "{route}: original profile refusal precedes evaluation"
        );
        assert_eq!(
            (owner.work_units(), owner.output_bytes()),
            (3, 0),
            "refused source/package selection never reaches output preparation"
        );
    });
}
