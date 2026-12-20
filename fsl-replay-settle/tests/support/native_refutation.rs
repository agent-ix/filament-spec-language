// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private fixture: an actual initial-state formula failure, independently replayed.

use filament_exact::Identifier;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::TransitionSystem;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
use fsl_foundation::{BackendId, QualifiedName, RequestIndex};
use fsl_replay_base::certificate::closure::vocabulary::CertificateRequest;
use fsl_replay_base::certificate::subject::vocabulary::SettlementClockSelection;
use fsl_replay_base::model_check::counterexample::{CounterexampleKind, TemporalCounterexample};
use fsl_replay_base::model_check::item::CheckItem;
use fsl_replay_base::model_check::outcome::{ModelCheckOutcome, RunStats};
use fsl_replay_base::target::{ReplayTargetMembers, RequestTargetWire};
use fsl_replay_base::test_support::prelude::FixtureContext;
use fsl_replay_base::witness::{EnvelopeSource, NoPayload, Witness, WitnessPacket};
use fsl_replay_settle::model_check::settle::{
    model_terminal, settle_model_check, settle_model_check_over_stutter_closure,
    ModelSettlementRequest, TraceReplayData, TraceReplayRoute,
};
use fsl_replay_settle::TerminalRecord;

pub(crate) fn refuted(index: RequestIndex, closure: bool) -> TerminalRecord {
    let fixture = FixtureContext::new();
    let mut ctx = fsl_eval::context::EvalContext::route_root(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
        fsl_eval::context::StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.pending_bytes",
        },
    );
    {
        use crate::counter::{self, CounterStarts};
        let formula = if closure {
            "always eventually holds(c.value > 0)"
        } else {
            "always holds(c.value > 0)"
        };
        let body = counter::clause_text("FalseInitially", "", formula);
        let unit = counter::unit_text(&body);
        let document = counter::document(false);
        let package = counter::package(&document, &body);
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = documents.start("initial-failure", &[("c", 0)]);
        let subject = counter::subject(&package, &documents, vec![initial], &["c"]);
        let [node] = package.checked().temporal_clauses() else {
            panic!("one checked clause");
        };
        let claim = OccurrenceKey::new(node.identity().clone(), node.claim().clone());
        let selected = fsl_replay_certificate_check::certificate::subject::checked_subject(
            &subject.simulation,
            Vec::new(),
        )
        .expect("original source subject");
        let certificate = CertificateRequest {
            subject: selected,
            package_provision: Ok(None),
            temporal_clock_selections: &[],
            item: CheckItem::Clause { claim: &claim },
            smt_encoding: Default::default(),
        };
        let name = QualifiedName::new(vec![Identifier::construct(
            "FalseInitially".to_owned(),
            ctx.bounds(),
            ctx.builder(),
        )
        .unwrap()])
        .unwrap();
        let source = package.checker_record().source();
        let data = TraceReplayData {
            route: TraceReplayRoute::Source {
                bytes: vec![(
                    source.authority().to_owned(),
                    source.identity().to_owned(),
                    unit.into_bytes(),
                )],
                dependencies: Vec::new(),
                emission_selections: fsl_replay_engine::spine::request_model_selections(&package),
            },
            packet: WitnessPacket {
                obligation_identity: Some(fsl_package::ObligationIdentity::new(
                    node.identity().clone(),
                    None,
                    0,
                )),
                occurrence_key: Some(claim.clone()),
                clause_node: Some(node.identity().clone()),
                replay_target: ReplayTargetMembers::state_clause(name.clone()),
                profile_selections: Some(Vec::new()),
                run_limits: Some(counter::UNLIMITED),
                declared_domains: Some(Vec::new()),
                backend: Some("en-1".to_owned()),
                trace_position: Some(None),
                source: Some(EnvelopeSource::Witness(
                    Witness::parse("<<<assertion|model_check|clause|>>>").unwrap(),
                )),
                family_payload: Some(NoPayload),
            },
            target: RequestTargetWire::state_clause(name),
            limits: Default::default(),
            stage_limits: Default::default(),
            invocation: None,
            observation: None,
            excluded_documents: Vec::new(),
            terminals: None,
        };
        let closure_stutters = if closure {
            let system =
                fsl_eval::simulation::model::ModelSystem::new(subject.simulation.clone(), &mut ctx)
                    .expect("the original model subject admits");
            let initial = system
                .try_initial(&mut ctx)
                .expect("the original initial state constructs");
            let (bytes, _) = system
                .state_key(&initial[0], system.identity_limits(), &mut ctx)
                .expect("the original initial key encodes");
            vec![
                fsl_replay_base::model_check::counterexample::ClosureStutter {
                    site: fsl_replay_base::model_check::counterexample::StepSite::Loop(0),
                    post_state: fsl_eval::simulation::StateKey::from_canonical_bytes(bytes),
                    delay: None,
                },
            ]
        } else {
            Vec::new()
        };
        let candidate = TemporalCounterexample {
            initial_state: 0,
            prefix: Vec::new(),
            over_binding: Some(counter::instance("c")),
            fairness: Vec::new(),
            kind: CounterexampleKind::Formula,
            lasso: closure.then_some(fsl_replay_base::model_check::counterexample::Lasso {
                entry: 0,
                terminal_stutter: false,
                terminal_stutter_delay: None,
            }),
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters,
        };
        let outcome = ModelCheckOutcome::Violated {
            counterexample: Box::new(candidate),
            stats: RunStats::default(),
        };
        let limits = Default::default();
        let request = ModelSettlementRequest {
            certificate: &certificate,
            limits: &limits,
            clocks: SettlementClockSelection::RetainedNative,
            reading: None,
            replay: Ok(data),
        };
        let mut output = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 10_000_000,
            output_bytes: 16_000_000,
        });
        let record = if closure {
            settle_model_check_over_stutter_closure(outcome, request, &mut output, &mut ctx)
        } else {
            settle_model_check(outcome, request, &mut output, &mut ctx)
        }
        .expect("original independent native replay");
        assert!(
            matches!(
                record.value(),
                fsl_replay_base::proof_result::TerminalValue::Refuted
            ),
            "{record:?}"
        );
        model_terminal(record, index, BackendId::new("en-1"))
            .expect("native issuer retains its checked refutation")
    }
}
