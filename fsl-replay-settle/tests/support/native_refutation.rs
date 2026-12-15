// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private fixture: an actual initial-state formula failure, independently replayed.

use filament_exact::{Cancel, Identifier};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
use fsl_foundation::{BackendId, QualifiedName, RequestIndex};
use fsl_replay_base::certificate::closure::vocabulary::CertificateRequest;
use fsl_replay_base::certificate::subject::vocabulary::SettlementClockSelection;
use fsl_replay_base::model_check::counterexample::{CounterexampleKind, TemporalCounterexample};
use fsl_replay_base::model_check::item::CheckItem;
use fsl_replay_base::model_check::outcome::{ModelCheckOutcome, RunStats};
use fsl_replay_base::target::{ReplayTargetMembers, RequestTargetWire};
use fsl_replay_base::witness::{EnvelopeSource, NoPayload, Witness, WitnessPacket};
use fsl_replay_settle::model_check::settle::{
    model_terminal, settle_model_check, settle_model_check_over_stutter_closure,
    ModelSettlementRequest, TraceReplayData, TraceReplayRoute,
};
use fsl_replay_settle::TerminalRecord;

pub(crate) fn refuted(index: RequestIndex, closure: bool) -> TerminalRecord {
    use crate::counter::{self, CounterStarts};
    let body = counter::clause_text("FalseInitially", "", "always holds(c.value > 0)");
    let unit = counter::unit_text(&body);
    let document = counter::document(false);
    let package = counter::package(&document, &body);
    let mut documents = crate::shared_world::ModelDocuments::new(document);
    let initial = documents.start("initial-failure", &[("c", 0)]);
    let subject = counter::subject(
        &package,
        &documents,
        vec![initial],
        &["c"],
        counter::UNLIMITED,
    );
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
    let name = QualifiedName::new(vec![Identifier::new("FalseInitially").unwrap()]).unwrap();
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
    let candidate = TemporalCounterexample {
        initial_state: 0,
        prefix: Vec::new(),
        over_binding: Some(counter::instance("c")),
        fairness: Vec::new(),
        kind: CounterexampleKind::Formula,
        lasso: None,
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: Vec::new(),
    };
    let outcome = ModelCheckOutcome::Violated {
        counterexample: Box::new(candidate),
        stats: RunStats::default(),
    };
    let cancel = Cancel::new();
    let limits = Default::default();
    let request = ModelSettlementRequest {
        certificate: &certificate,
        limits: &limits,
        cancel: &cancel,
        clocks: SettlementClockSelection::RetainedNative,
        reading: None,
        replay: Ok(data),
    };
    let mut output = OutputAdmission::new(OutputAdmissionLimits {
        work_units: 10_000_000,
        output_bytes: 16_000_000,
    });
    let record = if closure {
        settle_model_check_over_stutter_closure(outcome, request, &mut output)
    } else {
        settle_model_check(outcome, request, &mut output)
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
