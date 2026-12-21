// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-4251: capture-vector monitors. A clause some `holds` condition of
//! which reads a keyable capture is decided by the safety engine, which keys
//! its obligations by the values their captures fixed (FR-337 "Capture
//! observation", FR-338 "Capture vectors and bound instances"; FSpec FR-828
//! "Instance scope of an obligation").

use filament_exact::Cancel;
use fsl_analyze::model_check::{check_protocol, ModelCheckRefusal, ProtocolCheckRequest};
use crate::route::TestRoot;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::protocol::ProtocolTransition;
use fsl_replay::{
    IncompleteCause, ModelCheckItem, ModelCheckLimits, ModelCheckOutcome, UndecidedCause,
};
use ix_trace_rs::trace;

use crate::fill::{contracts, protocol};
use crate::protocol_counted_steps::Case;

/// The `Charge` protocol's members: FSL FR-894-AC-1's channel.
const CHANNEL: &str = "channel ch from w to w carries Boolean ordering fifo by (m: Boolean) \
     { true } delivery at-least-once capacity 2 overflow block;";

const SEND_RECEIVE: &str = "send Snd via ch as (s: Boolean) { true }; \
     receive Rcv via ch of Main::Snd as (r: Boolean) { true };";

const PAY: &str = "attempt Pay by w on M::Cell::touch contracts [TouchPre] as (p: Boolean) \
     { true }; effect Paid of Main::Pay as (paid: M::Cell) { true };";

/// FR-894-AC-1's run: one send, one receive, one `Paid`.
fn charge() -> String {
    format!("sequence Main {{ {SEND_RECEIVE} {PAY} }}")
}

/// A claim `on each` of the `when` guard `guard`, with the capture
/// `capture` and the formula `formula`.
fn each_claim(guard: &str, capture: &str, formula: &str) -> String {
    format!(
        "temporal Claim using t0 over (k: M::Cell) clock \"model-steps\" \
         on each (t: M::Cell) when ({guard}) {{ {capture} {formula} }}\n"
    )
}

/// The obligation "no `Paid` occurrence is established twice" (FSpec
/// FR-828-AC-5, FSL FR-894-AC-1 and AC-7).
fn paid_once(protocol_name: &str) -> String {
    each_claim(
        &format!("present(filament::protocol::effect({protocol_name}::Paid))"),
        &format!(
            "capture e: Option<filament::protocol::EffectOccurrence> = \
             filament::protocol::effect({protocol_name}::Paid);"
        ),
        &format!(
            "not eventually[1, *] holds(filament::protocol::effect({protocol_name}::Paid) = e)"
        ),
    )
}

/// EN-1 over the unit `members`/`run` named `name`, with the clause text
/// `clause`, to `max_depth`.
fn check(
    name: &str,
    members: &str,
    run: &str,
    clause: &str,
    max_depth: Option<usize>,
    max_live_instances: Option<u64>,
) -> Result<ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal> {
    let case = Case::new(&(contracts("self.v = 0") + &protocol(name, members, run, "d") + clause));
    run_case(&case, name, max_depth, max_live_instances)
}

fn run_case(
    case: &Case,
    name: &str,
    max_depth: Option<usize>,
    max_live_instances: Option<u64>,
) -> Result<ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal> {
    run_case_spilling(case, name, max_depth, max_live_instances, None)
}

/// [`run_case`] with the resident spill ceiling `ceiling`.
fn run_case_spilling(
    case: &Case,
    name: &str,
    max_depth: Option<usize>,
    max_live_instances: Option<u64>,
    ceiling: Option<u64>,
) -> Result<ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal> {
    let model =
        ModelSystem::new(case.subject(name).model.simulation.clone(), &mut crate::route::TestRoot::new().exec()).expect("the subject admits");
    let letters = model
        .clause_letters(&case.checked.checked().temporal_clauses()[0], &crate::route::TestRoot::new().exec())
        .expect("the clause has letters");
    let mut limits = ModelCheckLimits::default();
    limits.limits.max_states = 5000;
    check_protocol(
        ProtocolCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: ceiling,
            workers: 1,
            temporal_clock_selections: &case.temporal_clock_selections,
            subject: case.subject(name),
            item: ModelCheckItem::Clause {
                clause: case.clause(),
                letters: &letters,
            },
            constraint: None,
            max_depth,
            max_store_buffer: None,
            max_messages: None,
            max_live_instances,
            limits,
            ignore_memory_constraints: false,
        },
        &Cancel::new(),
        &mut TestRoot::new().exec(),
    )
}

fn holds(outcome: &ModelCheckOutcome<ProtocolTransition>) -> bool {
    matches!(
        outcome,
        ModelCheckOutcome::Holds { .. } | ModelCheckOutcome::HoldsReduced { .. }
    )
}

/// FSL FR-894-AC-1 and AC-6 (engine half): over `Charge`, one `Paid`
/// occurrence is established, so no later position reads the captured
/// occurrence again and the run holds. The clause reads its capture, which
/// the engine used to refuse (`CaptureRead`, QSL-1092).
#[trace("TC-2528", "FR-894-AC-1")]
#[test]
fn a_paid_occurrence_is_established_at_most_once_over_charge() {
    let case = Case::new(
        &(contracts("self.v = 0")
            + &protocol("Charge", CHANNEL, &charge(), "d")
            + &paid_once("Charge")),
    );
    let outcome =
        run_case(&case, "Charge", None, None).expect("a step identity capture is keyable");
    let ModelCheckOutcome::Holds {
        certificate: fsl_replay::ProofCertificate::Closure(certificate),
        ..
    } = &outcome
    else {
        panic!("a capture-reading proof carries its closure: {outcome:?}");
    };
    let model = ModelSystem::new(case.subject("Charge").model.simulation.clone(), &mut crate::route::TestRoot::new().exec())
        .expect("the subject admits");
    let letters = model
        .clause_letters(&case.checked.checked().temporal_clauses()[0], &crate::route::TestRoot::new().exec())
        .expect("the clause has letters");
    assert!(matches!(
        crate::protocol_counted_steps::closure_check_over(&case, "Charge", &letters, certificate),
        fsl_replay::TemporalCertificateCheck::Accepted,
    ));
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 10_000_000,
            output_bytes: 16_777_216,
        },
    );
    let record = case.record("Charge", &letters, outcome, &mut output_owner);
    let value = record.value();
    assert!(
        matches!(
            &value,
            fsl_replay::TerminalValue::Proved {
                basis: fsl_replay::ProofBasis::Exhaustive,
                certification: fsl_replay::Certification::Certified,
            }
        ),
        "{value:?}"
    );
}

/// A protocol proof is checked from its own capture initializers. The
/// removing step clears dead identities, and retaining one is an admission
/// negative rather than a missing-successor report.
#[trace("TC-525", "FR-338-AC-27")]
#[test]
fn fr_338_ac_27_protocol_capture_vectors_are_rederived_and_dead_values_are_null() {
    let case = Case::new(
        &(contracts("self.v = 0")
            + &protocol("Charge", CHANNEL, &charge(), "d")
            + &paid_once("Charge")),
    );
    let outcome = run_case(&case, "Charge", None, None).expect("capture reads are keyable");
    let ModelCheckOutcome::Holds {
        certificate: fsl_replay::ProofCertificate::Closure(certificate),
        ..
    } = outcome
    else {
        panic!("a capture proof carries its closure: {outcome:?}");
    };
    let model = ModelSystem::new(case.subject("Charge").model.simulation.clone(), &mut crate::route::TestRoot::new().exec()).expect("model");
    let letters = model
        .clause_letters(&case.checked.checked().temporal_clauses()[0], &crate::route::TestRoot::new().exec())
        .expect("letters");
    let check = |certificate: &fsl_replay::ClosureCertificate| {
        crate::protocol_counted_steps::closure_check_over(&case, "Charge", &letters, certificate)
    };
    assert!(matches!(
        check(&certificate),
        fsl_replay::TemporalCertificateCheck::Accepted
    ));
    let mut live_value = None;
    let mut removed = Vec::new();
    for (index, state) in certificate.states.iter().enumerate() {
        let key: serde_json::Value =
            serde_json::from_slice(state.automaton_state.as_bytes()).expect("key JSON");
        for branch in key[2][1].as_array().expect("branches") {
            for obligation in branch[0].as_array().expect("obligations") {
                let cv = obligation
                    .as_array()
                    .expect("obligation")
                    .last()
                    .expect("cv");
                assert_eq!(cv[0], "captures");
                assert_eq!(cv[1].as_array().expect("values").len(), 1);
                if cv[2][2] == "live" && !cv[1][0][1].is_null() {
                    live_value = Some(cv[1][0][1].clone());
                }
                if cv[2][2] == "removed" {
                    assert!(cv[1][0][1].is_null(), "dead identity was retained: {cv}");
                    removed.push(index);
                }
            }
        }
    }
    let live_value = live_value.expect("the live activation keeps its effect identity");
    assert!(!removed.is_empty(), "the closure reaches the removing step");
    for mutation in [
        "retained-dead",
        "missing-vector",
        "extra-unread",
        "added-unread",
    ] {
        let mut forged = certificate.clone();
        let index = removed[0];
        let mut key: serde_json::Value =
            serde_json::from_slice(forged.states[index].automaton_state.as_bytes())
                .expect("key JSON");
        let obligation = key[2][1][0][0][0].as_array_mut().expect("obligation");
        if mutation == "missing-vector" {
            obligation.pop();
        } else {
            let cv = obligation.last_mut().expect("cv");
            if mutation == "retained-dead" {
                cv[1][0][1] = live_value.clone();
            } else {
                let extra = cv[1][0].clone();
                cv[1].as_array_mut().expect("values").push(extra);
            }
        }
        forged.states[index].automaton_state = fsl_eval::automaton::AutomatonStateKey::imported(
            filament_canonical::to_vec(&key, filament_canonical::Limits::new(u64::MAX))
                .expect("canonical key"),
        );
        if mutation == "added-unread" {
            let added = forged.states[index].clone();
            forged.states[index] = certificate.states[index].clone();
            forged.states.push(added);
        }
        assert!(
            matches!(
                check(&forged),
                fsl_replay::TemporalCertificateCheck::Rejected(fsl_replay::CertificateRejection {
                    rule: fsl_replay::CertificateRule::ShapeMismatch,
                    at: fsl_replay::CertificateLocus::ProductState(_),
                    ..
                })
            ),
            "{mutation}: {:?}",
            check(&forged)
        );
    }
}

/// Unreached but admitted configurations remain harmless members of a
/// closure superset. The known capture vector is validated, while only the
/// actual reached conjunction is expanded by the checker.
#[trace("TC-525", "FR-338-AC-27")]
#[test]
fn fr_338_ac_27_valid_capture_vectors_allow_unreached_superset_states() {
    let clause = "temporal Claim using t0 over (k: M::Cell) clock \"model-steps\" on origin { \
        capture n: Int[0, 3] = k.v; \
        always holds(k.v >= n) and always holds(k.v <= 3) }\n";
    let case = Case::new(
        &(contracts("self.v = 0") + &protocol("Charge", CHANNEL, &charge(), "d") + clause),
    );
    let outcome = run_case(&case, "Charge", None, None).expect("capture conjunction");
    let ModelCheckOutcome::Holds {
        certificate: fsl_replay::ProofCertificate::Closure(mut certificate),
        ..
    } = outcome
    else {
        panic!("the capture conjunction carries its proof: {outcome:?}");
    };
    let mut added = certificate.states[0].clone();
    let mut key: serde_json::Value =
        serde_json::from_slice(added.automaton_state.as_bytes()).expect("key JSON");
    let obligations = key[2][1][0][0].as_array_mut().expect("obligations");
    assert!(
        obligations.len() >= 2,
        "the reached conjunction has both always obligations"
    );
    obligations.pop();
    added.automaton_state = fsl_eval::automaton::AutomatonStateKey::imported(
        filament_canonical::to_vec(&key, filament_canonical::Limits::new(u64::MAX))
            .expect("canonical key"),
    );
    assert!(
        !certificate.states.contains(&added),
        "the strict sub-conjunction is unreachable"
    );
    certificate.states.push(added);
    let model = ModelSystem::new(case.subject("Charge").model.simulation.clone(), &mut crate::route::TestRoot::new().exec()).expect("model");
    let letters = model
        .clause_letters(&case.checked.checked().temporal_clauses()[0], &crate::route::TestRoot::new().exec())
        .expect("letters");
    assert!(matches!(
        crate::protocol_counted_steps::closure_check_over(&case, "Charge", &letters, &certificate),
        fsl_replay::TemporalCertificateCheck::Accepted
    ));
}

/// The pre-capture TP-1 state spelling is a golden byte contract. The
/// context is supplied by the fixture's emitted declaration; the reached
/// state is the unchanged carried-root spelling, with no vector suffix.
#[trace("TC-525", "FR-338-AC-27")]
#[test]
fn fr_338_ac_27_a_clause_reading_no_capture_keeps_its_key_bytes() {
    let case = Case::new(&(contracts("self.v = 0")
        + &protocol("Charge", CHANNEL, &charge(), "d")
        + "temporal Claim using t0 over (k: M::Cell) clock \"model-steps\" on origin { always holds(k.v = 0) }\n"));
    let outcome = run_case(&case, "Charge", None, None).expect("capture-free clause");
    let ModelCheckOutcome::Holds {
        certificate: fsl_replay::ProofCertificate::Closure(certificate),
        ..
    } = outcome
    else {
        panic!("a TP-1 clause is certified: {outcome:?}");
    };
    assert!(!certificate.states.is_empty());
    for state in certificate.states {
        let key: serde_json::Value =
            serde_json::from_slice(state.automaton_state.as_bytes()).expect("key JSON");
        let golden = serde_json::json!([
            "filament.automaton-state-key/v1",
            key[1],
            ["safety", [[[[[], "positive"]], [], [], []]]]
        ]);
        let bytes = filament_canonical::to_vec(&golden, filament_canonical::Limits::new(u64::MAX))
            .expect("golden bytes");
        assert_eq!(
            state.automaton_state.as_bytes(),
            bytes,
            "capture-free key changed"
        );
    }
}

/// The checker derives the `each-activate` context independently for an
/// `on origin` capture over `Once`. Its missing initial product state has
/// the armed activation's real capture vector, even though a bounded run of
/// this subject never yields a proof certificate.
#[trace("TC-525", "FR-338-AC-27")]
#[test]
fn fr_338_ac_27_once_on_origin_has_the_each_activate_context() {
    let run = "sequence Main { send Snd via ch as (s: Boolean) { true }; \
        receive Rcv via ch of Main::Snd as (r: Boolean) { true }; }";
    let channel = "channel ch from w to w carries Boolean ordering fifo by (m: Boolean) \
        { true } delivery exactly-once-premise capacity 1 overflow block;";
    let claim = "temporal Claim using t0 over (k: M::Cell) clock \"model-steps\" on origin { \
        capture m: Option<filament::protocol::Message> = filament::protocol::message(Once::Rcv); \
        always holds(filament::protocol::message(Once::Rcv) = m or k.v = 0) }\n";
    let unit = contracts("self.v = 0")
        + &protocol("Once", channel, run, "d")
            .replace("on origin {", "on each (x: M::Cell) when (true) {")
        + claim;
    let case = Case::new(&unit);
    let outcome = run_case(&case, "Once", Some(12), Some(1)).expect("a scoped capture is decided");
    assert_instance_bound_reached(&outcome);
    let model = ModelSystem::new(case.subject("Once").model.simulation.clone(), &mut crate::route::TestRoot::new().exec()).expect("model");
    let letters = model
        .clause_letters(&case.checked.checked().temporal_clauses()[0], &crate::route::TestRoot::new().exec())
        .expect("letters");
    let request = crate::model_intake_support::with_protocol_certificate_provision(
        fsl_analyze::model_check::protocol_certificate_request(
            case.subject("Once"),
            &crate::route::TestRoot::new().exec(),
            &case.temporal_clock_selections,
            ModelCheckItem::Clause {
                clause: case.clause(),
                letters: &letters,
            },
            None,
            None,
            Some(1),
            None,
        )
        .expect("the bounded certificate request does not stop")
        .expect("request"),
        &case.checked,
        &case.temporal_clock_selections,
    );
    let checked = fsl_replay::check_protocol_closure(
        &request,
        &fsl_replay::ClosureCertificate { states: Vec::new() },
        &ModelCheckLimits::default(),
        &mut TestRoot::new().exec(),
    )
    .expect("checker request");
    let fsl_replay::TemporalCertificateCheck::Rejected(fsl_replay::CertificateRejection {
        rule: fsl_replay::CertificateRule::InitialMissing,
        at: fsl_replay::CertificateLocus::ProductState(at),
    }) = checked
    else {
        panic!("the initial activation needs a state: {checked:?}");
    };
    let key: serde_json::Value =
        serde_json::from_slice(at.automaton_state.as_bytes()).expect("key");
    assert_eq!(key[1][2], "each-activate");
    assert_eq!(key[2][1][0][0][0][2][0], "captures");
    assert!(
        key[2][1][0][0][0][2][2].is_null(),
        "the armed activation has no bound instance yet"
    );
}

/// Read the captures through the production observation seam in two actual
/// `Once` lifetimes, then encode the removed obligation of each lifetime.
/// The dead message is null and both complete obligation keys coincide.
#[trace("TC-525", "FR-338-AC-27")]
#[test]
fn fr_338_ac_27_once_removed_lifetimes_have_identical_obligation_keys() {
    use fsl_eval::automaton::{
        CaptureBound, CaptureVector, CapturedLane, Configuration, ContextBinding, Obligation,
        Occurrence, Polarity, SafetyStates, StateContext, SubjectKind,
    };
    use fsl_eval::model_subject::ModelLetters;
    use fsl_eval::simulation::protocol::StepKind;
    use fsl_eval::simulation::{InitialStream, SubjectSystem, TransitionSystem};
    let run = "sequence Main { send Snd via ch as (s: Boolean) { true }; \
        receive Rcv via ch of Main::Snd as (r: Boolean) { true }; }";
    let channel = "channel ch from w to w carries Boolean ordering fifo by (m: Boolean) \
        { true } delivery exactly-once-premise capacity 1 overflow block;";
    let claim = each_claim(
        "present(filament::protocol::message(Once::Rcv))",
        "capture m: Option<filament::protocol::Message> = filament::protocol::message(Once::Rcv);",
        "always holds(filament::protocol::message(Once::Rcv) = m or k.v = 0)",
    );
    let case = Case::new(
        &(contracts("self.v = 0")
            + &protocol("Once", channel, run, "d")
                .replace("on origin {", "on each (x: M::Cell) when (true) {")
            + &claim),
    );
    let subject = case.subject("Once");
    let model = ModelSystem::new(subject.model.simulation.clone(), &mut crate::route::TestRoot::new().exec()).expect("model");
    let letters = model
        .clause_letters(&case.checked.checked().temporal_clauses()[0], &crate::route::TestRoot::new().exec())
        .expect("letters");
    let identity = fsl_replay::ClauseIdentity::resolve(
        fsl_package::provide_package,
        &case.checked,
        &case.documents.packages,
        case.clause(),
        &case.temporal_clock_selections,
        &Cancel::new(),
        fsl_package::EmitLimits::fixture(),
    )
    .expect("identity");
    let capture = identity.captures()[0]
        .clone()
        .expect("read capture parameter");
    let evaluator = case.clause();
    let context = StateContext::clause(
        &evaluator,
        identity.occurrence().clone(),
        vec![ContextBinding::instance(
            identity.over().expect("over"),
            "c",
        )],
    );
    let keys = SafetyStates::clause(&evaluator, &context, SubjectKind::Protocol)
        .expect("keys")
        .with_capture_nodes(vec![capture.clone()]);
    let system = crate::fill::concrete_sc_system(&subject).with_max_live_instances(1);
    let mut state = system
        .initial_iter()
        .next_with(&mut TestRoot::new().exec())
        .expect("initial")
        .expect("state");
    let mut removed_keys = Vec::new();
    for _ in 0..2 {
        let mut captured = None;
        for kind in [
            StepKind::Activate,
            StepKind::Send,
            StepKind::Receive,
            StepKind::Finish,
        ] {
            let expansion = system.successors(&state, &mut crate::route::TestRoot::new().exec()).expect("successors");
            let (step, next) = expansion
                .successors
                .into_iter()
                .find(|(step, _)| step.kind() == kind)
                .unwrap_or_else(|| panic!("the next {kind:?} step exists"));
            let position = system.step_position(Some(&step)).expect("source position");
            if kind == StepKind::Receive {
                letters.at_step(Some(position.clone()));
                let (reading, values) = letters
                    .capture_values(
                        &subject.over,
                        &system.atom_state(&next),
                        &mut TestRoot::new().exec(),
                    )
                    .expect("capture seam");
                assert!(matches!(reading, fsl_eval::temporal::CaptureReading::Fixed));
                captured = Some((values, position.instance().expect("bound instance")));
            }
            if kind == StepKind::Finish {
                assert!(position.removes());
                let (values, instance) =
                    captured.take().expect("the lifetime received its message");
                assert_eq!(position.instance(), Some(instance));
                let dead = letters
                    .capture_vector_values(&values, true)
                    .expect("dead values");
                assert_eq!(dead, vec![None]);
                let cv = CaptureVector {
                    values: vec![(capture.clone(), dead[0].clone())],
                    bound: Some(CaptureBound {
                        instance,
                        removed: true,
                    }),
                };
                let lane = CapturedLane {
                    branches: vec![Configuration {
                        obligations: vec![Obligation::Current(Occurrence::new(
                            Vec::new(),
                            Polarity::Positive,
                        ))],
                        ..Configuration::default()
                    }],
                    captures: cv,
                };
                removed_keys.push(keys.key_lanes(&[lane]).expect("removed key"));
            }
            state = next;
        }
    }
    assert_eq!(removed_keys.len(), 2);
    assert_eq!(removed_keys[0], removed_keys[1]);
}

/// FSpec FR-828-AC-5 and FSL FR-894-AC-7: the unbounded `repeat` of
/// `attempt Pay; effect Paid` gives `Paid` ordinals 0 and 1, which are not
/// equal, so the obligation has no counterexample within depth 8 and is
/// never proved.
#[trace("TC-2068", "FSpec-FR-828-AC-5")]
#[test]
fn an_unbounded_repeat_of_paid_has_no_counterexample_and_is_never_proved() {
    let run = format!("sequence Main {{ repeat Loop by w visible () while {{ true }} sequence Body {{ {PAY} }} }}")
        .replace("Main::Pay", "Main::Loop::Body::Pay");
    let outcome = check("P", "", &run, &paid_once("P"), Some(8), None)
        .expect("a step identity capture is keyable");
    assert!(
        matches!(outcome, ModelCheckOutcome::BoundReached { .. }),
        "{outcome:?}"
    );
}

/// FSpec FR-828-AC-4: over `Echo2` the delivery claim has no counterexample
/// (the two receives read deliveries 0 and 1, which differ) and the message
/// claim is refuted (the two receives read one message).
#[trace("TC-2068", "FSpec-FR-828-AC-4")]
#[test]
fn a_duplicated_message_is_received_twice_but_each_delivery_once() {
    let run = "sequence Main { send Snd via ch as (s: Boolean) { true }; \
         receive Rcv via ch of Main::Snd as (r: Boolean) { true }; \
         receive Rcv2 via ch of Main::Snd as (r2: Boolean) { true }; }";
    let claim = |kind: &str, ty: &str| {
        let read = |node: &str| format!("filament::protocol::{kind}(Echo2::{node})");
        each_claim(
            &format!("present({}) or present({})", read("Rcv"), read("Rcv2")),
            &format!(
                "capture d: Option<filament::protocol::{ty}> = \
                 if present({}) then {} else {};",
                read("Rcv"),
                read("Rcv"),
                read("Rcv2")
            ),
            &format!(
                "not eventually[1, *] (holds({} = d) or holds({} = d))",
                read("Rcv"),
                read("Rcv2")
            ),
        )
    };
    let delivery = check(
        "Echo2",
        CHANNEL,
        run,
        &claim("delivery", "Delivery"),
        None,
        None,
    )
    .expect("a delivery capture is keyable");
    assert!(holds(&delivery), "{delivery:?}");
    let message = check(
        "Echo2",
        CHANNEL,
        run,
        &claim("message", "Message"),
        None,
        None,
    )
    .expect("a message capture is keyable");
    assert!(
        matches!(message, ModelCheckOutcome::Violated { .. }),
        "{message:?}"
    );
}

/// FR-337-AC-12: a capture whose type has no finite value set is refused
/// before a state is explored, naming the clause and the capture.
#[trace("TC-1267", "FR-337-AC-12")]
#[test]
fn an_unbounded_capture_read_is_refused() {
    let clause = each_claim(
        "true",
        "capture n: Integer = k.v;",
        "always holds(k.v >= n)",
    );
    let refused = check("Charge", CHANNEL, &charge(), &clause, None, None)
        .expect_err("an Integer capture is not keyable");
    assert!(
        matches!(
            &refused,
            ModelCheckRefusal::CaptureRead { capture, .. } if capture == "n"
        ),
        "{refused:?}"
    );
}

#[allow(dead_code)]
fn limit_reached(outcome: &ModelCheckOutcome<ProtocolTransition>) -> bool {
    matches!(
        outcome,
        ModelCheckOutcome::Stopped {
            cause: IncompleteCause::ResourceExhausted,
            ..
        }
    )
}

/// The `Once` protocol of FSpec FR-828-AC-8 over the unit's `Cell` model,
/// one live instance at a time, with `claim` as its clause text.
fn once(claim: &str) -> Result<ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal> {
    let run = "sequence Main { send Snd via ch as (s: Boolean) { true }; \
         receive Rcv via ch of Main::Snd as (r: Boolean) { true }; }";
    once_run(run, claim, 12)
}

/// The settled outcome FSpec FR-828-AC-8 requires: no counterexample, and
/// `instance-bound-reached` (never refuted, never proved).
fn assert_instance_bound_reached(outcome: &ModelCheckOutcome<ProtocolTransition>) {
    assert!(
        matches!(
            outcome,
            ModelCheckOutcome::Undecided {
                cause: UndecidedCause::InstanceBoundReached { bound, .. },
                ..
            } if bound.value == 1
        ),
        "{outcome:?}"
    );
}

/// FSpec FR-828-AC-8 and FSL FR-894-AC-8: over `Once`, an `on each`
/// protocol of one live instance at a time, the second instance reuses
/// message ordinal 0 and sends a message byte-equal to the first's. The
/// obligation instance activated at the first receive is bound to the first
/// instance, so it reads `none` at the second instance's receive: no
/// counterexample, and the run is `instance-bound-reached`, never `Violated`.
#[trace("TC-2528", "FR-894-AC-8", "FSpec-FR-828-AC-8")]
#[test]
fn an_obligation_does_not_read_the_message_of_the_next_protocol_instance() {
    let outcome = once(&each_claim(
        "present(filament::protocol::message(Once::Rcv))",
        "capture m: Option<filament::protocol::Message> = \
         filament::protocol::message(Once::Rcv);",
        "not eventually[1, *] holds(filament::protocol::message(Once::Rcv) = m)",
    ))
    .expect("a message capture over an on-each protocol is keyable");
    assert_instance_bound_reached(&outcome);
}

/// FSpec FR-828-AC-8, `on origin` variant: the same claim written `on
/// origin` binds one obligation instance per `activate` step (FSL FR-338
/// activation `"each-activate"`) and settles the same way.
///
/// Discrimination lives in the `on each` test above and in the masking
/// mutants run against it: a capture fixed at the `activate` step is `none`,
/// so this claim is quiet and FR-828-AC-8 only fixes the outcome of both
/// variants (no counterexample, `instance-bound-reached`).
#[trace("TC-2068", "FSpec-FR-828-AC-8")]
#[test]
fn an_on_origin_obligation_over_an_on_each_protocol_settles_the_same_way() {
    let outcome = once(
        "temporal Claim using t0 over (k: M::Cell) clock \"model-steps\" on origin { \
         capture m: Option<filament::protocol::Message> = \
         filament::protocol::message(Once::Rcv); \
         not eventually[1, *] holds(present(filament::protocol::message(Once::Rcv)) \
         and filament::protocol::message(Once::Rcv) = m) }\n",
    )
    .expect("a message capture over an on-each protocol is keyable");
    assert_instance_bound_reached(&outcome);
}

/// FSL FR-338 "Capture vectors and bound instances" and FSpec FR-828, an
/// UNGUARDED `on each` clause: each position activates one obligation, whose
/// formula is read from its own position. Here the capture is the delivery
/// read at the activation and the formula compares the read to it at that
/// same position, so it holds at every activation. A lane that re-checked the
/// formula at every later position (the clause's `always`-closed automaton)
/// would be refuted at the next position, where the delivery read differs.
#[trace("TC-2068")]
#[test]
fn an_unguarded_on_each_obligation_is_read_from_its_own_position_only() {
    let run = "sequence Main { send Snd via ch as (s: Boolean) { true }; \
         receive Rcv via ch of Main::Snd as (r: Boolean) { true }; }";
    let read = "filament::protocol::delivery(Echo::Rcv)";
    let clause = format!(
        "temporal Claim using t0 over (k: M::Cell) clock \"model-steps\" \
         on each (t: M::Cell) {{ \
         capture d: Option<filament::protocol::Delivery> = {read}; \
         holds({read} = d) }}\n"
    );
    let outcome =
        check("Echo", CHANNEL, run, &clause, None, None).expect("a delivery capture is keyable");
    assert!(holds(&outcome), "{outcome:?}");
}

/// FSL FR-338 `"each-activate"`: an `on origin` clause that reads a step
/// identity, checked over an `on each` protocol, binds ONE lane per
/// `activate` step, not one per step of an instance. `eventually[0, 5]` of the
/// receive holds for the lane forked at each instance's `activate` step. A
/// lane forked at a later step of an instance (the per-step rule), such as
/// the instance's `finish` step, has only other instances' receives left in
/// its window, which it reads as `none`: it is refuted at depth 12 and the
/// run is `Violated`, where the per-`activate` rule leaves it
/// `instance-bound-reached`.
#[trace("TC-2068", "FSpec-FR-828-AC-8")]
#[test]
fn an_on_origin_obligation_forks_one_lane_per_activate_step() {
    let outcome = once(
        "temporal Claim using t0 over (k: M::Cell) clock \"model-steps\" on origin { \
         eventually[0, 5] holds(present(filament::protocol::message(Once::Rcv))) }\n",
    )
    .expect("a step read over an on-each protocol is decided");
    assert_instance_bound_reached(&outcome);
}

/// FSL FR-338 "Dead captures": a capture is dead after its bound instance is
/// removed only when every condition reads it solely as an `=` operand
/// against a step identity read. A capture compared with another capture is
/// not dead: lanes `(x, x)` and `(x, y)` stay apart, so no violation of
/// `a = b` is lost by coalescing them.
///
/// No end-to-end test shows a missed violation here, because none can be
/// built: a step carries at most one identity per type (a `receive` its
/// message and its delivery, which are different types), so two step-identity
/// captures of one type fixed at one activation are equal, or one is `none`.
/// The dead key keeps presence, so lanes with equal dead keys have equal
/// `a = b` outcomes and coalescing them loses no violation. This test fixes
/// the deadness rule itself, which a later capture source may need.
#[trace("TC-525")]
#[test]
fn only_a_capture_compared_solely_against_a_step_read_is_dead() {
    let run = "sequence Main { send Snd via ch as (s: Boolean) { true }; \
         receive Rcv via ch of Main::Snd as (r: Boolean) { true }; }";
    let read = "filament::protocol::message(Echo::Rcv)";
    let dead = |clause: &str| {
        let unit = contracts("self.v = 0") + &protocol("Echo", CHANNEL, run, "d") + clause;
        Case::new(&unit).checked.checked().temporal_clauses()[0].dead_capture_reads()
    };
    let against_read = format!(
        "temporal Claim using t0 over (k: M::Cell) clock \"model-steps\" on origin {{ \
         capture a: Option<filament::protocol::Message> = {read}; \
         always holds({read} = a) }}\n"
    );
    assert_eq!(dead(&against_read), vec![0]);
    let against_capture = format!(
        "temporal Claim using t0 over (k: M::Cell) clock \"model-steps\" on origin {{ \
         capture a: Option<filament::protocol::Message> = {read}; \
         capture b: Option<filament::protocol::Message> = {read}; \
         always holds(a = b) }}\n"
    );
    assert!(dead(&against_capture).is_empty());
    let both = format!(
        "temporal Claim using t0 over (k: M::Cell) clock \"model-steps\" on origin {{ \
         capture a: Option<filament::protocol::Message> = {read}; \
         capture b: Option<filament::protocol::Message> = {read}; \
         always holds({read} = a and a = b) }}\n"
    );
    assert!(dead(&both).is_empty());
}

/// [`once`] over the run `run`, at depth `depth` and one live instance.
fn once_run(
    run: &str,
    claim: &str,
    depth: usize,
) -> Result<ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal> {
    let channel = "channel ch from w to w carries Boolean ordering fifo by (m: Boolean) \
         { true } delivery exactly-once-premise capacity 1 overflow block;";
    let unit = contracts("self.v = 0")
        + &protocol("Once", channel, run, "d")
            .replace("on origin {", "on each (x: M::Cell) when (true) {")
        + claim;
    run_case(&Case::new(&unit), "Once", Some(depth), Some(1))
}

/// FSpec FR-828 "Instance scope of an obligation" and FSL FR-338
/// `"each-activate"`: an `on each` obligation activated at position 0, which
/// belongs to no protocol instance, is bound to each instance the behaviour
/// starts, with its captures fixed at position 0. Each instance runs `send`,
/// `receive`, then `inc`, so the second instance receives at `v = 1` while
/// position 0 captured `z = 0`. No lane activated inside an instance captures
/// `z = 0` for the second instance, so the violation is found only through
/// the lane armed at position 0. A run that drops the armed lane finds none.
#[trace("TC-2068")]
#[test]
fn an_activation_at_position_zero_is_bound_to_the_instance_started_later() {
    let run = "sequence Main { send Snd via ch as (s: Boolean) { true }; \
         receive Rcv via ch of Main::Snd as (r: Boolean) { true }; \
         attempt Inc by w on M::Cell::inc contracts [IncPre, IncPost] \
         as (i: Boolean) { true }; }";
    let outcome = once_run(
        run,
        &each_claim(
            "true",
            "capture z: Int[0, 3] = k.v;",
            "not eventually[1, *] holds(present(filament::protocol::message(Once::Rcv)) \
             and z = 0 and k.v = 1)",
        ),
        16,
    )
    .expect("a capture read over an on-each protocol is decided");
    assert!(
        matches!(outcome, ModelCheckOutcome::Violated { .. }),
        "{outcome:?}"
    );
}

/// FSL FR-338 "Capture vectors and bound instances": two paths reach one
/// model state through different capture values. `Bump` sets `v` to 1, 2 or
/// 3, `Back` makes it 1 again and `Inc` makes it 2, so every path converges at
/// `Back`, the lanes of the three paths differing only in the value `n` they
/// captured at `Bump`. Only the path that captured `n = 3` reaches the
/// violating position, after the convergence: a key that drops the capture
/// vector keeps one of the three paths and misses it.
#[trace("TC-525")]
#[test]
fn paths_that_converge_with_different_captures_are_not_merged() {
    let run = "sequence Main { \
         attempt Bump by w on M::Cell::bump contracts [BumpPost] as (b: Boolean) { true }; \
         attempt Back by w on M::Cell::set contracts [SetPost] as (s: Boolean) { true }; \
         attempt Inc by w on M::Cell::inc contracts [IncPre, IncPost] \
         as (i: Boolean) { true }; }";
    let clause = format!(
        "temporal Claim using t0 over (k: M::Cell) clock \"model-steps\" \
         on each (t: M::Cell) when (k.v >= 1) {{ capture n: Int[0, 3] = k.v; \
         not eventually[1, *] holds(k.v = 2 and n = 3) }}\n"
    );
    let outcome = check("Conv", "", run, &clause, None, None).expect("an Int capture is keyable");
    assert!(
        matches!(outcome, ModelCheckOutcome::Violated { .. }),
        "{outcome:?}"
    );
}

/// FSL FR-894-AC-6 (engine half), FSpec FR-828-AC-4: over AC-1's `Charge`
/// the obligation "each delivery is received at most once" has no
/// counterexample. Over `Charge2`, AC-1's fixture with a second receive of
/// the same send, the delivery obligation has none (the two receives read
/// deliveries 0 and 1) while the message obligation is refuted (both read one
/// message).
#[trace("TC-2528", "FR-894-AC-6")]
#[test]
fn each_delivery_is_received_at_most_once_over_charge_and_charge2() {
    let delivery = |unit: &str, receives: &[&str]| {
        let read = |node: &str| format!("filament::protocol::delivery({unit}::{node})");
        let guard = receives
            .iter()
            .map(|node| format!("present({})", read(node)))
            .collect::<Vec<_>>()
            .join(" or ");
        let capture = match receives {
            [only] => read(only),
            [first, second] => format!(
                "if present({}) then {} else {}",
                read(first),
                read(first),
                read(second)
            ),
            _ => unreachable!("one or two receives"),
        };
        let formula = receives
            .iter()
            .map(|node| format!("holds({} = d)", read(node)))
            .collect::<Vec<_>>()
            .join(" or ");
        each_claim(
            &guard,
            &format!("capture d: Option<filament::protocol::Delivery> = {capture};"),
            &format!("not eventually[1, *] ({formula})"),
        )
    };
    let charge2 = format!(
        "sequence Main {{ {SEND_RECEIVE} \
         receive Rcv2 via ch of Main::Snd as (r2: Boolean) {{ true }}; {PAY} }}"
    );
    let once = check(
        "Charge",
        CHANNEL,
        &charge(),
        &delivery("Charge", &["Rcv"]),
        None,
        None,
    )
    .expect("a delivery capture is keyable");
    assert!(holds(&once), "{once:?}");
    let twice = check(
        "Charge2",
        CHANNEL,
        &charge2,
        &delivery("Charge2", &["Rcv", "Rcv2"]),
        None,
        None,
    )
    .expect("a delivery capture is keyable");
    assert!(holds(&twice), "{twice:?}");
    let message = check(
        "Charge2",
        CHANNEL,
        &charge2,
        &delivery("Charge2", &["Rcv", "Rcv2"])
            .replace("delivery", "message")
            .replace("Delivery", "Message"),
        None,
        None,
    )
    .expect("a message capture is keyable");
    assert!(
        matches!(message, ModelCheckOutcome::Violated { .. }),
        "{message:?}"
    );
}

/// FSL FR-338 "Capture vectors and bound instances" (design note section 6):
/// the interned obligation lanes stay resident for the whole run, so their
/// bytes count against the spill ceiling. Over `Charge`, a ceiling of 1024
/// bytes is exhausted by the lane sets alone and the run settles incomplete
/// with the existing `spill-memory-bytes` limit and `resource-exhausted`
/// cause; a ceiling of 4096 bytes holds them and the run reaches its verdict.
#[trace("TC-3245", "FR-126-AC-35")]
#[test]
fn the_bytes_of_the_lane_sets_count_against_the_spill_ceiling() {
    let run = |ceiling: u64| {
        let case = Case::new(
            &(contracts("self.v = 0")
                + &protocol("Charge", CHANNEL, &charge(), "d")
                + &paid_once("Charge")),
        );
        run_case_spilling(&case, "Charge", None, None, Some(ceiling))
            .expect("a step identity capture is keyable")
    };
    let tiny = run(1024);
    assert!(
        matches!(
            &tiny,
            ModelCheckOutcome::Stopped {
                cause: IncompleteCause::ResourceExhausted,
                limit: Some(reached),
                ..
            } if reached.limit == fsl_replay::ModelCheckLimit::SpillMemoryBytes
                && reached.value == 1024
        ),
        "{tiny:?}"
    );
    let roomy = run(4096);
    assert!(holds(&roomy), "{roomy:?}");
}

/// FSL FR-338 `"each-activate"`: the clause "reads as a guarded `on each`
/// clause whose guard is fixed to the position's step being an `activate`
/// step", so the obligation of an instance is evaluated from its `activate`
/// step and its interval is measured from there. In `Once` the instance runs
/// `activate`, `send`, `receive`, each a counted step: the receive is at
/// distance 2 from the `activate` step. `eventually[0, 1]` of the receive is
/// refuted (distance 2 is outside the window) and `eventually[0, n]` for
/// `n >= 2` is not, at every later instance too. A lane that read its atoms
/// only up to an absolute counted distance from position 0 never saw the
/// receive of `eventually[0, 2]` (position 3) and was refuted (false
/// refutation); the counterexample was `activate, send, receive, finish,
/// activate` with the lane of instance 0 rejecting at the second `activate`.
#[trace("TC-2068", "FSpec-FR-828-AC-8")]
#[test]
fn an_on_origin_interval_is_measured_from_each_activate_step() {
    let claim = |upper: u32| {
        format!(
            "temporal Claim using t0 over (k: M::Cell) clock \"model-steps\" on origin {{ \
             eventually[0, {upper}] holds(present(filament::protocol::message(Once::Rcv))) }}\n"
        )
    };
    for upper in [0, 1] {
        let outcome = once(&claim(upper)).expect("a step read over an on-each protocol is decided");
        assert!(
            matches!(outcome, ModelCheckOutcome::Violated { .. }),
            "[0, {upper}]: {outcome:?}"
        );
    }
    for upper in [2, 3, 4, 5] {
        let outcome = once(&claim(upper)).expect("a step read over an on-each protocol is decided");
        assert_instance_bound_reached(&outcome);
    }
}
