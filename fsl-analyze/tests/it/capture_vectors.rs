// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-4251: capture-vector monitors. A clause some `holds` condition of
//! which reads a keyable capture is decided by the safety engine, which keys
//! its obligations by the values their captures fixed (FR-337 "Capture
//! observation", FR-338 "Capture vectors and bound instances"; FSpec FR-828
//! "Instance scope of an obligation").

use filament_exact::Cancel;
use fsl_analyze::model_check::{check_protocol, ModelCheckRefusal, ProtocolCheckRequest};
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
    let model =
        ModelSystem::new(case.subject(name).model.simulation.clone()).expect("the subject admits");
    let letters = model
        .clause_letters(&case.checked.graph().temporal_clauses()[0])
        .expect("the clause has letters");
    let mut limits = ModelCheckLimits::default();
    limits.limits.max_states = 5000;
    check_protocol(
        ProtocolCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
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
fn a_paid_occurrence_is_established_at_most_once_over_charge() {
    let case = Case::new(
        &(contracts("self.v = 0")
            + &protocol("Charge", CHANNEL, &charge(), "d")
            + &paid_once("Charge")),
    );
    let outcome =
        run_case(&case, "Charge", None, None).expect("a step identity capture is keyable");
    assert!(holds(&outcome), "{outcome:?}");
    // The certificate is withheld for a capture-reading clause (commit 3 lifts
    // that), which must not downgrade the verdict: the settlement stays
    // `proved` (FSL FR-894-AC-1 claims `proved`), not `failed` or `inconclusive`.
    let model = ModelSystem::new(case.subject("Charge").model.simulation.clone())
        .expect("the subject admits");
    let letters = model
        .clause_letters(&case.checked.graph().temporal_clauses()[0])
        .expect("the clause has letters");
    let value = case.record("Charge", &letters, &outcome).value;
    assert!(
        matches!(
            &value,
            fsl_replay::TerminalValue::Proved {
                basis: fsl_replay::ProofBasis::Exhaustive,
                ..
            }
        ),
        "{value:?}"
    );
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
    let channel = "channel ch from w to w carries Boolean ordering fifo by (m: Boolean) \
         { true } delivery exactly-once-premise capacity 1 overflow block;";
    let run = "sequence Main { send Snd via ch as (s: Boolean) { true }; \
         receive Rcv via ch of Main::Snd as (r: Boolean) { true }; }";
    let unit = contracts("self.v = 0")
        + &protocol("Once", channel, run, "d")
            .replace("on origin {", "on each (x: M::Cell) when (true) {")
        + claim;
    run_case(&Case::new(&unit), "Once", Some(12), Some(1))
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
