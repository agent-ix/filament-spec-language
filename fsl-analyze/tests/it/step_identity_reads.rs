// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-828 over a protocol subject in EN-1. These are reader-level value
//! tests: the test-local letters call `StepPosition::identity` for the read at
//! each position the check visits, and the values they see are asserted
//! (FR-828-AC-3, value half). Whole-clause presence tests use production
//! letters over a finite delivery premise. An unknown-delivery clause that
//! reads delivery identities instead retains fresh indexes through arbitrary
//! duplicate/lose cycles and returns bounded evidence (FR-205-AC-12). The refusal
//! tests of the earlier design (a `StepRead` refusal with causes for another
//! protocol, spill, liveness, `on each` and a model subject) have no
//! counterpart on main, where the read is not refused by the checker, and are
//! not carried here.

use std::collections::BTreeSet;

use crate::route::TestRoot;
use filament_canonical::{Encode, Error, Limits, Sink, Writer};
use filament_checked::model::protocol::ProtocolNodeId;
use filament_checked::model::temporal::FormulaNodeId;
use filament_checked::node::StepIdentityField;
use fsl_analyze::model_check::{
    check_protocol, every_protocol_step_is_visible_for_test, ModelCheckRefusal,
    ProtocolCheckRequest,
};
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters};
use fsl_eval::simulation::model::ModelSimState;
use fsl_eval::simulation::protocol::ClauseStepReads;
use fsl_eval::simulation::protocol::StepReads;
use fsl_eval::temporal::AtomReading;
use fsl_replay::{ModelCheckItem, ModelCheckLimits, ModelCheckOutcome};
use fsl_semantics::model::object_environment::StepPosition;
use ix_trace_rs::trace;

use crate::fill::{contracts, package_with_protocol_results, protocol};
use crate::protocol_counted_steps::{claim, Case};

const CHANNEL: &str = "channel ch from w to w carries Boolean \
                       ordering unordered delivery unknown capacity 2 overflow block;";
const RUN: &str = "sequence Main { send Tx via ch as (tx: Boolean) { tx }; \
                   receive Rx via ch of Main::Tx as (rx: Boolean) { true }; }";

fn case() -> Case {
    real_case("always[0,10] holds(k.v <= 3)")
}

fn real_case(formula: &str) -> Case {
    Case::new(
        &(contracts("self.v = 0") + &protocol("Chat", CHANNEL, RUN, "true") + &claim(formula)),
    )
}

fn read(kind: &str, node: &str) -> String {
    format!("filament::protocol::{kind}(Chat::{node})")
}

/// The control node `Chat::node`, as the checked clause that reads its
/// `kind` identity names it.
fn node_of(make: fn(&str) -> Case, kind: &str, node: &str) -> usize {
    let read = read(kind, node);
    let case = make(&format!(
        "always[0,1] holds(present({read}) or not present({read}))"
    ));
    let reads = fsl_eval::simulation::protocol::clause_step_reads(
        &case.checked.checked().temporal_clauses()[0],
    );
    let ids = if kind == "message" {
        reads.message
    } else {
        reads.delivery
    };
    assert_eq!(ids.len(), 1, "the clause reads one {kind}: {ids:?}");
    ids.into_iter().next().expect("one id").index()
}

type Checked = Result<
    ModelCheckOutcome<fsl_eval::simulation::protocol::ProtocolTransition>,
    ModelCheckRefusal,
>;

fn run(case: &Case, letters: &dyn ModelLetters) -> Checked {
    run_with_depth(case, letters, None)
}

fn run_with_depth(case: &Case, letters: &dyn ModelLetters, max_depth: Option<usize>) -> Checked {
    check_protocol(
        ProtocolCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &case.temporal_clock_selections,
            subject: case.subject("Chat"),
            item: ModelCheckItem::Clause {
                clause: case.clause(),
                letters,
            },
            constraint: None,
            max_depth,
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
            limits: ModelCheckLimits::default(),
            ignore_memory_constraints: false,
        },
        &mut TestRoot::new().exec(),
    )
}

/// Letters of the same clause that read no step identity.
struct Plain;

impl ModelLetters for Plain {
    crate::units::unguarded!();

    fn reads(
        &self,
        _atom: FormulaNodeId,
        _ctx: &fsl_eval::context::EvalContext<'_>,
    ) -> crate::units::Reads {
        crate::units::unread()
    }

    fn atom(
        &self,
        _atom: FormulaNodeId,
        _instance: &ModelInstance,
        _state: &ModelSimState,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        Ok(AtomReading::True)
    }
}

/// Letters of the same clause that report one step read.
struct Reading(ClauseStepReads);

impl ModelLetters for Reading {
    crate::units::unguarded!();

    fn reads(
        &self,
        _atom: FormulaNodeId,
        _ctx: &fsl_eval::context::EvalContext<'_>,
    ) -> crate::units::Reads {
        crate::units::unread()
    }

    fn step_reads(&self) -> StepReads {
        StepReads::Source(self.0.clone())
    }

    fn atom(
        &self,
        _atom: FormulaNodeId,
        _instance: &ModelInstance,
        _state: &ModelSimState,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        Ok(AtomReading::True)
    }
}

/// FR-828 "Visibility": a claim that holds a step read sees every step; one
/// that reads none keeps its bounded anchor set. Fails if the steps of a
/// step-reading claim are left invisible to partial-order reduction.
#[test]
fn a_step_reading_claim_sees_every_protocol_step() {
    let case = case();
    let reading = Reading(ClauseStepReads {
        message: BTreeSet::from([ProtocolNodeId::new(node_of(real_case, "message", "Tx"))]),
        ..Default::default()
    });
    let item = |letters| ModelCheckItem::Clause {
        clause: case.clause(),
        letters,
    };
    let root = TestRoot::new();
    let exec = root.exec();
    assert!(every_protocol_step_is_visible_for_test(item(&reading), &exec).expect("prepares"));
    assert!(!every_protocol_step_is_visible_for_test(item(&Plain), &exec).expect("prepares"));
}

/// How a read turns a position into the identity bytes of one read. The
/// faithful reader is the evaluator's own `StepPosition::identity`; a mutant
/// is a faulty reader the value assertions must reject.
/// The three reads at one position: `message(Tx)`, `message(Rx)`, `delivery(Rx)`.
type Row = [Option<Vec<u8>>; 3];

type Reader = Box<dyn Fn(&StepPosition, StepIdentityField, usize) -> Option<Vec<u8>> + Send + Sync>;

fn faithful() -> Reader {
    Box::new(|position, field, node| position.identity(field, node).map(<[u8]>::to_vec))
}

/// Replace the first `from` in `bytes` with `to`.
fn swap(bytes: &[u8], from: &str, to: &str) -> Vec<u8> {
    String::from_utf8(bytes.to_vec())
        .expect("canonical identity is UTF-8")
        .replacen(from, to, 1)
        .into_bytes()
}

/// Letters that record, at every position the check visits, the three reads
/// of the `Chat` fixture as bytes, through `read`.
struct Recorder {
    nodes: [usize; 2],
    read: Reader,
    position: std::sync::Mutex<Option<StepPosition>>,
    seen: std::sync::Mutex<Vec<Row>>,
}

impl Recorder {
    fn new(make: fn(&str) -> Case, tx: &str, rx: &str, read: Reader) -> Self {
        Self {
            nodes: [node_of(make, "message", tx), node_of(make, "message", rx)],
            read,
            position: Default::default(),
            seen: Default::default(),
        }
    }

    /// Every row the check reads, one per position read, in the order read.
    fn rows(&self) -> Vec<Row> {
        self.seen.lock().unwrap().clone()
    }
}

impl ModelLetters for Recorder {
    crate::units::unguarded!();

    fn reads(
        &self,
        _atom: FormulaNodeId,
        _ctx: &fsl_eval::context::EvalContext<'_>,
    ) -> crate::units::Reads {
        crate::units::unread()
    }

    fn step_reads(&self) -> StepReads {
        let message = BTreeSet::from([
            ProtocolNodeId::new(self.nodes[0]),
            ProtocolNodeId::new(self.nodes[1]),
        ]);
        let delivery = BTreeSet::from([ProtocolNodeId::new(self.nodes[1])]);
        StepReads::Source(ClauseStepReads {
            message,
            delivery,
            ..Default::default()
        })
    }

    fn at_step(&self, position: Option<StepPosition>) {
        *self.position.lock().unwrap() = position;
    }

    fn atom(
        &self,
        _atom: FormulaNodeId,
        _instance: &ModelInstance,
        _state: &ModelSimState,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        let position = self.position.lock().unwrap().clone();
        let bytes = |field, node| {
            position
                .as_ref()
                .and_then(|position| (self.read)(position, field, node))
        };
        self.seen.lock().unwrap().push([
            bytes(StepIdentityField::Message, self.nodes[0]),
            bytes(StepIdentityField::Message, self.nodes[1]),
            bytes(StepIdentityField::Delivery, self.nodes[1]),
        ]);
        Ok(AtomReading::True)
    }
}

/// A message occurrence, encoded through the canonical writer by this test
/// and not through the evaluator's `Enc` tree: the expected bytes do not come
/// from the code under test. The root thread path is written by hand as well.
struct Occurrence {
    node: &'static str,
    ordinal: u64,
}

impl Occurrence {
    fn root(node: &'static str, ordinal: u64) -> Self {
        Self { node, ordinal }
    }

    fn bytes(&self) -> Vec<u8> {
        filament_canonical::to_vec(self, Limits::new(1 << 16)).expect("an identity encodes")
    }

    fn delivery(&self, index: u64) -> Vec<u8> {
        filament_canonical::to_vec(&Copy(self, index), Limits::new(1 << 16))
            .expect("an identity encodes")
    }
}

impl Encode for Occurrence {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        writer.begin_object()?;
        writer.name("type")?;
        writer.string("message-occurrence")?;
        writer.name("instance")?;
        writer.string("0")?;
        writer.name("node")?;
        writer.string(self.node)?;
        writer.name("path")?;
        // The root path of instance 0, written by hand and not through
        // `ThreadPath::encode_into`: a thread-path object with no steps.
        writer.begin_object()?;
        writer.name("type")?;
        writer.string("thread-path")?;
        writer.name("instance")?;
        writer.string("0")?;
        writer.name("steps")?;
        writer.begin_array()?;
        writer.end_array()?;
        writer.end_object()?;
        writer.name("ordinal")?;
        writer.string(&self.ordinal.to_string())?;
        writer.end_object()
    }
}

/// FR-828 packages the transition's message and decimal delivery index
/// together for a read. This object is never nested in the transition.
struct Copy<'a>(&'a Occurrence, u64);

impl Encode for Copy<'_> {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        writer.begin_object()?;
        writer.name("type")?;
        writer.string("delivery-identity")?;
        writer.name("message")?;
        self.0.encode_into(writer)?;
        writer.name("index")?;
        writer.string(&self.1.to_string())?;
        writer.end_object()
    }
}

/// The value assertions of FSpec FR-828-AC-3 over the rows `Recorder` saw,
/// in the order the check read them; the reason it fails, when it does.
///
/// The letters see a position's reads but not the step's label, so a row is
/// told apart by its value and by where it falls in the read order: the first
/// row is position 0 (all `none`); the send row, `Tx`'s message alone, is
/// read exactly once and before every receive row; every other position that
/// follows the send (the duplicate, and the steps that follow it) reads all
/// three `none`, so a message that stays readable after its step adds a send
/// row and removes a `none` row; each receive row carries the sent message and
/// the delivery of the copy received, index 0 on two paths (with and without
/// the duplicate) and index 1 on the one after the duplicate.
fn judge(rows: &[Row]) -> Result<(), String> {
    let sent = Occurrence::root("Main/Tx", 0);
    let message = sent.bytes();
    let show = || {
        format!(
            "{:?}",
            rows.iter()
                .map(|row| row.clone().map(|b| b.map(String::from_utf8)))
                .collect::<Vec<_>>()
        )
    };
    let none: Row = [None, None, None];
    let send: Row = [Some(message.clone()), None, None];
    let receive = |index| -> Row { [None, Some(message.clone()), Some(sent.delivery(index))] };
    let at = |row: &Row| rows.iter().position(|seen| seen == row);
    let count = |row: &Row| rows.iter().filter(|seen| *seen == row).count();
    let fail = |what: &str| Err(format!("{what}: {}", show()));
    if rows.first() != Some(&none) {
        return fail("position 0 does not read none");
    }
    if count(&send) != 1 {
        return fail("the send row is not read exactly once");
    }
    let after_send = at(&send).expect("counted once");
    if rows[..after_send].iter().any(|row| *row != none) {
        return fail("a read before the send is not none");
    }
    let duplicate_and_after = rows[after_send + 1..].iter().filter(|row| **row == none);
    if duplicate_and_after.count() < 2 {
        return fail("the duplicate position and its successors do not all read none");
    }
    if count(&receive(0)) != 2 || count(&receive(1)) != 1 {
        return fail("the receive rows are not delivery 0 twice and delivery 1 once");
    }
    if rows
        .iter()
        .any(|row| *row != none && *row != send && *row != receive(0) && *row != receive(1))
    {
        return fail("an unexpected read");
    }
    if [receive(0), receive(1)]
        .iter()
        .any(|row| at(row) < Some(after_send))
    {
        return fail("a receive is read before the send");
    }
    Ok(())
}

fn record(read: Reader) -> Vec<Row> {
    let case = case();
    let letters = Recorder::new(real_case, "Tx", "Rx", read);
    run(&case, &letters).expect("the check runs");
    letters.rows()
}

/// FSpec FR-828-AC-3 (value half): along send, duplicate, receive the reads
/// are the canonical encodings of the identities, built here through the
/// canonical writer: `Tx`'s message is (instance 0, `Main/Tx`, the root path,
/// ordinal 0); at the receive `Rx`'s message is that same message and `Rx`'s
/// delivery is that message with the index of the copy received (0, or 1
/// after a duplicate).
#[trace("FSpec-FR-828-AC-3")]
#[test]
fn the_values_read_along_a_send_a_duplicate_and_a_receive_are_the_identities() {
    judge(&record(faithful())).expect("the faithful read is the identities");
}

/// FSpec FR-828-AC-3 mutants over the same run: each faulty reader is
/// rejected by the value assertions of the faithful test.
#[trace("FSpec-FR-828-AC-3")]
#[test]
fn a_read_that_returns_the_payload_drops_the_index_or_loses_the_node_is_rejected() {
    use StepIdentityField::{Delivery, Message};
    let mutants: Vec<(&str, Reader)> = vec![
        (
            // The fixture exposes no payload to a reader: a `StepPosition` carries
            // identity bytes only, so the literal is the canonical encoding of a
            // payload `true`, not a value taken from the run.
            "payload instead of identity",
            Box::new(|position, field, node| {
                position.identity(field, node).map(|_| b"true".to_vec())
            }),
        ),
        (
            "delivery without its index",
            Box::new(|position, field, node| match field {
                Delivery => position.identity(Message, node).map(<[u8]>::to_vec),
                _ => position.identity(field, node).map(<[u8]>::to_vec),
            }),
        ),
        (
            "delivery index always 0",
            Box::new(|position, field, node| {
                let bytes = position.identity(field, node)?;
                Some(match field {
                    Delivery => swap(bytes, r#""index":"1""#, r#""index":"0""#),
                    Message => bytes.to_vec(),
                    _ => bytes.to_vec(),
                })
            }),
        ),
        (
            // A message that stays readable after its step: the reader
            // remembers the last identity it saw and returns it where the
            // position carries none.
            "sticky message after its step",
            {
                let last = std::sync::Mutex::new(std::collections::BTreeMap::new());
                Box::new(move |position, field, node| {
                    let mut last = last.lock().unwrap();
                    match position.identity(field, node) {
                        Some(bytes) => {
                            last.insert((field, node), bytes.to_vec());
                            Some(bytes.to_vec())
                        }
                        None => last.get(&(field, node)).cloned(),
                    }
                })
            },
        ),
        (
            "node match dropped",
            Box::new(|position, field, _| {
                (0..64).find_map(|node| position.identity(field, node).map(<[u8]>::to_vec))
            }),
        ),
    ];
    for (name, read) in mutants {
        let verdict = judge(&record(read));
        assert!(
            verdict.is_err(),
            "the mutant `{name}` passed the assertions"
        );
    }
}

/// A `repeat` whose body reuses one `parallel` branch path: the send node
/// occurs twice on one path, and its ordinal advances 0 then 1.
fn repeated_send(formula: &str) -> Case {
    let run = "sequence Main { repeat Loop by w visible () max 2 while { true } \
               sequence Body { parallel Pa { \
               branch a sequence Sending { send Snd via ch as (s: Boolean) { s }; } \
               branch b sequence Receiving { receive Rcv via ch of a::Sending::Snd as (r: Boolean) { r }; } \
               } join all [a, b]; } exhausted sequence Out { } }";
    let channel = CHANNEL.replace("delivery unknown", "delivery [1,1]");
    Case::new(
        &(contracts("self.v = 0")
            + &protocol("Chat", &channel, run, "true")
            + &claim(formula).replace("using tb over", "using t0 over")),
    )
}

/// The ordinal in a message identity's canonical bytes.
fn ordinal_of(bytes: &[u8]) -> String {
    let text = String::from_utf8(bytes.to_vec()).expect("UTF-8");
    let at = text.find(r#""ordinal":""#).expect("an ordinal") + r#""ordinal":""#.len();
    text[at..].split('"').next().expect("a value").to_owned()
}

/// The ordinals of the sends' messages a faithful or faulty reader sees.
fn send_ordinals(read: Reader) -> BTreeSet<String> {
    let case = repeated_send("always holds(k.v <= 3)");
    let letters = Recorder::new(repeated_send, "Snd", "Rcv", read);
    run(&case, &letters).expect("the check runs");
    letters
        .rows()
        .iter()
        .filter_map(|row| row[0].as_deref().map(ordinal_of))
        .collect()
}

/// FSpec FR-828 (ordinal): each occurrence of a send node reads its own
/// ordinal, 0 then 1; a read whose ordinal does not advance per occurrence
/// reads only 0, and the assertion rejects it.
/// No FSpec criterion covers the ordinal of a read message advancing per
/// occurrence: FR-828-AC-3 fixes ordinal 0 and FR-828-AC-5 is about effect
/// ordinals. The test is tagged to the requirement and the gap is reported on
/// QSL-4265.
#[trace("FSpec-FR-828")]
#[test]
fn the_ordinal_of_a_read_message_advances_with_each_occurrence() {
    assert_eq!(
        send_ordinals(faithful()),
        BTreeSet::from(["0".to_owned(), "1".to_owned()]),
        "the second occurrence of the send reads ordinal 1"
    );
    let stuck: Reader = Box::new(|position, field, node| {
        position
            .identity(field, node)
            .map(|bytes| swap(bytes, r#""ordinal":"1""#, r#""ordinal":"0""#))
    });
    assert_ne!(
        send_ordinals(stuck),
        BTreeSet::from(["0".to_owned(), "1".to_owned()]),
        "a read whose ordinal never advances is not the identity"
    );
}

/// The outcome of `case`'s clause, read through the production letters.
fn run_real(case: &Case, max_depth: Option<usize>) -> Checked {
    use fsl_eval::simulation::model::ModelSystem;
    let model = ModelSystem::new(
        case.subject("Chat").model.simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let node = &case.checked.checked().temporal_clauses()[0];
    let letters = model
        .clause_letters(node, &crate::route::TestRoot::new().exec())
        .expect("the production letters build");
    assert!(
        matches!(letters.step_reads(), StepReads::Source(reads) if !reads.message.is_empty() || !reads.delivery.is_empty()),
        "the production letters report the clause's step reads"
    );
    run_with_depth(case, &letters, max_depth)
}

fn holds(case: &str) -> bool {
    let channel = CHANNEL.replace("delivery unknown", "delivery [1,1]");
    let fixture = Case::new(
        &(contracts("self.v = 0") + &protocol("Chat", &channel, RUN, "true") + &claim(case)),
    );
    match run_real(&fixture, None).expect("the check runs") {
        ModelCheckOutcome::Holds { .. } => true,
        ModelCheckOutcome::Violated { .. } => false,
        other => panic!("{case}: {other:?}"),
    }
}

/// FSpec FR-828-AC-3 (presence half): through the production letters and the
/// evaluator's `StepRead` arm, every read is `none` at position 0, the `send`
/// position reads the `Tx` message and not `Rx`'s, and the `receive` position
/// reads `Rx`'s message and delivery. Windows are `[0,1]` and `[0,2]`: a longer
/// window is false-extended past the end of a run and refutes every claim.
#[trace("FSpec-FR-828-AC-3")]
#[test]
fn a_real_clause_reads_each_identity_at_the_position_its_step_enters() {
    let never = |kind: &str, node: &str, to: u32| {
        format!("always[0,{to}] holds(not present({}))", read(kind, node))
    };
    assert!(holds(&never("message", "Tx", 0)), "position 0 reads none");
    assert!(
        !holds(&never("message", "Tx", 1)),
        "the send enters position 1"
    );
    assert!(
        holds(&never("message", "Rx", 1)),
        "the send is not the receive"
    );
    assert!(holds(&never("delivery", "Rx", 1)));
    assert!(
        !holds(&never("message", "Rx", 2)),
        "the receive enters position 2"
    );
    assert!(!holds(&never("delivery", "Rx", 2)));
    assert!(
        holds(
            "always[0,1] holds(not (present(filament::protocol::message(Chat::Tx)) and \
               present(filament::protocol::message(Chat::Rx))))"
        ),
        "no position reads both"
    );
}

/// Delivery components pass through the checked graph and production evaluator.
#[trace("FSpec-FR-828-AC-1", "FSpec-FR-828-AC-9")]
#[test]
fn a_real_clause_projects_delivery_index_and_message() {
    let clause = |index| {
        format!(
            "always[0,2] holds(let d = filament::protocol::delivery(Chat::Rx) in \
         let m = filament::protocol::message(Chat::Rx) in \
         if present(d) and present(m) then \
         value(d).index = {index} and m = Some(value(d).message) \
         else true)"
        )
    };
    assert!(
        holds(&clause(0)),
        "the receive carries the first delivery and its message"
    );
    assert!(!holds(&clause(1)), "the first delivery is not index one");
}

/// Reading a delivery identity keeps its fresh index in the cycle key.
/// Capacity two still permits any number of duplicate/lose cycles before
/// the receive, so the unknown-delivery fixture has no finite closure.
#[trace("FR-205-AC-12")]
#[test]
fn an_unknown_delivery_identity_read_returns_bounded_evidence() {
    let case = real_case(&format!(
        "always[0,1] holds(not present({}))",
        read("delivery", "Rx")
    ));
    let outcome = run_real(&case, Some(8)).expect("the bounded check runs");
    assert!(
        matches!(outcome, ModelCheckOutcome::BoundReached { depth: 8, .. }),
        "fresh delivery indexes prevent an exhaustive proof: {outcome:?}"
    );
}

/// A step read names a protocol by its declaration index, so a protocol
/// refused ahead of `Chat` must not make `Chat`'s own reads unavailable. The
/// check goes on to the item's emission, which refuses a unit that holds a
/// refused protocol.
#[trace("TC-1298", "FR-503-AC-7", "FSpec-FR-828-AC-6")]
#[test]
fn a_refused_protocol_keeps_a_later_protocols_step_reads_available() {
    const BROKEN: &str = "protocol Broken using pp over (k: M::Cell) on origin {\n\
         role w on M::Cell;\n\
         run parallel Par { branch a sequence A { } branch b sequence B { } } join all [a, ghost];\n\
         finish Done as (d: Boolean) { true };\n\
         }\n";
    let formula = format!("always[0,0] holds(not present({}))", read("message", "Tx"));
    let body = contracts("self.v = 0")
        + BROKEN
        + &protocol("Chat", CHANNEL, RUN, "true")
        + &claim(&formula);
    let mut case = case();
    case.checked = package_with_protocol_results(&body);
    case.temporal_clock_selections = crate::fill::tcb_01_event_position_selection(&case.checked);
    case.body = body;
    assert_eq!(
        case.checked.checker_record().protocol_order(),
        ["Broken", "Chat"]
    );
    assert_eq!(case.checked.checked().protocols().len(), 1);
    let refusal = match run_real(&case, None) {
        Err(refusal @ ModelCheckRefusal::Item(_)) => format!("{refusal:?}"),
        other => panic!("Chat's own read is available: {other:?}"),
    };
    assert!(
        refusal.contains("require a protocol-results emission"),
        "{refusal}"
    );
}
