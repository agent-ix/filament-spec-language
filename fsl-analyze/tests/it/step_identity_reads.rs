// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-828 over a protocol subject in EN-1: a clause that reads a step
//! identity reads the step into each position, and a read that has no value
//! is refused before the check explores a state.

use std::collections::BTreeSet;

use filament_canonical::{Encode, Error, Limits, Sink, Writer};
use filament_checked::model::temporal::FormulaNodeId;
use filament_checked::node::StepIdentityField;
use filament_exact::{Cancel, Meter};
use fsl_analyze::model_check::{
    check_model, check_protocol, every_protocol_step_is_visible_for_test, ModelCheckRefusal,
    ModelCheckRequest, ProtocolCheckRequest, StepReadCause,
};
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters};
use fsl_eval::simulation::model::ModelSimState;
use fsl_eval::simulation::protocol::{StepReads, ThreadPath};
use fsl_eval::temporal::AtomReading;
use fsl_replay::{ModelCheckItem, ModelCheckLimits, ModelCheckOutcome};
use fsl_semantics::model::object_environment::StepPosition;
use fsl_semantics::source::ProtocolNodeId;
use ix_trace_rs::trace;

use crate::fill::{contracts, protocol, sc_system};
use crate::protocol_counted_steps::{claim, Case};

const CHANNEL: &str = "channel ch from w to w carries Boolean \
                       ordering unordered delivery unknown capacity 2 overflow block;";
const RUN: &str = "sequence Main { send Tx via ch as (tx: Boolean) { tx }; \
                   receive Rx via ch of Main::Tx as (rx: Boolean) { true }; }";

fn case() -> Case {
    Case::new(
        &(contracts("self.v = 0")
            + &protocol("Chat", CHANNEL, RUN, "true")
            + &claim("always[0,10] holds(k.v <= 3)")),
    )
}

/// The control node of the step named `text` that reads `field`.
fn node_of(case: &Case, text: &str) -> usize {
    let subject = case.subject("Chat");
    let system = sc_system(&subject);
    (0..64)
        .find(|node| {
            system
                .step_read_anchors(*node)
                .is_some_and(|(_, found)| found.rsplit('/').next() == Some(text))
        })
        .unwrap_or_else(|| panic!("no node {text}"))
}

/// Letters whose one atom is false at a position that entered `watched` by a
/// step carrying a message identity: `always holds` is then refuted at the
/// position the `send` enters.
struct Reads {
    protocol: usize,
    watched: usize,
    position: std::sync::Mutex<Option<StepPosition>>,
}

impl ModelLetters for Reads {
    crate::units::unguarded!();

    fn reads(&self, _atom: FormulaNodeId) -> crate::units::Reads {
        crate::units::unread()
    }

    fn step_reads(&self) -> StepReads {
        StepReads::Source(fsl_semantics::check::ClauseStepReads {
            message: BTreeSet::from([ProtocolNodeId(self.watched)]),
            targets: BTreeSet::from([(
                StepIdentityField::Message,
                self.protocol,
                ProtocolNodeId(self.watched),
            )]),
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
        _meter: &mut Meter,
    ) -> Result<AtomReading, AtomStop> {
        let carried = self
            .position
            .lock()
            .unwrap()
            .as_ref()
            .is_some_and(|position| {
                position
                    .identity(StepIdentityField::Message, self.watched)
                    .is_some()
            });
        Ok(if carried {
            AtomReading::False
        } else {
            AtomReading::True
        })
    }
}

type Checked = Result<
    ModelCheckOutcome<fsl_eval::simulation::protocol::ProtocolTransition>,
    ModelCheckRefusal,
>;

fn run(case: &Case, letters: &dyn ModelLetters) -> Checked {
    run_with(case, letters, None)
}

fn run_with(case: &Case, letters: &dyn ModelLetters, spill: Option<u64>) -> Checked {
    check_protocol(
        ProtocolCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: spill,
            workers: 1,
            temporal_clock_selections: &case.temporal_clock_selections,
            subject: case.subject("Chat"),
            item: ModelCheckItem::Clause {
                clause: case.clause(),
                letters,
            },
            constraint: None,
            max_depth: None,
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
            limits: ModelCheckLimits::default(),
            ignore_memory_constraints: false,
        },
        &Cancel::new(),
    )
}

/// FR-828 "Refusals before the run": a read of another protocol is refused
/// before any state is explored, naming the read.
#[trace("FSpec-FR-828-AC-6")]
#[test]
fn a_read_of_another_protocol_is_refused_before_the_run() {
    let case = case();
    let letters = Reads {
        protocol: 7,
        watched: node_of(&case, "Tx"),
        position: Default::default(),
    };
    let refusal = run(&case, &letters).expect_err("the read names another protocol");
    assert!(
        matches!(
            refusal,
            ModelCheckRefusal::StepRead {
                cause: StepReadCause::OtherProtocol,
                ..
            }
        ),
        "{refusal:?}"
    );
    assert!(
        refusal.to_string().contains("filament::protocol::message"),
        "the refusal names the read: {refusal}"
    );
}

fn cause_of(refusal: &ModelCheckRefusal) -> StepReadCause {
    match refusal {
        ModelCheckRefusal::StepRead { cause, .. } => *cause,
        other => panic!("not a step read refusal: {other:?}"),
    }
}

/// FR-828 "Refusals before the run": a step read over an exact spill run is
/// refused naming the engine.
#[trace("FSpec-TC-2068")]
#[test]
fn a_step_read_under_spill_is_refused() {
    let case = case();
    let letters = Reads {
        protocol: 0,
        watched: node_of(&case, "Tx"),
        position: Default::default(),
    };
    let refusal = run_with(&case, &letters, Some(1 << 30)).expect_err("spill refuses");
    assert_eq!(cause_of(&refusal), StepReadCause::Engine("exact spill"));
}

/// FR-828 "Refusals before the run": a step read in a liveness clause is
/// refused naming the engine.
#[trace("FSpec-TC-2068")]
#[test]
fn a_step_read_in_a_liveness_clause_is_refused() {
    let case = Case::new(
        &(contracts("self.v = 0")
            + &protocol("Chat", CHANNEL, RUN, "true")
            + "temporal Live using t0 over (k: M::Cell) clock \"model-steps\" on origin \
               { eventually holds(k.v = 3) }\n"),
    );
    let letters = Reads {
        protocol: 0,
        watched: node_of(&case, "Tx"),
        position: Default::default(),
    };
    let refusal = run(&case, &letters).expect_err("liveness refuses");
    assert_eq!(cause_of(&refusal), StepReadCause::Engine("liveness"));
}

/// FR-828 "Refusals before the run": a step read over a protocol activated
/// `on each` is refused as instance-scoped (QSL-4251).
#[trace("FSpec-TC-2068")]
#[test]
fn a_step_read_over_an_on_each_protocol_is_refused() {
    let each = format!(
        "protocol Chat using pp over (k: M::Cell) on each (t: M::Cell) {{\nrole w on M::Cell;\n{CHANNEL}\n\
         run {RUN}\nfinish Done as (d: Boolean) {{ true }};\n}}\n"
    );
    let case =
        Case::new(&(contracts("self.v = 0") + &each + &claim("always[0,10] holds(k.v <= 3)")));
    let letters = Reads {
        protocol: 0,
        watched: node_of(&case, "Tx"),
        position: Default::default(),
    };
    let refusal = run(&case, &letters).expect_err("on each refuses");
    assert_eq!(cause_of(&refusal), StepReadCause::InstanceScope);
}

/// FR-828 "Refusals before the run": a step read over a model subject is
/// refused, the model having no protocol position.
#[trace("FSpec-FR-828-AC-6")]
#[test]
fn a_step_read_over_a_model_subject_is_refused() {
    let case = case();
    let letters = Reads {
        protocol: 0,
        watched: node_of(&case, "Tx"),
        position: Default::default(),
    };
    let refusal = check_model(
        ModelCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &case.temporal_clock_selections,
            subject: crate::fill::model_subject(
                &case.checked,
                &case.documents,
                case.initial.clone(),
                &["c"],
            ),
            item: ModelCheckItem::Clause {
                clause: case.clause(),
                letters: &letters,
            },
            max_depth: None,
            limits: ModelCheckLimits::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &Cancel::new(),
    )
    .expect_err("a model subject has no position");
    assert_eq!(cause_of(&refusal), StepReadCause::ModelSubject);
}

/// Letters of the same clause that read no step identity.
struct Plain;

impl ModelLetters for Plain {
    crate::units::unguarded!();

    fn reads(&self, _atom: FormulaNodeId) -> crate::units::Reads {
        crate::units::unread()
    }

    fn atom(
        &self,
        _atom: FormulaNodeId,
        _instance: &ModelInstance,
        _state: &ModelSimState,
        _meter: &mut Meter,
    ) -> Result<AtomReading, AtomStop> {
        Ok(AtomReading::True)
    }
}

/// FR-828 "Visibility": the identity read at a position is the incoming
/// step's, so a claim that holds a step read sees every step; one that reads
/// none keeps its bounded anchor set. Fails if the steps of a step-reading
/// claim are left invisible to partial-order reduction. The refutation of a
/// real claim under reduction is
/// `a_real_clause_reads_each_identity_at_the_position_its_step_enters`.
#[trace("FR-894")]
#[test]
fn a_step_reading_claim_sees_every_protocol_step() {
    let case = case();
    let reading = Reads {
        protocol: 0,
        watched: node_of(&case, "Tx"),
        position: Default::default(),
    };
    let item = |letters| ModelCheckItem::Clause {
        clause: case.clause(),
        letters,
    };
    assert!(every_protocol_step_is_visible_for_test(item(&reading)).expect("prepares"));
    assert!(!every_protocol_step_is_visible_for_test(item(&Plain)).expect("prepares"));
}

fn real_case(formula: &str) -> Case {
    Case::new(
        &(contracts("self.v = 0") + &protocol("Chat", CHANNEL, RUN, "true") + &claim(formula)),
    )
}

/// The outcome of `case`'s clause, read through the production letters.
fn run_real(case: &Case) -> Checked {
    use fsl_eval::simulation::model::ModelSystem;
    let model =
        ModelSystem::new(case.subject("Chat").model.simulation).expect("the subject admits");
    let node = &case.checked.graph().temporal_clauses()[0];
    let letters = model
        .clause_letters(node)
        .expect("the production letters build");
    assert!(
        matches!(letters.step_reads(), StepReads::Source(reads) if !reads.targets.is_empty()),
        "the production letters report the clause's step reads"
    );
    run(case, &letters)
}

fn read(kind: &str, node: &str) -> String {
    format!("filament::protocol::{kind}(Chat::{node})")
}

fn holds(case: &str) -> bool {
    match run_real(&real_case(case)).expect("the check runs") {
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
/// Fails if the arm refuses as before, if `ClauseLetters::step_reads` is empty,
/// if an `Option<Bytes>` value does not conform to the `Option<identity>` node
/// type, or if the node match in `StepPosition::read` is dropped.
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

/// How a read turns a position into the identity bytes of one read. The
/// faithful reader is the evaluator's own `StepPosition::identity`; a mutant
/// is a faulty reader the value assertions must reject.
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
    seen: std::sync::Mutex<BTreeSet<[Option<Vec<u8>>; 3]>>,
}

impl Recorder {
    fn new(case: &Case, tx: &str, rx: &str, read: Reader) -> Self {
        Self {
            nodes: [node_of(case, tx), node_of(case, rx)],
            read,
            position: Default::default(),
            seen: Default::default(),
        }
    }

    /// Every row the check reads, one row per visited position.
    fn rows(&self) -> BTreeSet<[Option<Vec<u8>>; 3]> {
        self.seen.lock().unwrap().clone()
    }
}

impl ModelLetters for Recorder {
    crate::units::unguarded!();

    fn reads(&self, _atom: FormulaNodeId) -> crate::units::Reads {
        crate::units::unread()
    }

    fn step_reads(&self) -> StepReads {
        let message =
            BTreeSet::from([ProtocolNodeId(self.nodes[0]), ProtocolNodeId(self.nodes[1])]);
        let delivery = BTreeSet::from([ProtocolNodeId(self.nodes[1])]);
        let targets = BTreeSet::from([
            (StepIdentityField::Message, 0, ProtocolNodeId(self.nodes[0])),
            (StepIdentityField::Message, 0, ProtocolNodeId(self.nodes[1])),
            (
                StepIdentityField::Delivery,
                0,
                ProtocolNodeId(self.nodes[1]),
            ),
        ]);
        StepReads::Source(fsl_semantics::check::ClauseStepReads {
            message,
            delivery,
            targets,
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
        _meter: &mut Meter,
    ) -> Result<AtomReading, AtomStop> {
        let position = self.position.lock().unwrap().clone();
        let bytes = |field, node| {
            position
                .as_ref()
                .and_then(|position| (self.read)(position, field, node))
        };
        self.seen.lock().unwrap().insert([
            bytes(StepIdentityField::Message, self.nodes[0]),
            bytes(StepIdentityField::Message, self.nodes[1]),
            bytes(StepIdentityField::Delivery, self.nodes[1]),
        ]);
        Ok(AtomReading::True)
    }
}

/// A message occurrence, encoded through the canonical writer by this test
/// and not through the evaluator's `Enc` tree: the expected bytes do not come
/// from the code under test. The thread path is the type's own encoding.
struct Occurrence {
    node: &'static str,
    path: ThreadPath,
    ordinal: u64,
}

impl Occurrence {
    fn root(node: &'static str, ordinal: u64) -> Self {
        Self {
            node,
            path: ThreadPath::root(0),
            ordinal,
        }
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
        self.path.encode_into(writer)?;
        writer.name("ordinal")?;
        writer.string(&self.ordinal.to_string())?;
        writer.end_object()
    }
}

/// A delivery identity: a message occurrence and the index of its copy.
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

/// The value assertions of FSpec FR-828-AC-3 over the rows `Recorder` saw
/// along send, duplicate, receive; the reason it fails, when it does.
fn judge(rows: &BTreeSet<[Option<Vec<u8>>; 3]>) -> Result<(), String> {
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
    let mut expected = vec![[None, None, None], [Some(message.clone()), None, None]];
    for index in [0, 1] {
        expected.push([None, Some(message.clone()), Some(sent.delivery(index))]);
    }
    for row in &expected {
        if !rows.contains(row) {
            return Err(format!("missing {row:?}: {}", show()));
        }
    }
    if rows.len() != expected.len() {
        return Err(format!("an unexpected read: {}", show()));
    }
    Ok(())
}

fn record(read: Reader) -> BTreeSet<[Option<Vec<u8>>; 3]> {
    let case = case();
    let letters = Recorder::new(&case, "Tx", "Rx", read);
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
fn repeated_send() -> Case {
    let run = "sequence Main { repeat Loop by w visible () max 2 while { true } \
               sequence Body { parallel Pa { \
               branch a sequence Sending { send Snd via ch as (s: Boolean) { s }; } \
               branch b sequence Receiving { receive Rcv via ch of a::Sending::Snd as (r: Boolean) { r }; } \
               } join all [a, b]; } exhausted sequence Out { } }";
    let channel = CHANNEL.replace("delivery unknown", "delivery [1,1]");
    Case::new(
        &(contracts("self.v = 0")
            + &protocol("Chat", &channel, run, "true")
            + &claim("always holds(k.v <= 3)").replace("using tb over", "using t0 over")),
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
    let case = repeated_send();
    let letters = Recorder::new(&case, "Snd", "Rcv", read);
    run(&case, &letters).expect("the check runs");
    letters
        .rows()
        .iter()
        .filter_map(|row| row[0].as_deref().map(ordinal_of))
        .collect()
}

/// FSpec FR-828-AC-3 (ordinal): each occurrence of a send node reads its own
/// ordinal, 0 then 1; a read whose ordinal does not advance per occurrence
/// reads only 0, and the assertion rejects it.
#[trace("FSpec-FR-828-AC-3")]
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
