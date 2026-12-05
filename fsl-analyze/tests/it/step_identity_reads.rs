// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-828 over a protocol subject in EN-1: a clause that reads a step
//! identity reads the step into each position, and a read that has no value
//! is refused before the check explores a state.

use std::collections::BTreeSet;

use filament_checked::model::temporal::FormulaNodeId;
use filament_checked::node::StepIdentityField;
use filament_exact::{Cancel, Meter};
use fsl_analyze::model_check::{
    check_model, check_protocol, every_protocol_step_is_visible_for_test, ModelCheckRefusal,
    ModelCheckRequest, ProtocolCheckRequest, StepReadCause,
};
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters};
use fsl_eval::simulation::model::ModelSimState;
use fsl_eval::simulation::protocol::StepReads;
use fsl_eval::temporal::AtomReading;
use fsl_replay::{ModelCheckItem, ModelCheckLimits, ModelCheckOutcome};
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
    position: std::sync::Mutex<Option<fsl_semantics::model::object_environment::StepPosition>>,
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

    fn at_step(
        &self,
        position: Option<fsl_semantics::model::object_environment::StepPosition>,
    ) {
        *self.position.lock().unwrap() = position;
    }

    fn atom(
        &self,
        _atom: FormulaNodeId,
        _instance: &ModelInstance,
        _state: &ModelSimState,
        _meter: &mut Meter,
    ) -> Result<AtomReading, AtomStop> {
        let position = self.position.lock().unwrap();
        let identity = position.as_ref().and_then(|position| {
            (position.protocol() == self.protocol)
                .then(|| position.identity(StepIdentityField::Message, self.watched))
                .flatten()
        });
        Ok(if identity.is_none() {
            AtomReading::True
        } else {
            AtomReading::False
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

/// Letters that record, at every position the check visits, the three reads
/// of the `Chat` fixture as bytes.
struct Recorder {
    nodes: [usize; 2],
    position: std::sync::Mutex<Option<fsl_semantics::model::object_environment::StepPosition>>,
    seen: std::sync::Mutex<BTreeSet<[Option<Vec<u8>>; 3]>>,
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

    fn at_step(
        &self,
        position: Option<fsl_semantics::model::object_environment::StepPosition>,
    ) {
        *self.position.lock().unwrap() = position;
    }

    fn atom(
        &self,
        _atom: FormulaNodeId,
        _instance: &ModelInstance,
        _state: &ModelSimState,
        _meter: &mut Meter,
    ) -> Result<AtomReading, AtomStop> {
        let position = self.position.lock().unwrap();
        let bytes = |field, node| {
            position
                .as_ref()
                .filter(|position| position.protocol() == 0)
                .and_then(|position| position.identity(field, node))
                .map(<[u8]>::to_vec)
        };
        self.seen.lock().unwrap().insert([
            bytes(StepIdentityField::Message, self.nodes[0]),
            bytes(StepIdentityField::Message, self.nodes[1]),
            bytes(StepIdentityField::Delivery, self.nodes[1]),
        ]);
        Ok(AtomReading::True)
    }
}

/// FSpec FR-828-AC-3 (value half): along send, duplicate, receive the reads
/// are the independently spelled canonical encodings: `Tx`'s message is
/// (instance 0, `Main/Tx`, path (0), ordinal 0); at the receive `Rx`'s message
/// is that same message and `Rx`'s delivery is that message with the index of
/// the copy received (0, or 1 after a duplicate), never the payload. A mutant
/// that returns the payload, drops the index, or reads a node that did not
/// step fails it.
#[trace("FSpec-FR-828-AC-3")]
#[test]
fn the_values_read_along_a_send_a_duplicate_and_a_receive_are_the_identities() {
    let case = case();
    let letters = Recorder {
        nodes: [node_of(&case, "Tx"), node_of(&case, "Rx")],
        position: Default::default(),
        seen: Default::default(),
    };
    run(&case, &letters).expect("the check runs");
    let message = br#"{"instance":"0","node":"Main/Tx","ordinal":"0","path":{"instance":"0","steps":[],"type":"thread-path"},"type":"message-occurrence"}"#.to_vec();
    let delivery = |index: u8| {
        format!(
            r#"{{"index":"{index}","message":{},"type":"delivery-identity"}}"#,
            String::from_utf8(message.clone()).unwrap()
        )
        .into_bytes()
    };
    let seen = letters.seen.lock().unwrap().clone();
    let show = || {
        format!(
            "{:?}",
            seen.iter()
                .map(|row| row.clone().map(|b| b.map(String::from_utf8)))
                .collect::<Vec<_>>()
        )
    };
    assert!(
        seen.contains(&[None, None, None]),
        "position 0 and a duplicate read none: {}",
        show()
    );
    assert!(
        seen.contains(&[Some(message.clone()), None, None]),
        "the send reads only its message: {}",
        show()
    );
    for index in [0, 1] {
        assert!(
            seen.contains(&[None, Some(message.clone()), Some(delivery(index))]),
            "the receive of copy {index} reads the send's message and its delivery: {}",
            show()
        );
    }
    assert_eq!(seen.len(), 4, "no other combination is read: {}", show());
}
