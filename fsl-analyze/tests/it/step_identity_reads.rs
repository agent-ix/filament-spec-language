// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-828 over a protocol subject in EN-1: a clause that reads a step
//! identity reads the step into each position, and a read that has no value
//! is refused before the check explores a state.

use std::collections::BTreeSet;

use filament_checked::model::temporal::FormulaNodeId;
use filament_checked::node::StepIdentityField;
use filament_exact::{Cancel, Meter, OptionValue, ValueType};
use fsl_analyze::model_check::{
    check_model, check_protocol, every_protocol_step_is_visible_for_test, ModelCheckRefusal,
    ModelCheckRequest, ProtocolCheckRequest, StepReadCause,
};
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters};
use fsl_eval::simulation::model::ModelSimState;
use fsl_eval::simulation::protocol::read_step_identity;
use fsl_eval::temporal::AtomReading;
use fsl_replay::{ModelCheckItem, ModelCheckLimits, ModelCheckOutcome};
use fsl_semantics::check::StepReadTarget;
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
}

impl ModelLetters for Reads {
    crate::units::unguarded!();

    fn reads(&self, _atom: FormulaNodeId) -> crate::units::Reads {
        crate::units::unread()
    }

    fn step_reads(&self) -> BTreeSet<StepReadTarget> {
        BTreeSet::from([StepReadTarget {
            field: StepIdentityField::Message,
            protocol: self.protocol,
            node: ProtocolNodeId(self.watched),
        }])
    }

    fn atom(
        &self,
        _atom: FormulaNodeId,
        _instance: &ModelInstance,
        _state: &ModelSimState,
        _meter: &mut Meter,
    ) -> Result<AtomReading, AtomStop> {
        let read = read_step_identity(StepIdentityField::Message, self.protocol, self.watched)
            .expect("the position is in scope");
        Ok(
            if format!("{read:?}") == format!("{:?}", OptionValue::none(ValueType::Bytes)) {
                AtomReading::True
            } else {
                AtomReading::False
            },
        )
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

/// FR-828: the clause reads the identity of the step into each position, so
/// the claim over the `send` node is refuted at the position the `send`
/// enters and holds at the positions before it.
#[trace("FSpec-FR-828-AC-3")]
#[test]
fn a_clause_reads_the_identity_of_the_step_into_each_position() {
    let case = case();
    let letters = Reads {
        protocol: 0,
        watched: node_of(&case, "Tx"),
    };
    let outcome = run(&case, &letters).expect("the check runs");
    assert!(
        matches!(outcome, ModelCheckOutcome::Violated { .. }),
        "the send's position reads a message identity: {outcome:?}"
    );
    let other = Reads {
        protocol: 0,
        watched: node_of(&case, "Rx"),
    };
    let outcome = run(&case, &other).expect("the check runs");
    assert!(
        matches!(outcome, ModelCheckOutcome::Violated { .. }),
        "the receive's position reads the delivered message's identity: {outcome:?}"
    );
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
#[trace("FSpec-FR-828-AC-6")]
#[test]
fn a_step_read_under_spill_is_refused() {
    let case = case();
    let letters = Reads {
        protocol: 0,
        watched: node_of(&case, "Tx"),
    };
    let refusal = run_with(&case, &letters, Some(1 << 30)).expect_err("spill refuses");
    assert_eq!(cause_of(&refusal), StepReadCause::Engine("exact spill"));
}

/// FR-828 "Refusals before the run": a step read in a liveness clause is
/// refused naming the engine.
#[trace("FSpec-FR-828-AC-6")]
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
    };
    let refusal = run(&case, &letters).expect_err("liveness refuses");
    assert_eq!(cause_of(&refusal), StepReadCause::Engine("liveness"));
}

/// FR-828 "Refusals before the run": a step read over a protocol activated
/// `on each` is refused as instance-scoped (QSL-4251).
#[trace("FSpec-FR-828-AC-6")]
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
/// claim are left invisible to partial-order reduction.
#[trace("FSpec-FR-828-AC-3")]
#[test]
fn a_step_reading_claim_sees_every_protocol_step() {
    let case = case();
    let reading = Reads {
        protocol: 0,
        watched: node_of(&case, "Tx"),
    };
    let item = |letters| ModelCheckItem::Clause {
        clause: case.clause(),
        letters,
    };
    assert!(every_protocol_step_is_visible_for_test(item(&reading)).expect("prepares"));
    assert!(!every_protocol_step_is_visible_for_test(item(&Plain)).expect("prepares"));
}
