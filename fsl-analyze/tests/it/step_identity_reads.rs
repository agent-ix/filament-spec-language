// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-828 over a protocol subject in EN-1: a clause that reads a step
//! identity reads the step into each position, and a read that has no value
//! is refused before the check explores a state.

use std::collections::BTreeSet;

use filament_checked::model::temporal::FormulaNodeId;
use filament_checked::node::StepIdentityField;
use filament_exact::{Cancel, Meter, OptionValue, ValueType};
use fsl_analyze::model_check::{
    check_protocol, ModelCheckRefusal, ProtocolCheckRequest, StepReadCause,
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

fn run(
    case: &Case,
    letters: &dyn ModelLetters,
) -> Result<ModelCheckOutcome<fsl_eval::simulation::protocol::ProtocolTransition>, ModelCheckRefusal>
{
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
