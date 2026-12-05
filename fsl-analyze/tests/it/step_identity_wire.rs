// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-4265: independent protocol step identity encoding and node selection.

use crate::protocol_counted_steps::{claim, Case};
use filament_checked::node::StepIdentityField::Message;
use fsl_eval::simulation::protocol::StepKind;
use fsl_eval::simulation::{SubjectSystem, TransitionSystem};
use ix_trace_rs::trace;

struct IndependentMessage<'a>(&'a fsl_eval::simulation::protocol::MessageOccurrence);

impl filament_canonical::Encode for IndependentMessage<'_> {
    fn encode_into<S: filament_canonical::Sink + ?Sized>(
        &self,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        let message = self.0;
        assert!(
            message.path().steps.is_empty(),
            "fixture uses the root thread"
        );
        writer.begin_object()?;
        writer.name("instance")?;
        writer.string(&message.instance().to_string())?;
        writer.name("node")?;
        writer.string(message.node())?;
        writer.name("ordinal")?;
        writer.string(&message.ordinal().to_string())?;
        writer.name("path")?;
        writer.begin_object()?;
        writer.name("instance")?;
        writer.string(&message.path().instance.to_string())?;
        writer.name("steps")?;
        writer.begin_array()?;
        writer.end_array()?;
        writer.name("type")?;
        writer.string("thread-path")?;
        writer.end_object()?;
        writer.name("type")?;
        writer.string("message-occurrence")?;
        writer.end_object()
    }
}

/// FSpec FR-828-AC-3: independently derive a sent message's canonical
/// identity from its public occurrence fields, without calling its encoder.
#[trace("FSpec-FR-828-AC-3")]
#[test]
fn a_message_identity_matches_independent_canonical_encoding() {
    let members = "channel ch from w to w carries Boolean ordering fifo by (m: Boolean) \
         { true } delivery unknown capacity 2 overflow block;";
    let run = "sequence Main { send S1 via ch as (s1: Boolean) { s1 }; \
         receive R1 via ch of S1 as (r1: Boolean) { true }; }";
    let unit =
        crate::fill::contracts("self.v <= 1") + &crate::fill::protocol("P", members, run, "d");
    let body =
        unit + &claim("always[0,1] holds(k.v >= 0)").replace("using tb over", "using t0 over");
    let case = Case::new(&body);
    let system = crate::fill::concrete_sc_system(&case.subject("P"));
    let initial = system.try_initial().expect("initial states settle");
    let state = initial.first().expect("initial state");
    let sent = system
        .successors(state)
        .expect("the initial state expands")
        .successors
        .into_iter()
        .find(|(transition, _)| transition.kind() == StepKind::Send)
        .map(|(transition, _)| transition)
        .expect("send is enabled");
    let message = sent.message().expect("send carries a message");
    let send_node = case
        .checked
        .graph()
        .protocol("P")
        .expect("protocol is checked")
        .controls
        .controls
        .iter()
        .find(|control| control.kind == filament_semantic_value::protocol::ProtocolNodeKind::Send)
        .expect("send node is checked")
        .node
        .0;
    let position = system
        .step_position(Some(&sent))
        .expect("step has a position");
    let expected = filament_canonical::to_vec(
        &IndependentMessage(message),
        filament_canonical::Limits::new(4096),
    )
    .expect("independent encoding fits");

    assert_eq!(
        position.identity(Message, send_node),
        Some(expected.as_slice())
    );
}

/// FSpec FR-828-AC-3: the same identity is absent at another control node.
#[trace("FSpec-FR-828-AC-3")]
#[test]
fn a_step_position_does_not_return_an_identity_for_a_different_node() {
    let bytes = br#"{"type":"message-occurrence"}"#;
    let position = fsl_semantics::model::object_environment::StepPosition::none(0).carrying(
        Message,
        7,
        bytes.to_vec(),
    );

    assert_eq!(position.identity(Message, 7), Some(&bytes[..]));
    assert_eq!(position.identity(Message, 8), None);
}
