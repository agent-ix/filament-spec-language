// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-828 "Values at a position", read by the closure checker.
//!
//! A clause that reads a step identity (`filament::protocol::effect(N)` and
//! its siblings) is evaluated at the position the step into a state gives
//! it. The checker derives that position per edge from the edge's transition
//! and its own checked package (FSpec FR-828-AC-3): the protocol is found in the
//! checker's package by name, a control is found by its declared path in that
//! package's own control table, and each identity is encoded by this module.
//! It calls no producer function and reads no producer-resolved table; the
//! identity bytes only have to agree with themselves, since the checker
//! reads both sides of every comparison at its own positions.

use filament_canonical::{to_vec, Encode, Limits, Sink, Writer};
use filament_checked::node::StepIdentityField;
use fsl_eval::simulation::protocol::{
    BusinessEffectOccurrence, DeliveryIdentity, MessageOccurrence, ProtocolTransition, StepKind,
};
use fsl_semantics::model::object_environment::StepPosition;
use ix_trace_rs::implements;

use super::subject::SubjectPackage;

/// The tag and members of one occurrence identity, written as an array.
struct Occurrence<'a, P: Encode> {
    tag: &'static str,
    instance: u64,
    node: &'a str,
    path: &'a P,
    ordinal: u64,
    /// The delivery index, for a delivery identity.
    index: Option<u64>,
}

impl<P: Encode> Encode for Occurrence<'_, P> {
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        writer.begin_array()?;
        writer.string(self.tag)?;
        writer.string(&self.instance.to_string())?;
        writer.string(self.node)?;
        self.path.encode_into(writer)?;
        writer.string(&self.ordinal.to_string())?;
        if let Some(index) = self.index {
            writer.string(&index.to_string())?;
        }
        writer.end_array()
    }
}

fn message_bytes(
    message: &MessageOccurrence,
    limits: Limits,
    index: Option<u64>,
) -> Option<Vec<u8>> {
    to_vec(
        &Occurrence {
            tag: if index.is_some() {
                "delivery"
            } else {
                "message"
            },
            instance: message.instance(),
            node: message.node(),
            path: message.path(),
            ordinal: message.ordinal(),
            index,
        },
        limits,
    )
    .ok()
}

fn delivery_bytes(delivery: &DeliveryIdentity, limits: Limits) -> Option<Vec<u8>> {
    message_bytes(delivery.message(), limits, Some(delivery.index()))
}

fn effect_bytes(effect: &BusinessEffectOccurrence, limits: Limits) -> Option<Vec<u8>> {
    to_vec(
        &Occurrence {
            tag: "effect",
            instance: effect.instance(),
            node: effect.node(),
            path: effect.path(),
            ordinal: effect.ordinal(),
            index: None,
        },
        limits,
    )
    .ok()
}

/// The position the step into a state gives an identity read of the protocol
/// `protocol` in the checker's own `package`: the identities `step` carries,
/// each at the control node its path names, or the position of a step that
/// carries none for the initial state and a terminal stutter (`step` is
/// `None`). `None` when the package route gives no checked protocol to index
/// or a node or identity does not resolve: the read then refuses rather than
/// reading `none`.
#[implements("FSpec-FR-828-AC-3")]
#[implements("FR-338-AC-27")]
pub(crate) fn step_position(
    package: &SubjectPackage<'_>,
    protocol: &str,
    step: Option<&ProtocolTransition>,
    identity_bytes: u64,
) -> Option<StepPosition> {
    let SubjectPackage::Source { package, .. } = package else {
        return None;
    };
    let graph = package.graph();
    let index = graph
        .protocols()
        .iter()
        .position(|checked| checked.name == protocol)?;
    let checked = &graph.protocols()[index];
    let mut position = StepPosition::none(index);
    let Some(step) = step else {
        return Some(position);
    };
    let instance = match step.kind() {
        StepKind::Activate => step.started_instance(),
        _ => step.thread().map(|thread| thread.instance),
    };
    if let Some(instance) = instance {
        position = position.in_instance(
            instance,
            step.kind() == StepKind::Finish,
            step.kind() == StepKind::Activate,
        );
    }
    let limits = Limits::new(identity_bytes);
    let node = |text: &str| {
        checked
            .controls
            .controls
            .iter()
            .find(|control| control.path.join("/") == text)
            .map(|control| control.node.0)
    };
    match step.kind() {
        StepKind::Event => match step.business_effect() {
            Some(effect) => Some(position.carrying(
                StepIdentityField::Effect,
                node(effect.node())?,
                effect_bytes(effect, limits)?,
            )),
            None => Some(position),
        },
        StepKind::Send => match step.message() {
            Some(message) => Some(position.carrying(
                StepIdentityField::Message,
                node(step.node()?)?,
                message_bytes(message, limits, None)?,
            )),
            None => Some(position),
        },
        StepKind::Receive => {
            let delivery = step.delivery()?;
            let at = node(step.node()?)?;
            Some(
                position
                    .carrying(
                        StepIdentityField::Message,
                        at,
                        message_bytes(delivery.message(), limits, None)?,
                    )
                    .carrying(
                        StepIdentityField::Delivery,
                        at,
                        delivery_bytes(delivery, limits)?,
                    ),
            )
        }
        _ => Some(position),
    }
}
