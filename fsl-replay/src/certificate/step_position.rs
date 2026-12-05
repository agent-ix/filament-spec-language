// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-828 "Values at a position", read by the closure checker.
//!
//! A clause that reads a step identity (`filament::protocol::effect(N)` and
//! its siblings) is evaluated at the position the step into a state gives
//! it. The checker derives that position per edge from the edge's transition
//! and its own checked package (FSpec FR-828-AC-3): the protocol is found in the
//! checker's package by name, a control is found by its declared path in that
//! package's own control table. The native identity types supply their one
//! canonical encoding, so re-derived capture vectors use the same wire
//! spelling as the certificate. Control and activation facts are resolved
//! independently, without a producer-resolved table.

use filament_canonical::{to_vec, Limits};
use filament_checked::node::StepIdentityField;
use fsl_eval::simulation::model::ProtocolDefinition;
use fsl_eval::simulation::protocol::{ProtocolTransition, StepKind};
use fsl_semantics::model::object_environment::StepPosition;
use ix_trace_rs::implements;

use super::subject::SubjectPackage;

/// The position the step into a state gives an identity read of the protocol
/// `protocol` in the checker's own `package`: the identities `step` carries,
/// each at the control node its path names, or the position of a step that
/// carries none for the initial state and a terminal stutter (`step` is
/// `None`). `None` when the package gives no checked protocol to index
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
    let input = package.input();
    let definition = input.protocol_definition(protocol)?;
    let index = match package {
        SubjectPackage::Source { package, .. } => package
            .graph()
            .protocols()
            .iter()
            .position(|checked| checked.name == protocol)?,
        SubjectPackage::Package(_) => {
            fsl_package::protocol_view::protocol_index(input.admitted_package()?, protocol)?
        }
    };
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
    let node = |text: &str| match &definition {
        ProtocolDefinition::Source(checked) => checked
            .controls
            .controls
            .iter()
            .find(|control| control.path.join("/") == text)
            .map(|control| control.node.0),
        ProtocolDefinition::Package(checked) => checked
            .controls
            .iter()
            .find(|control| control.path.join("/") == text)
            .map(|control| control.id.0),
    };
    match step.kind() {
        StepKind::Event => match step.business_effect() {
            Some(effect) => Some(position.carrying(
                StepIdentityField::Effect,
                node(effect.node())?,
                to_vec(effect, limits).ok()?,
            )),
            None => Some(position),
        },
        StepKind::Send => match step.message() {
            Some(message) => Some(position.carrying(
                StepIdentityField::Message,
                node(step.node()?)?,
                to_vec(message, limits).ok()?,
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
                        to_vec(delivery.message(), limits).ok()?,
                    )
                    .carrying(
                        StepIdentityField::Delivery,
                        at,
                        to_vec(delivery, limits).ok()?,
                    ),
            )
        }
        _ => Some(position),
    }
}
