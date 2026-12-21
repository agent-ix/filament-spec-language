// SPDX-License-Identifier: AGPL-3.0-or-later
//! Resolve a protocol transition to the checked step position used by both
//! runtime clause evaluation and replay certificate verification.

use filament_canonical::{to_vec, Limits};
use filament_checked::node::StepIdentityField;
use fsl_semantics::model::object_environment::StepPosition;
use ix_trace_rs::implements;

use super::{ProtocolTransition, StepKind};
use crate::simulation::model::{ModelCheckInput, ProtocolDefinition};

/// Resolve the protocol position for a transition using this input's checked
/// protocol and control tables. Identity bytes use the canonical encodings of
/// the transition's admitted effect, message or delivery identity.
#[implements("FSpec-FR-828-AC-3", "FR-338-AC-27", "FR-503-AC-7")]
pub fn protocol_step_position(
    input: &ModelCheckInput<'_>,
    protocol_name: &str,
    transition: Option<&ProtocolTransition>,
    identity_bytes: u64,
) -> Option<StepPosition> {
    let definition = input.protocol_definition(protocol_name)?;
    let protocol_index = match &definition {
        // A step read names a protocol by its declaration index, which
        // counts the refused declarations `protocols()` leaves out.
        ProtocolDefinition::Source(_) => {
            fsl_package_base::CheckedPackage::protocol_order(input.source_package()?)
                .iter()
                .position(|name| name == protocol_name)?
        }
        ProtocolDefinition::Package(_) => fsl_package_read::protocol_view::protocol_index(
            input.admitted_package()?,
            protocol_name,
        )?,
    };
    let control_index = |path: &str| match &definition {
        ProtocolDefinition::Source(protocol) => protocol
            .controls()
            .controls()
            .iter()
            .find(|control| control.path().join("/") == path)
            .map(|control| control.node().index()),
        ProtocolDefinition::Package(protocol) => protocol
            .controls
            .iter()
            .find(|control| control.path.join("/") == path)
            .map(|control| control.id.index()),
    };

    let mut position = StepPosition::none(protocol_index);
    let Some(transition) = transition else {
        return Some(position);
    };
    let instance = match transition.kind() {
        StepKind::Activate => transition.started_instance(),
        _ => transition.thread().map(|thread| thread.instance),
    };
    if let Some(instance) = instance {
        position = position.in_instance(
            instance,
            transition.kind() == StepKind::Finish,
            transition.kind() == StepKind::Activate,
        );
    }
    let limits = Limits::new(identity_bytes);
    match transition.kind() {
        StepKind::Event => match transition.business_effect() {
            Some(effect) => Some(position.carrying(
                StepIdentityField::Effect,
                control_index(effect.node())?,
                to_vec(effect, limits).ok()?,
            )),
            None => Some(position),
        },
        StepKind::Send => match transition.message() {
            Some(message) => Some(position.carrying(
                StepIdentityField::Message,
                control_index(transition.node()?)?,
                to_vec(message, limits).ok()?,
            )),
            None => Some(position),
        },
        StepKind::Receive => {
            let delivery = transition.delivery()?;
            let control = control_index(transition.node()?)?;
            Some(
                position
                    .carrying(
                        StepIdentityField::Message,
                        control,
                        to_vec(delivery.message(), limits).ok()?,
                    )
                    .carrying(
                        StepIdentityField::Delivery,
                        control,
                        to_vec(delivery, limits).ok()?,
                    ),
            )
        }
        _ => Some(position),
    }
}
