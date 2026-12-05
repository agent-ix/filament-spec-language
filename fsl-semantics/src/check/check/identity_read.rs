// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-828 "Surface syntax" and "Refusals at check time": the typing of
//! a protocol step identity read, `filament::protocol::message(N)`,
//! `delivery(N)` or `effect(N)`.
//!
//! The argument is a node reference, never a value: it is not typed as an
//! expression and resolves in the named protocol's control nodes. The read
//! checks to the existing `NodeKind::StepRead`, typed an `Option` of the
//! checker-local identity type of its field.

use filament_checked::node::{NodeKind, StepIdentityField};
use filament_exact::{IllTypedCause, ValueType};
use filament_semantic_value::location::ExpressionLocation as Location;
use fsl_forms::{ExprNode, ExprRef};
use ix_trace_rs::implements;

use super::{node, Typer};
use crate::check::ir::Node;
use crate::check::refusal::{CheckCause, SemanticCheckRefusal};
use crate::check::step_read::{identity_of_field, identity_value_type, TargetRefusal};

impl Typer<'_> {
    /// The read of `field` that `call` writes, over `arguments`.
    ///
    /// Refused `ill_typed`/`operator-ineligible` at the call outside a
    /// temporal clause's own expressions, and for an argument count other
    /// than one or an argument that is not a `protocol-node-ref`; at the
    /// argument for a node of a kind the field does not read; and
    /// `missing_declaration`/`missing-name` at the argument for a protocol or
    /// node the unit does not hold.
    #[implements("FSpec-FR-828-AC-2")]
    pub(super) fn identity_read(
        &self,
        field: StepIdentityField,
        call: ExprRef<'_>,
        arguments: &[fsl_forms::ExprId],
        location: &Location,
    ) -> Result<Node, SemanticCheckRefusal> {
        let ineligible =
            |at: &Location| SemanticCheckRefusal::ill_typed(at, IllTypedCause::OperatorIneligible);
        if !self.step_reads {
            return Err(ineligible(location));
        }
        let [argument] = arguments else {
            return Err(ineligible(location));
        };
        let argument_location = location.child(0);
        let ExprNode::Name(name) = call.at(*argument).node() else {
            return Err(ineligible(location));
        };
        if name.segments.len() < 2 {
            return Err(ineligible(location));
        }
        let Some(targets) = self.step_targets else {
            return Err(SemanticCheckRefusal {
                location: argument_location,
                cause: Box::new(CheckCause::MissingName(name.name.clone())),
            });
        };
        let step = targets
            .resolve(field, &name.segments)
            .map_err(|refusal| match refusal {
                TargetRefusal::Missing(spelled) => SemanticCheckRefusal {
                    location: argument_location.clone(),
                    cause: Box::new(CheckCause::MissingName(spelled)),
                },
                TargetRefusal::Kind(node_kind) => SemanticCheckRefusal {
                    location: argument_location.clone(),
                    cause: Box::new(CheckCause::StepReadTargetKind { node_kind }),
                },
            })?;
        let identity = identity_value_type(identity_of_field(field), targets.package())
            .ok_or_else(|| ineligible(location))?;
        Ok(node(
            NodeKind::StepRead {
                field,
                protocol: step.protocol,
                node: filament_checked::construct::protocol_node_id(step.node.0),
            },
            ValueType::Option(std::sync::Arc::new(identity)),
            location,
        ))
    }
}
