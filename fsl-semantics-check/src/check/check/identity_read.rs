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
use crate::check::refusal::{CheckCause, SemanticCheckRefusal};
use crate::check::source_facts::NodeDraft;
use crate::check::step_read::{identity_value_type, ResolvedStep, TargetRefusal};
use filament_checked::model::protocol::ProtocolNodeId;

impl Typer<'_> {
    /// The read of `field` that `call` writes, over `arguments`.
    ///
    /// Refused `ill_typed`/`operator-ineligible` at the call outside a
    /// temporal clause's own expressions, and for an argument count other
    /// than one or an argument that is not a `protocol-node-ref`; at the
    /// argument for a node of a kind the field does not read; and
    /// `missing_declaration`/`missing-name` at the argument for a protocol or
    /// node the unit does not hold.
    #[implements("FSpec-FR-828-AC-10")]
    #[implements("FSpec-FR-828-AC-2")]
    pub(super) fn identity_read(
        &self,
        field: StepIdentityField,
        call: ExprRef<'_>,
        arguments: &[fsl_forms::ExprId],
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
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
        let identity = identity_value_type(field, targets.package(), self.bounds(), self.storage())
            .map_err(|stop| self.stopped(location, &stop))?;
        let step = match targets.resolve(field, &name.segments) {
            Ok(step) => step,
            Err(TargetRefusal::Missing(spelled)) => {
                // The read's type is its field's alone, so typing goes on
                // and the clause reports every miss, once each, in the order
                // met. The placeholder never outlives the refusal.
                let refusal = SemanticCheckRefusal {
                    location: argument_location,
                    cause: Box::new(CheckCause::MissingName(spelled)),
                };
                let mut misses = self.step_misses.borrow_mut();
                if !misses.iter().any(|existing| {
                    existing.location == refusal.location
                        && matches!(
                            (existing.cause.as_ref(), refusal.cause.as_ref()),
                            (CheckCause::MissingName(left), CheckCause::MissingName(right))
                                if left == right
                        )
                }) {
                    misses.push(refusal);
                }
                ResolvedStep {
                    protocol: 0,
                    node: ProtocolNodeId::new(0),
                }
            }
            Err(TargetRefusal::Kind(node_kind)) => {
                return Err(SemanticCheckRefusal {
                    location: argument_location,
                    cause: Box::new(CheckCause::StepReadTargetKind { node_kind }),
                });
            }
        };
        let value_type = ValueType::option(identity, self.bounds(), self.storage())
            .map_err(|stop| self.stopped(location, &stop))?;
        Ok(node(
            NodeKind::StepRead {
                field,
                protocol: step.protocol,
                node: filament_checked::model::protocol::ProtocolNodeId::new(step.node.index()),
            },
            value_type,
            location,
        ))
    }
}
