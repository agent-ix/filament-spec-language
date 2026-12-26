// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-484: the value-parity identity of a function and the node lookups its
//! preimage reads, shared by `call_site` and the replay executor.

use filament_exact::{NodeKey, Origin, Role};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_package_base::CheckedPackage;
use fsl_package_base::obligation_identity::ObligationIdentity;

/// Why an identity could not be minted. The claim refuses; no identity is
/// ever produced from an error.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum IdentityEncodeError {
    /// An occurrence ordinal beyond the identity's `u32` ordinal.
    #[error("the integer {magnitude} is beyond the identity's ordinal range")]
    IntegerBeyondEncoder {
        /// The refused integer.
        magnitude: i128,
    },
    /// Two harness bounds of one operand name the same domain key.
    #[error("two harness bounds name the domain key {key}")]
    DuplicateKey {
        /// The repeated key, in its display form.
        key: String,
    },
    /// A value-parity argument's `position` is not its index in the declared
    /// parameter list (FR-484): the arguments are never sorted, so the list
    /// and the positions must already agree.
    #[error("the value-parity argument at index {index} claims position {position}")]
    PositionOrder {
        /// The argument's index in the list.
        index: usize,
        /// The position the argument claims.
        position: usize,
    },
}

/// FR-484: one declared parameter of a function-value parity claim.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ValueParityArgument {
    /// The parameter's `value`/`parameter` node id, the id
    /// `FunctionSite.parameters` pairs with the parameter.
    pub parameter: NodeKey,
    /// The parameter's zero-based position in the declared parameter list.
    pub position: usize,
    /// The node id of the parameter node's `semantic_type`, its declared
    /// type.
    pub semantic_type: NodeKey,
}

/// FR-484's preimage of a function-value parity claim. The occurrence key
/// (the function's one `declaration` occurrence) and the `subject_kind` are
/// fixed by the form and are not fields.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ValueParityPreimage {
    /// The function's checked `function` node id.
    pub node: NodeKey,
    /// One entry per declared parameter, in declared parameter order.
    pub arguments: Vec<ValueParityArgument>,
}

/// FR-484: the identity of a function-value parity claim: the function node,
/// no owning model and ordinal 0 (the function's one `declaration`
/// occurrence). An argument whose `position` is not its index refuses
/// [`IdentityEncodeError::PositionOrder`].
pub fn value_parity_obligation(
    preimage: &ValueParityPreimage,
) -> Result<ObligationIdentity, IdentityEncodeError> {
    if let Some((index, argument)) = preimage
        .arguments
        .iter()
        .enumerate()
        .find(|(index, argument)| argument.position != *index)
    {
        return Err(IdentityEncodeError::PositionOrder {
            index,
            position: argument.position,
        });
    }
    Ok(ObligationIdentity::new(preimage.node.clone(), None, 0))
}

/// A function node's one `declaration` occurrence (ADR-013 O-07): the node,
/// role `declaration`, ordinal 0. The one constructor `call_site`, the
/// predicate claim and the value-parity claim share.
#[doc(hidden)]
pub fn declaration_occurrence(
    function: NodeKey,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<OccurrenceKey, filament_exact::Stop> {
    let role = Role::construct("declaration".to_owned(), bounds, storage)?;
    Ok(OccurrenceKey::new(
        function,
        Origin::construct(role, 0, bounds, storage)?,
    ))
}

/// `callable`'s own parameter node keys, checked against its own declared
/// signature: the node lookup replay's `select` and [`call_site`](super::call_site)
/// each need to turn a `CallableFunction` into the parameter node ids a
/// `CanonicalAssignment` or a witness transcript names (ADR-013 O-25, C-11).
/// Shared so the two entries cannot silently drift apart (SR-780 FND-002).
#[doc(hidden)]
pub fn callable_parameter_keys(
    package: &CheckedPackage,
    callable: &filament_checked::model::function::CallableFunction<'_>,
) -> Result<Vec<NodeKey>, InternalFault> {
    let parameters = package
        .checker_record()
        .semantic_graph()
        .node(callable.identity().clone())
        .and_then(|node| node.function_parameters())
        .ok_or_else(|| InternalFault::new("replay", "callable-identity-is-a-function-node"))?;
    if parameters.len() != callable.parameters().len() {
        return Err(InternalFault::new(
            "replay",
            "function-node-parameters-match-signature",
        ));
    }
    Ok(parameters)
}

/// FR-484: the preimage of the value-parity claim about the function node
/// `function` with the parameter nodes `parameters`, read from the checked
/// package alone: each argument names the parameter node and its declared
/// type node (`semantic_type`). The one builder `call_site` mints from and
/// `replay_value_parity` recomputes from, so the two cannot disagree.
#[doc(hidden)]
pub fn value_parity_preimage(
    package: &CheckedPackage,
    function: NodeKey,
    parameters: &[NodeKey],
) -> Result<ValueParityPreimage, InternalFault> {
    let graph = package.checker_record().semantic_graph();
    let arguments = parameters
        .iter()
        .enumerate()
        .map(|(position, parameter)| {
            let semantic_type = graph
                .node(parameter.clone())
                .and_then(|node| node.semantic_type())
                .ok_or_else(|| {
                    InternalFault::new("replay", "parameter-node-has-a-semantic-type")
                })?;
            Ok(ValueParityArgument {
                parameter: parameter.clone(),
                position,
                semantic_type: semantic_type.clone(),
            })
        })
        .collect::<Result<Vec<_>, InternalFault>>()?;
    Ok(ValueParityPreimage {
        node: function.clone(),
        arguments,
    })
}
