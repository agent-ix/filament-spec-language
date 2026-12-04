// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-366, FSpec FR-832: lower one checked type invariant's body and original
//! level-zero receiver to graph nodes.
//!
//! The body is the checked Boolean expression the evaluator already runs; the
//! receiver is the `self` parameter at lexical level zero, typed as the
//! declaring type itself for a record or event value and as a reference to it
//! for an object. Neither adds a declaration, claim or requirement record:
//! the shared carrier (`type_invariant_forms`) names these nodes, and a
//! reader of the emitted package finds the invariant through that carrier.

use filament_exact::ValueType;
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};

use super::{Binder, Binders, Lowering};
use crate::check::family::OccurrenceRole;
use crate::check::node_key::LeafTerm;
use crate::check::refusal::{KeyFault, SemanticCheckRefusal};
use crate::check::type_invariant::{CheckedTypeInvariant, LoweredTypeInvariant, TypeSlot};

/// The `Origin::TypeDeclaration` name of the `type_invariant`-th checked type
/// invariant's expression tree. Spaced, so it names no declared type.
pub(crate) fn type_invariant_site(index: usize) -> String {
    format!("type invariant {index}")
}

/// The root location of [`type_invariant_site`].
fn type_invariant_location(index: usize) -> Location {
    Location::root(Origin::TypeDeclaration {
        name: type_invariant_site(index),
    })
}

impl Lowering<'_> {
    /// Lower and key the checked type invariant `invariant`, the
    /// `index`-th of the unit's, returning the nodes the shared carrier names.
    pub(crate) fn type_invariant(
        &mut self,
        index: usize,
        invariant: &CheckedTypeInvariant,
    ) -> Result<LoweredTypeInvariant, SemanticCheckRefusal> {
        let at = type_invariant_location(index);
        let unkeyable = || super::fault(&at, KeyFault::UnkeyableRequirements);
        let [(name, receiver)] = invariant.parameters.as_slice() else {
            return Err(unkeyable());
        };
        let self_type = self.type_node(receiver, &at)?;
        self.record(self_type.clone(), OccurrenceRole::Type, at.clone());
        let parameter = self.parameter(name, 0, self_type.clone(), &at)?;
        // The declaring type's own model node: a composite's receiver type
        // is that node; an object's receiver is a reference to it.
        let owner = match receiver {
            ValueType::Reference(identity) => self.object_node(identity.clone(), &at)?,
            _ => self_type.clone(),
        };
        let scope = [Binder {
            slot: 0,
            parameter: parameter.clone().into(),
            semantic_type: self_type.into(),
        }];
        let mut binders = Binders::new(&invariant.slot_names, &scope);
        let term = self.expression(invariant.body.root(), &mut binders)?;
        let LeafTerm::Reference { target: body } = term else {
            return Err(unkeyable());
        };
        let mut applies_to = Vec::with_capacity(invariant.applies_to.len());
        for slot in &invariant.applies_to {
            applies_to.push(match slot {
                TypeSlot::Composite(handle) => {
                    self.type_node(&ValueType::Composite(handle.clone()), &at)?
                }
                TypeSlot::Object(identity) => self.object_node(identity.clone(), &at)?,
            });
        }
        Ok(LoweredTypeInvariant {
            owner,
            self_parameter: parameter,
            body: super::require_admitted(body, &at)?,
            applies_to,
        })
    }
}

/// The `Origin::TypeDeclaration` name of the `index`-th type invariant's
/// expression tree, apart from [`type_invariant_site`] (its receiver and
/// types): the declaration's span locates the one, expression spans the other.
pub(crate) fn type_invariant_expression_site(index: usize) -> String {
    format!("type invariant {index} expression")
}

/// The root location of [`type_invariant_expression_site`].
pub(crate) fn type_invariant_expression_location(index: usize) -> Location {
    Location::root(Origin::TypeDeclaration {
        name: type_invariant_expression_site(index),
    })
}

/// Whether `name` is a [`type_invariant_expression_site`]. A clause is read
/// from a domain package, not from the unit, so the one region its whole
/// tree can name is the model selection of the unit that carries it.
pub(crate) fn is_type_invariant_expression_site(name: &str) -> bool {
    name.strip_prefix("type invariant ")
        .and_then(|rest| rest.strip_suffix(" expression"))
        .is_some_and(|index| index.parse::<usize>().is_ok())
}
