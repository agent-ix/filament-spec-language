// SPDX-License-Identifier: AGPL-3.0-or-later
//! The immutable law of a checked application or structural operation.

use filament_contract_model::CheckedApplicationOperation;
use ix_trace_rs::implements;

use crate::term::{Instantiation, Occurrence, Profile, ShapeId};

/// The semantic recipes in ADR-005 §5.2.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Recipe {
    /// Ordered Boolean evaluation.
    Boolean,
    /// Exact integer arithmetic and division laws.
    Integral,
    /// Reduced rational arithmetic.
    Fraction,
    /// Decimal placement, checks and loss.
    Decimal,
    /// Quantity arithmetic and checked unit conversion.
    Quantity,
    /// IEEE operations and observed exceptions.
    Ieee,
    /// Text and string conversions.
    Text,
    /// Equality, identity, transport and native bytes.
    Identity,
    /// Checked selection, narrowing and control.
    Control,
    /// Collection construction and finite iteration.
    Collection,
    /// Bound access, dispatch and invocation.
    Invocation,
    /// Protocol, state and temporal primitives.
    Temporal,
}

/// One cross-operand constraint of the published signature.
#[derive(Debug, Eq, PartialEq)]
#[non_exhaustive]
pub struct SignatureConstraint {
    /// The catalog's constraint kind.
    pub kind: &'static str,
    /// Checked operand positions in order.
    pub operands: &'static [u32],
    /// A catalog family when the constraint requires one.
    pub family: Option<&'static str>,
}

/// An immutable signature generated from the authoritative catalog entry.
#[derive(Debug, Eq, PartialEq)]
#[non_exhaustive]
pub struct Signature {
    /// Exact operation identity.
    pub identity: &'static str,
    /// The operator class.
    pub operator: &'static str,
    /// The catalog families for the fixed operands, in application order.
    pub operands: &'static [&'static str],
    /// The optional family of all remaining operands.
    pub rest: Option<&'static str>,
    /// The result form.
    pub result: &'static str,
    /// Required checked law roles.
    pub laws: &'static [&'static str],
    /// Required mode family.
    pub mode: Option<&'static str>,
    /// Required semantic member kind.
    pub member: Option<&'static str>,
    /// Ordered cross-operand conditions.
    pub constraints: &'static [SignatureConstraint],
    /// The source of recursively compared leaves, when applicable.
    pub leaves: Option<&'static str>,
}

include!(concat!(env!("OUT_DIR"), "/catalog.rs"));

/// A non-catalog operation with a closed structural meaning.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Operator {
    /// Run only the selected branch.
    Branch,
    /// Read the currently active sum arm.
    ActiveArm,
    /// Read a value under the declared binding.
    Read,
}

/// A catalog law with its actual checked mode, members and constraints.
#[derive(Debug)]
pub struct CatalogLaw<'a> {
    operation: OperationId,
    checked: &'a CheckedApplicationOperation,
    profile: Profile,
}

impl<'a> CatalogLaw<'a> {
    /// Bind the law to the operation admitted by the checked package reader.
    #[implements("FSpec-FR-840-AC-1")]
    pub fn from_checked(
        checked: &'a CheckedApplicationOperation,
        profile: Profile,
    ) -> Option<Self> {
        let operation = OperationId::from_identity(checked.identity()?)?;
        Some(Self {
            operation,
            checked,
            profile,
        })
    }

    /// The operation's original catalog identity.
    pub const fn operation(&self) -> OperationId {
        self.operation
    }

    /// The original checked member, law, mode and leaves.
    pub const fn checked(&self) -> &'a CheckedApplicationOperation {
        self.checked
    }

    /// The checked evaluation profile.
    pub const fn profile(&self) -> Profile {
        self.profile
    }
}

/// A law referenced by one typed instruction.
#[derive(Debug)]
pub enum Law<'a> {
    /// A closed structural operation in a checked profile.
    Builtin(Operator, Profile),
    /// A checked catalog application.
    Catalog(CatalogLaw<'a>),
    /// A checked declaration and exact instantiation.
    Declaration(Occurrence<'a>, Instantiation<'a>),
    /// Expression equality at the given semantic shape.
    Equality(ShapeId),
    /// Identity-preserving transport across checked shapes.
    Transport(ShapeId, ShapeId),
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::collections::BTreeSet;

    #[test]
    #[trace("FSpec-FR-840-AC-1")]
    fn the_generated_catalog_is_closed_and_signatures_preserve_the_row() {
        let mut identities = BTreeSet::new();
        for operation in OperationId::ALL {
            let signature = operation.signature();
            assert!(identities.insert(signature.identity));
            assert_eq!(
                OperationId::from_identity(signature.identity),
                Some(operation)
            );
            let invented = format!("{}.changed", signature.identity);
            assert_eq!(OperationId::from_identity(&invented), None);
        }
        assert_eq!(OperationId::IntegerDiv.recipe(), Recipe::Integral);
        assert_eq!(
            OperationId::IntegerDiv.signature().laws,
            &["integer_division"]
        );
    }
}
