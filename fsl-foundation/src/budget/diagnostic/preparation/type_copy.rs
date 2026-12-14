// SPDX-License-Identifier: AGPL-3.0-or-later
//! One admission schedule for actual native ValueType copies (FR-226).

use core::mem::size_of;
use ix_trace_rs::implements;

use super::DiagnosticPreparationBudget;
use filament_exact::{EffectiveId, Integer, NodeKey, UnitId, ValueType, VariantId};

/// Admit the original native exact-type copy before its caller clones it.
///
/// The original logical walker admits owned descriptor fields before clone
/// and registers shared input payloads once. Actual outgoing shallow references
/// are admitted separately below. Native physical copy footprints remain work
/// and request/error metadata; they are not a second retained debit for the
/// same descriptor. This routine neither copies/reconstructs a type nor creates
/// a grant, ledger, normalized representation or receipt. The native Clone
/// retains its existing allocator contract.
///
/// # Errors
/// `denied` returns the caller's existing unwinding error after the budget has
/// retained its first original failure. `overflow` returns that caller's typed
/// size error when the planned operation is not representable. Neither factory
/// decides a budget bound or replaces the recorded original failure.
#[implements("FR-226-AC-13")]
pub fn admit_exact_type_copy<Error>(
    value: &ValueType,
    budget: &mut dyn DiagnosticPreparationBudget,
    denied: &mut impl FnMut() -> Error,
    overflow: &mut impl FnMut() -> Error,
) -> Result<(), Error> {
    TypeCopy {
        budget,
        denied,
        overflow,
    }
    .value_type(value)
}

/// Admit original effective-identity copy work after its logical COPY input
/// was registered through the same preparation owner. No fields are copied,
/// normalized or billed as physical capacity a second time.
///
/// # Errors
/// The caller's original denied marker or typed arithmetic overflow.
#[implements("FR-226-AC-13")]
pub fn admit_effective_copy_work<Error>(
    value: &EffectiveId,
    budget: &mut (impl DiagnosticPreparationBudget + ?Sized),
    denied: &mut impl FnMut() -> Error,
    overflow: &mut impl FnMut() -> Error,
) -> Result<(), Error> {
    // Exact214 EffectiveId::Clone and try_clone_with use SAME
    // copy_controlled: one dispatch, then one step per original owner before
    // copying that owner's two texts. Keep this native mechanical work
    // separate from the logical input walk and the native physical requests.
    budget.work(1).map_err(|_| denied())?;
    for original in value.owner_chain() {
        budget.work(1).map_err(|_| denied())?;
        let bytes = original
            .package()
            .len()
            .checked_add(original.node().len())
            .ok_or_else(&mut *overflow)?;
        let work = u64::try_from(bytes).map_err(|_| overflow())?;
        budget.work(work).map_err(|_| denied())?;
    }
    Ok(())
}

struct TypeCopy<'a, Error> {
    budget: &'a mut dyn DiagnosticPreparationBudget,
    denied: &'a mut dyn FnMut() -> Error,
    overflow: &'a mut dyn FnMut() -> Error,
}

impl<Error> TypeCopy<'_, Error> {
    #[implements("FR-226-AC-13")]
    fn work(&mut self, units: u64) -> Result<(), Error> {
        self.budget.work(units).map_err(|_| (self.denied)())
    }
    #[implements("FR-226-AC-13")]
    fn storage(&mut self, bytes: usize) -> Result<(), Error> {
        self.budget.reserve(bytes).map_err(|_| (self.denied)())
    }
    #[implements("FR-226-AC-13")]
    fn node(&mut self, node: &NodeKey) -> Result<(), Error> {
        self.budget
            .retain_node_input(node)
            .map_err(|_| (self.denied)())?;
        self.storage(8)
    }
    #[implements("FR-226-AC-13")]
    fn integer(&mut self, value: &Integer) -> Result<(), Error> {
        self.work(1)?;
        let footprint = value.copy_footprint();
        let work = u64::try_from(footprint.limbs).map_err(|_| (self.overflow)())?;
        // Keep the native physical copy work/request description separate
        // from the logical owned descriptor paid by the whole-type hook.
        self.work(work)
    }
    #[implements("FR-226-AC-13")]
    fn effective(&mut self, value: &EffectiveId) -> Result<(), Error> {
        admit_effective_copy_work(value, self.budget, &mut self.denied, &mut self.overflow)
    }

    #[implements("FR-226-AC-13")]

    fn variant(&mut self, value: &VariantId) -> Result<(), Error> {
        let work = u64::try_from(value.case().len()).map_err(|_| (self.overflow)())?;
        self.work(work)?;
        self.node(value.owner())
    }
    #[implements("FR-226-AC-13")]
    fn value_type(&mut self, value: &ValueType) -> Result<(), Error> {
        self.work(1)?;
        self.budget
            .retain_type_input(value)
            .map_err(|_| (self.denied)())?;
        match value {
            ValueType::Int(value) => {
                self.integer(value.lower())?;
                self.integer(value.upper())
            }
            ValueType::Rational(value) => {
                for interval in [value.numerator(), value.denominator()] {
                    self.integer(interval.lower())?;
                    self.integer(interval.upper())?;
                }
                Ok(())
            }
            ValueType::Decimal(value) => {
                self.integer(value.lower())?;
                self.integer(value.upper())
            }
            ValueType::Quantity(UnitId::Compound(terms)) => {
                let _requested = terms
                    .len()
                    .checked_mul(size_of::<(NodeKey, Integer)>())
                    .ok_or_else(|| (self.overflow)())?;
                for (node, exponent) in terms.iter() {
                    self.node(node)?;
                    self.integer(exponent)?;
                }
                Ok(())
            }
            ValueType::Enum(shape) => {
                self.work(1)?;
                let mut count = 0_usize;
                let mut variants = shape.variants();
                loop {
                    self.work(1)?;
                    if variants.next().is_none() {
                        break;
                    }
                    count = count.checked_add(1).ok_or_else(|| (self.overflow)())?;
                }
                let _requested = count
                    .checked_mul(size_of::<VariantId>())
                    .ok_or_else(|| (self.overflow)())?;
                let mut variants = shape.variants();
                loop {
                    self.work(1)?;
                    let Some(variant) = variants.next() else {
                        break;
                    };
                    self.variant(variant)?;
                }
                Ok(())
            }
            ValueType::Reference(value) => self.effective(value),
            ValueType::Composite(node) | ValueType::Quantity(UnitId::Declared(node)) => {
                self.node(node)
            }
            ValueType::Option(_)
            | ValueType::Collection(_)
            | ValueType::Map(_)
            | ValueType::CarriedQuantity(_)
            | ValueType::BoundedQuantity(_) => self.storage(8),
            ValueType::Boolean
            | ValueType::Integer
            | ValueType::Float(_)
            | ValueType::Text(_)
            | ValueType::Population(_)
            | ValueType::Uuid
            | ValueType::Timestamp
            | ValueType::String
            | ValueType::Bytes
            | ValueType::JsonObject
            | ValueType::ClockReference => Ok(()),
        }
    }
}
