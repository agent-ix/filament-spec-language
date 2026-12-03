// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admission for the original native metadata equality kernels. These walks
//! retain no copied type/value and never decide semantic equality. They admit
//! the actual borrowed descriptor fields, native limb comparisons and original
//! node-comparison bound before the unchanged kernel is invoked.

use super::Values;
use filament_exact::{
    CardinalityBound, CollectionType, DecimalType, EffectiveId, EnumShape, Integer,
    IntegerInterval, NodeKey, Quantity, QuantityCarrier, Rational, RationalDomain, UnitId,
    ValueType,
};
use ix_trace_rs::implements;

/// Shared admission schedule for the original native metadata equality
/// kernels. Implementations borrow the actual caller owner and keep its first
/// stop; the default methods create no allowance and decide no equality.
pub(crate) trait NativeMetadataAdmission {
    fn work(&mut self, units: u64) -> Option<()>;
    fn fail(&mut self, error: crate::simulation::model::ModelKeyError) -> Option<()>;
    fn room<T>(&mut self, values: &mut Vec<T>, additional: usize) -> Option<()>;
    fn capacity<T>(&mut self, len: usize) -> Option<Vec<T>>;
    #[implements("FR-226-AC-13")]
    fn push<T>(&mut self, values: &mut Vec<T>, ready: T) -> Option<()> {
        self.work(1)?;
        self.room(values, 1)?;
        values.push(ready);
        Some(())
    }
    fn node_comparison_work(&mut self, left: &NodeKey, right: &NodeKey) -> Option<()>;
    fn integer_comparison_work(&mut self, left: &Integer, right: &Integer) -> Option<()> {
        self.work(1)?;
        let left = left.magnitude_bits().div_ceil(32).max(1);
        let right = right.magnitude_bits().div_ceil(32).max(1);
        let Some(work) = left.checked_add(right).and_then(|n| n.checked_add(2)) else {
            return self.fail(crate::simulation::model::ModelKeyError::SizeOverflow);
        };
        self.work(work)
    }

    fn text_comparison_work(&mut self, left: &str, right: &str) -> Option<()> {
        self.work(1)?;
        if left.len() == right.len() {
            let Ok(work) = u64::try_from(left.len()) else {
                return self.fail(crate::simulation::model::ModelKeyError::SizeOverflow);
            };
            self.work(work)?;
        }
        Some(())
    }

    fn node_order(&mut self, left: &NodeKey, right: &NodeKey) -> Option<std::cmp::Ordering> {
        self.node_comparison_work(left, right)?;
        Some(left.cmp(right))
    }

    fn effective_comparison_work(&mut self, left: &EffectiveId, right: &EffectiveId) -> Option<()> {
        self.work(1)?;
        if left.owner_chain().len() != right.owner_chain().len() {
            return Some(());
        }
        let mut pairs = left.owner_chain().iter().zip(right.owner_chain());
        loop {
            self.work(1)?;
            let Some((left, right)) = pairs.next() else {
                break;
            };
            self.text_comparison_work(left.package(), right.package())?;
            self.text_comparison_work(left.node(), right.node())?;
        }
        Some(())
    }

    fn interval_comparison_work(
        &mut self,
        left: &IntegerInterval,
        right: &IntegerInterval,
    ) -> Option<()> {
        self.integer_comparison_work(left.lower(), right.lower())?;
        self.integer_comparison_work(left.upper(), right.upper())
    }

    fn rational_domain_comparison_work(
        &mut self,
        left: &RationalDomain,
        right: &RationalDomain,
    ) -> Option<()> {
        self.interval_comparison_work(left.numerator(), right.numerator())?;
        self.interval_comparison_work(left.denominator(), right.denominator())
    }

    fn decimal_type_comparison_work(
        &mut self,
        left: &DecimalType,
        right: &DecimalType,
    ) -> Option<()> {
        self.integer_comparison_work(left.lower(), right.lower())?;
        self.integer_comparison_work(left.upper(), right.upper())?;
        // The declared minimum/maximum scale and rounding mode are native
        // fixed-width fields; their comparison creates no integer payload.
        self.work(3)
    }

    fn unit_comparison_work(&mut self, left: &UnitId, right: &UnitId) -> Option<()> {
        self.work(1)?;
        match (left, right) {
            (UnitId::Declared(left), UnitId::Declared(right)) => {
                self.node_comparison_work(left, right)
            }
            (UnitId::Compound(left), UnitId::Compound(right)) => {
                self.work(1)?;
                if left.len() != right.len() {
                    return Some(());
                }
                let mut pairs = left.iter().zip(right.iter());
                loop {
                    self.work(1)?;
                    let Some(((ln, le), (rn, re))) = pairs.next() else {
                        break;
                    };
                    self.node_comparison_work(ln, rn)?;
                    self.integer_comparison_work(le, re)?;
                }
                Some(())
            }
            (UnitId::Declared(_), UnitId::Compound(_))
            | (UnitId::Compound(_), UnitId::Declared(_)) => Some(()),
        }
    }

    fn rational_comparison_work(&mut self, left: &Rational, right: &Rational) -> Option<()> {
        self.integer_comparison_work(left.numerator(), right.numerator())?;
        self.integer_comparison_work(left.denominator(), right.denominator())
    }

    fn quantity_comparison_work(&mut self, left: &Quantity, right: &Quantity) -> Option<()> {
        self.rational_comparison_work(left.magnitude(), right.magnitude())?;
        self.unit_comparison_work(left.unit(), right.unit())
    }

    fn same_quantity_comparison_work(&mut self, left: &Quantity, right: &Quantity) -> Option<()> {
        self.unit_comparison_work(left.unit(), right.unit())?;
        self.rational_comparison_work(left.magnitude(), right.magnitude())
    }

    fn carrier_comparison_work(
        &mut self,
        left: &QuantityCarrier,
        right: &QuantityCarrier,
    ) -> Option<()> {
        self.work(1)?;
        match (left, right) {
            (QuantityCarrier::Decimal(left), QuantityCarrier::Decimal(right)) => {
                self.decimal_type_comparison_work(left, right)
            }
            (
                QuantityCarrier::Integer { domain: left, .. },
                QuantityCarrier::Integer { domain: right, .. },
            ) => {
                self.interval_comparison_work(left, right)?;
                self.work(1)
            }
            (QuantityCarrier::Rational(left), QuantityCarrier::Rational(right)) => {
                self.rational_domain_comparison_work(left, right)
            }
            (
                QuantityCarrier::Decimal(_)
                | QuantityCarrier::Integer { .. }
                | QuantityCarrier::Rational(_),
                _,
            ) => Some(()),
        }
    }

    fn enum_member_comparison_work(
        &mut self,
        left: &filament_exact::EnumMember,
        right: &filament_exact::EnumMember,
    ) -> Option<()> {
        self.node_comparison_work(left.variant().owner(), right.variant().owner())?;
        self.text_comparison_work(left.variant().case(), right.variant().case())?;
        self.work(1)
    }

    fn enum_comparison_work(&mut self, left: &EnumShape, right: &EnumShape) -> Option<()> {
        // The original descriptor compares its ordered flag and variant Vec.
        self.work(2)?;
        let (mut li, mut ri) = (left.variants(), right.variants());
        let (mut lc, mut rc) = (0usize, 0usize);
        loop {
            self.work(1)?;
            if li.next().is_none() {
                break;
            }
            let Some(next) = lc.checked_add(1) else {
                return self.fail(crate::simulation::model::ModelKeyError::SizeOverflow);
            };
            lc = next;
        }
        loop {
            self.work(1)?;
            if ri.next().is_none() {
                break;
            }
            let Some(next) = rc.checked_add(1) else {
                return self.fail(crate::simulation::model::ModelKeyError::SizeOverflow);
            };
            rc = next;
        }
        if lc != rc {
            return Some(());
        }
        let (mut li, mut ri) = (left.variants(), right.variants());
        loop {
            self.work(1)?;
            let (Some(left), Some(right)) = (li.next(), ri.next()) else {
                break;
            };
            self.node_comparison_work(left.owner(), right.owner())?;
            self.text_comparison_work(left.case(), right.case())?;
        }
        Some(())
    }

    fn cardinality_comparison_work(
        &mut self,
        left: Option<CardinalityBound>,
        right: Option<CardinalityBound>,
    ) -> Option<()> {
        self.work(1)?;
        if matches!((left, right), (Some(_), Some(_))) {
            self.work(2)?
        }
        Some(())
    }

    fn collection_type_comparison_work(
        &mut self,
        left: &CollectionType,
        right: &CollectionType,
    ) -> Option<()> {
        self.work(1)?;
        self.type_comparison_work(left.element(), right.element())?;
        self.cardinality_comparison_work(left.bound(), right.bound())
    }

    #[implements("FR-226-AC-13")]
    fn type_comparison_work(&mut self, left: &ValueType, right: &ValueType) -> Option<()> {
        let mut pending = self.capacity(1)?;
        self.push(&mut pending, (left, right))?;
        while !pending.is_empty() {
            // Descriptor view, the original shallow equality, and native child
            // selection are admitted separately from payload comparisons.
            self.work(3)?;
            let Some((left, right)) = pending.pop() else {
                break;
            };
            match (left, right) {
                (ValueType::Option(left), ValueType::Option(right)) => {
                    let ready = (left.as_ref(), right.as_ref());
                    self.push(&mut pending, ready)?;
                }
                (ValueType::Collection(left), ValueType::Collection(right)) => {
                    self.work(1)?;
                    self.cardinality_comparison_work(left.bound(), right.bound())?;
                    let ready = (left.element(), right.element());
                    self.push(&mut pending, ready)?;
                }
                (ValueType::Map(left), ValueType::Map(right)) => {
                    self.cardinality_comparison_work(left.bound(), right.bound())?;
                    let ready = (left.values(), right.values());
                    self.push(&mut pending, ready)?;
                    let ready = (left.key(), right.key());
                    self.push(&mut pending, ready)?;
                }
                (ValueType::Int(left), ValueType::Int(right)) => {
                    self.interval_comparison_work(left, right)?
                }
                (ValueType::Rational(left), ValueType::Rational(right)) => {
                    self.rational_domain_comparison_work(left, right)?
                }
                (ValueType::Decimal(left), ValueType::Decimal(right)) => {
                    self.decimal_type_comparison_work(left, right)?
                }
                (ValueType::Quantity(left), ValueType::Quantity(right)) => {
                    self.unit_comparison_work(left, right)?
                }
                (ValueType::CarriedQuantity(left), ValueType::CarriedQuantity(right)) => {
                    self.unit_comparison_work(left.unit(), right.unit())?;
                    self.carrier_comparison_work(left.carrier(), right.carrier())?;
                }
                (ValueType::BoundedQuantity(left), ValueType::BoundedQuantity(right)) => {
                    self.unit_comparison_work(left.unit(), right.unit())?;
                    for (left, right) in [(left.min(), right.min()), (left.max(), right.max())] {
                        self.work(1)?;
                        if let (Some(left), Some(right)) = (left, right) {
                            self.quantity_comparison_work(left, right)?
                        }
                    }
                }
                (ValueType::Enum(left), ValueType::Enum(right)) => {
                    self.enum_comparison_work(left, right)?
                }
                (ValueType::Composite(left), ValueType::Composite(right)) => {
                    self.node_comparison_work(left, right)?
                }
                (ValueType::Reference(left), ValueType::Reference(right)) => {
                    self.effective_comparison_work(left, right)?
                }
                (ValueType::Float(_), ValueType::Float(_)) => self.work(2)?,
                (ValueType::Text(_), ValueType::Text(_)) => self.work(3)?,
                (ValueType::Population(left), ValueType::Population(right)) => {
                    self.work(1)?;
                    if matches!((left, right), (Some(_), Some(_))) {
                        self.work(1)?
                    }
                }
                (
                    ValueType::Boolean
                    | ValueType::Integer
                    | ValueType::Int(_)
                    | ValueType::Rational(_)
                    | ValueType::Decimal(_)
                    | ValueType::Float(_)
                    | ValueType::Quantity(_)
                    | ValueType::CarriedQuantity(_)
                    | ValueType::BoundedQuantity(_)
                    | ValueType::Text(_)
                    | ValueType::String
                    | ValueType::Bytes
                    | ValueType::JsonObject
                    | ValueType::ClockReference
                    | ValueType::Uuid
                    | ValueType::Timestamp
                    | ValueType::Enum(_)
                    | ValueType::Option(_)
                    | ValueType::Composite(_)
                    | ValueType::Collection(_)
                    | ValueType::Map(_)
                    | ValueType::Reference(_)
                    | ValueType::Population(_),
                    _,
                ) => {}
            }
        }
        Some(())
    }
}

impl NativeMetadataAdmission for Values<'_> {
    fn work(&mut self, units: u64) -> Option<()> {
        Values::work(self, units)
    }
    fn fail(&mut self, error: crate::simulation::model::ModelKeyError) -> Option<()> {
        Values::fail(self, error)
    }
    fn room<T>(&mut self, values: &mut Vec<T>, additional: usize) -> Option<()> {
        Values::room(self, values, additional)
    }
    #[implements("FR-226-AC-13")]
    fn capacity<T>(&mut self, len: usize) -> Option<Vec<T>> {
        Values::capacity(self, len)
    }
    fn node_comparison_work(&mut self, left: &NodeKey, right: &NodeKey) -> Option<()> {
        match self.budget.admit_node_comparisons(left, right, 1) {
            Ok(()) => Some(()),
            Err(_) => Values::fail(self, crate::simulation::model::ModelKeyError::Denied),
        }
    }
}

impl Values<'_> {
    pub(in crate::simulation::model) fn integer_comparison_work(
        &mut self,
        left: &Integer,
        right: &Integer,
    ) -> Option<()> {
        NativeMetadataAdmission::integer_comparison_work(self, left, right)
    }
    pub(in crate::simulation::model) fn text_comparison_work(
        &mut self,
        left: &str,
        right: &str,
    ) -> Option<()> {
        NativeMetadataAdmission::text_comparison_work(self, left, right)
    }
    pub(in crate::simulation::model) fn node_order(
        &mut self,
        left: &NodeKey,
        right: &NodeKey,
    ) -> Option<std::cmp::Ordering> {
        NativeMetadataAdmission::node_order(self, left, right)
    }
    pub(in crate::simulation::model) fn quantity_comparison_work(
        &mut self,
        left: &Quantity,
        right: &Quantity,
    ) -> Option<()> {
        NativeMetadataAdmission::quantity_comparison_work(self, left, right)
    }
    pub(in crate::simulation::model) fn same_quantity_comparison_work(
        &mut self,
        left: &Quantity,
        right: &Quantity,
    ) -> Option<()> {
        NativeMetadataAdmission::same_quantity_comparison_work(self, left, right)
    }
    pub(in crate::simulation::model) fn enum_member_comparison_work(
        &mut self,
        left: &filament_exact::EnumMember,
        right: &filament_exact::EnumMember,
    ) -> Option<()> {
        NativeMetadataAdmission::enum_member_comparison_work(self, left, right)
    }
    pub(in crate::simulation::model) fn collection_type_comparison_work(
        &mut self,
        left: &CollectionType,
        right: &CollectionType,
    ) -> Option<()> {
        NativeMetadataAdmission::collection_type_comparison_work(self, left, right)
    }
    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn type_comparison_work(
        &mut self,
        left: &ValueType,
        right: &ValueType,
    ) -> Option<()> {
        NativeMetadataAdmission::type_comparison_work(self, left, right)
    }
}
