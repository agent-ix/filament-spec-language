// SPDX-License-Identifier: AGPL-3.0-or-later
//! The existing type reader borrowing native input admission, without a kernel.

use std::cell::RefCell;
use std::cmp::Ordering;

use filament_contract_model::{
    CheckedLiteralRead, CheckedNodeComparisonError, CheckedNodeId, CheckedNodeKind,
    CheckedPackageV2, CheckedTerm, NativeJoinLocus, NativeJoinLocusSource,
};
use filament_exact::{EffectiveId, NodeKey, UnitId, ValueType};
use ix_trace_rs::implements;
use fsl_semantics::model::state::StateModel;

use super::super::TypeError;
use super::id_order::NodeOrders;
use crate::input_preparation::{InputPreparation, InputPreparationFailure};
use crate::wire_id::{WireGraph, WireGraphPreparationError};

/// Primitive funding of the original type interpretation. No evaluator or
/// diagnostic custody capability is implied by this native input capability.
pub(crate) trait NativeTypeProvision {
    fn work_at(&self, units: usize, locus: NativeJoinLocus) -> Result<(), TypeError>;
    /// The node `id` names in `package`.
    fn node<'p>(
        &self,
        package: &'p CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<Option<&'p filament_contract_model::CheckedSemanticNodeV2>, TypeError>;

    fn work(&self, units: usize) -> Result<(), TypeError>;
    fn storage(&self, units: usize, bytes: usize) -> Result<(), TypeError>;
    fn permit(&self, bytes: usize) -> Result<(), TypeError>;
    fn allocation(
        &self,
        result: Result<(), std::collections::TryReserveError>,
    ) -> Result<(), TypeError>;
    fn overflow(&self);
    fn compare_ids(
        &self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> Result<Ordering, TypeError>;
    fn key(&self, graph: &WireGraph, id: &CheckedNodeId) -> Result<NodeKey, TypeError>;
    fn literal_read<'a>(
        &self,
        term: &'a CheckedTerm,
    ) -> Result<Option<CheckedLiteralRead<'a>>, TypeError>;
    fn kind(
        &self,
        package: &CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<Option<CheckedNodeKind>, TypeError>;
    fn copy_type(&self, value: &ValueType) -> Result<ValueType, TypeError>;
    fn copy_effective(&self, value: &EffectiveId) -> Result<EffectiveId, TypeError>;
    fn model_type_identity(
        &self,
        model: &StateModel,
        package: &str,
        node: &str,
    ) -> Result<Option<EffectiveId>, TypeError>;
    fn copy_unit(&self, value: &UnitId) -> Result<UnitId, TypeError>;
    fn copy_node(&self, value: &NodeKey) -> Result<NodeKey, TypeError>;
    fn growth(&self, length: usize, capacity: usize, width: usize) -> Result<usize, TypeError>;
    fn parse_integer(&self, text: &str) -> Result<Option<filament_exact::Integer>, TypeError>;
    /// Run a kernel construction under the invocation's bounds and storage
    /// owner. A stop is this provision's first failure.
    fn exact(
        &self,
        construct: &mut dyn FnMut(
            &filament_exact::Bounds,
            &filament_exact::StorageBudget,
        ) -> Result<(), filament_exact::Stop>,
    ) -> Result<(), TypeError>;
}

/// `construct`'s value, built under `native`'s bounds and storage owner.
pub(crate) fn exact_with<T>(
    native: &dyn NativeTypeProvision,
    construct: impl FnOnce(
        &filament_exact::Bounds,
        &filament_exact::StorageBudget,
    ) -> Result<T, filament_exact::Stop>,
) -> Result<T, TypeError> {
    let mut construct = Some(construct);
    let mut built = None;
    native.exact(&mut |bounds, storage| {
        if let Some(construct) = construct.take() {
            built = Some(construct(bounds, storage)?);
        }
        Ok(())
    })?;
    built.ok_or(TypeError::Preparation)
}

/// Only a loan of the original invocation and its first typed failure.
/// Logical ownership follows the existing native row-copy policy, which is
/// separate from diagnostic retained-backing custody.
pub(crate) trait InputLoan {
    fn run(
        &self,
        visit: &mut dyn FnMut(&mut InputPreparation<'_>) -> Result<(), InputPreparationFailure>,
    ) -> Result<(), InputPreparationFailure>;
}

enum NativeInput<'a> {
    Owned(RefCell<InputPreparation<'a>>),
    Borrowed(&'a dyn InputLoan),
}

enum NativeFailure<'a> {
    Owned(RefCell<Option<InputPreparationFailure>>),
    Borrowed(&'a RefCell<Option<InputPreparationFailure>>),
}

impl std::ops::Deref for NativeFailure<'_> {
    type Target = RefCell<Option<InputPreparationFailure>>;
    fn deref(&self) -> &Self::Target {
        match self {
            Self::Owned(failure) => failure,
            Self::Borrowed(failure) => failure,
        }
    }
}

pub(crate) struct NativeTypePreparation<'a> {
    input: NativeInput<'a>,
    failure: NativeFailure<'a>,
    nodes: NodeOrders,
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn locus() -> NativeJoinLocus {
    NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form: "source-model-input",
    }
}

impl<'a> NativeTypePreparation<'a> {
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    pub(crate) fn new(input: InputPreparation<'a>) -> Self {
        Self {
            input: NativeInput::Owned(RefCell::new(input)),
            failure: NativeFailure::Owned(RefCell::new(None)),
            nodes: NodeOrders::default(),
        }
    }

    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    pub(crate) fn borrowed(
        input: &'a dyn InputLoan,
        failure: &'a RefCell<Option<InputPreparationFailure>>,
    ) -> Self {
        Self {
            input: NativeInput::Borrowed(input),
            failure: NativeFailure::Borrowed(failure),
            nodes: NodeOrders::default(),
        }
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    pub(crate) fn take_failure(&self) -> Option<InputPreparationFailure> {
        self.failure.borrow_mut().take()
    }

    /// Borrow the existing native owned-copy schedule at its actual call site.
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    pub(crate) fn rows<T>(
        &self,
        run: impl FnOnce(
            &mut dyn fsl_package_base::internal::native_row::NativeRowFunding<Error = TypeError>,
        ) -> Result<T, TypeError>,
    ) -> Result<T, TypeError> {
        run(&mut RowFunding(self))
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    pub(crate) fn text(&self, value: &str) -> Result<String, TypeError> {
        self.rows(|rows| fsl_package_base::internal::native_row::text(rows, locus(), value))?;
        self.permit(value.len())?;
        let mut copied = String::new();
        self.allocation(copied.try_reserve_exact(value.len()))?;
        copied.push_str(value);
        Ok(copied)
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    pub(crate) fn copy_id(&self, value: &CheckedNodeId) -> Result<CheckedNodeId, TypeError> {
        self.rows(|rows| fsl_package_base::internal::native_row::node(rows, locus(), value))?;
        self.permit(
            value
                .path
                .len()
                .checked_mul(std::mem::size_of::<
                    filament_contract_model::CheckedNodePathSegment,
                >())
                .ok_or_else(|| {
                    self.overflow();
                    TypeError::Preparation
                })?,
        )?;
        Ok(value.clone())
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    pub(crate) fn room<T>(&self, values: &mut Vec<T>) -> Result<(), TypeError> {
        let additional = self.growth(values.len(), values.capacity(), std::mem::size_of::<T>())?;
        if additional != 0 {
            self.allocation(values.try_reserve_exact(additional))?;
        }
        Ok(())
    }

    /// Fund the borrowed descriptors before native equality. The existing
    /// copy schedule bounds input size; this visit never decides equality.
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    pub(crate) fn equal_types(
        &self,
        left: &ValueType,
        right: &ValueType,
    ) -> Result<bool, TypeError> {
        let mut pending = Vec::new();
        for original in [left, right] {
            self.room(&mut pending)?;
            pending.push(original);
        }
        while let Some(at) = pending.pop() {
            fsl_package_base::internal::native_row::value_type(
                &mut ComparisonFunding(self),
                locus(),
                at,
            )?;
            self.fund_scalar_comparison(at)?;
            match at {
                ValueType::Option(value) => {
                    self.room(&mut pending)?;
                    pending.push(value);
                }
                ValueType::Collection(value) => {
                    self.room(&mut pending)?;
                    pending.push(value.element());
                }
                ValueType::Map(value) => {
                    self.room(&mut pending)?;
                    pending.push(value.key());
                    self.room(&mut pending)?;
                    pending.push(value.values());
                }
                _ => {}
            }
        }

        self.work(0)?;
        let equal = left == right;
        self.work(0)?;
        Ok(equal)
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn fund_integer_comparison(&self, value: &filament_exact::Integer) -> Result<(), TypeError> {
        let units = value.magnitude_bits().div_ceil(32).saturating_add(1);
        self.work(usize::try_from(units).map_err(|_| {
            self.overflow();
            TypeError::Preparation
        })?)
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn fund_unit_comparison(&self, unit: &UnitId) -> Result<(), TypeError> {
        match unit {
            UnitId::Declared(node) => self.fund_node_comparison(node),
            UnitId::Compound(terms) => {
                for (node, exponent) in terms.iter() {
                    self.work(1)?;
                    self.fund_node_comparison(node)?;
                    self.fund_integer_comparison(exponent)?;
                }
                Ok(())
            }
        }
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn fund_scalar_comparison(&self, value: &ValueType) -> Result<(), TypeError> {
        let interval = |value: &filament_exact::IntegerInterval| -> Result<(), TypeError> {
            self.fund_integer_comparison(value.lower())?;
            self.fund_integer_comparison(value.upper())
        };
        match value {
            ValueType::Int(value) => interval(value)?,
            ValueType::Rational(value) => {
                interval(value.numerator())?;
                interval(value.denominator())?;
            }
            ValueType::Decimal(value) => {
                self.fund_integer_comparison(value.lower())?;
                self.fund_integer_comparison(value.upper())?;
            }
            ValueType::Composite(node) => self.fund_node_comparison(node)?,
            ValueType::Quantity(unit) => self.fund_unit_comparison(unit)?,
            ValueType::CarriedQuantity(value) => {
                self.fund_unit_comparison(value.unit())?;
                match value.carrier() {
                    filament_exact::QuantityCarrier::Integer { domain, .. } => interval(domain)?,
                    filament_exact::QuantityCarrier::Rational(domain) => {
                        interval(domain.numerator())?;
                        interval(domain.denominator())?;
                    }
                    filament_exact::QuantityCarrier::Decimal(domain) => {
                        self.fund_integer_comparison(domain.lower())?;
                        self.fund_integer_comparison(domain.upper())?;
                    }
                }
            }
            ValueType::BoundedQuantity(value) => {
                self.fund_unit_comparison(value.unit())?;
                for bound in [value.min(), value.max()].into_iter().flatten() {
                    self.fund_unit_comparison(bound.unit())?;
                    self.fund_integer_comparison(bound.magnitude().numerator())?;
                    self.fund_integer_comparison(bound.magnitude().denominator())?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn fund_node_comparison(&self, node: &NodeKey) -> Result<(), TypeError> {
        self.apply(|input| {
            crate::wire_id::admit_node_key_comparisons_native(node, 1, input)
                .map_err(InputPreparationFailure::Graph)
        })
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    pub(crate) fn apply<T>(
        &self,
        run: impl FnOnce(&mut InputPreparation<'_>) -> Result<T, InputPreparationFailure>,
    ) -> Result<T, TypeError> {
        if self.failure.borrow().is_some() {
            return Err(TypeError::Preparation);
        }
        let result = match &self.input {
            NativeInput::Owned(input) => run(&mut input.borrow_mut()),
            NativeInput::Borrowed(input) => {
                let mut operation = Some(run);
                let mut result = None;
                let admitted = input.run(&mut |preparation| {
                    if let Some(operation) = operation.take() {
                        result = Some(operation(preparation)?);
                    }
                    Ok(())
                });
                match admitted {
                    Ok(()) => return result.ok_or(TypeError::Preparation),
                    Err(original) => Err(original),
                }
            }
        };
        match result {
            Ok(value) => Ok(value),
            Err(original) => {
                *self.failure.borrow_mut() = Some(original);
                Err(TypeError::Preparation)
            }
        }
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn codec<T>(&self, error: WireGraphPreparationError) -> Result<T, TypeError> {
        self.apply(|_| Err(InputPreparationFailure::Codec(error)))
    }

}

struct RowFunding<'a, 'input>(&'a NativeTypePreparation<'input>);
struct ComparisonFunding<'a, 'input>(&'a NativeTypePreparation<'input>);
impl fsl_package_base::internal::native_row::NativeRowFunding for ComparisonFunding<'_, '_> {
    type Error = TypeError;
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn row_poll(&mut self, _at: NativeJoinLocus) -> Result<(), Self::Error> {
        self.0.apply(|input| input.poll().map_err(Into::into))
    }
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn row_reserve(
        &mut self,
        _at: NativeJoinLocus,
        _bytes: u128,
    ) -> Result<(), Self::Error> {
        self.0.apply(|input| input.poll().map_err(Into::into))
    }
}
impl fsl_package_base::internal::native_row::NativeRowFunding for RowFunding<'_, '_> {
    type Error = TypeError;
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn row_poll(&mut self, _at: NativeJoinLocus) -> Result<(), Self::Error> {
        self.0.apply(|input| input.poll().map_err(Into::into))
    }
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn row_reserve(
        &mut self,
        _at: NativeJoinLocus,
        _bytes: u128,
    ) -> Result<(), Self::Error> {
        // The materialization methods reserve their own actual allocation bytes.
        self.0.apply(|input| input.poll().map_err(Into::into))
    }
}

impl NativeTypeProvision for NativeTypePreparation<'_> {
    fn work_at(&self, _units: usize, locus: NativeJoinLocus) -> Result<(), TypeError> {
        self.apply(|input| input.at_locus(locus, |input| input.poll()).map_err(Into::into))
    }
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn node<'p>(
        &self,
        package: &'p CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<Option<&'p filament_contract_model::CheckedSemanticNodeV2>, TypeError> {
        self.apply(|input| self.nodes.node(package, id, input))
    }
    #[implements("FR-1039-AC-19", "FR-940-AC-77")]
    fn model_type_identity(
        &self,
        model: &StateModel,
        package: &str,
        node: &str,
    ) -> Result<Option<EffectiveId>, TypeError> {
        let owner = filament_checked::key::DeclarationKey {
            package: self.text(package)?,
            node: self.text(node)?,
        };
        self.apply(|preparation| {
            model.type_identity_with_work(&owner, &mut |_| preparation.poll())?
                .map(|identity| preparation.copy_effective(identity))
                .transpose()
        })
    }
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn parse_integer(&self, text: &str) -> Result<Option<filament_exact::Integer>, TypeError> {
        use filament_exact::{Integer, SemanticStop, Stop};
        self.apply(|input| {
            match Integer::parse_canonical(text, input.bounds(), input.storage_owner()) {
                Ok(value) => Ok(Some(value)),
                Err(Stop::Semantic(SemanticStop::IntegerSpelling)) => Ok(None),
                Err(stop) => Err(stop.into()),
            }
        })
    }
    fn exact(
        &self,
        construct: &mut dyn FnMut(
            &filament_exact::Bounds,
            &filament_exact::StorageBudget,
        ) -> Result<(), filament_exact::Stop>,
    ) -> Result<(), TypeError> {
        self.apply(|input| Ok(construct(input.bounds(), input.storage_owner())?))
    }
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn work(&self, _units: usize) -> Result<(), TypeError> {
        self.apply(|input| input.poll().map_err(Into::into))
    }
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn storage(&self, _units: usize, bytes: usize) -> Result<(), TypeError> {
        self.apply(|input| {
            input
                .reserve_bytes(bytes as u128)
                .map_err(Into::into)
        })
    }
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn permit(&self, _bytes: usize) -> Result<(), TypeError> {
        // The bytes the copy owns are reserved by its storage request; an
        // allocation step observes cancellation.
        self.apply(|input| input.poll().map_err(Into::into))
    }
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn allocation(
        &self,
        result: Result<(), std::collections::TryReserveError>,
    ) -> Result<(), TypeError> {
        match result {
            Ok(()) => Ok(()),
            Err(error) => self.codec(WireGraphPreparationError::Allocation(error)),
        }
    }
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn overflow(&self) {
        self.codec::<()>(WireGraphPreparationError::SizeOverflow)
            .expect_err("original size failure retained");
    }
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn compare_ids(
        &self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> Result<Ordering, TypeError> {
        self.apply(|input| {
            crate::wire_id::compare_node_ids_with(left, right, input).map_err(|error| {
                input
                    .first_stop()
                    .map(InputPreparationFailure::Stop)
                    .unwrap_or(InputPreparationFailure::Codec(error))
            })
        })
    }
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn key(&self, graph: &WireGraph, id: &CheckedNodeId) -> Result<NodeKey, TypeError> {
        self.apply(|input| {
            graph
                .try_key_native(id, input)
                .map_err(InputPreparationFailure::Graph)
        })
    }
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn literal_read<'a>(
        &self,
        term: &'a CheckedTerm,
    ) -> Result<Option<CheckedLiteralRead<'a>>, TypeError> {
        self.apply(|input| {
            term.literal_read(input.bounds(), input.storage_owner())
                .map_err(Into::into)
        })
    }
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn kind(
        &self,
        package: &CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<Option<CheckedNodeKind>, TypeError> {
        self.apply(|input| {
            package
                .node_kind_with_budget(id, input, locus())
                .map_err(|original| match original {
                    CheckedNodeComparisonError::Budget(stop) => stop.into(),
                    CheckedNodeComparisonError::Allocation { requested, source } => {
                        InputPreparationFailure::Codec(
                            WireGraphPreparationError::NativeAllocation { requested, source },
                        )
                    }
                })
        })
    }
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn copy_type(&self, value: &ValueType) -> Result<ValueType, TypeError> {
        self.apply(|input| {
            value
                .checked_copy(input.bounds(), input.storage_owner())
                .map_err(Into::into)
        })
    }
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn copy_effective(&self, value: &EffectiveId) -> Result<EffectiveId, TypeError> {
        self.work(1)?;
        self.storage(1, std::mem::size_of::<EffectiveId>())?;
        fsl_package_base::internal::native_row::effective(&mut RowFunding(self), locus(), value)?;
        self.apply(|input| input.copy_effective(value))
    }
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn copy_unit(&self, value: &UnitId) -> Result<UnitId, TypeError> {
        self.storage(1, std::mem::size_of::<UnitId>())?;
        fsl_package_base::internal::native_row::unit(&mut RowFunding(self), locus(), value)?;
        self.work(0)?;
        let copied = value.clone();
        self.work(0)?;
        Ok(copied)
    }
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn copy_node(&self, value: &NodeKey) -> Result<NodeKey, TypeError> {
        self.work(1)?;
        self.storage(1, std::mem::size_of::<NodeKey>())?;
        Ok(value.clone())
    }
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn growth(&self, length: usize, capacity: usize, width: usize) -> Result<usize, TypeError> {
        self.work(1)?;
        self.storage(1, width)?;
        if length != capacity {
            return Ok(0);
        }
        let additional = length.max(1);
        let bytes = length
            .checked_add(additional)
            .and_then(|next| next.checked_mul(width))
            .ok_or_else(|| {
                self.overflow();
                TypeError::Preparation
            })?;
        // An allocator may move every initialized entry. Pay that native
        // movement bound before asking it to grow; capacity is not ownership.
        self.work(length)?;
        self.permit(bytes)?;
        Ok(additional)
    }
}
