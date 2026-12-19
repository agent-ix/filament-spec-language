// SPDX-License-Identifier: AGPL-3.0-or-later
//! The ID table borrows its original diagnostic or native input operations.

use filament_contract_model::CheckedNodeId;
use filament_exact::ValueType;
use filament_semantic_value::declaration::{CompositeDeclaration, TypeEnvironment};
use ix_trace_rs::implements;

use super::super::native_index::NativeLookup;
use super::super::BuildError;
use super::caller::{AdmissionStopped, ReaderProvision};

pub(in crate::reader_protocol_projection) trait TypeInspectionFunding:
    Copy
{
    type Error;
    fn inspection_work(self, units: usize) -> Result<(), Self::Error>;
    fn inspection_room<T>(self, values: &mut Vec<T>) -> Result<(), Self::Error>;
    fn inspection_copy_key(
        self,
        key: &filament_exact::NodeKey,
    ) -> Result<filament_exact::NodeKey, Self::Error>;
    fn inspection_compare_keys(
        self,
        left: &filament_exact::NodeKey,
        right: &filament_exact::NodeKey,
    ) -> Result<std::cmp::Ordering, Self::Error>;
    /// Whether `value_type` resolves to a runtime type in `types`.
    fn inspection_representable(
        self,
        types: &TypeEnvironment,
        value_type: &ValueType,
    ) -> Result<bool, Self::Error>;
    /// The record or tuple declaration `key` names in `types`.
    fn inspection_composite<'t>(
        self,
        types: &'t TypeEnvironment,
        key: &filament_exact::NodeKey,
    ) -> Result<Option<&'t CompositeDeclaration>, Self::Error>;
}

impl TypeInspectionFunding for &dyn ReaderProvision {
    type Error = AdmissionStopped;
    fn inspection_representable(
        self,
        types: &TypeEnvironment,
        value_type: &ValueType,
    ) -> Result<bool, Self::Error> {
        types
            .runtime_type_is_representable(value_type, self.bounds(), self.storage_budget())
            .map_err(|stop| self.stop(stop))
    }
    fn inspection_composite<'t>(
        self,
        types: &'t TypeEnvironment,
        key: &filament_exact::NodeKey,
    ) -> Result<Option<&'t CompositeDeclaration>, Self::Error> {
        types
            .composite(key, self.bounds(), self.storage_budget())
            .map_err(|stop| self.stop(stop))
    }
    fn inspection_work(self, units: usize) -> Result<(), Self::Error> {
        ReaderProvision::work(self, units)
    }
    fn inspection_room<T>(self, values: &mut Vec<T>) -> Result<(), Self::Error> {
        self.storage(std::mem::size_of::<T>())?;
        self.allocation(values.try_reserve_exact(1))
    }
    fn inspection_copy_key(
        self,
        key: &filament_exact::NodeKey,
    ) -> Result<filament_exact::NodeKey, Self::Error> {
        ReaderProvision::copy_key(self, key)
    }
    fn inspection_compare_keys(
        self,
        left: &filament_exact::NodeKey,
        right: &filament_exact::NodeKey,
    ) -> Result<std::cmp::Ordering, Self::Error> {
        ReaderProvision::compare_keys(self, left, right)
    }
}

impl TypeInspectionFunding for MapFunding<'_> {
    type Error = BuildError;
    fn inspection_representable(
        self,
        types: &TypeEnvironment,
        value_type: &ValueType,
    ) -> Result<bool, Self::Error> {
        types
            .runtime_type_is_representable(value_type, self.bounds(), self.storage_budget())
            .map_err(|stop| self.codec_failure(stop.into()))
    }
    fn inspection_composite<'t>(
        self,
        types: &'t TypeEnvironment,
        key: &filament_exact::NodeKey,
    ) -> Result<Option<&'t CompositeDeclaration>, Self::Error> {
        types
            .composite(key, self.bounds(), self.storage_budget())
            .map_err(|stop| self.codec_failure(stop.into()))
    }
    #[implements("FR-752-AC-26")]
    fn inspection_work(self, units: usize) -> Result<(), Self::Error> {
        MapFunding::work(self, units)
    }
    #[implements("FR-752-AC-26")]
    fn inspection_room<T>(self, values: &mut Vec<T>) -> Result<(), Self::Error> {
        MapFunding::room(self, values)
    }
    #[implements("FR-752-AC-26")]
    fn inspection_copy_key(
        self,
        key: &filament_exact::NodeKey,
    ) -> Result<filament_exact::NodeKey, Self::Error> {
        MapFunding::copy_key(self, key)
    }
    #[implements("FR-752-AC-26")]
    fn inspection_compare_keys(
        self,
        left: &filament_exact::NodeKey,
        right: &filament_exact::NodeKey,
    ) -> Result<std::cmp::Ordering, Self::Error> {
        MapFunding::compare_keys(self, left, right)
    }
}

fn native_locus() -> filament_contract_model::NativeJoinLocus {
    filament_contract_model::NativeJoinLocus {
        source: filament_contract_model::NativeJoinLocusSource::Package,
        form: "callable-body-read",
    }
}

#[implements("FR-752-AC-26")]
fn field_error(
    caller: MapFunding<'_>,
    original: filament_contract_model::CheckedModelFieldReadError<filament_exact::Stop>,
) -> BuildError {
    use filament_contract_model::{
        CheckedModelFieldReadError as Error, CheckedNodeComparisonError as Compare,
    };
    let original = match original {
        Error::Budget(stop) | Error::Compare(Compare::Budget(stop)) => {
            return caller.codec_failure(stop.into())
        }
        Error::Object(original) => Error::Object(original),
        Error::Record(original) => Error::Record(original),
        Error::Compare(Compare::Allocation { requested, source }) => {
            Error::Compare(Compare::Allocation { requested, source })
        }
        Error::AmbiguousObjectField(name) => Error::AmbiguousObjectField(name),
        Error::AmbiguousRecordField(name) => Error::AmbiguousRecordField(name),
        Error::MissingDeclaringNode { field_identity } => {
            Error::MissingDeclaringNode { field_identity }
        }
        Error::AmbiguousDeclaringNode { field_identity } => {
            Error::AmbiguousDeclaringNode { field_identity }
        }
    };
    caller.codec_failure(crate::wire_id::WireGraphPreparationError::Fields(original))
}

#[derive(Clone, Copy)]
pub(in crate::reader_protocol_projection) enum MapFunding<'a> {
    Diagnostic(&'a dyn ReaderProvision),
    Native(&'a dyn NativeLookup),
}

impl<'a> MapFunding<'a> {
    #[implements("FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn integer_u64(
        self,
        value: &filament_exact::Integer,
    ) -> Result<Option<u64>, BuildError> {
        match self {
            Self::Diagnostic(caller) => caller.integer_u64(value).map_err(BuildError::from),
            Self::Native(_) => {
                self.work(value.copy_footprint().limbs.saturating_add(1))?;
                Ok(value.to_u64())
            }
        }
    }
    #[implements("FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn check(self) -> Result<(), BuildError> {
        match self {
            Self::Diagnostic(caller) => caller.check().map_err(BuildError::from),
            Self::Native(native) => native.work(0).map_err(BuildError::from),
        }
    }

    #[implements("FR-380-AC-7", "FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn effective_equal(
        self,
        left: &filament_exact::EffectiveId,
        right: &filament_exact::EffectiveId,
    ) -> Result<bool, BuildError> {
        match self {
            Self::Diagnostic(caller) => caller.effective_equal(left, right).map_err(BuildError::from),
            Self::Native(_) => {
                for value in [left, right] {
                    self.work(1)?;
                    for original in value.owner_chain() {
                        self.work(1)?;
                        self.work(original.package().len())?;
                        self.work(original.node().len())?;
                    }
                }
                Ok(left == right)
            }
        }
    }

    /// The caller's value bounds and cancellation handle.
    pub(in crate::reader_protocol_projection) fn bounds(self) -> &'a filament_exact::Bounds {
        match self {
            Self::Diagnostic(caller) => caller.bounds(),
            Self::Native(native) => native.bounds(),
        }
    }

    /// The caller's live storage owner.
    pub(in crate::reader_protocol_projection) fn storage_budget(
        self,
    ) -> &'a filament_exact::StorageBudget {
        match self {
            Self::Diagnostic(caller) => caller.storage_budget(),
            Self::Native(native) => native.storage_budget(),
        }
    }

    fn traversal(self) -> filament_contract_model::CheckedNativeTraversalBudget<'a> {
        filament_contract_model::CheckedNativeTraversalBudget::new(
            self.bounds(),
            self.storage_budget(),
        )
    }

    #[implements("FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn structural_key<'p>(
        self,
        package: &'p filament_contract_model::CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<Option<&'p CheckedNodeId>, BuildError> {
        match self {
            Self::Diagnostic(caller) => {
                caller.structural_key(package, id).map_err(BuildError::from)
            }
            Self::Native(_) => package
                .structural_key_with_budget(id, &mut self.traversal(), native_locus())
                .map_err(|original| match original {
                    filament_contract_model::CheckedNodeComparisonError::Budget(stop) => {
                        self.codec_failure(stop.into())
                    }
                    filament_contract_model::CheckedNodeComparisonError::Allocation {
                        requested,
                        source,
                    } => self.codec_failure(
                        crate::wire_id::WireGraphPreparationError::NativeAllocation {
                            requested,
                            source,
                        },
                    ),
                }),
        }
    }

    #[implements("FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn object_fields<'p>(
        self,
        package: &'p filament_contract_model::CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<filament_contract_model::CheckedBorrowedModelObjectFields<'p>, BuildError> {
        match self {
            Self::Diagnostic(caller) => caller.object_fields(package, id).map_err(BuildError::from),
            Self::Native(_) => package
                .model_object_fields_with_budget(id, &mut self.traversal(), native_locus())
                .map_err(|original| field_error(self, original)),
        }
    }

    #[implements("FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn record_fields<'p>(
        self,
        package: &'p filament_contract_model::CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<filament_contract_model::CheckedBorrowedModelRecordFields<'p>, BuildError> {
        match self {
            Self::Diagnostic(caller) => caller.record_fields(package, id).map_err(BuildError::from),
            Self::Native(_) => package
                .model_record_fields_with_budget(id, &mut self.traversal(), native_locus())
                .map_err(|original| field_error(self, original)),
        }
    }

    #[implements("FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn member_type<'p>(
        self,
        reader: filament_contract_model::CheckedMemberTypeReader<'p>,
    ) -> Result<filament_contract_model::CheckedMemberTypeView<'p>, BuildError> {
        match self {
            Self::Diagnostic(caller) => caller.member_type(reader).map_err(BuildError::from),
            Self::Native(_) => reader
                .read(&mut self.traversal(), native_locus())
                .map_err(|stop| self.codec_failure(stop.into())),
        }
    }
    #[implements("FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn overflow(self) -> BuildError {
        self.codec_failure(crate::wire_id::WireGraphPreparationError::SizeOverflow)
    }
    #[implements("FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn admit_integer_copy(
        self,
        value: &filament_exact::Integer,
    ) -> Result<(), BuildError> {
        match self {
            Self::Diagnostic(caller) => caller.admit_integer_copy(value).map_err(BuildError::from),
            Self::Native(native) => native.admit_integer_copy(value).map_err(BuildError::from),
        }
    }
    #[implements("FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn admit_unit_copy(
        self,
        value: &filament_exact::UnitId,
    ) -> Result<(), BuildError> {
        match self {
            Self::Diagnostic(caller) => caller.admit_unit_copy(value).map_err(BuildError::from),
            Self::Native(native) => native.admit_unit_copy(value).map_err(BuildError::from),
        }
    }
    #[implements("FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn admit_key_copy(
        self,
        value: &filament_exact::NodeKey,
    ) -> Result<(), BuildError> {
        match self {
            Self::Diagnostic(caller) => caller.admit_key_copy(value).map_err(BuildError::from),
            Self::Native(native) => native.admit_key_copy(value).map_err(BuildError::from),
        }
    }
    #[implements("FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn retain_key_input(
        self,
        value: &filament_exact::NodeKey,
    ) -> Result<(), BuildError> {
        match self {
            Self::Diagnostic(caller) => caller.retain_key_input(value).map_err(BuildError::from),
            Self::Native(native) => native.work(0).map_err(BuildError::from),
        }
    }
    #[implements("FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn admit_key_index(
        self,
        value: &filament_exact::NodeKey,
        count: usize,
    ) -> Result<(), BuildError> {
        match self {
            Self::Diagnostic(caller) => caller
                .admit_key_index(value, count)
                .map_err(BuildError::from),
            Self::Native(native) => {
                for _ in 0..count {
                    native
                        .compare_keys(value, value)
                        .map_err(BuildError::from)?;
                }
                Ok(())
            }
        }
    }
    #[implements("FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn copy_unit(
        self,
        value: &filament_exact::UnitId,
    ) -> Result<filament_exact::UnitId, BuildError> {
        match self {
            Self::Diagnostic(caller) => caller.copy_unit(value).map_err(BuildError::from),
            Self::Native(native) => native.copy_unit(value).map_err(BuildError::from),
        }
    }
    #[implements("FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn storage(
        self,
        bytes: usize,
    ) -> Result<(), BuildError> {
        match self {
            Self::Diagnostic(caller) => caller.storage(bytes).map_err(BuildError::from),
            Self::Native(native) => native.storage(1, bytes).map_err(BuildError::from),
        }
    }

    #[implements("FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn permit(
        self,
        bytes: usize,
    ) -> Result<(), BuildError> {
        match self {
            Self::Diagnostic(caller) => caller.permit_allocation(bytes).map_err(BuildError::from),
            Self::Native(native) => native.permit(bytes).map_err(BuildError::from),
        }
    }

    #[implements("FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn allocation(
        self,
        result: Result<(), std::collections::TryReserveError>,
    ) -> Result<(), BuildError> {
        match self {
            Self::Diagnostic(caller) => caller.allocation(result).map_err(BuildError::from),
            Self::Native(native) => native.allocation(result).map_err(BuildError::from),
        }
    }

    #[implements("FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn copy_key(
        self,
        key: &filament_exact::NodeKey,
    ) -> Result<filament_exact::NodeKey, BuildError> {
        match self {
            Self::Diagnostic(caller) => caller.copy_key(key).map_err(BuildError::from),
            Self::Native(native) => native.copy_node(key).map_err(BuildError::from),
        }
    }

    #[implements("FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn compare_keys(
        self,
        left: &filament_exact::NodeKey,
        right: &filament_exact::NodeKey,
    ) -> Result<std::cmp::Ordering, BuildError> {
        match self {
            Self::Diagnostic(caller) => caller.compare_keys(left, right).map_err(BuildError::from),
            Self::Native(native) => native.compare_keys(left, right).map_err(BuildError::from),
        }
    }

    #[implements("FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn text(
        self,
        value: &str,
    ) -> Result<String, BuildError> {
        match self {
            Self::Diagnostic(caller) => caller.text(value).map_err(BuildError::from),
            Self::Native(native) => native.text(value).map_err(BuildError::from),
        }
    }

    #[implements("FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn codec_failure(
        self,
        error: crate::wire_id::WireGraphPreparationError,
    ) -> BuildError {
        match self {
            Self::Diagnostic(caller) => {
                caller.fail(error.into());
                BuildError::Preparation
            }
            Self::Native(native) => native.codec_failure(error).into(),
        }
    }
    #[implements("FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn work(
        self,
        units: usize,
    ) -> Result<(), BuildError> {
        match self {
            Self::Diagnostic(caller) => caller.work(units).map_err(BuildError::from),
            Self::Native(native) => native.work(units).map_err(BuildError::from),
        }
    }

    #[implements("FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn compare(
        self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> Result<std::cmp::Ordering, BuildError> {
        match self {
            Self::Diagnostic(caller) => caller.compare_ids(left, right).map_err(BuildError::from),
            Self::Native(native) => native.compare_ids(left, right).map_err(BuildError::from),
        }
    }

    #[implements("FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn copy_id(
        self,
        original: &CheckedNodeId,
    ) -> Result<CheckedNodeId, BuildError> {
        match self {
            Self::Diagnostic(caller) => caller.copy_id(original).map_err(BuildError::from),
            Self::Native(native) => native.copy_id(original).map_err(BuildError::from),
        }
    }

    #[implements("FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn room<T>(
        self,
        values: &mut Vec<T>,
    ) -> Result<(), BuildError> {
        match self {
            Self::Diagnostic(caller) => {
                caller
                    .storage(std::mem::size_of::<T>())
                    .map_err(BuildError::from)?;
                caller
                    .allocation(values.try_reserve_exact(1))
                    .map_err(BuildError::from)
            }
            Self::Native(native) => {
                let width = std::mem::size_of::<T>();
                native.storage(1, width).map_err(BuildError::from)?;
                if values.len() == values.capacity() {
                    let requested = values
                        .len()
                        .checked_add(1)
                        .and_then(|length| length.checked_mul(width))
                        .ok_or_else(|| {
                            native.overflow();
                            BuildError::Preparation
                        })?;
                    native.permit(requested).map_err(BuildError::from)?;
                    native
                        .allocation(values.try_reserve_exact(1))
                        .map_err(BuildError::from)?;
                }
                Ok(())
            }
        }
    }

    #[implements("FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn table_room<T>(
        self,
        values: &mut Vec<T>,
    ) -> Result<(), BuildError> {
        match self {
            Self::Diagnostic(caller) => {
                caller.storage(256).map_err(BuildError::from)?;
                caller
                    .allocation(values.try_reserve_exact(1))
                    .map_err(BuildError::from)
            }
            Self::Native(_) => self.room(values),
        }
    }
}
