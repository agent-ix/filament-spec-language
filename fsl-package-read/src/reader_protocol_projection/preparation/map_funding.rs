// SPDX-License-Identifier: AGPL-3.0-or-later
//! The ID table borrows its original diagnostic or native input operations.

use filament_contract_model::CheckedNodeId;

use super::super::native_index::NativeLookup;
use super::super::BuildError;
use super::caller::{AdmissionStopped, ReaderProvision};

fn native_locus() -> filament_contract_model::NativeJoinLocus {
    filament_contract_model::NativeJoinLocus {
        source: filament_contract_model::NativeJoinLocusSource::Package,
        form: "callable-body-read",
    }
}

fn field_error(
    caller: MapFunding<'_>,
    original: filament_contract_model::CheckedModelFieldReadError<BuildError>,
) -> BuildError {
    use filament_contract_model::{
        CheckedModelFieldReadError as Error, CheckedNodeComparisonError as Compare,
    };
    let original = match original {
        Error::Budget(original) | Error::Compare(Compare::Budget(original)) => return original,
        Error::Object(original) => Error::Object(original),
        Error::Record(original) => Error::Record(original),
        Error::Allocation { requested } => Error::Allocation { requested },
        Error::Compare(Compare::Allocation { requested, source }) => {
            Error::Compare(Compare::Allocation { requested, source })
        }
    };
    caller.codec_failure(crate::wire_id::WireGraphPreparationError::Fields(original))
}

#[derive(Clone, Copy)]
pub(in crate::reader_protocol_projection) enum MapFunding<'a> {
    Diagnostic(&'a dyn ReaderProvision),
    Native(&'a dyn NativeLookup),
}

impl MapFunding<'_> {
    pub(in crate::reader_protocol_projection) fn integer_u64(
        self,
        value: &filament_exact::Integer,
    ) -> Result<Option<u64>, BuildError> {
        match self {
            Self::Diagnostic(caller) => caller
                .integer_u64(value)
                .map_err(|_| BuildError::Preparation),
            Self::Native(_) => {
                self.work(value.copy_footprint().limbs.saturating_add(1))?;
                Ok(value.to_u64())
            }
        }
    }
    pub(in crate::reader_protocol_projection) fn check(self) -> Result<(), BuildError> {
        match self {
            Self::Diagnostic(caller) => caller.check().map_err(|_| BuildError::Preparation),
            Self::Native(native) => native.work(0).map_err(BuildError::from),
        }
    }

    pub(in crate::reader_protocol_projection) fn structural_key<'a>(
        self,
        package: &'a filament_contract_model::CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<Option<&'a CheckedNodeId>, BuildError> {
        match self {
            Self::Diagnostic(caller) => caller
                .structural_key(package, id)
                .map_err(|_| BuildError::Preparation),
            Self::Native(_) => package
                .structural_key_with_budget(
                    id,
                    &mut super::body::FundedTraversal(self),
                    native_locus(),
                )
                .map_err(|original| match original {
                    filament_contract_model::CheckedNodeComparisonError::Budget(original) => {
                        original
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

    pub(in crate::reader_protocol_projection) fn object_fields<'a>(
        self,
        package: &'a filament_contract_model::CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<filament_contract_model::CheckedBorrowedModelObjectFields<'a>, BuildError> {
        match self {
            Self::Diagnostic(caller) => caller
                .object_fields(package, id)
                .map_err(|_| BuildError::Preparation),
            Self::Native(_) => package
                .model_object_fields_with_budget(
                    id,
                    &mut super::body::FundedTraversal(self),
                    native_locus(),
                )
                .map_err(|original| field_error(self, original)),
        }
    }

    pub(in crate::reader_protocol_projection) fn record_fields<'a>(
        self,
        package: &'a filament_contract_model::CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<filament_contract_model::CheckedBorrowedModelRecordFields<'a>, BuildError> {
        match self {
            Self::Diagnostic(caller) => caller
                .record_fields(package, id)
                .map_err(|_| BuildError::Preparation),
            Self::Native(_) => package
                .model_record_fields_with_budget(
                    id,
                    &mut super::body::FundedTraversal(self),
                    native_locus(),
                )
                .map_err(|original| field_error(self, original)),
        }
    }

    pub(in crate::reader_protocol_projection) fn member_type<'a>(
        self,
        reader: filament_contract_model::CheckedMemberTypeReader<'a>,
    ) -> Result<filament_contract_model::CheckedMemberTypeView<'a>, BuildError> {
        match self {
            Self::Diagnostic(caller) => caller
                .member_type(reader)
                .map_err(|_| BuildError::Preparation),
            Self::Native(_) => reader.read(&mut super::body::FundedTraversal(self), native_locus()),
        }
    }
    pub(in crate::reader_protocol_projection) fn overflow(self) -> BuildError {
        self.codec_failure(crate::wire_id::WireGraphPreparationError::SizeOverflow)
    }
    pub(in crate::reader_protocol_projection) fn admit_integer_copy(
        self,
        value: &filament_exact::Integer,
    ) -> Result<(), BuildError> {
        match self {
            Self::Diagnostic(caller) => caller
                .admit_integer_copy(value)
                .map_err(|_| BuildError::Preparation),
            Self::Native(native) => native.admit_integer_copy(value).map_err(BuildError::from),
        }
    }
    pub(in crate::reader_protocol_projection) fn admit_unit_copy(
        self,
        value: &filament_exact::UnitId,
    ) -> Result<(), BuildError> {
        match self {
            Self::Diagnostic(caller) => caller
                .admit_unit_copy(value)
                .map_err(|_| BuildError::Preparation),
            Self::Native(native) => native.admit_unit_copy(value).map_err(BuildError::from),
        }
    }
    pub(in crate::reader_protocol_projection) fn admit_key_copy(
        self,
        value: &filament_exact::NodeKey,
    ) -> Result<(), BuildError> {
        match self {
            Self::Diagnostic(caller) => caller
                .admit_key_copy(value)
                .map_err(|_| BuildError::Preparation),
            Self::Native(native) => native.admit_key_copy(value).map_err(BuildError::from),
        }
    }
    pub(in crate::reader_protocol_projection) fn retain_key_input(
        self,
        value: &filament_exact::NodeKey,
    ) -> Result<(), BuildError> {
        match self {
            Self::Diagnostic(caller) => caller
                .retain_key_input(value)
                .map_err(|_| BuildError::Preparation),
            Self::Native(native) => native.work(0).map_err(BuildError::from),
        }
    }
    pub(in crate::reader_protocol_projection) fn admit_key_index(
        self,
        value: &filament_exact::NodeKey,
        count: usize,
    ) -> Result<(), BuildError> {
        match self {
            Self::Diagnostic(caller) => caller
                .admit_key_index(value, count)
                .map_err(|_| BuildError::Preparation),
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
    pub(in crate::reader_protocol_projection) fn copy_unit(
        self,
        value: &filament_exact::UnitId,
    ) -> Result<filament_exact::UnitId, BuildError> {
        match self {
            Self::Diagnostic(caller) => {
                caller.copy_unit(value).map_err(|_| BuildError::Preparation)
            }
            Self::Native(native) => native.copy_unit(value).map_err(BuildError::from),
        }
    }
    pub(in crate::reader_protocol_projection) fn storage(
        self,
        bytes: usize,
    ) -> Result<(), BuildError> {
        match self {
            Self::Diagnostic(caller) => caller.storage(bytes).map_err(|_| BuildError::Preparation),
            Self::Native(native) => native.storage(1, bytes).map_err(BuildError::from),
        }
    }

    pub(in crate::reader_protocol_projection) fn permit(
        self,
        bytes: usize,
    ) -> Result<(), BuildError> {
        match self {
            Self::Diagnostic(caller) => caller
                .permit_allocation(bytes)
                .map_err(|_| BuildError::Preparation),
            Self::Native(native) => native.permit(bytes).map_err(BuildError::from),
        }
    }

    pub(in crate::reader_protocol_projection) fn allocation(
        self,
        result: Result<(), std::collections::TryReserveError>,
    ) -> Result<(), BuildError> {
        match self {
            Self::Diagnostic(caller) => caller
                .allocation(result)
                .map_err(|_| BuildError::Preparation),
            Self::Native(native) => native.allocation(result).map_err(BuildError::from),
        }
    }

    pub(in crate::reader_protocol_projection) fn copy_key(
        self,
        key: &filament_exact::NodeKey,
    ) -> Result<filament_exact::NodeKey, BuildError> {
        match self {
            Self::Diagnostic(caller) => caller.copy_key(key).map_err(|_| BuildError::Preparation),
            Self::Native(native) => native.copy_node(key).map_err(BuildError::from),
        }
    }

    pub(in crate::reader_protocol_projection) fn compare_keys(
        self,
        left: &filament_exact::NodeKey,
        right: &filament_exact::NodeKey,
    ) -> Result<std::cmp::Ordering, BuildError> {
        match self {
            Self::Diagnostic(caller) => caller
                .compare_keys(left, right)
                .map_err(|_| BuildError::Preparation),
            Self::Native(native) => native.compare_keys(left, right).map_err(BuildError::from),
        }
    }

    pub(in crate::reader_protocol_projection) fn text(
        self,
        value: &str,
    ) -> Result<String, BuildError> {
        if let Self::Diagnostic(caller) = self {
            return caller.text(value).map_err(|_| BuildError::Preparation);
        }
        self.work(value.len())?;
        self.storage(value.len())?;
        self.permit(value.len())?;
        let mut result = String::new();
        self.allocation(result.try_reserve_exact(value.len()))?;
        result.push_str(value);
        Ok(result)
    }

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
    pub(in crate::reader_protocol_projection) fn work(
        self,
        units: usize,
    ) -> Result<(), BuildError> {
        match self {
            Self::Diagnostic(caller) => caller
                .work(units)
                .map_err(|AdmissionStopped| BuildError::Preparation),
            Self::Native(native) => native.work(units).map_err(BuildError::from),
        }
    }

    pub(in crate::reader_protocol_projection) fn compare(
        self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> Result<std::cmp::Ordering, BuildError> {
        match self {
            Self::Diagnostic(caller) => caller
                .compare_ids(left, right)
                .map_err(|AdmissionStopped| BuildError::Preparation),
            Self::Native(native) => native.compare_ids(left, right).map_err(BuildError::from),
        }
    }

    pub(in crate::reader_protocol_projection) fn copy_id(
        self,
        original: &CheckedNodeId,
    ) -> Result<CheckedNodeId, BuildError> {
        match self {
            Self::Diagnostic(caller) => caller
                .copy_id(original)
                .map_err(|AdmissionStopped| BuildError::Preparation),
            Self::Native(native) => native.copy_id(original).map_err(BuildError::from),
        }
    }

    pub(in crate::reader_protocol_projection) fn room<T>(
        self,
        values: &mut Vec<T>,
    ) -> Result<(), BuildError> {
        match self {
            Self::Diagnostic(caller) => {
                caller
                    .storage(std::mem::size_of::<T>())
                    .map_err(|AdmissionStopped| BuildError::Preparation)?;
                caller
                    .allocation(values.try_reserve_exact(1))
                    .map_err(|AdmissionStopped| BuildError::Preparation)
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

    pub(in crate::reader_protocol_projection) fn table_room<T>(
        self,
        values: &mut Vec<T>,
    ) -> Result<(), BuildError> {
        match self {
            Self::Diagnostic(caller) => {
                caller.storage(256).map_err(|_| BuildError::Preparation)?;
                caller
                    .allocation(values.try_reserve_exact(1))
                    .map_err(|_| BuildError::Preparation)
            }
            Self::Native(_) => self.room(values),
        }
    }
}
