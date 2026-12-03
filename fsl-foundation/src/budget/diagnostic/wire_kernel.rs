// SPDX-License-Identifier: AGPL-3.0-or-later
//! Typed Serde adapters over the original kernel diagnostic payloads.

use ix_trace_rs::implements;

use filament_exact::{CheckedInvariantCause, ConstructionCause};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct KernelInvariant(pub CheckedInvariantCause);

impl Serialize for KernelInvariant {
    #[implements("FSpec-FR-331-AC-80")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        CheckedInvariantWire::serialize(&self.0, serializer)
    }
}

impl<'de> Deserialize<'de> for KernelInvariant {
    #[implements("FSpec-FR-331-AC-80")]
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        CheckedInvariantWire::deserialize(decoder).map(Self)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct KernelConstruction(pub ConstructionCause);

impl Serialize for KernelConstruction {
    #[implements("FSpec-FR-331-AC-80")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        ConstructionWire::serialize(&self.0, serializer)
    }
}

impl<'de> Deserialize<'de> for KernelConstruction {
    #[implements("FSpec-FR-331-AC-80")]
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        ConstructionWire::deserialize(decoder).map(Self)
    }
}

#[derive(Serialize, Deserialize)]
#[serde(
    remote = "filament_exact::CheckedInvariantCause",
    tag = "kind",
    rename_all = "kebab-case",
    deny_unknown_fields
)]
enum CheckedInvariantWire {
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    NativeIntegerCapacityBreach,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    CollectionElementNotAdmitted,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    DeferredResultNotAdmitted,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    CanonicalKeyUnavailable,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    BoundedDivisionExpected,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    CollectionKindMismatch,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    PopulationPair,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    ValueKindMismatch,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    UnknownCheckedFunction,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    ForeignCheckedExpression,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    MeterBorrowConflict,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    PackageReentry,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    EqualityScheduleMismatch,
    ScheduledComparisonRefused {
        #[serde(with = "ill_typed")]
        cause: filament_exact::IllTypedCause,
    },
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    EqualityOperandSourceNotAdmitted,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    EqualityOperandNonIntegralDecimal,
    EqualityQuantityConversionRejected {
        #[serde(with = "ill_typed")]
        cause: filament_exact::IllTypedCause,
    },
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    EqualityQuantityNonExactPlacement,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    EqualityConversionShapeMismatch,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    EqualityOperandTargetNotAdmitted,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    EqualityUnitUnresolved,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    EqualityEnumVariantUnresolved,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    ExpectedIntegerPlacement,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    GeneratedArgumentShapeMismatch,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    GeneratedOperandKindUnsupported,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    GeneratedUnexpectedOutcome,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    GeneratedIntervalInvalid,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    GeneratedEnvironmentRejected,
    GeneratedTypeCheckRejected {
        #[serde(with = "ill_typed")]
        cause: filament_exact::IllTypedCause,
    },
    GeneratedEqualityCheckRejected {
        #[serde(with = "ill_typed")]
        cause: filament_exact::IllTypedCause,
    },
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    GeneratedDescriptorReconstructionFailed,
}

#[derive(Serialize, Deserialize)]
#[serde(remote = "filament_exact::IllTypedCause", rename_all = "kebab-case")]
enum IllTypedWire {
    DistinctTextProfiles,
    DistinctEnumDeclarations,
    UnorderedEnumOrdering,
    IncompatibleDimensions,
    AffineUnitArithmetic,
    DistinctUnits,
    MalformedDecimalType,
    MalformedBoundedQuantityType,
    DistinctIeeeWidths,
    IeeeWithExactOperand,
    IeeeToNonRationalExact,
    TypeMismatch,
    OperatorIneligible,
    AmbiguousLiteral,
}

#[derive(Serialize, Deserialize)]
#[serde(
    remote = "filament_exact::ConstructionCause",
    tag = "construction",
    rename_all = "kebab-case",
    deny_unknown_fields
)]
enum ConstructionWire {
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    MissingField,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    UndeclaredField,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    DuplicateField,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    NullForRequiredField,
    WrongArity {
        #[serde(with = "usize_string")]
        declared: usize,
        #[serde(with = "usize_string")]
        supplied: usize,
    },
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    TypeMismatch,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    MissingAdmissionAuthority,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    DuplicateMember,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    UuidNoncanonical,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    PlaceIdNoncanonical,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    TimestampNoncanonical,
    #[serde(deserialize_with = "crate::serde_object::deserialize_empty_object")]
    TimestampOutOfDomain,
}

mod usize_string {
    use crate::scalar_wire::U64String;
    use ix_trace_rs::implements;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    #[implements("FSpec-FR-331-AC-80")]
    pub(super) fn serialize<S: Serializer>(
        value: &usize,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        U64String(u64::try_from(*value).map_err(serde::ser::Error::custom)?).serialize(serializer)
    }

    #[implements("FSpec-FR-331-AC-80")]
    pub(super) fn deserialize<'de, D: Deserializer<'de>>(decoder: D) -> Result<usize, D::Error> {
        usize::try_from(U64String::deserialize(decoder)?.0).map_err(serde::de::Error::custom)
    }
}

mod ill_typed {
    use ix_trace_rs::implements;
    use serde::{Deserialize, Deserializer, Serializer};
    #[implements("FSpec-FR-331-AC-80")]
    pub(super) fn serialize<S: Serializer>(
        value: &filament_exact::IllTypedCause,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        super::IllTypedWire::serialize(value, serializer)
    }
    #[implements("FSpec-FR-331-AC-80")]
    pub(super) fn deserialize<'de, D: Deserializer<'de>>(
        decoder: D,
    ) -> Result<filament_exact::IllTypedCause, D::Error> {
        let text = alloc::string::String::deserialize(decoder)?;
        super::IllTypedWire::deserialize(serde::de::value::StrDeserializer::<D::Error>::new(&text))
    }
}
