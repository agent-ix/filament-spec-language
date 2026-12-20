// SPDX-License-Identifier: AGPL-3.0-or-later
//! Kernel operations under limits no fixture reaches. The wrappers carry the
//! names of the operations they call, so a test names a bound or a cancel
//! handle only when it is about one; a `Stop` here is a broken fixture.

use filament_checked::model::domain_package::DomainPackageRef;
use filament_checked::model::operation::OperationDeclaration;
use filament_exact::{
    Bounds, Cancel, CardinalityBound, CollectionKind, CollectionType, Decimal, EnumMember, Integer,
    IntegerInterval, NodeKey, PathSegment, Rational, Stop, StorageBox, StorageBudget, StorageClass,
    ValueLimits, ValueType, VariantId,
};
use filament_semantic_value::declaration::TypeEnvironment;
use fsl_foundation::selection::ModelSelection;
use fsl_semantics::check::{AssemblyLimits, AssemblyRefusal, PackageDeclarations};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::domain_package::DomainPackage;
use fsl_semantics::model::intake::{
    ModelPackageDocument, ModelPackageInput, SelectedModels, UnitIntakeRefusal,
};
use fsl_semantics::model::normalize::{ModelRefusal, NormalizeOutcome};

const UNREACHED: u64 = u64::MAX;

/// Value limits no fixture reaches, with a fresh cancellation handle.
pub(crate) fn bounds() -> Bounds {
    Bounds::new(
        ValueLimits {
            integer_bits: UNREACHED,
            decimal_digits: UNREACHED,
            scale_expansion: UNREACHED,
            text_input_bytes: UNREACHED,
            text_scalars: UNREACHED,
            normalized_scalars: UNREACHED,
            unit_edges: UNREACHED,
            value_occurrences: UNREACHED,
        },
        Cancel::new(),
    )
}

/// A live-byte owner no fixture fills.
pub(crate) fn storage() -> StorageBudget {
    StorageBudget::new(StorageClass::Builder, 1 << 30)
}

/// The value a fixture builds under the roomy limits.
pub(crate) fn built<T>(result: Result<T, Stop>) -> T {
    result.expect("the roomy test limits stop nothing")
}

pub(crate) fn node_key(
    package: impl Into<String>,
    path: Vec<PathSegment>,
    ordinal: u64,
) -> Result<NodeKey, Stop> {
    NodeKey::construct(package.into(), path, ordinal, &bounds(), &storage())
}

pub(crate) fn interval(lower: Integer, upper: Integer) -> Result<IntegerInterval, Stop> {
    IntegerInterval::construct(lower, upper, &bounds(), &storage())
}

pub(crate) fn rational(numerator: Integer, denominator: Integer) -> Result<Rational, Stop> {
    Rational::from_parts(&numerator, &denominator, &bounds(), &storage())
}

pub(crate) fn whole(value: Integer) -> Rational {
    built(rational(value, Integer::one()))
}

pub(crate) fn option_type(payload: ValueType) -> ValueType {
    built(ValueType::option(payload, &bounds(), &storage()))
}

pub(crate) fn collection_type(
    kind: CollectionKind,
    element: ValueType,
    bound: Option<CardinalityBound>,
) -> ValueType {
    built(ValueType::collection(
        CollectionType::new(kind, element, bound),
        &bounds(),
        &storage(),
    ))
}

pub(crate) fn admit_unit(
    selections: &[ModelSelection],
    packages: &ModelPackageInput,
    limits: ModelNormalizationLimits,
) -> Result<SelectedModels, Box<UnitIntakeRefusal>> {
    fsl_semantics::model::intake::admit_unit(selections, packages, limits, &bounds(), &storage())
        .map_err(Box::new)
}

pub(crate) fn assemble(
    source: fsl_foundation::source::provenance::RawSourceRef,
    package_name: String,
    unit: fsl_forms::ParsedUnit,
    models: impl Into<SelectedModels>,
    imports: Vec<fsl_semantics::check::AdmittedImport>,
) -> Result<PackageDeclarations, AssemblyRefusal> {
    PackageDeclarations::assemble(
        source,
        package_name,
        unit,
        models,
        imports,
        &bounds(),
        &storage(),
    )
}

pub(crate) fn assemble_units(
    package_name: String,
    units: Vec<(
        fsl_foundation::source::provenance::RawSourceRef,
        fsl_forms::ParsedUnit,
    )>,
    models: impl Into<SelectedModels>,
    imports: Vec<fsl_semantics::check::AdmittedImport>,
    limits: AssemblyLimits,
) -> Result<PackageDeclarations, AssemblyRefusal> {
    PackageDeclarations::assemble_units(
        package_name,
        units,
        models,
        imports,
        limits,
        &bounds(),
        &storage(),
    )
}

pub(crate) fn normalize_with_meter(
    domain_package: &DomainPackage,
    limits: ModelNormalizationLimits,
) -> (
    NormalizeOutcome,
    fsl_semantics::model::accounting::NormalizationMeter,
) {
    fsl_semantics::model::normalize::normalize_with_meter(
        domain_package,
        limits,
        &bounds(),
        &storage(),
    )
}

pub(crate) fn read_domain_package(
    selection: DomainPackageRef,
    document: &ModelPackageDocument,
) -> Result<DomainPackage, Vec<ModelRefusal>> {
    built(fsl_semantics::model::intake::read_domain_package(
        selection,
        document,
        &bounds(),
        &storage(),
    ))
}

pub(crate) fn admit_units(
    selections_by_unit: &[&[ModelSelection]],
    packages: &ModelPackageInput,
    limits: ModelNormalizationLimits,
) -> Result<SelectedModels, Box<UnitIntakeRefusal>> {
    fsl_semantics::model::intake::admit_units(
        selections_by_unit,
        packages,
        limits,
        &bounds(),
        &storage(),
    )
    .map_err(Box::new)
}

pub(crate) fn variant_id(owner: NodeKey, case: impl Into<String>) -> Result<VariantId, Stop> {
    VariantId::construct(owner, case.into(), &bounds(), &storage())
}

pub(crate) fn enum_member(variant: VariantId, rank: u32) -> EnumMember {
    built(EnumMember::construct(variant, rank, &bounds(), &storage()))
}

pub(crate) fn decimal(coefficient: Integer, scale: u32) -> Decimal {
    built(Decimal::from_coefficient(
        coefficient,
        scale,
        &bounds(),
        &storage(),
    ))
}

/// The canonical decimal spelling of an integer.
pub(crate) fn integer_text(value: &Integer) -> String {
    built(value.to_decimal_text(&bounds(), &storage())).to_string()
}

/// The integer a canonical decimal spelling names.
pub(crate) fn parse_integer(text: &str) -> Integer {
    built(Integer::parse_canonical(text, &bounds(), &storage()))
}

/// A rational spelled `numerator/denominator`.
pub(crate) fn rational_text(value: &Rational) -> String {
    format!(
        "{}/{}",
        integer_text(value.numerator()),
        integer_text(value.denominator())
    )
}

/// A shared payload admitted under the roomy limits.
pub(crate) fn boxed<T>(value: T) -> StorageBox<T> {
    built(StorageBox::admitted(value, &bounds(), &storage()))
}

/// A checked type copied under the roomy limits.
pub(crate) fn type_copy(value_type: &ValueType) -> ValueType {
    built(value_type.checked_copy(&bounds(), &storage()))
}

/// An admitted type environment copied under the roomy limits.
pub(crate) fn environment_copy(types: &TypeEnvironment) -> TypeEnvironment {
    built(types.checked_copy(&bounds(), &storage()))
}

/// An admitted operation declaration copied under the roomy limits.
pub(crate) fn operation_copy(declaration: &OperationDeclaration) -> OperationDeclaration {
    built(declaration.checked_copy(&bounds(), &storage()))
}
