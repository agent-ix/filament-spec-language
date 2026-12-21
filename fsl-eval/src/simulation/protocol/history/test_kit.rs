// SPDX-License-Identifier: AGPL-3.0-or-later
//! The bounds and storage owner the history fixtures build under outside a
//! route: value limits no fixture reaches and a builder owner no fixture fills.
//! The wrappers carry the names of the setup operations they call, so a test
//! names a bound only when it is about one.

use filament_exact::{Bounds, StorageBudget, StorageClass};
use fsl_semantics::check::{AssemblyRefusal, PackageDeclarations};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::{ModelPackageInput, SelectedModels, UnitIntakeRefusal};

/// Fixture bounds over the test route's limits and a 4 GiB builder owner.
pub(crate) fn kit() -> (Bounds, StorageBudget) {
    (
        crate::simulation::test_route::bounds(),
        StorageBudget::new(StorageClass::Builder, 1 << 32),
    )
}

/// The model packages `documents` name, read under [`kit`].
pub(crate) fn package_input<'a>(
    documents: impl IntoIterator<Item = &'a [u8]>,
) -> Result<
    ModelPackageInput,
    Box<fsl_model_intake::ReadFailure<fsl_semantics::model::normalize::ModelRefusal>>,
> {
    let (bounds, storage) = kit();
    fsl_model_intake::package_input(documents, &bounds, &storage).map_err(Box::new)
}

/// A unit's model selections admitted over `packages` under [`kit`].
pub(crate) fn admit_unit(
    selections: &[fsl_foundation::selection::ModelSelection],
    packages: &ModelPackageInput,
    limits: ModelNormalizationLimits,
) -> Result<SelectedModels, Box<UnitIntakeRefusal>> {
    let (bounds, storage) = kit();
    fsl_semantics::model::intake::admit_unit(selections, packages, limits, &bounds, &storage)
        .map_err(Box::new)
}

/// A unit's declarations assembled under [`kit`].
pub(crate) fn assemble(
    source: fsl_foundation::source::provenance::RawSourceRef,
    package_name: String,
    unit: fsl_forms::ParsedUnit,
    models: impl Into<SelectedModels>,
    imports: Vec<fsl_semantics::check::AdmittedImport>,
) -> Result<PackageDeclarations, AssemblyRefusal> {
    let (bounds, storage) = kit();
    PackageDeclarations::assemble(
        source,
        package_name,
        unit,
        models,
        imports,
        &bounds,
        &storage,
    )
}

/// The top-level effective identity of the declaration `node` of `package`,
/// built under [`kit`].
pub(crate) fn effective_id(package: &str, node: &str) -> filament_exact::EffectiveId {
    let (bounds, storage) = kit();
    let original = filament_exact::OriginalDeclarationKey::construct(
        package.to_owned(),
        node.to_owned(),
        &bounds,
        &storage,
    )
    .expect("a fixture declaration key fits the fixture bounds");
    filament_exact::EffectiveId::construct(None, original, &bounds, &storage)
        .expect("a fixture effective identity fits the fixture bounds")
}

/// The `String` value `text`, built under [`kit`].
pub(crate) fn string(text: &str) -> filament_exact::Value {
    let (bounds, storage) = kit();
    filament_exact::Value::string(text, &bounds, &storage)
        .expect("a fixture string fits the fixture bounds")
}

/// The `Bytes` value `bytes`, built under [`kit`].
pub(crate) fn bytes(bytes: &[u8]) -> filament_exact::Value {
    let (bounds, storage) = kit();
    filament_exact::Value::bytes(bytes, &bounds, &storage)
        .expect("fixture bytes fit the fixture bounds")
}

/// The decimal `coefficient` scaled by `scale`, built under [`kit`].
pub(crate) fn decimal(coefficient: i64, scale: u32) -> filament_exact::Decimal {
    let (bounds, storage) = kit();
    filament_exact::Decimal::from_coefficient(
        filament_exact::Integer::from(coefficient),
        scale,
        &bounds,
        &storage,
    )
    .expect("a fixture decimal fits the fixture bounds")
}

/// The text payload `text` with its source `spelling`, built under [`kit`].
pub(crate) fn text_payload(
    text: &str,
    spelling: Option<&str>,
) -> filament_exact::StorageBox<filament_exact::TextPayload> {
    let (bounds, storage) = kit();
    filament_exact::TextPayload::construct(text, spelling, &bounds, &storage)
        .expect("a fixture text payload fits the fixture bounds")
}

/// The population identity of `key`, built under [`kit`].
pub(crate) fn population_node_key(
    key: &filament_checked::key::DeclarationKey,
) -> Result<filament_exact::NodeKey, filament_exact::Stop> {
    let (bounds, storage) = kit();
    fsl_semantics::model::key::population_node_key(key, &bounds, &storage)
}

/// The node identity of `path` in `package`, built under [`kit`].
pub(crate) fn node_key(
    package: &str,
    path: Vec<filament_exact::PathSegment>,
    ordinal: u64,
) -> filament_exact::NodeKey {
    let (bounds, storage) = kit();
    filament_exact::NodeKey::construct(package.to_owned(), path, ordinal, &bounds, &storage)
        .expect("a fixture node identity fits the fixture bounds")
}

/// The population value of `node`, built under [`kit`].
pub(crate) fn population(node: filament_exact::NodeKey) -> filament_exact::Value {
    let (bounds, storage) = kit();
    filament_exact::Value::Population(
        filament_exact::PopulationId::construct(node, &bounds, &storage)
            .expect("a fixture population fits the fixture bounds"),
    )
}

/// The type `Option<payload>`, built under [`kit`].
pub(crate) fn option_type(payload: filament_exact::ValueType) -> filament_exact::ValueType {
    let (bounds, storage) = kit();
    filament_exact::ValueType::option(payload, &bounds, &storage)
        .expect("a fixture option type fits the fixture bounds")
}

/// The universe rooted at `root_type`, built under [`kit`].
pub(crate) fn universe(root_type: filament_exact::NodeKey) -> filament_exact::UniverseId {
    let (bounds, storage) = kit();
    filament_exact::UniverseId::construct(root_type, &bounds, &storage)
        .expect("a fixture universe fits the fixture bounds")
}

/// A bounded copy of the proof bounds `bounds_in`, built under [`kit`].
pub(crate) fn proof_bounds(
    bounds_in: &[fsl_foundation::bound::ProofBound],
) -> Vec<fsl_foundation::bound::ProofBound> {
    let (bounds, storage) = kit();
    bounds_in
        .iter()
        .map(|bound| {
            bound
                .checked_copy(&bounds, &storage)
                .expect("a fixture proof bound copies under the fixture bounds")
        })
        .collect()
}

/// `value` in a shared storage box, admitted under [`kit`].
pub(crate) fn boxed<T>(value: T) -> filament_exact::StorageBox<T> {
    let (bounds, storage) = kit();
    filament_exact::StorageBox::admitted(value, &bounds, &storage)
        .expect("a fixture box fits the fixture bounds")
}

/// The smallest retained-byte grant at which `completes` holds, found by
/// halving the byte range. One grant bounds both the owner's retention ledger
/// and its live workspace, so this is a production's exact storage bound.
pub(crate) fn least_grant(mut completes: impl FnMut(u64) -> bool) -> u64 {
    let (mut refused, mut admitted) = (0, 1_u64 << 27);
    assert!(completes(admitted), "a roomy grant completes");
    assert!(!completes(refused), "an empty grant is refused");
    while admitted - refused > 1 {
        let middle = refused + (admitted - refused) / 2;
        if completes(middle) {
            admitted = middle;
        } else {
            refused = middle;
        }
    }
    admitted
}

/// Whether `stop` is the storage denial of the grant `bound`, from the
/// retention ledger or from the live workspace.
pub(crate) fn is_storage_denial(stop: &fsl_foundation::budget::BudgetStop, bound: u64) -> bool {
    use fsl_foundation::budget::BudgetStop;
    match stop {
        BudgetStop::Limit(limit) => {
            limit.setting() == fsl_foundation::Setting::AnalysisRetainedBytes
                && limit.configured_bound() == bound
        }
        BudgetStop::Kernel(filament_exact::Stop::Physical(
            filament_exact::PhysicalStop::WorkspaceLimit { bound: limit, .. },
        )) => *limit == bound,
        _ => false,
    }
}
