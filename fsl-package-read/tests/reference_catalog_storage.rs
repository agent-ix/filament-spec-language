// SPDX-License-Identifier: AGPL-3.0-or-later
//! The reference catalog keeps the storage lease for every byte it retains.

use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass, ValueLimits};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_package_base::CheckedPackage;
use fsl_package_read::reference_catalog::ReferenceCatalog;
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::intake::{admit_unit, SelectedModels};
use ix_trace_rs::trace;

#[path = "../../examples/config-version/spine_unit.rs"]
#[allow(dead_code, reason = "this test uses part of the shared fixture")]
mod config_version;

const fn value_limits() -> ValueLimits {
    ValueLimits {
        integer_bits: 65_536,
        decimal_digits: 65_536,
        scale_expansion: 65_536,
        text_input_bytes: 1_048_576,
        text_scalars: 1_048_576,
        normalized_scalars: 18_874_368,
        unit_edges: 65_536,
        value_occurrences: 1_000_000,
    }
}

fn admitted_models(
    unit: &fsl_forms::ParsedUnit,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> SelectedModels {
    admit_unit(
        &unit.selections().models,
        packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        bounds,
        storage,
    )
    .expect("the ConfigVersion model admits")
}

fn checked_call_fixture() -> (CheckedPackage, SelectedModels) {
    let text = config_version::unit_text();
    let bounds = Bounds::new(value_limits(), Cancel::new());
    let storage = StorageBudget::new(StorageClass::Builder, 1 << 24);
    let packages = fsl_model_intake::package_input(
        [config_version::DOMAIN_PACKAGE.as_bytes()],
        &bounds,
        &storage,
    )
    .unwrap();
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("agent-ix", "test:reference-catalog-storage"),
        "program.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the source parses");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let raw = parsed.source().reference().clone();
    let unit = fsl_forms::build_unit(&parsed).expect("the source builds");
    let call_models = admitted_models(&unit, &packages, &bounds, &storage);
    let package_models = admitted_models(&unit, &packages, &bounds, &storage);
    let graph = PackageDeclarations::assemble(
        raw,
        "reference-catalog-storage".to_owned(),
        unit,
        package_models,
        Vec::new(),
        &bounds,
        &storage,
    )
    .expect("the source assembles")
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_semantics::check::test_support::ZeroRewardEvaluator,
    )
    .unwrap_or_else(|refusal| panic!("the unit checks: {refusal:?}"));
    (CheckedPackage::link(graph), call_models)
}

#[test]
#[trace("FR-255-AC-8")]
fn catalog_holds_its_storage_lease_until_it_drops() {
    let (package, models) = checked_call_fixture();
    let bounds = Bounds::new(value_limits(), Cancel::new());
    let storage = StorageBudget::new(StorageClass::Retained, 1 << 20);

    let catalog = ReferenceCatalog::from_checked_call(&package, &models, &bounds, &storage)
        .expect("the catalog admits under a generous budget");
    let retained = catalog.declarations().len();
    assert!(retained > 0, "the fixture retains at least one declaration");
    let charged = u64::try_from(std::mem::size_of_val(catalog.declarations())).unwrap();
    assert!(
        storage.live() >= charged,
        "the live catalog holds {} bytes in the budget, below the {charged} it retains",
        storage.live()
    );

    drop(catalog);
    assert_eq!(
        storage.live(),
        0,
        "dropping the catalog releases every byte"
    );
}

#[test]
#[trace("FR-255-AC-8")]
fn catalog_admission_is_bounded_by_the_bytes_it_holds() {
    let (package, models) = checked_call_fixture();
    let bounds = Bounds::new(value_limits(), Cancel::new());
    let held = StorageBudget::new(StorageClass::Retained, 1 << 20);
    let catalog = ReferenceCatalog::from_checked_call(&package, &models, &bounds, &held)
        .expect("the catalog admits under a generous budget");
    let bytes = held.live();
    assert!(bytes > 0, "the catalog holds the bytes it retains");
    drop(catalog);

    let exact = StorageBudget::new(StorageClass::Retained, bytes);
    let catalog = ReferenceCatalog::from_checked_call(&package, &models, &bounds, &exact)
        .expect("a bound equal to the held bytes admits");
    assert_eq!(exact.live(), bytes);
    drop(catalog);

    let short = StorageBudget::new(StorageClass::Retained, bytes - 1);
    let failure = match ReferenceCatalog::from_checked_call(&package, &models, &bounds, &short) {
        Err(failure) => failure,
        Ok(_) => panic!("a bound one byte below the held bytes denies"),
    };
    assert!(
        matches!(
            &failure,
            fsl_package_read::reference_catalog::ReferenceCatalogError::Denied(
                filament_exact::Stop::Physical(
                    filament_exact::PhysicalStop::WorkspaceLimit { bound, .. }
                )
            ) if *bound == bytes - 1
        ),
        "the catalog returns the original storage-bound Stop: {failure:?}"
    );
    assert_eq!(short.live(), 0, "a denied catalog retains nothing");
}
