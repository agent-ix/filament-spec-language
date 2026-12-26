// SPDX-License-Identifier: AGPL-3.0-or-later
//! Values of source declarations, shared by split integration test binaries.

use filament_exact::Value;
use fsl_package::CheckedPackage;
use fsl_replay_base::test_support::prelude::FixtureContext;

/// The value of `case` of the source `enum Color` that `package` declares.
pub(crate) fn source_color(package: &CheckedPackage, case: &str) -> Value {
    let shape = package
        .checker_record()
        .scope()
        .enums()
        .iter()
        .find(|binding| binding.name == "Color")
        .expect("the unit declares Color")
        .shape();
    let (rank, variant) = shape
        .variants()
        .enumerate()
        .find(|(_, variant)| variant.case() == case)
        .expect("a case of Color");
    let fixture = FixtureContext::new();
    let variant = filament_exact::VariantId::construct(
        variant.owner().clone(),
        variant.case().to_owned(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the declared variant fits fixture bounds");
    Value::Enum(
        filament_exact::EnumMember::construct(
            variant,
            u32::try_from(rank).expect("the enum has a small finite domain"),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the declared enum member fits fixture bounds"),
    )
}
