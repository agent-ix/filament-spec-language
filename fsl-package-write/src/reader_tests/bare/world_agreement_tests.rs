// SPDX-License-Identifier: AGPL-3.0-or-later
//! Building a bare package's world refuses two definitions of one unit node
//! key that disagree. The views are attached directly, below the checks the
//! dependency join makes on names.

use super::{BarePackage, BareSupply};
use crate::bare_slot::BareSelectionFailure;
use crate::bare_world::BareWorld;
use crate::protocol_selection::SlotSelectionFailure;
use filament_contract_model::CheckedPackageV2;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_semantics::check::PackageDeclarations;
use ix_trace_rs::trace;

struct Owner {
    package: CheckedPackageV2,
    identities: crate::ReadIdentityRows,
    equality: crate::ReadEqualityRows,
}

/// The package `name`, whose unit `ms` is `1/divisor` of a second.
fn owner(name: &str, divisor: u32) -> Owner {
    declaring(name, divisor, "/")
}

/// [`owner`], whose derived dimension `Rate` is `Length {operator} Time`.
fn declaring(name: &str, divisor: u32, operator: &str) -> Owner {
    admitted(
        name,
        &format!(
            "dimension Time;\ndimension Length;\ndimension Rate = Length {operator} Time;\nunit s : Time = rational(1, 1);\nunit m : Length = rational(1, 1);\nunit r : Rate = rational(1, 1);\nunit ms : Time = rational(1, {divisor}) * s;\n\
             function in_ms_is_3000 using v(): Boolean pure {{ convert<Quantity<ms>>(3 s) = 3000 ms }}\n"
        ),
    )
}

/// The package `name`, whose dimension equivalence makes `1 sec` equal
/// `{ratio} s`.
fn equivalent(name: &str, ratio: u32) -> Owner {
    admitted(
        name,
        &format!(
            "dimension Time;\ndimension Period;\nunit s : Time = rational(1, 1);\n\
             unit sec : Period = rational(1, 1);\ndimension Period ~ Time by 1 sec = {ratio} s;\n"
        ),
    )
}

/// The package `name` of `declarations`, emitted and admitted with its witnesses.
fn admitted(name: &str, declarations: &str) -> Owner {
    admitted_in("filament.value.complete/v1", name, declarations)
}

/// The package `name` of `declarations` under `profile`, emitted and admitted
/// with its witnesses.
fn admitted_in(profile: &str, name: &str, declarations: &str) -> Owner {
    let (bounds, storage) = crate::emit::tests::execution();
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"{profile}\";\n{declarations}"
    );
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("fixture", name),
        "unit.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the source parses");
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        name.to_owned(),
        fsl_forms::build_unit(&parsed).expect("the unit forms"),
        Vec::new(),
        Vec::new(),
        &bounds,
        &storage,
    )
    .expect("the unit assembles");
    let checked = crate::CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .expect("the unit checks"),
    );
    let emission = crate::emit(
        &checked,
        &crate::EmitRequest::new(crate::EmitLimits::fixture()),
    )
    .expect("the declarations emit");
    let package = crate::package_admission::admit_checked_package(
        emission.package().bytes(),
        &std::collections::BTreeMap::<String, Vec<u8>>::new(),
        crate::V2ReadLimits::fixture(),
    )
    .expect("the emission admits");
    let identities =
        crate::emit::identity_rows::identity_rows(&emission, &package, &bounds, &storage)
            .expect("identity rows");
    let equality =
        crate::emit::equality_reader::equality_witness(&emission, &package, &bounds, &storage)
            .expect("equality rows");
    Owner {
        package,
        identities,
        equality,
    }
}

fn joined(owner: &Owner) -> BarePackage<'_> {
    let (bounds, storage) = crate::emit::tests::execution();
    BarePackage::new(&owner.package)
        .with_supply(
            BareSupply {
                identities: &owner.identities,
                equality: Some(&owner.equality),
            },
            &bounds,
            &storage,
        )
        .expect("the package joins its own witnesses")
}

/// Both public world constructors over `bare`.
fn worlds(bare: &BarePackage<'_>) -> [Result<BareWorld, BareSelectionFailure>; 2] {
    let (bounds, storage) = crate::emit::tests::execution();
    [
        bare.world(&bounds, &storage),
        bare.world_with_source_objects(&bounds, &storage),
    ]
}

/// Both constructors refuse `bare` with the unit-agreement fault.
fn assert_disagreement(bare: &BarePackage<'_>, case: &str) {
    for world in worlds(bare) {
        let Err(BareSelectionFailure::Slot(SlotSelectionFailure::Fault(fault))) = world else {
            panic!("{case}: {world:?}");
        };
        assert_eq!(
            fault.invariant(),
            "authenticated-unit-definitions-agree",
            "{case}"
        );
    }
}

/// Views that hold unequal unit definitions under one node key refuse both
/// world constructors; equal definitions form one world holding each once.
#[trace("TC-1331", "FR-531-AC-62")]
#[test]
fn unequal_definitions_for_one_unit_key_are_a_world_fault() {
    let (thousand, two_thousand) = (owner("dep", 1000), owner("dep", 2000));
    let other_root = owner("root", 1000);

    let alone = worlds(&joined(&thousand)).map(|world| world.expect("one view forms a world"));
    let mut equal = joined(&thousand);
    equal
        .dependency_views_mut_for_test()
        .push(joined(&thousand));
    for (world, alone) in worlds(&equal).into_iter().zip(alone) {
        let world = world.expect("equal definitions form one world");
        assert_eq!(world.types().units(), alone.types().units());
    }

    for (root, views) in [
        (&thousand, vec![&two_thousand]),
        (&two_thousand, vec![&thousand]),
        (&other_root, vec![&thousand, &two_thousand]),
    ] {
        let mut bare = joined(root);
        bare.dependency_views_mut_for_test()
            .extend(views.into_iter().map(joined));
        assert_disagreement(&bare, root.package.name());
    }
}

/// Dimension definitions are held to the same agreement: two views whose
/// derived dimension under one node key has other terms refuse, with every unit
/// definition equal.
#[trace("TC-1331", "FR-531-AC-62")]
#[test]
fn unequal_definitions_for_one_dimension_key_are_a_world_fault() {
    let (quotient, product) = (declaring("dep", 1000, "/"), declaring("dep", 1000, "*"));
    for (root, view) in [(&quotient, &product), (&product, &quotient)] {
        let mut bare = joined(root);
        bare.dependency_views_mut_for_test().push(joined(view));
        assert_disagreement(&bare, "a dimension");
    }
}

/// Dimension equivalences are held to the same agreement: two views whose
/// equivalence under one node key has another ratio refuse, with every
/// dimension and unit definition equal.
#[trace("TC-1331")]
#[test]
fn unequal_ratios_for_one_equivalence_key_are_a_world_fault() {
    let (one, two) = (equivalent("dep", 1), equivalent("dep", 2));

    let mut equal = joined(&one);
    equal.dependency_views_mut_for_test().push(joined(&one));
    for world in worlds(&equal) {
        world.expect("equal equivalences form one world");
    }

    for (root, view) in [(&one, &two), (&two, &one)] {
        let mut bare = joined(root);
        bare.dependency_views_mut_for_test().push(joined(view));
        assert_disagreement(&bare, "an equivalence");
    }
}

/// The owning world runs under the caller's storage and cancellation.
#[trace("TC-3220", "FR-1044-AC-16")]
#[test]
fn owning_world_refuses_without_storage_and_on_cancellation() {
    let owner = admitted_in(
        "filament.model.complete/v1",
        "world",
        "union Shape { Empty, Circle(Integer), Rect(Integer, Integer) }\nfunction t using v(): Boolean pure { true }\n",
    );
    let bare = joined(&owner);

    let (bounds, storage) = crate::emit::tests::execution();
    bare.world(&bounds, &storage)
        .expect("the owning world fits the storage budget");

    let no_storage = filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 0);
    assert!(matches!(
        bare.world(&bounds, &no_storage),
        Err(BareSelectionFailure::NativeJoin(failure))
            if matches!(failure.stop(), Some(filament_exact::Stop::Physical(
                filament_exact::PhysicalStop::WorkspaceLimit { bound: 0, .. }
            )))
    ));
    assert_eq!(no_storage.live(), 0);

    bounds
        .cancel()
        .cancel(filament_exact::CancelCause::Requested);
    assert!(matches!(
        bare.world(&bounds, &storage),
        Err(BareSelectionFailure::NativeJoin(failure))
            if matches!(failure.stop(), Some(filament_exact::Stop::Cancelled {
                cause: filament_exact::CancelCause::Requested
            }))
    ));
}
