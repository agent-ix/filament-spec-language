// SPDX-License-Identifier: AGPL-3.0-or-later
//! Building a bare package's world refuses two definitions of one unit node
//! key that disagree. The views are attached directly, below the checks the
//! dependency join makes on names.

use super::{BarePackage, BareSupply};
use crate::bare_slot::BareSelectionFailure;
use crate::bare_world::BareWorld;
use crate::protocol_selection::SlotSelectionFailure;
use filament_contract_model::{CheckedPackageV2, NativeJoinBudget};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_semantics::check::PackageDeclarations;
use ix_trace_rs::trace;

struct Owner {
    package: CheckedPackageV2,
    identities: crate::ReadIdentityRows,
    equality: crate::ReadEqualityRows,
}

fn budget() -> NativeJoinBudget {
    crate::V2ReadLimits::fixture().native_join_budget()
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
    let mut budget = budget();
    let identities = crate::emit::identity_rows::identity_rows(&emission, &package, &mut budget)
        .expect("identity rows");
    let equality = crate::emit::equality_reader::equality_witness(&emission, &package, &mut budget)
        .expect("equality rows");
    Owner {
        package,
        identities,
        equality,
    }
}

fn joined(owner: &Owner) -> BarePackage<'_> {
    BarePackage::new(&owner.package)
        .with_supply(
            BareSupply {
                identities: &owner.identities,
                equality: Some(&owner.equality),
            },
            &mut budget(),
        )
        .expect("the package joins its own witnesses")
}

/// Both public world constructors over `bare`.
fn worlds(bare: &BarePackage<'_>) -> [Result<BareWorld, BareSelectionFailure>; 2] {
    [bare.world(), bare.world_with_source_objects()]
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
    equal.dependency_views_mut_for_test().push(joined(&thousand));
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
        bare.dependency_views_mut_for_test().extend(views.into_iter().map(joined));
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

/// The owning world charges actual semantic-value work before each native
/// operation, including when earlier package work has already used the ledger.
#[trace("TC-3220", "FR-1044-AC-16")]
#[test]
fn owning_world_uses_the_cumulative_native_work_budget() {
    let owner = admitted_in(
        "filament.model.complete/v1",
        "world",
        "union Shape { Empty, Circle(Integer), Rect(Integer, Integer) }\nfunction t using v(): Boolean pure { true }\n",
    );
    let bare = joined(&owner);

    let mut measured = NativeJoinBudget::new(1_000_000, 1_000_000);
    bare.world_with_native_budget(&mut measured)
        .expect("the owning world fits the generous ledger");
    let required = measured.consumed().work;
    assert!(required > 0, "the fixture must exercise native work");

    let mut exact = NativeJoinBudget::new(required, 1_000_000);
    bare.world_with_native_budget(&mut exact)
        .expect("the exact work allowance admits the world");
    assert_eq!(exact.consumed().work, required);

    let mut first_denial = NativeJoinBudget::new(0, 1_000_000);
    assert!(matches!(
        bare.world_with_native_budget(&mut first_denial),
        Err(BareSelectionFailure::NativeJoin(
            crate::NativeJoinFailure::Limit(_)
        ))
    ));
    assert_eq!(first_denial.consumed().work, 0);
    assert_eq!(
        first_denial.first_unpaid().map(|charge| charge.kind),
        Some(filament_contract_model::NativeJoinChargeKind::Work)
    );
    assert!(
        first_denial
            .first_unpaid()
            .is_some_and(|charge| charge.amount > 0),
        "the denial names the attempted amount"
    );

    // Model a prior admitted composition-fact charge in the same invocation.
    let mut later_denial = NativeJoinBudget::new(required, 1_000_000);
    let locus = crate::native_row::start(&mut later_denial, "composition-facts")
        .expect("the prior phase starts");
    crate::native_row::work(&mut later_denial, locus, 1).expect("the prior phase is admitted");
    assert!(matches!(
        bare.world_with_native_budget(&mut later_denial),
        Err(BareSelectionFailure::NativeJoin(
            crate::NativeJoinFailure::Limit(_)
        ))
    ));
    assert!(later_denial.consumed().work >= 1);
    assert_eq!(
        later_denial.first_unpaid().map(|charge| charge.kind),
        Some(filament_contract_model::NativeJoinChargeKind::Work)
    );
}
