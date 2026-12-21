// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-315 "Product identity" (TC-1190): `HyperProductIdentity::of` and the
//! four refusals that precede every other check of `encode_hyper_query`.

use filament_exact::NodeKey;
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use fsl_foundation::bound::DomainKind;
use fsl_foundation::bound::{FiniteBound, ProofBound};
use fsl_package::CheckedPackage;
use fsl_replay::{
    HyperProductIdentity, HyperQueryRequest, SmtEncodingLimits, SmtEncodingRefusal, SubjectIdentity,
};
use fsl_semantics::check::{admitted_source, PackageDeclarations};
use ix_trace_rs::trace;

fn fixture_node(fill: u8) -> NodeKey {
    fsl_replay_base::test_support::fixture_node(fill)
}

use crate::vault_world::{
    bounds, ctx, non_interference, World, EQUAL_INPUTS, FORALL_EXISTS, LIVENESS, SAVES_POWER,
};

fn instance(key: &str) -> Vec<(String, String)> {
    vec![("v".to_owned(), key.to_owned())]
}

fn pairs(parameter: &str, key: &str) -> Vec<(String, String)> {
    vec![(parameter.to_owned(), key.to_owned())]
}

/// `HyperProductIdentity::of` over `world`'s assembled clause and subject.
fn identity(
    world: &World,
    instance: &[(String, String)],
) -> Result<HyperProductIdentity, SmtEncodingRefusal> {
    let subjects = [world.subject()];
    HyperProductIdentity::of(
        &HyperQueryRequest {
            clause: world.clause(),
            subjects: &subjects,
            instance,
            bounds: bounds(),
            encoding: SmtEncodingLimits::default(),
        },
        &mut ctx(),
    )
}

fn named(refusal: &SmtEncodingRefusal) -> (&'static str, String) {
    (
        refusal.code().expect("a refusal, not a fault"),
        refusal.to_string(),
    )
}

fn refused(result: Result<HyperProductIdentity, SmtEncodingRefusal>) -> SmtEncodingRefusal {
    result.expect_err("the request is refused")
}

fn bound(maximum: u64) -> ProofBound {
    ProofBound::new(
        DomainKey::Node {
            node: fixture_node(7),
            path: Vec::new(),
        },
        Some(DomainKind::Population),
        FiniteBound::Cardinality { maximum },
    )
    .expect("a population takes a cardinality bound")
}

/// FR-315-AC-12: the identity's three members are the clause's `claim`
/// occurrence, FR-336's projection of the subject and the instance; the
/// instance `w` differs only in `instance()`, a proof bound only in
/// `subjects()`, and bounds of different value limits give equal identities.
#[trace("TC-1190", "FR-315-AC-12")]
#[test]
fn the_identity_is_the_clause_the_subjects_and_the_instance() {
    let world = World::new(&["v", "w"], false, &non_interference(EQUAL_INPUTS, ""));
    let base = identity(&world, &instance("v")).expect("the request is identified");
    assert_eq!(
        Some(base.clause()),
        world.clause().occurrence(),
        "the clause member is the assembled occurrence"
    );
    assert_eq!(
        base.subjects(),
        [SubjectIdentity::of(
            &world.subject(),
            bounds(),
            fsl_replay_base::test_support::fixture_storage()
        )
        .expect("the subject projects")]
    );
    assert_eq!(base.instance(), instance("v"));

    let other = identity(&world, &instance("w")).expect("instance w");
    assert_eq!(other.clause(), base.clause());
    assert_eq!(other.subjects(), base.subjects());
    assert_eq!(other.instance(), instance("w"));
    assert_ne!(other, base);

    let bounded = [world.subject_over(world.package(), vec![bound(2)])];
    let bounded = HyperProductIdentity::of(
        &HyperQueryRequest {
            clause: world.clause(),
            subjects: &bounded,
            instance: &instance("v"),
            bounds: bounds(),
            encoding: SmtEncodingLimits::default(),
        },
        &mut ctx(),
    )
    .expect("a proof bound");
    assert_eq!(bounded.clause(), base.clause());
    assert_eq!(bounded.instance(), base.instance());
    assert_ne!(bounded.subjects(), base.subjects());

    // Bounds of other value limits give the same identity.
    let subjects = [world.subject()];
    let other_bounds = fsl_replay_spine::route::test_bounds();
    let mut other_ctx =
        fsl_replay_spine::route::route_ctx(&other_bounds, filament_eval::StorageLimits::default());
    let other_limits = HyperProductIdentity::of(
        &HyperQueryRequest {
            clause: world.clause(),
            subjects: &subjects,
            instance: &instance("v"),
            bounds: &other_bounds,
            encoding: SmtEncodingLimits::default(),
        },
        &mut other_ctx,
    )
    .expect("other value limits");
    assert_eq!(other_limits, base);
}

/// FR-315-AC-13: an `instance` that is not one pair for the parameter, with a
/// key in its universe, names `instance-binding` at the parameter.
#[trace("TC-1190", "FR-315-AC-13")]
#[test]
fn a_malformed_instance_names_the_parameter() {
    let world = World::new(&["v"], false, &non_interference(EQUAL_INPUTS, ""));
    for bad in [Vec::new(), instance("x"), pairs("u", "v")] {
        let refusal = refused(identity(&world, &bad));
        let (code, text) = named(&refusal);
        assert_eq!(code, "instance-binding", "{bad:?}");
        assert!(text.contains("`v`"), "{text}");
    }
    let liveness = World::new(&["v"], false, LIVENESS);
    let (code, _) = named(&refused(identity(&liveness, &[])));
    assert_eq!(code, "instance-binding");
}

/// FR-315-AC-13: an HP-3 clause names `hyper-form`, before any other check.
#[trace("TC-1190", "FR-315-AC-13")]
#[test]
fn an_hp3_clause_names_hyper_form() {
    let world = World::new(&["v"], false, FORALL_EXISTS);
    let (code, text) = named(&refused(identity(&world, &[])));
    assert_eq!(code, "hyper-form");
    assert!(text.contains("HP-3"), "{text}");
}

/// FR-315-AC-13: `SavesPower` with one subject, or with the `N` subject over
/// another checked package, names `subject-binding` at alias `N`; a subject
/// beyond the aliases names none.
#[trace("TC-1190", "FR-315-AC-13")]
#[test]
fn a_missing_or_foreign_subject_names_its_alias() {
    let world = World::new(&["v"], true, SAVES_POWER);
    let both = [("d", "v"), ("e", "v")]
        .iter()
        .map(|(parameter, key)| ((*parameter).to_owned(), (*key).to_owned()))
        .collect::<Vec<_>>();
    let run = |subjects: &[fsl_eval::model_subject::ModelSubject<'_>]| {
        HyperProductIdentity::of(
            &HyperQueryRequest {
                clause: world.clause(),
                subjects,
                instance: &both,
                bounds: bounds(),
                encoding: SmtEncodingLimits::default(),
            },
            &mut ctx(),
        )
    };
    let aliases: Vec<&str> = world
        .clause()
        .identity()
        .aliases()
        .iter()
        .map(|alias| alias.as_str())
        .collect();
    assert_eq!(aliases, ["V", "N"]);

    let (code, text) = named(&refused(run(&[world.subject()])));
    assert_eq!(code, "subject-binding");
    assert!(text.contains("`N`"), "{text}");

    let elsewhere = World::new(&["v"], true, SAVES_POWER);
    let foreign = [world.subject(), elsewhere.subject()];
    let (code, text) = named(&refused(run(&foreign)));
    assert_eq!(code, "subject-binding");
    assert!(text.contains("`N`"), "{text}");

    let three = [world.subject(), world.subject(), world.subject()];
    let (code, text) = named(&refused(run(&three)));
    assert_eq!(code, "subject-binding");
    assert!(text.contains("more subjects"), "{text}");

    run(&[world.subject(), world.subject()]).expect("one subject per alias");
}

/// FR-315-AC-13: a subject whose checked package has no emission names
/// `product-identity` at the clause.
#[trace("TC-1190", "FR-315-AC-13")]
#[test]
fn a_package_with_no_emission_names_product_identity() {
    let world = World::new(&["v"], false, &non_interference(EQUAL_INPUTS, ""));
    let mut declarations = PackageDeclarations::new(
        admitted_source(fsl_foundation::SourceIdentity::new("a", "u"), b""),
        "fixture",
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    declarations.types = filament_semantic_value::declaration::TypeEnvironment::bounded(
        [
            filament_semantic_value::declaration::CompositeDeclaration::new(
                fixture_node(255),
                "FixturePlaceholder",
                filament_semantic_value::declaration::CompositeShape::Record(vec![]),
            ),
        ],
        [],
        filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
        bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .unwrap();
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect("an empty package checks");
    let empty = CheckedPackage::link(graph);
    let subjects = [world.subject_over(&empty, Vec::new())];
    let refusal = refused(HyperProductIdentity::of(
        &HyperQueryRequest {
            clause: world.clause(),
            subjects: &subjects,
            instance: &instance("v"),
            bounds: bounds(),
            encoding: SmtEncodingLimits::default(),
        },
        &mut ctx(),
    ));
    let (code, text) = named(&refusal);
    assert_eq!(code, "product-identity");
    assert!(text.contains("NonInterference"), "{text}");
}

/// FR-315-AC-49: the clause as S3 checked it, before any package assembled
/// it, names `product-identity`; the assembled clause returns the identity.
#[trace("TC-1190", "FR-315-AC-49")]
#[test]
fn an_unassembled_clause_names_product_identity() {
    let world = World::new(&["v"], false, &non_interference(EQUAL_INPUTS, ""));
    assert!(world.unassembled.occurrence().is_none());
    let subjects = [world.subject()];
    let refusal = refused(HyperProductIdentity::of(
        &HyperQueryRequest {
            clause: &world.unassembled,
            subjects: &subjects,
            instance: &instance("v"),
            bounds: bounds(),
            encoding: SmtEncodingLimits::default(),
        },
        &mut ctx(),
    ));
    assert_eq!(named(&refusal).0, "product-identity");
    identity(&world, &instance("v")).expect("the assembled clause is identified");
}

/// FR-315-AC-12: two clauses of one checked package over the same subject
/// differ in `clause()` alone.
#[trace("TC-1190", "FR-315-AC-12")]
#[test]
fn two_clauses_of_one_package_differ_in_the_clause_member() {
    let declarations = format!(
        "{}\n{}",
        non_interference(EQUAL_INPUTS, ""),
        non_interference(EQUAL_INPUTS, "").replace("NonInterference", "Second")
    );
    let world = World::new(&["v"], false, &declarations);
    let clauses = world.package().checked().hyper_clauses();
    assert_eq!(clauses.len(), 2);
    let of = |clause: &filament_checked::model::hyper::CheckedHyperClause| {
        let subjects = [world.subject()];
        HyperProductIdentity::of(
            &HyperQueryRequest {
                clause,
                subjects: &subjects,
                instance: &instance("v"),
                bounds: bounds(),
                encoding: SmtEncodingLimits::default(),
            },
            &mut ctx(),
        )
        .expect("identified")
    };
    let (first, second) = (of(&clauses[0]), of(&clauses[1]));
    assert_ne!(first.clause(), second.clause());
    assert_eq!(first.subjects(), second.subjects());
    assert_eq!(first.instance(), second.instance());
}

/// FR-315-AC-52: a parameter that names an alias the clause does not have
/// breaks an invariant of the checked clause, which `of` returns as a fault
/// and not as `instance-binding`.
#[trace("TC-1190", "FR-315-AC-52")]
#[test]
fn a_parameter_with_an_unknown_alias_is_a_fault() {
    let world = World::new(&["v"], false, &non_interference(EQUAL_INPUTS, ""));
    let altered = crate::altered_clause::with_parameter_alias(world.clause(), "Z");
    let subjects = [world.subject()];
    let result = HyperProductIdentity::of(
        &HyperQueryRequest {
            clause: &altered,
            subjects: &subjects,
            instance: &instance("v"),
            bounds: bounds(),
            encoding: SmtEncodingLimits::default(),
        },
        &mut ctx(),
    );
    assert!(
        matches!(
            &result,
            Err(SmtEncodingRefusal::Fault(fault))
                if fault.stage() == "smt-encoding"
                    && fault.invariant() == "a parameter names an alias of the clause"
        ),
        "{result:?}"
    );
}
