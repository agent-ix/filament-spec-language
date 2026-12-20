// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-198: closed model lookup (FR-153).
//!
//! Fixtures reuse TC-195 F1 (`model.A`, `model.B`, generalization `B -> A`)
//! exactly as TC-198 imports it as `M`, and population documents P1/P2 as
//! TC-198 states them. L07 (`pre(allInstances<T>(p))` in a postcondition,
//! `admit_invocation`'s created/deleted-identity and operation-frame
//! enforcement) is backed at this model layer below (the
//! `l07_invocation_*` tests); the source-expression form of the same
//! scenario (`Expression::Pre`, the real `Typer`/`Machine`) is
//! `fsl-eval/tests/it/model_reference_queries.rs`'s own `l07_pre_*` tests. L08 (FR-149
//! reference equality/upcast) and L10/L11 (`reaches`/`deref`, FR-043's graph
//! navigation) stay out of this rung's scope.

use std::collections::{BTreeMap, BTreeSet};

use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use filament_checked::model::domain_package::OperationEffect;
use filament_exact::{
    NodeKey, ObjectId, ObjectReference, OriginalDeclarationKey, PathSegment, UniverseId, Value,
};
use filament_semantic_value::absence::AbsenceMode;
use fsl_foundation::diagnostic::Code;
use fsl_semantics::check::test_support::TestExec;
use fsl_semantics::model::accounting::{
    ModelNormalizationLimits, NormalizationLimitKind as ModelNormalizationLimitKind,
};
use fsl_semantics::model::dispatch::GeneralizationClosure;
use fsl_semantics::model::domain_package::{
    DomainPackage, DomainPackageRecord, Extent, FieldMemberRecord, Multiplicity, ObjectTypeRecord,
    PopulationRecord, ValueTypeRef,
};
use fsl_semantics::model::domain_package_fixture::DomainPackageRefFixture as _;
use fsl_semantics::model::index::ModelIndex;
use fsl_semantics::model::key::EffectiveId;
use fsl_semantics::model::normalize::{
    EffectiveView, ModelRefusal, ModelRefusalCause, NormalizeOutcome, OfferedSelection,
};
use fsl_semantics::model::population::{
    admit_binding, admit_invocation, admit_invocation_bound, all_instances, decide_frame, lookup,
    AdmissionChargePoint, AdmissionIncomplete, AdmissionLimitKind, AdmissionMeter,
    AdmissionOutcome, AllInstancesOutcome, FrameCharge, FrameDecision, FrameDelta, FrameObject,
    FrameStop, InvocationBinding, InvocationContext, InvocationDelta, LookupKey, LookupOutcome,
    MemberFieldValues, PopulationAdmissionLimits, PopulationBinding, PopulationDocument,
    PopulationMember, ReferenceKey, TypedReference,
};
use ix_trace_rs::trace;

const MULTIPLICITY_0_1: Multiplicity = Multiplicity {
    lower: 0,
    upper: Some(1),
    ordered: false,
    unique: true,
};

fn object_type(identity: &str, supertypes: Vec<&str>) -> DomainPackageRecord {
    DomainPackageRecord::ObjectType(ObjectTypeRecord {
        key: DeclarationKey::fixture(identity),
        interface_features: None,
        abstract_type: false,
        supertypes: supertypes
            .into_iter()
            .map(DeclarationKey::fixture)
            .collect(),
    })
}

fn field_member(identity: &str, owner: &str, value_type: &str) -> DomainPackageRecord {
    field_member_redefining(identity, owner, value_type, None, vec![])
}

/// `field_member`, plus this field's own inline `redefines`
/// (`model-complete.md`:162) and `subsets` (`model-complete.md`:161)
/// properties -- never a separate redefinition or subsetting record.
fn field_member_redefining(
    identity: &str,
    owner: &str,
    value_type: &str,
    redefines: Option<&str>,
    subsets: Vec<&str>,
) -> DomainPackageRecord {
    DomainPackageRecord::FieldMember(FieldMemberRecord {
        key: DeclarationKey::fixture(identity),
        owner: DeclarationKey::fixture(owner),
        value_type: ValueTypeRef::Package(DeclarationKey::fixture(value_type)),
        multiplicity: MULTIPLICITY_0_1,
        presence: filament_exact::Presence::Required,
        subsets: subsets.into_iter().map(DeclarationKey::fixture).collect(),
        redefines: redefines.map(DeclarationKey::fixture),
        position: 0,
    })
}

fn field_member_mult(
    identity: &str,
    owner: &str,
    value_type: &str,
    lower: u64,
    upper: Option<u64>,
) -> DomainPackageRecord {
    field_member_mult_redefining(identity, owner, value_type, lower, upper, None, vec![])
}

/// `field_member_mult`, plus this field's own inline `redefines` and
/// `subsets` properties -- never a separate redefinition or subsetting
/// record.
fn field_member_mult_redefining(
    identity: &str,
    owner: &str,
    value_type: &str,
    lower: u64,
    upper: Option<u64>,
    redefines: Option<&str>,
    subsets: Vec<&str>,
) -> DomainPackageRecord {
    DomainPackageRecord::FieldMember(FieldMemberRecord {
        key: DeclarationKey::fixture(identity),
        owner: DeclarationKey::fixture(owner),
        value_type: ValueTypeRef::Package(DeclarationKey::fixture(value_type)),
        multiplicity: Multiplicity {
            lower,
            upper,
            ordered: false,
            unique: true,
        },
        presence: filament_exact::Presence::Required,
        subsets: subsets.into_iter().map(DeclarationKey::fixture).collect(),
        redefines: redefines.map(DeclarationKey::fixture),
        position: 0,
    })
}

/// A population declaration record naming `member_types`, at the given
/// `extent`. `admit_binding` resolves this record from the admitting domain
/// package's own `records` by key (FR-153's "Its declaration key must belong
/// to the binding's ModelSelection") and reads only `extent` from it (object
/// closure holds exactly when it is [`Extent::Closed`], FR-153:68); the
/// foreign-type check below still reads the whole effective view, not
/// `member_types`, so `member_types` here need not enumerate every type a
/// fixture document actually uses.
fn population_record(identity: &str, member_types: &[&str], extent: Extent) -> DomainPackageRecord {
    DomainPackageRecord::Population(PopulationRecord {
        key: DeclarationKey::fixture(identity),
        member_types: member_types
            .iter()
            .map(|type_name| DeclarationKey::fixture(*type_name))
            .collect(),
        extent,
        symmetric: false,
    })
}

/// The identity of the closed population declaration backing every
/// P1/P2-shaped fixture document in this file ([`fixture_f1`]'s own
/// `Population` record).
const P1_POPULATION: &str = "model.pop.p1";

/// [`P1_POPULATION`]'s own declaration key, the argument every
/// [`admit_binding`]/[`invocation_context`] call in this file passes.
fn p1_population_key() -> DeclarationKey {
    DeclarationKey::fixture(P1_POPULATION)
}

/// A second `Population` declaration identity, distinct from
/// [`P1_POPULATION`] but on the same [`fixture_f1`] domain package --
/// FR-089-AC-1's own distinct-`population_key` case (TC-291) needs two
/// population declarations on one domain package to admit the same document
/// against.
const SECOND_POPULATION: &str = "model.pop.second";

/// [`SECOND_POPULATION`]'s own declaration key.
fn second_population_key() -> DeclarationKey {
    DeclarationKey::fixture(SECOND_POPULATION)
}

/// [`fixture_f1`], plus [`SECOND_POPULATION`] alongside its own
/// [`P1_POPULATION`] (same member types, same extent).
fn fixture_f1_with_second_population() -> DomainPackage {
    let mut domain_package = fixture_f1();
    domain_package.records.push(population_record(
        SECOND_POPULATION,
        &["model.A", "model.B"],
        Extent::Closed,
    ));
    domain_package
}

/// A second population's identity, declared over [`fixture_two_components`]'s
/// own `model.E` -- an object type wholly unrelated to `model.A`/`model.B`
/// (no supertype, no subtype): ADR-013 §8 OQ-E's own second connected
/// component.
const E_POPULATION: &str = "model.pop.e";

/// [`E_POPULATION`]'s own declaration key.
fn e_population_key() -> DeclarationKey {
    DeclarationKey::fixture(E_POPULATION)
}

/// [`fixture_f1`] plus a wholly unrelated object type `model.E` (no
/// supertype, no subtype) and its own closed population [`E_POPULATION`]:
/// ADR-013 §8 OQ-E's own two-connected-component domain package, `{A, B}`
/// and `{E}`. Before OQ-E's per-component partition, both populations'
/// bindings shared one whole-package universe; after it, each binds its own
/// component's universe (`crate::model::population::admit_binding_as`'s own
/// `population.member_types.first()` lookup).
fn fixture_two_components() -> DomainPackage {
    let mut domain_package = fixture_f1();
    domain_package.records.push(object_type("model.E", vec![]));
    domain_package.records.push(population_record(
        E_POPULATION,
        &["model.E"],
        Extent::Closed,
    ));
    domain_package
}

/// [`E_POPULATION`]'s own single-member FCD FR-121 document: `e1` of
/// `model.E`.
fn p_e(model_identity: &str) -> PopulationDocument {
    PopulationDocument {
        model_identity: model_identity.to_owned(),
        members: vec![member("e1", "model.E")],
    }
}

/// TC-195 F1 (domain package `bundle.n01`), imported as `M` by TC-198: types
/// `A`, `B`; field `A.x` of `A`; generalization `B -> A`; plus its own FR-153
/// population declaration [`P1_POPULATION`] (member types `A`, `B`), at the
/// given `extent`.
fn fixture_f1_with_extent(extent: Extent) -> DomainPackage {
    DomainPackage::new(
        DomainPackageRef::fixture("bundle.n01"),
        vec![
            object_type("model.A", vec![]),
            object_type("model.B", vec!["model.A"]),
            field_member("model.A.x", "model.A", "model.A"),
            population_record(P1_POPULATION, &["model.A", "model.B"], extent),
        ],
    )
}

/// [`fixture_f1_with_extent`] at [`Extent::Closed`], the extent every test in
/// this file other than `l02_unknown_closure_is_incomplete_not_refused` uses.
fn fixture_f1() -> DomainPackage {
    fixture_f1_with_extent(Extent::Closed)
}

/// A second, distinct domain package so its object universe genuinely differs from
/// F1's (TC-198 L04's foreign-universe key).
fn fixture_other_universe() -> DomainPackage {
    DomainPackage::new(
        DomainPackageRef {
            identity: "bundle.n02".to_owned(),
        },
        vec![object_type("model.Foreign", vec![])],
    )
}

fn view_of(domain_package: &DomainPackage) -> EffectiveView {
    match crate::kernel::normalize(domain_package, ModelNormalizationLimits::UNLIMITED) {
        NormalizeOutcome::Completed(view) => view,
        other => panic!("expected a completed effective view, got {other:?}"),
    }
}

/// The effective identity of the type-level declaration named `identity`.
fn type_id(view: &EffectiveView, identity: &str) -> EffectiveId {
    let original = DeclarationKey::fixture(identity);
    view.declarations()
        .iter()
        .find(|entry| entry.owner_effective_type().is_none() && *entry.original() == original)
        .map(|entry| {
            entry
                .effective_id(&crate::kernel::bounds(), &crate::kernel::storage())
                .expect("the roomy test limits stop nothing")
        })
        .unwrap_or_else(|| panic!("{identity} has no type-level effective declaration"))
}

fn member(object: &str, type_identity: &str) -> PopulationMember {
    PopulationMember {
        object: object.to_owned(),
        type_identity: DeclarationKey::fixture(type_identity),
        field_values: Vec::new(),
    }
}

/// [`member`], plus declared field values (FCD FR-121 data, not
/// expressions): each `(field, values)` pair becomes one
/// [`MemberFieldValues`] entry.
fn member_with_fields(
    object: &str,
    type_identity: &str,
    fields: Vec<(&str, Vec<&str>)>,
) -> PopulationMember {
    PopulationMember {
        field_values: fields
            .into_iter()
            .map(|(field, values)| MemberFieldValues {
                field: DeclarationKey::fixture(field),
                values: values.into_iter().map(reference_value).collect(),
            })
            .collect(),
        ..member(object, type_identity)
    }
}

fn reference_value(object: &str) -> Value {
    let exec = TestExec::roomy();
    let (bounds, storage) = (exec.bounds(), exec.storage());
    let node = NodeKey::construct(
        "fixture".to_owned(),
        vec![PathSegment::Text("Root".to_owned())],
        0,
        bounds,
        storage,
    )
    .expect("node");
    let original = OriginalDeclarationKey::construct(
        "test/orders".to_owned(),
        "model.A".to_owned(),
        bounds,
        storage,
    )
    .expect("original declaration");
    Value::Reference(
        ObjectReference::construct(
            UniverseId::construct(node, bounds, storage).expect("universe"),
            EffectiveId::construct(None, original, bounds, storage).expect("effective id"),
            ObjectId::construct(object.to_owned(), bounds, storage).expect("object identity"),
            bounds,
            storage,
        )
        .expect("reference"),
    )
}

/// FCD FR-121 document **P1**: members `a1`/`a2` of `model.A`, `b1` of `model.B`.
fn p1(model_identity: &str) -> PopulationDocument {
    PopulationDocument {
        model_identity: model_identity.to_owned(),
        members: vec![
            member("a1", "model.A"),
            member("a2", "model.A"),
            member("b1", "model.B"),
        ],
    }
}

fn reference_key(universe: &UniverseId, type_identity: &EffectiveId, object: &str) -> ReferenceKey {
    ReferenceKey {
        universe: universe.clone(),
        type_identity: type_identity.clone(),
        object: object.to_owned(),
    }
}

/// A [`LookupKey`] naming a well-formed (valid UTF-8) candidate member
/// identity: `universe`'s own raw bytes (a `LookupKey`'s `universe` is
/// compared to `binding`'s own by raw bytes, see `LookupKey`'s own doc
/// comment), never a bridged `EffectiveId`; `object`'s own UTF-8 bytes,
/// never a caller-asserted classification -- `lookup` itself decides
/// well-formedness from these same bytes.
fn lookup_key(
    static_type: DeclarationKey,
    universe: &UniverseId,
    type_identity: &EffectiveId,
    object: &str,
) -> LookupKey {
    LookupKey {
        static_type,
        universe: universe.clone(),
        type_identity: type_identity.clone(),
        object: object.as_bytes().to_vec(),
    }
}

/// V1-TYPE-021: the declared closed population admits finite object members
/// even though none has a value-containment field. Without closure authority
/// the same offered members cannot become a complete universe.
#[test]
#[trace("FSpec-V1-TYPE-021", "FSpec-FR-011-AC-3")]
fn finite_object_population_requires_explicit_closure() {
    let document = p1("test/orders");
    assert!(document
        .members
        .iter()
        .all(|member| member.field_values.is_empty()));
    let closed = fixture_f1();
    let view = view_of(&closed);
    let binding = admitted_binding(&view, &document);
    let a = type_id(&view, "model.A");
    let b = type_id(&view, "model.B");
    let universe = view
        .object_universe()
        .identity(&crate::kernel::bounds(), &crate::kernel::storage())
        .expect("the universe has a root type");
    let expected: BTreeSet<_> = [
        reference_key(&universe, &a, "a1"),
        reference_key(&universe, &a, "a2"),
        reference_key(&universe, &b, "b1"),
    ]
    .into_iter()
    .collect();
    assert_eq!(
        binding.members().keys().cloned().collect::<BTreeSet<_>>(),
        expected
    );

    let open = fixture_f1_with_extent(Extent::Open);
    let mut meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    match admit_binding(
        &view_of(&open),
        &document,
        &p1_population_key(),
        GeneralizationClosure::Closed,
        Some(3),
        &mut meter,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    ) {
        AdmissionOutcome::UnknownClosure(refusal) => {
            assert_eq!(refusal.code, Code::IncompletePopulation);
        }
        other => panic!("an open universe cannot be admitted as complete: {other:?}"),
    }
}

/// TC-198 L01: closed all-instances over P1 returns every and only member of
/// the selected typed population, once, in canonical reference-key order,
/// including the subtype `B` population under `M::A` — and `b1`'s reference
/// key is identical whether queried through `M::A` or its own type `M::B`.
/// Also backs FR-153's Outputs clause directly: the result is a typed,
/// bounded [`ReferenceSet`], not a bare unbounded set — `element_type()`
/// names the queried type and `bound()` carries `[0, declared_maximum]`.
///
/// Mutation used (selection): in `all_instances`, inverted the
/// `ModelIndex::conforms` match (`Ok(true) => selected.insert(...)` swapped to fire
/// on `Ok(false)`), which drove the `M::A` selection empty instead of
/// `{b1, a1, a2}` — red as expected, reverted.
///
/// Mutation used (bound): in `all_instances`, changed the returned
/// `ReferenceSet`'s `bound` from `CardinalityBound::new(0, declared_maximum)`
/// to `CardinalityBound::new(0, u64::MAX)`, which left the binding's own
/// declared maximum unreflected in the Outputs — the
/// `selected_a.bound().maximum() == 3` assertion went red as expected,
/// reverted.
#[trace("TC-242", "FR-084-AC-6")]
#[test]
#[trace(
    "FSpec-TC-198",
    "FSpec-FR-153-AC-1",
    "FSpec-FR-153-AC-5",
    "FSpec-FR-153-AC-6"
)]
fn l01_all_instances_selects_subtype_population_once() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);
    let universe = view_of(&domain_package)
        .object_universe()
        .identity(&crate::kernel::bounds(), &crate::kernel::storage())
        .expect("the universe has a root type");
    let a = type_id(&view, "model.A");
    let b = type_id(&view, "model.B");

    let mut admission = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let binding = match admit_binding(
        &view,
        &p1("test/orders"),
        &p1_population_key(),
        GeneralizationClosure::Closed,
        Some(3),
        &mut admission,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    ) {
        AdmissionOutcome::Admitted(binding) => binding,
        other => panic!("expected an admitted binding, got {other:?}"),
    };

    let exec = TestExec::roomy();
    let selected_a = match all_instances(
        &binding,
        &DeclarationKey::fixture("model.A"),
        exec.bounds(),
        exec.storage(),
    ) {
        AllInstancesOutcome::Completed(set) => set,
        other => panic!("expected a completed M::A selection, got {other:?}"),
    };
    let expected_a: BTreeSet<ReferenceKey> = [
        reference_key(&universe, &b, "b1"),
        reference_key(&universe, &a, "a1"),
        reference_key(&universe, &a, "a2"),
    ]
    .into_iter()
    .collect();
    assert_eq!(selected_a.members(), &expected_a);
    // Canonical reference-key order is the key's own order: universe, then
    // the member's effective type identity, then the object bytes.
    let mut canonical = vec![
        reference_key(&universe, &a, "a1"),
        reference_key(&universe, &a, "a2"),
        reference_key(&universe, &b, "b1"),
    ];
    canonical.sort();
    assert_eq!(
        selected_a.members().iter().cloned().collect::<Vec<_>>(),
        canonical,
        "canonical reference-key order"
    );
    // Outputs clause: a typed reference to the queried type, bounded [0, 3]
    // (this binding's declared_maximum), never a bare unbounded set.
    assert_eq!(
        selected_a.element_type(),
        &DeclarationKey::fixture("model.A")
    );
    assert_eq!(
        selected_a.bound().expect("a bounded selection").minimum(),
        0
    );
    assert_eq!(
        selected_a.bound().expect("a bounded selection").maximum(),
        3
    );
    assert_eq!(selected_a.len(), 3);
    assert!(!selected_a.is_empty());
    let selected_b = match all_instances(
        &binding,
        &DeclarationKey::fixture("model.B"),
        exec.bounds(),
        exec.storage(),
    ) {
        AllInstancesOutcome::Completed(set) => set,
        other => panic!("expected a completed M::B selection, got {other:?}"),
    };
    let b1_via_b = reference_key(&universe, &b, "b1");
    assert_eq!(
        selected_b.members(),
        &[b1_via_b.clone()].into_iter().collect::<BTreeSet<_>>()
    );
    assert_eq!(
        selected_b.element_type(),
        &DeclarationKey::fixture("model.B")
    );
    assert_eq!(
        selected_b.bound().expect("a bounded selection").maximum(),
        3
    );

    // AC-6: one reference key, identical, regardless of which type queried it.
    let b1_via_a = selected_a
        .members()
        .iter()
        .find(|key| key.object == "b1")
        .expect("b1 selected under M::A");
    assert_eq!(*b1_via_a, b1_via_b);
}

/// FR-084-AC-2 / TC-227: object closure can hold while the declared member
/// types omit the queried type itself. Such a query must not publish the
/// members it happened to gather; complete coverage remains deterministic
/// under member order changes.
#[test]
#[trace("TC-227", "FR-084-AC-2")]
fn all_instances_requires_declared_subtype_closure() {
    let domain_package = DomainPackage::new(
        DomainPackageRef::fixture("tc-227"),
        vec![
            object_type("model.A", vec![]),
            object_type("model.B", vec!["model.A"]),
            population_record("model.pop", &["model.B"], Extent::Closed),
            population_record(
                "model.pop.complete",
                &["model.A", "model.B"],
                Extent::Closed,
            ),
        ],
    );
    let view = view_of(&domain_package);
    let document = PopulationDocument {
        model_identity: "test/orders".to_owned(),
        members: vec![member("b1", "model.B")],
    };
    let mut admission = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let binding = match admit_binding(
        &view,
        &document,
        &DeclarationKey::fixture("model.pop"),
        GeneralizationClosure::Closed,
        Some(3),
        &mut admission,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    ) {
        AdmissionOutcome::Admitted(binding) => binding,
        other => panic!("expected object-closed binding, got {other:?}"),
    };

    let exec = TestExec::roomy();
    let outcome = all_instances(
        &binding,
        &DeclarationKey::fixture("model.A"),
        exec.bounds(),
        exec.storage(),
    );
    match outcome {
        AllInstancesOutcome::IncompleteSubtypeClosure(incomplete) => {
            assert_eq!(incomplete.queried_type, DeclarationKey::fixture("model.A"));
            assert_eq!(
                incomplete.missing_types,
                [DeclarationKey::fixture("model.A")]
            );
        }
        other => {
            panic!("expected typed subtype-closure incompleteness without a set, got {other:?}")
        }
    }

    let complete_document = PopulationDocument {
        model_identity: document.model_identity.clone(),
        members: vec![
            member("b1", "model.B"),
            member("a2", "model.A"),
            member("a1", "model.A"),
        ],
    };
    let reordered = PopulationDocument {
        model_identity: complete_document.model_identity.clone(),
        members: complete_document
            .members
            .iter()
            .rev()
            .map(copy_member)
            .collect(),
    };
    let complete_binding = |document: &PopulationDocument| match admit_binding(
        &view,
        document,
        &DeclarationKey::fixture("model.pop.complete"),
        GeneralizationClosure::Closed,
        Some(3),
        &mut AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    ) {
        AdmissionOutcome::Admitted(binding) => binding,
        other => panic!("expected subtype-closed binding, got {other:?}"),
    };
    let first = complete_binding(&complete_document);
    let second = complete_binding(&reordered);
    let select = |binding: &PopulationBinding| match all_instances(
        binding,
        &DeclarationKey::fixture("model.A"),
        exec.bounds(),
        exec.storage(),
    ) {
        AllInstancesOutcome::Completed(set) => set,
        other => panic!("expected complete allInstances<A>, got {other:?}"),
    };
    let first_set = select(&first);
    let second_set = select(&second);
    assert_eq!(first_set, second_set);
    let canonical: Vec<_> = first_set.members().iter().collect();
    assert!(canonical.windows(2).all(|pair| pair[0] < pair[1]));
}

/// FR-084-AC-2 / TC-227: subtype coverage checks the query against its
/// declared member types. A deep, unrelated catalog chain must not be walked
/// as part of the query: with a zero ancestor-step ceiling, the reflexive
/// query succeeds while any attempt to inspect that chain would be refused.
#[test]
#[trace("TC-227", "FR-084-AC-2")]
fn all_instances_does_not_walk_unrelated_type_catalog() {
    let mut records = vec![object_type("model.T", vec![])];
    let mut previous = "model.U0".to_owned();
    records.push(object_type(&previous, vec![]));
    for index in 1..=4 {
        let current = format!("model.U{index}");
        records.push(object_type(&current, vec![previous.as_str()]));
        previous = current;
    }
    records.push(population_record("model.pop", &["model.T"], Extent::Closed));

    let domain_package =
        DomainPackage::new(DomainPackageRef::fixture("tc-227-no-catalog-walk"), records);
    let view = view_of(&domain_package);
    let document = PopulationDocument {
        model_identity: "test/orders".to_owned(),
        members: vec![member("t1", "model.T")],
    };
    let limits = PopulationAdmissionLimits {
        ancestor_steps: 0,
        ..PopulationAdmissionLimits::UNLIMITED
    };
    let binding = match admit_binding(
        &view,
        &document,
        &DeclarationKey::fixture("model.pop"),
        GeneralizationClosure::Closed,
        Some(3),
        &mut AdmissionMeter::new(limits),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    ) {
        AdmissionOutcome::Admitted(binding) => binding,
        other => panic!("expected an admitted reflexive population, got {other:?}"),
    };

    let exec = TestExec::roomy();
    match all_instances(
        &binding,
        &DeclarationKey::fixture("model.T"),
        exec.bounds(),
        exec.storage(),
    ) {
        AllInstancesOutcome::Completed(set) => assert_eq!(set.members().len(), 1),
        other => panic!("unrelated catalog ancestry must not affect the query: {other:?}"),
    }
}

/// Runs one admitted `allInstances` query over a small explicitly declared
/// type tree. The population's declared types describe coverage; the member
/// rows independently provide a nonempty result when the queried closure is
/// covered.
fn all_instances_for_declared_type_tree(
    types: &[(&str, &[&str])],
    declared: &[&str],
    queried: &str,
    members: Vec<PopulationMember>,
) -> AllInstancesOutcome {
    let mut records: Vec<_> = types
        .iter()
        .map(|(identity, supertypes)| object_type(identity, supertypes.to_vec()))
        .collect();
    records.push(population_record("model.pop", declared, Extent::Closed));
    let domain_package = DomainPackage::new(DomainPackageRef::fixture("tc-227"), records);
    let view = view_of(&domain_package);
    let document = PopulationDocument {
        model_identity: "test/orders".to_owned(),
        members,
    };
    let mut admission = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let binding = match admit_binding(
        &view,
        &document,
        &DeclarationKey::fixture("model.pop"),
        GeneralizationClosure::Closed,
        Some(3),
        &mut admission,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    ) {
        AdmissionOutcome::Admitted(binding) => binding,
        other => panic!("expected an admitted binding, got {other:?}"),
    };
    let exec = TestExec::roomy();
    all_instances(
        &binding,
        &DeclarationKey::fixture(queried),
        exec.bounds(),
        exec.storage(),
    )
}

/// FR-153 coverage is reflexive conformance from queried T to a declared
/// member type: a declared parent covers its queried child.
#[trace("TC-227", "FR-084-AC-2")]
#[test]
fn all_instances_declared_parent_covers_queried_child() {
    let outcome = all_instances_for_declared_type_tree(
        &[("model.A", &[]), ("model.B", &["model.A"])],
        &["model.A"],
        "model.B",
        vec![member("b1", "model.B")],
    );

    let AllInstancesOutcome::Completed(result) = outcome else {
        panic!("a declared parent covers its queried child, got {outcome:?}");
    };
    assert_eq!(result.element_type(), &DeclarationKey::fixture("model.B"));
    assert_eq!(result.len(), 1);
    assert_eq!(result.members().first().unwrap().object, "b1");
}

/// A declared child does not conform upward to its parent query.
#[trace("TC-227", "FR-084-AC-2")]
#[test]
fn all_instances_declared_child_does_not_cover_parent_query() {
    let outcome = all_instances_for_declared_type_tree(
        &[("model.T", &[]), ("model.C", &["model.T"])],
        &["model.C"],
        "model.T",
        vec![member("c1", "model.C")],
    );

    let AllInstancesOutcome::IncompleteSubtypeClosure(incomplete) = outcome else {
        panic!("a declared child does not cover its parent query, got {outcome:?}");
    };
    assert_eq!(incomplete.queried_type, DeclarationKey::fixture("model.T"));
    assert_eq!(
        incomplete.missing_types,
        [DeclarationKey::fixture("model.T")]
    );
}

/// A declared grandparent covers the queried type by conformance.
#[trace("TC-227", "FR-084-AC-2")]
#[test]
fn all_instances_declared_grandparent_covers_query_by_conformance() {
    let outcome = all_instances_for_declared_type_tree(
        &[
            ("model.G", &[]),
            ("model.P", &["model.G"]),
            ("model.T", &["model.P"]),
            ("model.C", &["model.T"]),
        ],
        &["model.G"],
        "model.T",
        vec![member("c1", "model.C")],
    );

    let AllInstancesOutcome::Completed(result) = outcome else {
        panic!("a declared grandparent covers the query closure, got {outcome:?}");
    };
    assert_eq!(result.element_type(), &DeclarationKey::fixture("model.T"));
    assert_eq!(result.len(), 1);
    assert_eq!(result.members().first().unwrap().object, "c1");
}

/// FR-153 conformance is reflexive: declaring T covers query T.
#[trace("TC-227", "FR-084-AC-2")]
#[test]
fn all_instances_declared_query_type_covers_itself() {
    let outcome = all_instances_for_declared_type_tree(
        &[("model.T", &[])],
        &["model.T"],
        "model.T",
        vec![member("t1", "model.T")],
    );

    let AllInstancesOutcome::Completed(result) = outcome else {
        panic!("the declared query type covers itself, got {outcome:?}");
    };
    assert_eq!(result.element_type(), &DeclarationKey::fixture("model.T"));
    assert_eq!(result.len(), 1);
    assert_eq!(result.members().first().unwrap().object, "t1");
}

/// A declared child does not cover a sibling query type.
#[trace("TC-227", "FR-084-AC-2")]
#[test]
fn all_instances_declared_sibling_does_not_cover_query() {
    let outcome = all_instances_for_declared_type_tree(
        &[
            ("model.T", &[]),
            ("model.C1", &["model.T"]),
            ("model.C2", &["model.T"]),
        ],
        &["model.C1"],
        "model.C2",
        vec![member("c1", "model.C1")],
    );

    let AllInstancesOutcome::IncompleteSubtypeClosure(incomplete) = outcome else {
        panic!("a sibling does not cover the queried type, got {outcome:?}");
    };
    assert_eq!(incomplete.queried_type, DeclarationKey::fixture("model.C2"));
    assert_eq!(
        incomplete.missing_types,
        [DeclarationKey::fixture("model.C2")]
    );
}

/// TC-198 L02: an unclosed object world or an open subtype closure is
/// admission's `incomplete_population` outcome, never a refusal, and never a
/// binding.
///
/// Mutation used: inverted `population.extent != Extent::Closed` to
/// `population.extent == Extent::Closed` in `admit_binding`, so the
/// open-extent population fell through instead of returning
/// `UnknownClosure` — red as expected, reverted.
#[trace("TC-226", "FR-084-AC-1")]
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-2")]
fn l02_unknown_closure_is_incomplete_not_refused() {
    let open_extent = fixture_f1_with_extent(Extent::Open);
    let open_view = view_of(&open_extent);

    let mut admission = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    assert_eq!(
        admit_binding(
            &open_view,
            &p1("test/orders"),
            &p1_population_key(),
            GeneralizationClosure::Closed,
            Some(3),
            &mut admission,
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        ),
        AdmissionOutcome::UnknownClosure(ModelRefusal {
            code: Code::IncompletePopulation,
            cause: ModelRefusalCause::IncompleteScope {
                selection: "test/orders".to_string(),
            },
            detail: "population model.pop.p1 for test/orders does not declare extent: closed"
                .to_string(),
        })
    );
    assert!(
        admission.admitted_charges().is_empty(),
        "no charge before a binding exists"
    );

    let domain_package = fixture_f1();
    let view = view_of(&domain_package);
    let mut open_subtypes = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    assert_eq!(
        admit_binding(
            &view,
            &p1("test/orders"),
            &p1_population_key(),
            GeneralizationClosure::Open,
            Some(3),
            &mut open_subtypes,
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        ),
        AdmissionOutcome::UnknownClosure(ModelRefusal {
            code: Code::IncompletePopulation,
            cause: ModelRefusalCause::UnclosedSubtypes {
                selection: "test/orders".to_string(),
                type_name: Some(DeclarationKey::fixture("model.A")),
            },
            detail: "model selection test/orders naming model.A does not have a closed \
                     generalization graph"
                .to_string(),
        })
    );
    assert!(open_subtypes.admitted_charges().is_empty());
}

fn admitted_binding(view: &EffectiveView, document: &PopulationDocument) -> PopulationBinding {
    let mut admission = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    match admit_binding(
        view,
        document,
        &p1_population_key(),
        GeneralizationClosure::Closed,
        Some(3),
        &mut admission,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    ) {
        AdmissionOutcome::Admitted(binding) => binding,
        other => panic!("expected an admitted binding, got {other:?}"),
    }
}

/// TC-198 L03's `undefined` mode: present returns the member reference;
/// absent returns `LookupOutcome::Undefined`.
/// The present result also backs FR-153's Outputs clause: a typed
/// [`TypedReference`] naming the queried type `T`, not a bare `ReferenceKey`.
///
/// Mutation used (absence): in `lookup`, changed the `AbsenceMode::Undefined`
/// arm to return `LookupOutcome::Completed(None)` instead of `Undefined` —
/// the absent-`rc` assertion went red as expected, reverted.
///
/// Mutation used (typed result): in `lookup`, changed the present branch's
/// `TypedReference::new(t.clone(), r.key.clone())` to
/// `TypedReference::new(r.static_type.clone(), r.key.clone())`, swapping the
/// queried type `M::A` for the reference key's own static type `M::B` — the
/// `Completed(Some(TypedReference::new(DeclarationKey::fixture("model.A"), ...)))`
/// assertion went red as expected, reverted.
#[trace("TC-228", "FR-084-AC-3")]
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-2", "FSpec-FR-153-AC-4")]
fn l03_lookup_undefined_mode() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);
    let universe = view_of(&domain_package)
        .object_universe()
        .identity(&crate::kernel::bounds(), &crate::kernel::storage())
        .expect("the universe has a root type");
    let a = type_id(&view, "model.A");
    let b = type_id(&view, "model.B");
    let binding = admitted_binding(&view, &p1("test/orders"));

    let rb = lookup_key(DeclarationKey::fixture("model.B"), &universe, &b, "b1");
    let exec = TestExec::roomy();
    let present = lookup(
        &binding,
        &DeclarationKey::fixture("model.A"),
        &rb,
        AbsenceMode::Undefined,
        exec.bounds(),
        exec.storage(),
    );
    assert_eq!(
        present,
        LookupOutcome::Completed(Some(TypedReference::new(
            DeclarationKey::fixture("model.A"),
            reference_key(&universe, &b, "b1")
        )))
    );

    // `rc` is bound to `q` (document P2), never admitted into `p`, so it is
    // absent from `p`'s binding.
    let rc = lookup_key(DeclarationKey::fixture("model.A"), &universe, &a, "c9");
    let absent = lookup(
        &binding,
        &DeclarationKey::fixture("model.A"),
        &rc,
        AbsenceMode::Undefined,
        exec.bounds(),
        exec.storage(),
    );
    assert_eq!(absent, LookupOutcome::Undefined);
}

/// TC-198 L03's `empty` mode: a present result is the typed reference; an
/// absent result is `none`. The present result also backs the same
/// typed-Outputs property as `l03_lookup_undefined_mode`.
///
/// Mutation used (typed result): same as `l03_lookup_undefined_mode`'s typed-
/// result mutation, confirmed independently red here too, reverted.
#[trace("TC-228", "FR-084-AC-3")]
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-2", "FSpec-FR-153-AC-4")]
fn l03_lookup_empty_mode() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);
    let universe = view_of(&domain_package)
        .object_universe()
        .identity(&crate::kernel::bounds(), &crate::kernel::storage())
        .expect("the universe has a root type");
    let a = type_id(&view, "model.A");
    let b = type_id(&view, "model.B");
    let binding = admitted_binding(&view, &p1("test/orders"));

    let rb = lookup_key(DeclarationKey::fixture("model.B"), &universe, &b, "b1");
    let exec = TestExec::roomy();
    let present = lookup(
        &binding,
        &DeclarationKey::fixture("model.A"),
        &rb,
        AbsenceMode::Empty,
        exec.bounds(),
        exec.storage(),
    );
    assert_eq!(
        present,
        LookupOutcome::Completed(Some(TypedReference::new(
            DeclarationKey::fixture("model.A"),
            reference_key(&universe, &b, "b1")
        )))
    );

    let rc = lookup_key(DeclarationKey::fixture("model.A"), &universe, &a, "c9");
    let absent = lookup(
        &binding,
        &DeclarationKey::fixture("model.A"),
        &rc,
        AbsenceMode::Empty,
        exec.bounds(),
        exec.storage(),
    );
    assert_eq!(absent, LookupOutcome::Completed(None));
}

/// TC-198 L03's `refused` mode: an absent key is a typed refusal naming
/// `invalid_runtime_input`/`absent-key`, never a substitute value.
///
/// Mutation used: in `lookup`, changed the `AbsenceMode::Refused` arm's
/// `Code::InvalidRuntimeInput` to `Code::IllTyped` — the code assertion went
/// red as expected, reverted.
#[trace("TC-228", "FR-084-AC-3")]
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-2", "FSpec-FR-153-AC-4")]
fn l03_lookup_refused_mode() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);
    let universe = view_of(&domain_package)
        .object_universe()
        .identity(&crate::kernel::bounds(), &crate::kernel::storage())
        .expect("the universe has a root type");
    let a = type_id(&view, "model.A");
    let binding = admitted_binding(&view, &p1("test/orders"));

    let rc = lookup_key(DeclarationKey::fixture("model.A"), &universe, &a, "c9");
    let exec = TestExec::roomy();
    let outcome = lookup(
        &binding,
        &DeclarationKey::fixture("model.A"),
        &rc,
        AbsenceMode::Refused,
        exec.bounds(),
        exec.storage(),
    );
    match outcome {
        LookupOutcome::Refused(refusal) => {
            assert_eq!(refusal.code, Code::InvalidRuntimeInput);
            assert_eq!(
                refusal.cause,
                ModelRefusalCause::AbsentKey {
                    binding: node_text(binding.population_id().node()),
                    key: b"c9".to_vec(),
                }
            );
        }
        other => panic!("expected Refused(invalid_runtime_input/absent-key), got {other:?}"),
    }
}

/// `LookupKey.object`'s raw bytes are the only input `lookup` uses to
/// decide well-formedness -- there is no separate caller-asserted
/// classification to get out of sync with them. A present member's
/// identity, passed through as plain UTF-8 bytes (exactly how
/// [`bridge_lookup_key`](fsl_semantics::value) and [`lookup_key`]
/// both build it), is found.
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-2", "FSpec-FR-153-AC-4")]
fn l03_lookup_present_member_found_through_the_raw_bytes_path() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);
    let universe = view_of(&domain_package)
        .object_universe()
        .identity(&crate::kernel::bounds(), &crate::kernel::storage())
        .expect("the universe has a root type");
    let a = type_id(&view, "model.A");
    let binding = admitted_binding(&view, &p1("test/orders"));

    let ra = LookupKey {
        static_type: DeclarationKey::fixture("model.A"),
        universe: universe.clone(),
        type_identity: a.clone(),
        object: b"a1".to_vec(),
    };
    let exec = TestExec::roomy();
    let outcome = lookup(
        &binding,
        &DeclarationKey::fixture("model.A"),
        &ra,
        AbsenceMode::Undefined,
        exec.bounds(),
        exec.storage(),
    );
    assert_eq!(
        outcome,
        LookupOutcome::Completed(Some(TypedReference::new(
            DeclarationKey::fixture("model.A"),
            reference_key(&universe, &a, "a1")
        )))
    );
}

/// TC-198 L03's final vector: `lookup<M::B>(p, ra)` refuses `ill_typed`/
/// `type-mismatch`, because `M::A` does not conform to `M::B`.
///
/// Mutation used: in `lookup`, changed `Ok(false) => return Refused(...)` to
/// `Ok(false) => {}` (fall through instead of refusing) — the call then
/// returned a lookup result instead of refusing, red as expected, reverted.
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-3")]
fn l03_lookup_type_mismatch_refuses() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);
    let universe = view_of(&domain_package)
        .object_universe()
        .identity(&crate::kernel::bounds(), &crate::kernel::storage())
        .expect("the universe has a root type");
    let a = type_id(&view, "model.A");
    let binding = admitted_binding(&view, &p1("test/orders"));

    let ra = lookup_key(DeclarationKey::fixture("model.A"), &universe, &a, "a1");
    let exec = TestExec::roomy();
    let outcome = lookup(
        &binding,
        &DeclarationKey::fixture("model.B"),
        &ra,
        AbsenceMode::Empty,
        exec.bounds(),
        exec.storage(),
    );
    match outcome {
        LookupOutcome::Refused(refusal) => {
            assert_eq!(refusal.code, Code::IllTyped);
            assert_eq!(refusal.cause, ModelRefusalCause::TypeMismatch);
        }
        other => panic!("expected Refused(ill_typed/type-mismatch), got {other:?}"),
    }
}

/// TC-198 L04: a reference key naming a foreign universe refuses
/// `foreign_reference`/`foreign-universe`.
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-3")]
fn l04_lookup_foreign_universe_refuses() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);
    let a = type_id(&view, "model.A");
    let binding = admitted_binding(&view, &p1("test/orders"));

    let other = fixture_other_universe();
    let foreign_universe = view_of(&other)
        .object_universe()
        .identity(&crate::kernel::bounds(), &crate::kernel::storage())
        .expect("the universe has a root type");
    assert_ne!(&foreign_universe, binding.universe());

    let rx = lookup_key(
        DeclarationKey::fixture("model.A"),
        &foreign_universe,
        &a,
        "a1",
    );
    let exec = TestExec::roomy();
    let outcome = lookup(
        &binding,
        &DeclarationKey::fixture("model.A"),
        &rx,
        AbsenceMode::Empty,
        exec.bounds(),
        exec.storage(),
    );
    match outcome {
        LookupOutcome::Refused(refusal) => {
            assert_eq!(refusal.code, Code::ForeignReference);
            assert_eq!(
                refusal.cause,
                ModelRefusalCause::ForeignUniverse {
                    actual: foreign_universe.root_type().clone(),
                    expected: binding.universe().clone(),
                    required: root_text(binding.universe()),
                    supplied: root_text(&foreign_universe),
                }
            );
        }
        other => panic!("expected Refused(foreign_reference/foreign-universe), got {other:?}"),
    }
}

/// ADR-013 §8 OQ-E: one domain package's two connected components --
/// [`fixture_two_components`]'s `{A, B}` and `{E}` -- bind two distinct
/// `filament.model.object-universe/v2` universes, never the one whole-package
/// universe every domain package produced before this fix. A reference
/// minted in `E`'s own population is then a *foreign* universe against the
/// `{A, B}` population's binding -- exactly [`l04_lookup_foreign_universe_refuses`]'s
/// scenario, but from a reference that is perfectly well-formed under this
/// very domain package's own other population, not an unrelated domain
/// package.
///
/// Mutation used: collapsing `build`'s per-component partition back to one
/// universe over every root type in the domain package (the pre-fix
/// behavior) turns this test red -- `ab_binding.universe()` and
/// `e_binding.universe()` become equal, so the lookup below no longer
/// refuses as foreign at all (it would instead reach `AbsentKey`, `e1` not
/// being a member of the `{A, B}` binding).
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-3")]
fn oqe_lookup_across_connected_components_refuses_as_foreign_universe() {
    let domain_package = fixture_two_components();
    let view = view_of(&domain_package);

    let mut ab_admission = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let ab_binding = match admit_binding(
        &view,
        &p1("test/orders"),
        &p1_population_key(),
        GeneralizationClosure::Closed,
        Some(3),
        &mut ab_admission,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    ) {
        AdmissionOutcome::Admitted(binding) => binding,
        other => panic!("expected an admitted {{A, B}} binding, got {other:?}"),
    };

    let mut e_admission = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let e_binding = match admit_binding(
        &view,
        &p_e("test/orders"),
        &e_population_key(),
        GeneralizationClosure::Closed,
        Some(1),
        &mut e_admission,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    ) {
        AdmissionOutcome::Admitted(binding) => binding,
        other => panic!("expected an admitted {{E}} binding, got {other:?}"),
    };

    assert_ne!(
        ab_binding.universe(),
        e_binding.universe(),
        "the {{A, B}} and {{E}} components must bind distinct universes"
    );

    let e = type_id(&view, "model.E");
    let rx = lookup_key(
        DeclarationKey::fixture("model.E"),
        e_binding.universe(),
        &e,
        "e1",
    );
    let exec = TestExec::roomy();
    let outcome = lookup(
        &ab_binding,
        &DeclarationKey::fixture("model.E"),
        &rx,
        AbsenceMode::Empty,
        exec.bounds(),
        exec.storage(),
    );
    match outcome {
        LookupOutcome::Refused(refusal) => {
            assert_eq!(refusal.code, Code::ForeignReference);
            assert_eq!(
                refusal.cause,
                ModelRefusalCause::ForeignUniverse {
                    actual: e_binding.universe().root_type().clone(),
                    expected: ab_binding.universe().clone(),
                    required: root_text(ab_binding.universe()),
                    supplied: root_text(e_binding.universe()),
                }
            );
        }
        other => panic!("expected Refused(foreign_reference/foreign-universe), got {other:?}"),
    }
}

/// TC-198 L05: two member records naming the same object with different
/// types refuse `invalid_runtime_input`/`conflicting-identity`, decided at
/// the fourth `binding.member` charge.
///
/// Mutation used: in `admit_binding`, changed the conflicting-identity
/// lookup's predicate from `existing.object == key.object` to `false` (never
/// match), so the conflicting second `a1` record was admitted instead of
/// refused — the `AdmissionOutcome::Refused` assertion went red as expected,
/// reverted.
#[trace("TC-1308", "TC-229", "FR-084-AC-4")]
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-3")]
fn l05_conflicting_identity_refuses_after_fourth_member_charge() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);
    let mut document = p1("test/orders");
    document.members.push(member("a1", "model.B"));

    let mut admission = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let outcome = admit_binding(
        &view,
        &document,
        &p1_population_key(),
        GeneralizationClosure::Closed,
        Some(3),
        &mut admission,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    );
    match outcome {
        AdmissionOutcome::Refused(refusal) => {
            assert_eq!(refusal.code, Code::InvalidRuntimeInput);
            assert_eq!(
                refusal.cause,
                ModelRefusalCause::ConflictingIdentity {
                    object: "a1".to_string(),
                    existing_type: type_id(&view, "model.A"),
                    declared_type: type_id(&view, "model.B"),
                }
            );
        }
        other => {
            panic!("expected Refused(invalid_runtime_input/conflicting-identity), got {other:?}")
        }
    }
    assert_eq!(
        admission
            .admitted_charges()
            .iter()
            .filter(|point| **point == AdmissionChargePoint::BindingMember)
            .count(),
        4
    );
}

/// TC-198 L05: an exact duplicate `a1` record collapses rather than
/// conflicting, still consuming a fourth `binding.member` charge, and the
/// resulting binding evaluates identically to L01's undivided P1.
///
/// Mutation used: in `admit_binding`, removed the `if admitted.contains_key
/// (&key) { continue; }` duplicate-collapse guard, which made the exact
/// duplicate fall into the conflicting-identity check (it shares an object
/// with an already-admitted entry) and wrongly refuse — the
/// `AdmissionOutcome::Admitted` assertion went red as expected, reverted.
#[trace("TC-1308", "TC-229", "FR-084-AC-4")]
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-1")]
fn l05_duplicate_collapses_and_recovers_l01() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);
    let mut document = p1("test/orders");
    document.members.push(member("a1", "model.A"));

    let mut admission = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let binding = match admit_binding(
        &view,
        &document,
        &p1_population_key(),
        GeneralizationClosure::Closed,
        Some(3),
        &mut admission,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    ) {
        AdmissionOutcome::Admitted(binding) => binding,
        other => panic!("expected an admitted binding, got {other:?}"),
    };
    assert_eq!(
        binding.members().len(),
        3,
        "the exact duplicate collapses, not a fourth member"
    );
    assert_eq!(admission.consumed(AdmissionLimitKind::PopulationMembers), 4);

    let exec = TestExec::roomy();
    let selected = match all_instances(
        &binding,
        &DeclarationKey::fixture("model.A"),
        exec.bounds(),
        exec.storage(),
    ) {
        AllInstancesOutcome::Completed(set) => set,
        other => panic!("expected a completed selection, got {other:?}"),
    };
    assert_eq!(selected.len(), 3);
}

/// Raw document records consume admission capacity even when their identities
/// collapse. A denied final record must not expose its foreign-type error.
#[test]
#[trace("FR-084-AC-4")]
fn duplicate_records_use_member_capacity_before_a_foreign_tail_is_inspected() {
    let view = view_of(&fixture_f1());
    let mut document = p1("test/orders");
    document.members.push(member("a1", "model.A"));
    let admit = |document: &PopulationDocument, population_members| {
        let mut meter = AdmissionMeter::new(PopulationAdmissionLimits {
            population_members,
            ..PopulationAdmissionLimits::UNLIMITED
        });
        let outcome = admit_binding(
            &view,
            document,
            &p1_population_key(),
            GeneralizationClosure::Closed,
            Some(3),
            &mut meter,
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        );
        (outcome, meter)
    };

    // The fourth raw record is a duplicate, so the completed result still
    // contains exactly the three original object identities.
    let (AdmissionOutcome::Admitted(binding), meter) = admit(&document, 4) else {
        panic!("four raw records must fit an inclusive capacity of four");
    };
    assert_eq!(binding.members().len(), 3);
    assert_eq!(meter.consumed(AdmissionLimitKind::PopulationMembers), 4);
    let actual: BTreeSet<_> = binding
        .members()
        .keys()
        .map(|key| key.object.as_str())
        .collect();
    assert_eq!(actual, BTreeSet::from(["a1", "a2", "b1"]));

    for foreign_tail in [false, true] {
        let mut input = copy_document(&document);
        if foreign_tail {
            input.members[3] = member("foreign", "model.Missing");
        }
        let (outcome, meter) = admit(&input, 3);
        let AdmissionOutcome::Incomplete(incomplete) = outcome else {
            panic!("the fourth raw record must be denied before inspection: {outcome:?}");
        };
        assert_eq!(
            incomplete,
            AdmissionIncomplete {
                limit_kind: AdmissionLimitKind::PopulationMembers,
                limit: 3,
                consumed: 3,
                next_charge: 4,
                charge_point: AdmissionChargePoint::BindingMember,
            }
        );
        assert_eq!(meter.admission_count(), 3);
        if foreign_tail {
            let (AdmissionOutcome::Refused(refusal), _) = admit(&input, 4) else {
                panic!("admitting the final charge must expose the foreign member");
            };
            assert_eq!(refusal.code, Code::ForeignReference);
            assert_eq!(
                refusal.cause,
                ModelRefusalCause::ForeignType {
                    member: "foreign".to_owned(),
                    type_name: DeclarationKey::fixture("model.Missing"),
                }
            );
        }
    }
}

/// Each of three subset values scans three candidate values: nine work units,
/// following three member admissions. The last scan costs three units even
/// when the matching value happens to occur first in the candidate list.
#[test]
fn subset_scans_charge_the_candidate_width_before_a_semantic_verdict() {
    let view = view_of(&r06_bundle());
    let document = |invalid: bool| PopulationDocument {
        model_identity: "test/orders".to_owned(),
        members: vec![
            member_with_fields(
                "a1",
                "model.B",
                vec![
                    ("model.A.all", vec!["a1", "a2", "a3"]),
                    (
                        "model.A.some",
                        vec!["a3", "a2", if invalid { "missing" } else { "a1" }],
                    ),
                ],
            ),
            member("a2", "model.B"),
            member("a3", "model.B"),
        ],
    };
    for invalid in [false, true] {
        for work_units in [11, 12] {
            let mut meter = AdmissionMeter::new(PopulationAdmissionLimits {
                population_members: 3,
                work_units,
                ..PopulationAdmissionLimits::UNLIMITED
            });
            let outcome = admit_binding(
                &view,
                &document(invalid),
                &p1_population_key(),
                GeneralizationClosure::Closed,
                Some(3),
                &mut meter,
                &crate::kernel::bounds(),
                &crate::kernel::storage(),
            );
            if work_units == 11 {
                let AdmissionOutcome::Incomplete(incomplete) = outcome else {
                    panic!("the final three-unit scan must be denied: {outcome:?}");
                };
                assert_eq!(
                    incomplete,
                    AdmissionIncomplete {
                        limit_kind: AdmissionLimitKind::WorkUnits,
                        limit: 11,
                        consumed: 9,
                        next_charge: 3,
                        charge_point: AdmissionChargePoint::BindingSubsetValue,
                    }
                );
                assert_eq!(meter.admission_count(), 5);
                assert_eq!(meter.consumed(AdmissionLimitKind::WorkUnits), 9);
            } else {
                assert_eq!(meter.consumed(AdmissionLimitKind::WorkUnits), 12);
                assert_eq!(meter.admission_count(), 6);
                if invalid {
                    let AdmissionOutcome::Refused(refusal) = outcome else {
                        panic!("the funded final scan must reject the invalid subset: {outcome:?}");
                    };
                    assert_eq!(refusal.code, Code::InvalidRuntimeInput);
                    assert_eq!(
                        refusal.cause,
                        ModelRefusalCause::SubsettingViolation {
                            object: "a1".to_owned(),
                            subsetting: DeclarationKey::fixture("model.A.some"),
                            subsetted: DeclarationKey::fixture("model.A.all"),
                        }
                    );
                } else {
                    let AdmissionOutcome::Admitted(binding) = outcome else {
                        panic!("all twelve units must complete admission: {outcome:?}");
                    };
                    assert_eq!(binding.members().len(), 3);
                }
            }
        }
    }
}

/// TC-198 L05: a member naming a type absent from the effective view refuses
/// `foreign_reference`/`foreign-type`.
///
/// Mutation used: in `admit_binding`, changed the effective-type lookup's
/// predicate to ignore `entry.preimage.original == member.type_identity`
/// (always matching the first type-level entry found), so the foreign
/// `model.Z` member no longer refused — the `AdmissionOutcome::Refused`
/// assertion went red as expected, reverted.
#[trace("TC-1308", "TC-226", "FR-084-AC-1")]
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-3")]
fn l05_foreign_type_refuses() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);
    let mut document = p1("test/orders");
    document.members.push(member("z1", "model.Z"));

    let mut admission = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let outcome = admit_binding(
        &view,
        &document,
        &p1_population_key(),
        GeneralizationClosure::Closed,
        Some(3),
        &mut admission,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    );
    match outcome {
        AdmissionOutcome::Refused(refusal) => {
            assert_eq!(refusal.code, Code::ForeignReference);
            assert_eq!(
                refusal.cause,
                ModelRefusalCause::ForeignType {
                    member: "z1".to_string(),
                    type_name: DeclarationKey::fixture("model.Z"),
                }
            );
        }
        other => panic!("expected Refused(foreign_reference/foreign-type), got {other:?}"),
    }
}

/// FR-153:57/:72: a member type present in the effective view but not
/// covered by the population's own declared `member_types` (itself, or a
/// type conforming to one of them) is refused `foreign_reference`/
/// `foreign-type`, distinct from [`l05_foreign_type_refuses`]'s absent-type
/// case: `model.C` is a real declared object type here, just not one
/// [`P1_POPULATION`] lists.
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-3")]
fn l05b_member_type_not_covered_by_population_member_types_refuses() {
    let mut domain_package = fixture_f1();
    domain_package.records.push(object_type("model.C", vec![]));

    let view = view_of(&domain_package);
    let mut document = p1("test/orders");
    document.members.push(member("c1", "model.C"));

    let mut admission = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let outcome = admit_binding(
        &view,
        &document,
        &p1_population_key(),
        GeneralizationClosure::Closed,
        Some(4),
        &mut admission,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    );
    match outcome {
        AdmissionOutcome::Refused(refusal) => {
            assert_eq!(refusal.code, Code::ForeignReference);
            assert_eq!(
                refusal.cause,
                ModelRefusalCause::ForeignType {
                    member: "c1".to_string(),
                    type_name: DeclarationKey::fixture("model.C"),
                }
            );
        }
        other => panic!("expected Refused(foreign_reference/foreign-type), got {other:?}"),
    }
}

/// D05 (`model-complete.md:156`): a member whose most-specific type is
/// declared `abstract` is refused `invalid_runtime_input`/`abstract-instance`,
/// even though that type is a real declared object type covered by the
/// population's own `member_types`.
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-3")]
fn l05c_abstract_instance_refuses() {
    let mut domain_package = fixture_f1();
    for record in &mut domain_package.records {
        if let DomainPackageRecord::ObjectType(object) = record {
            if object.key == DeclarationKey::fixture("model.B") {
                object.abstract_type = true;
            }
        }
    }

    let view = view_of(&domain_package);
    let document = p1("test/orders"); // "b1" names `model.B`, now abstract.

    let mut admission = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let outcome = admit_binding(
        &view,
        &document,
        &p1_population_key(),
        GeneralizationClosure::Closed,
        Some(3),
        &mut admission,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    );
    match outcome {
        AdmissionOutcome::Refused(refusal) => {
            assert_eq!(refusal.code, Code::InvalidRuntimeInput);
            assert_eq!(
                refusal.cause,
                ModelRefusalCause::AbstractInstance {
                    member: "b1".to_string(),
                    abstract_type: DeclarationKey::fixture("model.B"),
                }
            );
        }
        other => panic!("expected Refused(invalid_runtime_input/abstract-instance), got {other:?}"),
    }
}

/// TC-198 L06: a selected count above the declared maximum refuses
/// `cardinality_out_of_bound`/`above-maximum`.
///
/// Mutation used: in `all_instances`, removed the `if n > declared_maximum`
/// check, letting the over-bound selection proceed to `Completed` instead of
/// refusing — the `AllInstancesOutcome::Refused` assertion went red as
/// expected, reverted.
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-3")]
fn l06_cardinality_bound_refuses() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);
    let mut admission = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let binding = match admit_binding(
        &view,
        &p1("test/orders"),
        &p1_population_key(),
        GeneralizationClosure::Closed,
        Some(2),
        &mut admission,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    ) {
        AdmissionOutcome::Admitted(binding) => binding,
        other => panic!("expected an admitted binding, got {other:?}"),
    };

    let exec = TestExec::roomy();
    let outcome = all_instances(
        &binding,
        &DeclarationKey::fixture("model.A"),
        exec.bounds(),
        exec.storage(),
    );
    match outcome {
        AllInstancesOutcome::Refused(refusal) => {
            assert_eq!(refusal.code, Code::CardinalityOutOfBound);
            assert_eq!(
                refusal.cause,
                ModelRefusalCause::AboveMaximum {
                    selected: 3,
                    maximum: 2,
                }
            );
        }
        other => panic!("expected Refused(cardinality_out_of_bound/above-maximum), got {other:?}"),
    }
}

// Round-3 review finding (PR #148): the prior fix cycle's
// `require_bundle_matches` compared `all_instances`/`lookup`'s separate
// `domain_package` argument against the binding's admitted `DomainPackageRef` header
// (identity, revision, digest), rather than against the binding's own
// admitted `records`. Nothing in this crate verifies `export.digest`
// against a domain package's actual `records` anywhere, and the test-only
// `DomainPackageRef::fixture` derives that digest from the identity string
// alone — so a caller could present a domain package with the exact admitted header
// but different `records` (e.g. F1 with its `B -> A` supertype record
// removed) and the header check would pass while `all_instances`/`lookup`
// silently answered against the wrong content (`b1` dropping out of
// `allInstances<M::A>(p)` instead of the query refusing).
//
// This is now unrepresentable, not merely refused: `all_instances` and
// `lookup` no longer take a `domain_package` argument at all (see the module docs'
// "Binding/domain package correspondence"), so there is no way for a caller to
// evaluate a query against anything other than the exact domain package
// `admit_binding` admitted. The prior fix cycle's `fixture_f1_with_
// foreign_digest` fixture and its query-time test are deleted along with
// `require_bundle_matches` itself, rather than adapted — there is no longer
// a second domain package parameter for either one to exercise. The reachable
// sibling of this defect class — a `LookupKey` naming a foreign universe,
// independent of which domain package is bound — stays covered by
// `l04_lookup_foreign_universe_refuses` above, whose `LookupKey.universe`
// field a caller can still set to anything regardless of the bound domain package.

/// TC-198's own admission-time `modelIdentity` check: a population document
/// naming a `modelIdentity` other than the admitting domain package's own refuses
/// before any `binding.member` charge. Every other test in this file admits
/// `p1("test/orders")` against `fixture_f1()`, whose own `modelIdentity` is
/// also `test/orders` (`DomainPackageRef::fixture`'s fixed identity), so
/// this path was untested.
///
/// Mutation used: in `admit_binding`, changed the `modelIdentity` guard's
/// condition from `document.model_identity != domain_package.model_selection.
/// identity` to `false` (never fires), which let the mismatched document
/// proceed to `AdmissionOutcome::Admitted` instead of refusing — the
/// `Refused(foreign_reference/foreign-model-selection)` assertion went red
/// as expected, reverted.
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-3")]
fn l05_foreign_model_selection_refuses_at_admission() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);
    let mismatched = p1("bundle.other");

    let mut admission = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let outcome = admit_binding(
        &view,
        &mismatched,
        &p1_population_key(),
        GeneralizationClosure::Closed,
        Some(3),
        &mut admission,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    );
    match outcome {
        AdmissionOutcome::Refused(refusal) => {
            assert_eq!(refusal.code, Code::ForeignReference);
            assert_eq!(
                refusal.cause,
                ModelRefusalCause::ForeignModelSelection {
                    actual: OfferedSelection::Document("bundle.other".to_string()),
                    expected: domain_package.model_selection.clone(),
                }
            );
        }
        other => {
            panic!("expected Refused(foreign_reference/foreign-model-selection), got {other:?}")
        }
    }
    assert!(admission.admitted_charges().is_empty());
}

/// #196 review finding 1, happy path: `admit_binding` resolves
/// `p1_population_key()` against `fixture_f1()`'s own `Population` record
/// and admits normally -- the by-key resolution this fix added does not
/// itself change an already-passing admission.
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-1")]
fn admission_admits_when_the_population_key_resolves_in_the_domain_package() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);

    let mut admission = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let outcome = admit_binding(
        &view,
        &p1("test/orders"),
        &p1_population_key(),
        GeneralizationClosure::Closed,
        Some(3),
        &mut admission,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    );
    let AdmissionOutcome::Admitted(binding) = outcome else {
        panic!("expected Admitted, got {outcome:?}");
    };
    assert_eq!(binding.declared_maximum(), Some(3));
    assert_eq!(binding.members().len(), 3);
    assert_eq!(
        admission.admitted_charges().len(),
        3,
        "three binding.member charges"
    );
}

/// #196 review finding 1: extent is read from the `Population` record
/// `admit_binding` itself resolves by key, never a value a caller states
/// independently of it -- `admit_binding` takes only `population_key`, a
/// `DeclarationKey`, so there is no parameter left through which a caller
/// could claim `Closed` for a population the domain package itself declares
/// `Open`.
///
/// Mutation used: in `admit_binding`, changed `population.extent !=
/// Extent::Closed` to `false` (the resolved record's own extent never
/// denies), which let the open-extent population admit instead of returning
/// `UnknownClosure` -- red as expected, reverted.
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-3")]
fn admission_reads_extent_from_the_resolved_record_never_a_caller_claim() {
    let open_extent = fixture_f1_with_extent(Extent::Open);
    let view = view_of(&open_extent);

    let mut admission = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    assert_eq!(
        admit_binding(
            &view,
            &p1("test/orders"),
            &p1_population_key(),
            GeneralizationClosure::Closed,
            Some(3),
            &mut admission,
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        ),
        AdmissionOutcome::UnknownClosure(ModelRefusal {
            code: Code::IncompletePopulation,
            cause: ModelRefusalCause::IncompleteScope {
                selection: "test/orders".to_string(),
            },
            detail: "population model.pop.p1 for test/orders does not declare extent: closed"
                .to_string(),
        })
    );
    assert!(admission.admitted_charges().is_empty());
}

/// #196 review finding 1: a population key naming another domain package's
/// `Population` declaration -- not one of the admitting `domain_package`'s
/// own records -- refuses `foreign_reference`/`foreign-model-selection`
/// rather than resolving against nothing or admitting with no population
/// declaration behind it at all.
///
/// Mutation used: in `admit_binding`, changed the resolving `find_map`'s
/// predicate from `population.key == *population_key` to `true` (matches
/// whichever `Population` record is declared first, regardless of key),
/// which let a foreign key resolve to `fixture_f1()`'s own `model.pop.p1`
/// record instead of refusing -- red as expected, reverted.
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-3")]
fn admission_refuses_a_population_key_from_another_domain_package() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);
    let foreign_key = DeclarationKey::fixture("model.pop.g1");

    let mut admission = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    assert_eq!(
        admit_binding(
            &view,
            &p1("test/orders"),
            &foreign_key,
            GeneralizationClosure::Closed,
            Some(3),
            &mut admission,
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        ),
        AdmissionOutcome::Refused(ModelRefusal {
            code: Code::ForeignReference,
            cause: ModelRefusalCause::ForeignModelSelection {
                actual: OfferedSelection::Population(foreign_key.clone()),
                expected: domain_package.model_selection.clone(),
            },
            detail: format!(
                "population key {} names no Population declaration of domain package test/orders",
                foreign_key.node
            ),
        })
    );
    assert!(admission.admitted_charges().is_empty());
}

/// TC-198 AC-3's "a denied charge is incomplete", `population_members`
/// dimension: every prior test in this file left both
/// `PopulationAdmissionLimits` counters `UNLIMITED`, so this dimension was
/// never actually driven to denial. P1's third member (`b1`) charges
/// `binding.member` sized `3` (the running high-water member count);
/// `population_members: 2` admits the first two charges (sizes `1`, `2`)
/// and denies the third.
///
/// Mutation used: in `AdmissionMeter::charge`, changed `amount >
/// kind.limit(&self.limits)` to `false` (the `population_members` check
/// never fires), which let the third `b1` charge succeed and the whole
/// document admit instead of denying — the `AdmissionOutcome::Incomplete`
/// assertion went red as expected, reverted.
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-3")]
#[trace("TC-720", "FR-255-AC-1")]
#[trace("TC-721", "FR-255-AC-4")]
fn l02_population_members_limit_denies_the_third_member_charge() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);
    let limits = PopulationAdmissionLimits {
        population_members: 2,
        ..PopulationAdmissionLimits::UNLIMITED
    };
    let mut admission = AdmissionMeter::new(limits);
    let outcome = admit_binding(
        &view,
        &p1("test/orders"),
        &p1_population_key(),
        GeneralizationClosure::Closed,
        Some(3),
        &mut admission,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    );
    match outcome {
        AdmissionOutcome::Incomplete(incomplete) => {
            assert_eq!(incomplete.limit_kind, AdmissionLimitKind::PopulationMembers);
            assert_eq!(
                incomplete.denial().setting(),
                fsl_foundation::Setting::AdmissionPopulationMembers
            );
            assert_eq!(incomplete.limit, 2);
            assert_eq!(incomplete.consumed, 2);
            assert_eq!(incomplete.next_charge, 3);
            assert_eq!(incomplete.charge_point, AdmissionChargePoint::BindingMember);
        }
        other => panic!(
            "expected Incomplete(population_members, limit 2, consumed 2, next 3), got {other:?}"
        ),
    }
    assert_eq!(
        admission
            .admitted_charges()
            .iter()
            .filter(|point| **point == AdmissionChargePoint::BindingMember)
            .count(),
        2
    );
    // Raised to the size the denied charge asked for, the same input admits.
    let raised = PopulationAdmissionLimits {
        population_members: 3,
        ..PopulationAdmissionLimits::UNLIMITED
    };
    assert!(matches!(
        admit_binding(
            &view,
            &p1("test/orders"),
            &p1_population_key(),
            GeneralizationClosure::Closed,
            Some(3),
            &mut AdmissionMeter::new(raised),
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        ),
        AdmissionOutcome::Admitted(_)
    ));
}

/// TC-198 AC-3's "a denied charge is incomplete", `work_units` dimension:
/// each `binding.member` charge costs exactly one work unit regardless of
/// its `population_members` size, so `work_units: 2` admits P1's first two
/// members and denies the third on work units alone (its
/// `population_members` size, `3`, is within an otherwise-`UNLIMITED`
/// counter).
///
/// Mutation used: in `AdmissionMeter::charge`, changed
/// `total <= self.limits.work_units` to `true` (the `work_units` check
/// never denies), which let the third `b1` charge succeed and the whole
/// document admit instead of denying — the `AdmissionOutcome::Incomplete`
/// assertion went red as expected, reverted.
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-3")]
#[trace("TC-720", "FR-255-AC-1")]
#[trace("TC-721", "FR-255-AC-4")]
fn l02_work_units_limit_denies_the_third_member_charge() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);
    let limits = PopulationAdmissionLimits {
        work_units: 2,
        ..PopulationAdmissionLimits::UNLIMITED
    };
    let mut admission = AdmissionMeter::new(limits);
    let outcome = admit_binding(
        &view,
        &p1("test/orders"),
        &p1_population_key(),
        GeneralizationClosure::Closed,
        Some(3),
        &mut admission,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    );
    match outcome {
        AdmissionOutcome::Incomplete(incomplete) => {
            assert_eq!(incomplete.limit_kind, AdmissionLimitKind::WorkUnits);
            assert_eq!(
                incomplete.denial().setting(),
                fsl_foundation::Setting::AdmissionWorkUnits
            );
            assert_eq!(incomplete.limit, 2);
            assert_eq!(incomplete.consumed, 2);
            assert_eq!(incomplete.next_charge, 1);
            assert_eq!(incomplete.charge_point, AdmissionChargePoint::BindingMember);
        }
        other => {
            panic!("expected Incomplete(work_units, limit 2, consumed 2, next 1), got {other:?}")
        }
    }
    assert_eq!(
        admission
            .admitted_charges()
            .iter()
            .filter(|point| **point == AdmissionChargePoint::BindingMember)
            .count(),
        2
    );
    // Raised, the same input admits.
    let raised = PopulationAdmissionLimits {
        work_units: 20_000,
        ..PopulationAdmissionLimits::UNLIMITED
    };
    assert!(matches!(
        admit_binding(
            &view,
            &p1("test/orders"),
            &p1_population_key(),
            GeneralizationClosure::Closed,
            Some(3),
            &mut AdmissionMeter::new(raised),
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        ),
        AdmissionOutcome::Admitted(_)
    ));
}

/// Review finding (PR #148): every other `Completed` test in this file admits
/// P1 (3 members: `a1`, `a2`, `b1`) with `declared_maximum: Some(3)`, so a
/// hard-coded `3` and P1's own member count are indistinguishable from the
/// binding's actual declared maximum — both give the right answer for the
/// wrong reason. This admits P1 the same way but with `declared_maximum:
/// Some(5)`, a value equal to neither the constant `3` nor `binding.members()
/// .len()` (still 3), so `bound().maximum()` can only be `5` if
/// `all_instances` is genuinely reading the binding's own declared maximum.
///
/// Mutation used (constant): in `all_instances`, changed
/// `CardinalityBound::new(0, declared_maximum)` to
/// `CardinalityBound::new(0, 3)` — `selected_a.bound().maximum() == 5` went
/// red as expected (got `3`), reverted.
///
/// Mutation used (member count): in `all_instances`, changed
/// `CardinalityBound::new(0, declared_maximum)` to
/// `CardinalityBound::new(0, length_amount(binding.members().len()))` —
/// `selected_a.bound().maximum() == 5` went red as expected (got `3`),
/// reverted.
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-1", "FSpec-FR-153-AC-5")]
fn l08_bound_reflects_declared_maximum_not_member_count_or_a_constant() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);

    let mut admission = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let binding = match admit_binding(
        &view,
        &p1("test/orders"),
        &p1_population_key(),
        GeneralizationClosure::Closed,
        Some(5),
        &mut admission,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    ) {
        AdmissionOutcome::Admitted(binding) => binding,
        other => panic!("expected an admitted binding, got {other:?}"),
    };
    assert_eq!(binding.declared_maximum(), Some(5));
    assert_eq!(binding.members().len(), 3);

    let exec = TestExec::roomy();
    let selected_a = match all_instances(
        &binding,
        &DeclarationKey::fixture("model.A"),
        exec.bounds(),
        exec.storage(),
    ) {
        AllInstancesOutcome::Completed(set) => set,
        other => panic!("expected a completed M::A selection, got {other:?}"),
    };
    assert_eq!(selected_a.len(), 3);
    assert_eq!(
        selected_a.bound().expect("a bounded selection").minimum(),
        0
    );
    assert_eq!(
        selected_a.bound().expect("a bounded selection").maximum(),
        5,
        "bound().maximum() must be the binding's own declared maximum (5), \
         not the constant 3 or the 3-member selection count"
    );
}

/// TC-196 R06's admission-binding half: types `A`, `B <= A`; field
/// `model.A.all` typed `model.A` `{0,5}`; field `model.A.some` typed
/// `model.B` `{0,3}` with a subsetting record (`A`, `A.some` subsets
/// `A.all`); a closed population where `a1.all = [a2]` and `a1.some = [a3]`.
/// `a3` is not among `a1.all`'s values, so binding admission refuses
/// `invalid_runtime_input`/`subsetting-violation` naming the record, `a1` and
/// `a3`, after three `binding.member` charges and one `binding.subset-value`
/// charge for `a1`'s one `some` value (`n = 1`): four admission work units.
/// The type-level axes (multiplicity-narrowing, subsetting-type, admitted)
/// are already covered by `model_conformance.rs`'s
/// `r06_subsetting_type_and_multiplicity_axes`; this backs only the runtime
/// `binding.subset-value` charge and refusal FR-151-AC-10 adds.
fn r06_bundle() -> DomainPackage {
    DomainPackage::new(
        DomainPackageRef::fixture("bundle.r06pop"),
        vec![
            object_type("model.A", vec![]),
            object_type("model.B", vec!["model.A"]),
            field_member_mult("model.A.all", "model.A", "model.A", 0, Some(5)),
            field_member_mult_redefining(
                "model.A.some",
                "model.A",
                "model.B",
                0,
                Some(3),
                None,
                vec!["model.A.all"],
            ),
            population_record(P1_POPULATION, &["model.A", "model.B"], Extent::Closed),
        ],
    )
}

#[test]
#[trace("FSpec-TC-196", "FSpec-FR-151-AC-10")]
fn r06_subsetting_violation_refuses_after_the_charged_subset_value() {
    let domain_package = r06_bundle();
    let view = view_of(&domain_package);
    let document = PopulationDocument {
        model_identity: "test/orders".to_owned(),
        members: vec![
            member_with_fields(
                "a1",
                "model.A",
                vec![("model.A.all", vec!["a2"]), ("model.A.some", vec!["a3"])],
            ),
            member("a2", "model.A"),
            member("a3", "model.A"),
        ],
    };

    let mut admission = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let outcome = admit_binding(
        &view,
        &document,
        &p1_population_key(),
        GeneralizationClosure::Closed,
        Some(3),
        &mut admission,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    );
    match outcome {
        AdmissionOutcome::Refused(refusal) => {
            assert_eq!(refusal.code, Code::InvalidRuntimeInput);
            assert_eq!(
                refusal.cause,
                ModelRefusalCause::SubsettingViolation {
                    object: "a1".to_owned(),
                    subsetting: DeclarationKey::fixture("model.A.some"),
                    subsetted: DeclarationKey::fixture("model.A.all"),
                }
            );
            assert!(refusal.detail.contains("a1"));
            assert!(refusal.detail.contains("a3"));
            assert!(
                refusal.detail.contains("model.A.some"),
                "the detail must name the subsetting field, got: {}",
                refusal.detail
            );
            assert!(refusal.detail.contains("model.A.all"));
        }
        other => {
            panic!("expected Refused(invalid_runtime_input/subsetting-violation), got {other:?}")
        }
    }
    assert_eq!(
        admission
            .admitted_charges()
            .iter()
            .filter(|point| **point == AdmissionChargePoint::BindingMember)
            .count(),
        3
    );
    assert_eq!(
        admission
            .admitted_charges()
            .iter()
            .filter(|point| **point == AdmissionChargePoint::BindingSubsetValue)
            .count(),
        1
    );
    assert_eq!(admission.consumed(AdmissionLimitKind::WorkUnits), 4);
}

/// FR-151-AC-10 under a caller's budget: the violating `r06` population needs
/// four work units (three `binding.member` charges and one
/// `binding.subset-value`). Three units deny the subset charge before any
/// comparison, so the result is `Incomplete`, not a refusal; four units reach
/// the comparison and refuse `subsetting-violation`.
#[test]
#[trace("FSpec-FR-151-AC-10", "FR-106-AC-93")]
fn the_subsetting_check_is_denied_by_a_small_budget_and_refuses_under_a_sufficient_one() {
    let domain_package = r06_bundle();
    let view = view_of(&domain_package);
    let document = PopulationDocument {
        model_identity: "test/orders".to_owned(),
        members: vec![
            member_with_fields(
                "a1",
                "model.A",
                vec![("model.A.all", vec!["a2"]), ("model.A.some", vec!["a3"])],
            ),
            member("a2", "model.A"),
            member("a3", "model.A"),
        ],
    };
    for (work_units, refused) in [(3, false), (4, true)] {
        let mut admission = AdmissionMeter::new(PopulationAdmissionLimits {
            work_units,
            ..PopulationAdmissionLimits::UNLIMITED
        });
        let outcome = admit_binding(
            &view,
            &document,
            &p1_population_key(),
            GeneralizationClosure::Closed,
            Some(3),
            &mut admission,
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        );
        match (outcome, refused) {
            (AdmissionOutcome::Incomplete(_), false) => {}
            (AdmissionOutcome::Refused(refusal), true) => assert!(
                matches!(refusal.cause, ModelRefusalCause::SubsettingViolation { .. }),
                "{refusal:?}"
            ),
            (other, _) => panic!("{work_units} work units: unexpected {other:?}"),
        }
    }
}

/// FR-403-AC-8 (TC-1121): a population document whose members are listed in
/// two different orders, with a subsetting violation on two of them, refuses
/// both times naming the violating member with the lowest reference key, on
/// each of ten runs. The admission walks its members in ascending
/// reference-key order, so the lookup map's order reaches no refusal.
#[test]
#[trace("FR-403-AC-8", "TC-1121", "FR-106-AC-93")]
fn the_subsetting_refusal_names_the_lowest_violating_member_in_any_listing_order() {
    let domain_package = r06_bundle();
    let view = view_of(&domain_package);
    // a1 and a2 each declare a `some` value that is not among their `all`
    // values; a3 is plain. A walk in document order would name a2 in the
    // second listing.
    let violating = |name: &str, all: &str, some: &str| {
        member_with_fields(
            name,
            "model.A",
            vec![("model.A.all", vec![all]), ("model.A.some", vec![some])],
        )
    };
    let listings: [[&str; 3]; 2] = [["a1", "a2", "a3"], ["a3", "a2", "a1"]];
    for listing in listings {
        for _ in 0..10 {
            let members = listing
                .iter()
                .map(|name| match *name {
                    "a1" => violating("a1", "a3", "a2"),
                    "a2" => violating("a2", "a3", "a1"),
                    plain => member(plain, "model.A"),
                })
                .collect();
            let document = PopulationDocument {
                model_identity: "test/orders".to_owned(),
                members,
            };
            let mut admission = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
            let outcome = admit_binding(
                &view,
                &document,
                &p1_population_key(),
                GeneralizationClosure::Closed,
                Some(5),
                &mut admission,
                &crate::kernel::bounds(),
                &crate::kernel::storage(),
            );
            let AdmissionOutcome::Refused(refusal) = outcome else {
                panic!("expected a subsetting refusal, got {outcome:?}");
            };
            let ModelRefusalCause::SubsettingViolation { object, .. } = refusal.cause else {
                panic!("expected subsetting-violation, got {:?}", refusal.cause);
            };
            assert_eq!(object, "a1", "listing {listing:?}");
        }
    }
}

/// R06's satisfying counterpart: `a1.some = [a2]`, and `a2` is among
/// `a1.all`'s one value, so the same one `binding.subset-value` charge
/// (`n = 1`) discharges instead of refusing. The work total also includes
/// each member and the bounded identity preimage/member encoding passes.
#[test]
#[trace("FSpec-TC-196", "FSpec-FR-151-AC-10")]
fn r06_subsetting_satisfied_admits_with_the_charged_subset_value() {
    let domain_package = r06_bundle();
    let view = view_of(&domain_package);
    let document = PopulationDocument {
        model_identity: "test/orders".to_owned(),
        members: vec![
            member_with_fields(
                "a1",
                "model.A",
                vec![("model.A.all", vec!["a2"]), ("model.A.some", vec!["a2"])],
            ),
            member("a2", "model.A"),
        ],
    };

    let mut admission = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let outcome = admit_binding(
        &view,
        &document,
        &p1_population_key(),
        GeneralizationClosure::Closed,
        Some(3),
        &mut admission,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    );
    match outcome {
        AdmissionOutcome::Admitted(binding) => assert_eq!(binding.members().len(), 2),
        other => panic!("expected an admitted binding, got {other:?}"),
    }
    assert_eq!(
        admission
            .admitted_charges()
            .iter()
            .filter(|point| **point == AdmissionChargePoint::BindingSubsetValue)
            .count(),
        1
    );
}

/// A member declaring the same field twice in its own `field_values` must
/// refuse rather than silently keep only the first entry: `values_of`'s
/// `find` would otherwise discard the second `model.A.all` entry with no
/// signal at all, so [`admit_binding`] refuses `invalid_runtime_input`/
/// `duplicate-member` (FR-272's closed cause; there is no dedicated
/// duplicate-field variant) naming the object and the duplicated field.
#[test]
#[trace("FSpec-TC-196", "FSpec-FR-151-AC-10")]
fn r06_duplicate_field_values_refuse_rather_than_silently_keep_the_first() {
    let domain_package = r06_bundle();
    let view = view_of(&domain_package);
    let document = PopulationDocument {
        model_identity: "test/orders".to_owned(),
        members: vec![
            member_with_fields(
                "a1",
                "model.A",
                vec![
                    ("model.A.all", vec!["a2"]),
                    ("model.A.all", vec!["a9"]),
                    ("model.A.some", vec!["a2"]),
                ],
            ),
            member("a2", "model.A"),
        ],
    };

    let mut admission = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let outcome = admit_binding(
        &view,
        &document,
        &p1_population_key(),
        GeneralizationClosure::Closed,
        Some(3),
        &mut admission,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    );
    match outcome {
        AdmissionOutcome::Refused(refusal) => {
            assert_eq!(refusal.code, Code::InvalidRuntimeInput);
            assert_eq!(
                refusal.cause,
                ModelRefusalCause::DuplicateMember {
                    object: "a1".to_owned(),
                    field: DeclarationKey::fixture("model.A.all"),
                }
            );
            assert!(refusal.detail.contains("a1"));
            assert!(refusal.detail.contains("model.A.all"));
        }
        other => {
            panic!("expected Refused(invalid_runtime_input/duplicate-member), got {other:?}")
        }
    }
}

// ---------------------------------------------------------------------------
// TC-198 L07: admit_invocation -- created/deleted identities and the
// operation frame (EXPR-020/021/022)
// ---------------------------------------------------------------------------

/// TC-198 P1 (see [`p1`]) after the operation's own effect deletes `a2`:
/// `a1`/`b1` survive unchanged.
fn p1_minus_a2(model_identity: &str) -> PopulationDocument {
    PopulationDocument {
        model_identity: model_identity.to_owned(),
        members: vec![member("a1", "model.A"), member("b1", "model.B")],
    }
}

/// TC-198 L07's own `model.A.remove` effect: `{modifies: [], creates: [],
/// deletes: [model.A]}`.
fn deletes_a_effect() -> OperationEffect {
    OperationEffect {
        modifies: Vec::new(),
        creates: Vec::new(),
        deletes: vec![DeclarationKey::fixture("model.A")],
        ..Default::default()
    }
}

/// An operation effect declaring no frame at all: every create, delete and
/// field write it did not itself grant is unauthorized.
fn empty_effect() -> OperationEffect {
    OperationEffect {
        modifies: Vec::new(),
        creates: Vec::new(),
        deletes: Vec::new(),
        ..Default::default()
    }
}

fn invocation_context<'a>(
    view: &'a EffectiveView,
    population: &'a DeclarationKey,
) -> InvocationContext<'a> {
    InvocationContext {
        view,
        population,
        subtype_closure: GeneralizationClosure::Closed,
        declared_maximum: Some(3),
    }
}

/// TC-198 L07: `admit_invocation` admits P1 (pre) and P1-without-`a2` (post)
/// under `model.A.remove`'s declared frame -- `a2`'s deletion conforms to
/// the declared `deletes: [model.A]` grant -- and attaches the pre binding
/// as the post binding's own `pre_anchor`, so `pre(allInstances(p))`/
/// `pre(lookup(p, r) absent m)` (backed at the source-expression layer by
/// `fsl-eval/tests/it/model_reference_queries.rs`'s `l07_pre_*` tests) can read it. The
/// deleted object, `a2`, keeps its pre most-specific type in the attached
/// pre anchor.
///
/// Mutation used: in `enforce_frame`, replaced the deleted-identity loop's
/// `if !allowed { return Err(..) }` with an unconditional no-op (accepting
/// every deletion regardless of the declared frame). This test still went
/// green (it never violates the frame), but
/// `l07_invocation_refuses_a_delete_outside_the_declared_frame` below went
/// green when it should have stayed red, confirming the mutation defeats
/// the guard that test exists to pin; reverted.
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-7")]
fn l07_invocation_admits_a_declared_delete_and_attaches_the_pre_anchor() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);
    let universe = view_of(&domain_package)
        .object_universe()
        .identity(&crate::kernel::bounds(), &crate::kernel::storage())
        .expect("the universe has a root type");
    let a = type_id(&view, "model.A");
    let effect = deletes_a_effect();
    let mut pre_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let mut post_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);

    let declared = InvocationDelta {
        effect: &effect,
        declared_created: &[],
        declared_deleted: &["a2".to_owned()],
    };
    let post = match admit_invocation(
        invocation_context(&view, &p1_population_key()),
        &p1("test/orders"),
        &p1_minus_a2("test/orders"),
        &declared,
        &mut pre_meter,
        &mut post_meter,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    ) {
        AdmissionOutcome::Admitted(binding) => binding,
        other => panic!("expected an admitted invocation, got {other:?}"),
    };

    let pre = post
        .pre_anchor()
        .expect("post binding must carry its pre anchor");
    assert_eq!(pre.members().len(), 3);
    assert_eq!(post.members().len(), 2);

    let a2_key = reference_key(&universe, &a, "a2");
    assert_eq!(
        pre.members().get(&a2_key),
        Some(&DeclarationKey::fixture("model.A"))
    );
    assert!(!post.members().contains_key(&a2_key));
}

/// A deletion the operation's own effect does not grant refuses
/// `Code::FrameViolation`/cause `unauthorized-change` -- the same TC-198 L07
/// scenario (deleting `a2`), but under `empty_effect()`'s empty `deletes:
/// []`.
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-046-AC-3")]
fn l07_invocation_refuses_a_delete_outside_the_declared_frame() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);
    let effect = empty_effect();
    let declared = InvocationDelta {
        effect: &effect,
        declared_created: &[],
        declared_deleted: &["a2".to_owned()],
    };
    let mut pre_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let mut post_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);

    let outcome = admit_invocation(
        invocation_context(&view, &p1_population_key()),
        &p1("test/orders"),
        &p1_minus_a2("test/orders"),
        &declared,
        &mut pre_meter,
        &mut post_meter,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    );
    match outcome {
        AdmissionOutcome::Refused(refusal) => {
            assert_eq!(refusal.code, Code::FrameViolation);
            assert_eq!(
                refusal.cause,
                ModelRefusalCause::FrameDeleteOutsideGrant {
                    object: "a2".to_owned(),
                    type_name: DeclarationKey::fixture("model.A"),
                }
            );
            assert!(refusal.detail.contains("a2"));
        }
        other => panic!("expected Refused(frame_violation/unauthorized-change), got {other:?}"),
    }
}

/// A creation the operation's own effect does not grant refuses the same
/// way: post names `a9` (of `model.A`), absent from pre, under an effect
/// declaring no `creates` grant at all.
#[test]
#[trace("FSpec-FR-046-AC-3")]
fn invocation_refuses_a_create_outside_the_declared_frame() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);
    let effect = empty_effect();
    let post_document = PopulationDocument {
        model_identity: "test/orders".to_owned(),
        members: vec![
            member("a1", "model.A"),
            member("a2", "model.A"),
            member("b1", "model.B"),
            member("a9", "model.A"),
        ],
    };
    let declared = InvocationDelta {
        effect: &effect,
        declared_created: &["a9".to_owned()],
        declared_deleted: &[],
    };
    let mut pre_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let mut post_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);

    let outcome = admit_invocation(
        invocation_context(&view, &p1_population_key()),
        &p1("test/orders"),
        &post_document,
        &declared,
        &mut pre_meter,
        &mut post_meter,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    );
    match outcome {
        AdmissionOutcome::Refused(refusal) => {
            assert_eq!(refusal.code, Code::FrameViolation);
            assert_eq!(
                refusal.cause,
                ModelRefusalCause::FrameCreateOutsideGrant {
                    object: "a9".to_owned(),
                    type_name: DeclarationKey::fixture("model.A"),
                }
            );
            assert!(refusal.detail.contains("a9"));
        }
        other => panic!("expected Refused(frame_violation/unauthorized-change), got {other:?}"),
    }
}

/// A surviving member's field value changing pre to post refuses when the
/// operation's effect does not declare that field a `modifies` member,
/// and admits when it does -- both over the identical pre/post pair, so only
/// the declared frame decides the outcome.
#[test]
#[trace("FSpec-FR-046-AC-3")]
fn invocation_field_write_outside_the_declared_frame_refuses_and_inside_it_admits() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);
    let pre_document = PopulationDocument {
        model_identity: "test/orders".to_owned(),
        members: vec![member_with_fields(
            "a1",
            "model.A",
            vec![("model.A.x", vec!["a2"])],
        )],
    };
    let post_document = PopulationDocument {
        model_identity: "test/orders".to_owned(),
        members: vec![member_with_fields(
            "a1",
            "model.A",
            vec![("model.A.x", vec!["a9"])],
        )],
    };

    let undeclared = empty_effect();
    let undeclared_delta = InvocationDelta {
        effect: &undeclared,
        declared_created: &[],
        declared_deleted: &[],
    };
    let mut pre_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let mut post_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let outcome = admit_invocation(
        invocation_context(&view, &p1_population_key()),
        &pre_document,
        &post_document,
        &undeclared_delta,
        &mut pre_meter,
        &mut post_meter,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    );
    match outcome {
        AdmissionOutcome::Refused(refusal) => {
            assert_eq!(refusal.code, Code::FrameViolation);
            assert_eq!(
                refusal.cause,
                ModelRefusalCause::FrameFieldWriteOutsideGrant {
                    object: "a1".to_owned(),
                    field: DeclarationKey::fixture("model.A.x"),
                }
            );
            assert!(refusal.detail.contains("a1"));
            assert!(refusal.detail.contains("model.A.x"));
        }
        other => panic!("expected Refused(frame_violation/unauthorized-change), got {other:?}"),
    }

    let declared_effect = OperationEffect {
        modifies: vec![DeclarationKey::fixture("model.A.x")],
        creates: Vec::new(),
        deletes: Vec::new(),
        ..Default::default()
    };
    let declared = InvocationDelta {
        effect: &declared_effect,
        declared_created: &[],
        declared_deleted: &[],
    };
    let mut pre_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let mut post_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let outcome = admit_invocation(
        invocation_context(&view, &p1_population_key()),
        &pre_document,
        &post_document,
        &declared,
        &mut pre_meter,
        &mut post_meter,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    );
    match outcome {
        AdmissionOutcome::Admitted(_) => {}
        other => {
            panic!("expected Admitted once model.A.x is a declared modifies member, got {other:?}")
        }
    }
}

// ---------------------------------------------------------------------------
// PR #168 review: object identity vs. type, ordered/unordered field
// comparison, redefinition-reaching field-write coverage, subtype
// created/deleted under a supertype grant, and FR-046 delta agreement.
// ---------------------------------------------------------------------------

/// A dedicated domain package for the ordered/unordered field-comparison tests:
/// `model.A.ordered` (declared `ordered: true`, so pre/post comparison is
/// exact-sequence) and `model.A.unordered` (declared `ordered: false`, so
/// comparison is order-insensitive), both fields of `model.A`.
fn ordering_bundle() -> DomainPackage {
    DomainPackage::new(
        DomainPackageRef::fixture("bundle.ordering"),
        vec![
            object_type("model.A", vec![]),
            DomainPackageRecord::FieldMember(FieldMemberRecord {
                key: DeclarationKey::fixture("model.A.ordered"),
                owner: DeclarationKey::fixture("model.A"),
                value_type: ValueTypeRef::Package(DeclarationKey::fixture("model.A")),
                multiplicity: Multiplicity {
                    lower: 0,
                    upper: Some(5),
                    ordered: true,
                    unique: true,
                },
                presence: filament_exact::Presence::Required,
                subsets: Vec::new(),
                redefines: None,
                position: 0,
            }),
            DomainPackageRecord::FieldMember(FieldMemberRecord {
                key: DeclarationKey::fixture("model.A.unordered"),
                owner: DeclarationKey::fixture("model.A"),
                value_type: ValueTypeRef::Package(DeclarationKey::fixture("model.A")),
                multiplicity: Multiplicity {
                    lower: 0,
                    upper: Some(5),
                    ordered: false,
                    unique: true,
                },
                presence: filament_exact::Presence::Required,
                subsets: Vec::new(),
                redefines: None,
                position: 0,
            }),
            population_record(P1_POPULATION, &["model.A"], Extent::Closed),
        ],
    )
}

/// Item 6: reordering an *unordered* field's values between pre and post is
/// not a write at all -- `enforce_frame` compares by the field's own
/// declared collection kind (`Multiplicity::ordered`), never by `Vec`
/// sequence, for a field declared unordered. `empty_effect()` (no declared
/// `modifies`) still admits, because there is no write to authorize.
///
/// Mutation used: in `field_values_equal`, removed the `if
/// field_ordered(...)` branch entirely (always comparing `pre == post` as
/// plain sequences). This test went red as expected (`Refused(
/// frame_violation/unauthorized-change)` instead of `Admitted`); reverted.
#[test]
#[trace("FSpec-FR-046-AC-3")]
fn enforce_frame_admits_an_unordered_field_reorder_without_a_write() {
    let domain_package = ordering_bundle();
    let view = view_of(&domain_package);
    let pre_document = PopulationDocument {
        model_identity: "test/orders".to_owned(),
        members: vec![member_with_fields(
            "a1",
            "model.A",
            vec![("model.A.unordered", vec!["a1", "a2"])],
        )],
    };
    let post_document = PopulationDocument {
        model_identity: "test/orders".to_owned(),
        members: vec![member_with_fields(
            "a1",
            "model.A",
            vec![("model.A.unordered", vec!["a2", "a1"])],
        )],
    };
    let effect = empty_effect();
    let declared = InvocationDelta {
        effect: &effect,
        declared_created: &[],
        declared_deleted: &[],
    };
    let mut pre_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let mut post_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let outcome = admit_invocation(
        invocation_context(&view, &p1_population_key()),
        &pre_document,
        &post_document,
        &declared,
        &mut pre_meter,
        &mut post_meter,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    );
    match outcome {
        AdmissionOutcome::Admitted(_) => {}
        other => panic!(
            "expected Admitted -- an unordered field's reordered values are not a write, got \
             {other:?}"
        ),
    }
}

/// Item 6's other half: the identical reorder over the *ordered* sibling
/// field is a write (an ordered field's declared sequence is exact, so a
/// different order is a different sequence), and `empty_effect()` declares
/// no `modifies`, so it refuses.
///
/// Mutation used: in `field_ordered`, replaced the body with an
/// unconditional `false` (treating every field, including this one's own
/// declared-`ordered: true` field, as order-insensitive). This test went
/// red as expected (`Admitted` instead of `Refused`); reverted.
#[test]
#[trace("FSpec-FR-046-AC-3")]
fn enforce_frame_refuses_an_ordered_field_reorder_as_a_write() {
    let domain_package = ordering_bundle();
    let view = view_of(&domain_package);
    let pre_document = PopulationDocument {
        model_identity: "test/orders".to_owned(),
        members: vec![member_with_fields(
            "a1",
            "model.A",
            vec![("model.A.ordered", vec!["a1", "a2"])],
        )],
    };
    let post_document = PopulationDocument {
        model_identity: "test/orders".to_owned(),
        members: vec![member_with_fields(
            "a1",
            "model.A",
            vec![("model.A.ordered", vec!["a2", "a1"])],
        )],
    };
    let effect = empty_effect();
    let declared = InvocationDelta {
        effect: &effect,
        declared_created: &[],
        declared_deleted: &[],
    };
    let mut pre_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let mut post_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let outcome = admit_invocation(
        invocation_context(&view, &p1_population_key()),
        &pre_document,
        &post_document,
        &declared,
        &mut pre_meter,
        &mut post_meter,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    );
    match outcome {
        AdmissionOutcome::Refused(refusal) => {
            assert_eq!(refusal.code, Code::FrameViolation);
            assert_eq!(
                refusal.cause,
                ModelRefusalCause::FrameFieldWriteOutsideGrant {
                    object: "a1".to_owned(),
                    field: DeclarationKey::fixture("model.A.ordered"),
                }
            );
            assert!(refusal.detail.contains("model.A.ordered"));
        }
        other => panic!(
            "expected Refused(frame_violation/unauthorized-change) -- an ordered field's \
             reordered values are a write, got {other:?}"
        ),
    }
}

/// A dedicated domain package for item 7's redefinition-reaching field-write test:
/// `model.B.x` redefines `model.A.x` (`B` a subtype of `A`).
fn redefinition_bundle() -> DomainPackage {
    DomainPackage::new(
        DomainPackageRef::fixture("bundle.redef"),
        vec![
            object_type("model.A", vec![]),
            object_type("model.B", vec!["model.A"]),
            field_member("model.A.x", "model.A", "model.A"),
            field_member_redefining("model.B.x", "model.B", "model.A", Some("model.A.x"), vec![]),
            population_record(P1_POPULATION, &["model.A", "model.B"], Extent::Closed),
        ],
    )
}

/// A dedicated domain package for the review's own chained-redefinition test:
/// `model.A <- model.B <- model.C`, with `model.B.x` redefining `model.A.x`
/// and `model.C.x` redefining `model.B.x` -- no direct `model.C.x ->
/// model.A.x` record exists, per model-complete.md:56 ("the redefining
/// feature replaces the *one* inherited redefined feature").
fn redefinition_chain_bundle() -> DomainPackage {
    DomainPackage::new(
        DomainPackageRef::fixture("bundle.redef.chain"),
        vec![
            object_type("model.A", vec![]),
            object_type("model.B", vec!["model.A"]),
            object_type("model.C", vec!["model.B"]),
            field_member("model.A.x", "model.A", "model.A"),
            field_member_redefining("model.B.x", "model.B", "model.A", Some("model.A.x"), vec![]),
            field_member_redefining("model.C.x", "model.C", "model.A", Some("model.B.x"), vec![]),
            population_record(
                P1_POPULATION,
                &["model.A", "model.B", "model.C"],
                Extent::Closed,
            ),
        ],
    )
}

/// Item 7: a field write is covered by `effect.modifies` when it reaches one
/// through a member's own inline `redefines` property (FR-151's own effect-
/// inclusion rule), not only by an exact key match. The operation declares
/// only the redefined ancestor member, `model.A.x`; the population document
/// writes the redefining member, `model.B.x` -- admitted because `model.B.x`
/// itself names `model.A.x` as its `redefines` target above.
#[test]
#[trace("FSpec-FR-046-AC-3")]
fn enforce_frame_admits_a_field_write_that_reaches_a_declared_grant_through_redefinition() {
    let domain_package = redefinition_bundle();
    let view = view_of(&domain_package);
    let pre_document = PopulationDocument {
        model_identity: "test/orders".to_owned(),
        members: vec![member_with_fields(
            "b1",
            "model.B",
            vec![("model.B.x", vec!["a1"])],
        )],
    };
    let post_document = PopulationDocument {
        model_identity: "test/orders".to_owned(),
        members: vec![member_with_fields(
            "b1",
            "model.B",
            vec![("model.B.x", vec!["a9"])],
        )],
    };
    let effect = OperationEffect {
        modifies: vec![DeclarationKey::fixture("model.A.x")],
        creates: Vec::new(),
        deletes: Vec::new(),
        ..Default::default()
    };
    let declared = InvocationDelta {
        effect: &effect,
        declared_created: &[],
        declared_deleted: &[],
    };
    let mut pre_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let mut post_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let outcome = admit_invocation(
        invocation_context(&view, &p1_population_key()),
        &pre_document,
        &post_document,
        &declared,
        &mut pre_meter,
        &mut post_meter,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    );
    match outcome {
        AdmissionOutcome::Admitted(_) => {}
        other => panic!(
            "expected Admitted -- model.B.x reaches the declared model.A.x grant through \
             redefinition, got {other:?}"
        ),
    }
}

/// Re-review finding 3: one redefinition hop is not enough. `model.C.x`
/// reaches `model.A.x` only through a *chain* (`model.C.x -> model.B.x ->
/// model.A.x`, two hops, `redefinition_chain_bundle`'s own two records) --
/// there is no direct `model.C.x -> model.A.x` record to satisfy a one-hop
/// lookup, yet the write must still admit under `modifies: [model.A.x]`,
/// since model-complete.md:56 makes this chain shape legal and ordinary.
///
/// Mutation used: in `redefinition_reaches`, replaced the loop bound
/// `0..=bound` with `0..=0` (a single iteration: check `field` itself, hop
/// once, then stop without checking the hop's own result). This test went
/// red as expected (`Refused(frame_violation/unauthorized-change)` instead
/// of `Admitted` -- the walk found `model.C.x -> model.B.x` but never
/// checked whether `model.B.x` itself reached a grant); reverted.
#[test]
#[trace("FSpec-FR-046-AC-3")]
fn enforce_frame_admits_a_field_write_that_reaches_a_declared_grant_through_a_redefinition_chain() {
    let domain_package = redefinition_chain_bundle();
    let view = view_of(&domain_package);
    let pre_document = PopulationDocument {
        model_identity: "test/orders".to_owned(),
        members: vec![member_with_fields(
            "c1",
            "model.C",
            vec![("model.C.x", vec!["a1"])],
        )],
    };
    let post_document = PopulationDocument {
        model_identity: "test/orders".to_owned(),
        members: vec![member_with_fields(
            "c1",
            "model.C",
            vec![("model.C.x", vec!["a9"])],
        )],
    };
    let effect = OperationEffect {
        modifies: vec![DeclarationKey::fixture("model.A.x")],
        creates: Vec::new(),
        deletes: Vec::new(),
        ..Default::default()
    };
    let declared = InvocationDelta {
        effect: &effect,
        declared_created: &[],
        declared_deleted: &[],
    };
    let mut pre_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let mut post_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let outcome = admit_invocation(
        invocation_context(&view, &p1_population_key()),
        &pre_document,
        &post_document,
        &declared,
        &mut pre_meter,
        &mut post_meter,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    );
    match outcome {
        AdmissionOutcome::Admitted(_) => {}
        other => panic!(
            "expected Admitted -- model.C.x reaches the declared model.A.x grant through the \
             two-hop chain model.C.x -> model.B.x -> model.A.x, got {other:?}"
        ),
    }
}

/// PR #177 review finding 1: `field_write_covered`'s `redefinition_reaches`
/// call compares `DeclarationKey`s by their full derived `PartialEq`
/// (`package`, `node`), not `.node` alone -- a write naming `model.A.x` in
/// package `other/pkg` does not reach a grant for `model.A.x` in package
/// `test/orders`, even though both share the display node `model.A.x`. This
/// behavior predates FSL #171 (`field_write_covered` already compared full
/// keys; #171 only fixed how many hops the walk takes), but nothing in this
/// file pinned it: every other field-write test here uses
/// `DeclarationKey::fixture`'s fixed `test/orders` package on both the
/// write and the grant, so it cannot tell full-key equality apart from
/// node-only comparison. Retargets the pre-#131 revision-differing
/// regression test: under the dropped `revision`/`digest` fields, a
/// `package`-differing key is now the only way to construct two
/// `DeclarationKey`s that share a display node but are not equal.
///
/// Mutation used: in `field_write_covered`'s closure, compared
/// `candidate.node == write.node` instead of full equality
/// (`effect.modifies.contains(candidate)`). This whole test file stayed
/// green except this test, which went from `Refused` to `Admitted`;
/// reverted.
#[test]
#[trace("FSpec-FR-046-AC-3")]
fn enforce_frame_refuses_a_field_write_at_a_package_the_declared_grant_does_not_name() {
    let domain_package = DomainPackage::new(
        DomainPackageRef::fixture("bundle.redef.package"),
        vec![
            object_type("model.A", vec![]),
            field_member("model.A.x", "model.A", "model.A"),
            population_record(P1_POPULATION, &["model.A"], Extent::Closed),
        ],
    );
    let view = view_of(&domain_package);
    let write_in_another_package = DeclarationKey {
        package: "other/pkg".to_owned(),
        node: "model.A.x".to_owned(),
    };
    let pre_document = PopulationDocument {
        model_identity: "test/orders".to_owned(),
        members: vec![PopulationMember {
            object: "a1".to_owned(),
            type_identity: DeclarationKey::fixture("model.A"),
            field_values: vec![MemberFieldValues {
                field: write_in_another_package.clone(),
                values: vec![reference_value("a2")],
            }],
        }],
    };
    let post_document = PopulationDocument {
        model_identity: "test/orders".to_owned(),
        members: vec![PopulationMember {
            object: "a1".to_owned(),
            type_identity: DeclarationKey::fixture("model.A"),
            field_values: vec![MemberFieldValues {
                field: write_in_another_package.clone(),
                values: vec![reference_value("a9")],
            }],
        }],
    };
    let effect = OperationEffect {
        modifies: vec![DeclarationKey::fixture("model.A.x")], // package "test/orders"
        creates: Vec::new(),
        deletes: Vec::new(),
        ..Default::default()
    };
    let declared = InvocationDelta {
        effect: &effect,
        declared_created: &[],
        declared_deleted: &[],
    };
    let mut pre_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let mut post_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let outcome = admit_invocation(
        invocation_context(&view, &p1_population_key()),
        &pre_document,
        &post_document,
        &declared,
        &mut pre_meter,
        &mut post_meter,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    );
    assert_eq!(
        outcome,
        AdmissionOutcome::Refused(ModelRefusal {
            code: Code::FrameViolation,
            cause: ModelRefusalCause::FrameFieldWriteOutsideGrant {
                object: "a1".to_owned(),
                field: write_in_another_package.clone(),
            },
            detail: "invocation changes object a1's field model.A.x, outside the operation's \
                      declared modifies frame"
                .to_owned(),
        })
    );
}

/// Item 5: an object that changes its most-specific type between pre and
/// post (`a1: model.A -> a1: model.B`) has no authorization path under any
/// declared frame -- FR-151's effect vocabulary grants only `modifies`/
/// `creates`/`deletes`, never a retype, and FR-143 binds the most-specific
/// type into an object reference's own identity -- so it always refuses,
/// even though `model.A`/`model.B` both appear in `creates`/`deletes` (which
/// would admit it if it were silently reinterpreted as an unrelated
/// delete-plus-create rather than caught as a type change).
///
/// Mutation used: in `enforce_frame`, replaced the type-change condition
/// (`*pre_type != *post_type`) with `false` (never refusing a type change).
/// This test went red as expected (`Admitted` instead of `Refused` -- the
/// invocation was silently admitted, `a1` ending up typed `model.B` in the
/// returned post binding); reverted.
#[test]
#[trace("FSpec-FR-046-AC-3")]
fn enforce_frame_refuses_an_object_that_changes_type_between_pre_and_post() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);
    let pre_document = PopulationDocument {
        model_identity: "test/orders".to_owned(),
        members: vec![member("a1", "model.A"), member("b1", "model.B")],
    };
    let post_document = PopulationDocument {
        model_identity: "test/orders".to_owned(),
        members: vec![member("a1", "model.B"), member("b1", "model.B")],
    };
    let effect = OperationEffect {
        modifies: Vec::new(),
        creates: vec![
            DeclarationKey::fixture("model.A"),
            DeclarationKey::fixture("model.B"),
        ],
        deletes: vec![
            DeclarationKey::fixture("model.A"),
            DeclarationKey::fixture("model.B"),
        ],
        ..Default::default()
    };
    let declared = InvocationDelta {
        effect: &effect,
        declared_created: &[],
        declared_deleted: &[],
    };
    let mut pre_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let mut post_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let outcome = admit_invocation(
        invocation_context(&view, &p1_population_key()),
        &pre_document,
        &post_document,
        &declared,
        &mut pre_meter,
        &mut post_meter,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    );
    match outcome {
        AdmissionOutcome::Refused(refusal) => {
            assert_eq!(refusal.code, Code::FrameViolation);
            assert_eq!(
                refusal.cause,
                ModelRefusalCause::FrameTypeChanged {
                    object: "a1".to_owned(),
                    pre_type: DeclarationKey::fixture("model.A"),
                    post_type: DeclarationKey::fixture("model.B"),
                }
            );
            assert!(refusal.detail.contains("a1"));
        }
        other => panic!(
            "expected Refused(frame_violation/unauthorized-change) -- a mid-lifetime type \
             change has no authorization path, got {other:?}"
        ),
    }
}

/// Item 8: a subtype (`model.B`) created and deleted under a supertype
/// (`model.A`) grant admits -- `enforce_frame` decides `creates`/`deletes`
/// membership by conformance (`crate::model::index::ModelIndex::conforms`),
/// not exact type equality, exactly like `all_instances`'s own subtype
/// selection (`tests/model_population.rs`'s `l01_*` test).
#[test]
#[trace(
    "FSpec-TC-198",
    "FSpec-FR-046-AC-3",
    "FSpec-V1-EXPR-022",
    "FSpec-FR-013-AC-6"
)]
fn invocation_admits_a_subtype_created_and_deleted_under_a_supertype_grant() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);
    let pre_document = p1("test/orders"); // a1, a2, b1
    let post_document = PopulationDocument {
        model_identity: "test/orders".to_owned(),
        members: vec![
            member("a1", "model.A"),
            member("a2", "model.A"),
            member("b9", "model.B"),
        ],
    };
    let effect = OperationEffect {
        modifies: Vec::new(),
        creates: vec![DeclarationKey::fixture("model.A")],
        deletes: vec![DeclarationKey::fixture("model.A")],
        ..Default::default()
    };
    let declared = InvocationDelta {
        effect: &effect,
        declared_created: &["b9".to_owned()],
        declared_deleted: &["b1".to_owned()],
    };
    let mut pre_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let mut post_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let outcome = admit_invocation(
        invocation_context(&view, &p1_population_key()),
        &pre_document,
        &post_document,
        &declared,
        &mut pre_meter,
        &mut post_meter,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    );
    match outcome {
        AdmissionOutcome::Admitted(_) => {}
        other => panic!(
            "expected Admitted -- model.B conforms to the declared model.A creates/deletes \
             grant, got {other:?}"
        ),
    }
}

/// PR #168 review round 5: `check_declared_delta`'s own `DuplicateDeclaredIdentity`
/// branch (FR-046: "no duplicate within either list") had no test of its
/// own -- every other `delta_mismatch` branch (overlap, full-set mismatch)
/// was exercised, but declaring the *same* identity twice in one list
/// (`created = ["o1", "o1"]`) never was. `Code::PopulationDeltaMismatch`/
/// cause `delta-disagreement`, the typed `DuplicateDeclaredIdentity {
/// identity: "o1" }` variant specifically.
///
/// Mutation used: in `check_declared_delta`, deleted the
/// `if !identities.insert(identity.clone()) { return Err(delta_mismatch(...)); }`
/// block entirely (the whole `DuplicateDeclaredIdentity` branch), leaving
/// only the overlap and full-set-equality checks below it. This test went
/// red as expected (`Admitted` instead of `Refused` -- `o1` is created and
/// the duplicate declaration collapses into the same single-membered set
/// the complete computed set already agrees with, once nothing catches the
/// duplicate itself); reverted.
#[test]
#[trace("FSpec-FR-046-AC-3")]
fn invocation_refuses_a_declared_delta_that_declares_the_same_identity_twice() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);
    let effect = OperationEffect {
        modifies: Vec::new(),
        creates: vec![DeclarationKey::fixture("model.A")],
        deletes: Vec::new(),
        ..Default::default()
    };
    let post_document = PopulationDocument {
        model_identity: "test/orders".to_owned(),
        members: vec![
            member("a1", "model.A"),
            member("a2", "model.A"),
            member("b1", "model.B"),
            member("o1", "model.A"),
        ],
    };
    let declared = InvocationDelta {
        effect: &effect,
        declared_created: &["o1".to_owned(), "o1".to_owned()],
        declared_deleted: &[],
    };
    let mut pre_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let mut post_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let outcome = admit_invocation(
        invocation_context(&view, &p1_population_key()),
        &p1("test/orders"),
        &post_document,
        &declared,
        &mut pre_meter,
        &mut post_meter,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    );
    match outcome {
        AdmissionOutcome::Refused(refusal) => {
            assert_eq!(refusal.code, Code::PopulationDeltaMismatch);
            assert_eq!(
                refusal.cause,
                ModelRefusalCause::DuplicateDeclaredIdentity {
                    identity: "o1".to_owned(),
                }
            );
        }
        other => {
            panic!("expected Refused(population_delta_mismatch/delta-disagreement), got {other:?}")
        }
    }
}

/// Item 4 (FR-046): the invocation's own declared created/deleted identity
/// lists must equal the complete computed sets [`enforce_frame`] derives
/// from the two documents. Here the operation's own frame authorizes
/// deleting `a2` (so the frame check itself passes), but the invocation
/// declares no delta at all -- `Code::PopulationDeltaMismatch`/cause
/// `delta-disagreement`, the same cause the native runtime's own
/// `declared_deltas` uses for this violation.
///
/// Mutation used: in `admit_invocation`, replaced the `enforce_frame(...)`
/// call's `Err` arm with an unconditional fallthrough to
/// `AdmissionOutcome::Admitted(...)` (never propagating a delta refusal).
/// This test went red as expected (`Admitted` instead of `Refused`);
/// reverted.
#[test]
#[trace("FSpec-FR-046-AC-3")]
fn invocation_refuses_a_declared_delta_that_disagrees_with_the_complete_populations() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);
    let effect = deletes_a_effect();
    let declared = InvocationDelta {
        effect: &effect,
        declared_created: &[],
        declared_deleted: &[], // wrong: a2 is actually deleted
    };
    let mut pre_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let mut post_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let outcome = admit_invocation(
        invocation_context(&view, &p1_population_key()),
        &p1("test/orders"),
        &p1_minus_a2("test/orders"),
        &declared,
        &mut pre_meter,
        &mut post_meter,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    );
    match outcome {
        AdmissionOutcome::Refused(refusal) => {
            assert_eq!(refusal.code, Code::PopulationDeltaMismatch);
            assert_eq!(
                refusal.cause,
                ModelRefusalCause::DeclaredDeltaMismatch {
                    declared_created: BTreeSet::new(),
                    declared_deleted: BTreeSet::new(),
                    computed_created: BTreeSet::new(),
                    computed_deleted: ["a2".to_owned()].into_iter().collect(),
                }
            );
        }
        other => {
            panic!("expected Refused(population_delta_mismatch/delta-disagreement), got {other:?}")
        }
    }
}

/// FR-046's other declared-delta requirement: the same identity may not be
/// declared both created and deleted in one invocation, regardless of what
/// the two documents actually show (here, pre and post are identical, so
/// there is no real change at all).
///
/// No isolated mutation pins this test to `check_declared_delta`'s own
/// overlap check specifically: `computed_created`/`computed_deleted` are
/// always disjoint by construction (an object can only be classified
/// created *or* deleted, never both, in `enforce_frame`'s own loops), so a
/// declared pair that overlaps can never coincidentally equal both computed
/// sets either -- the final full-set-equality check below the overlap check
/// already refuses this same input on its own. Disabling only the overlap
/// check (removing its `if let Some(overlap) = ...` block) leaves this test
/// green, still refused via the equality check, with an unchanged code/cause
/// (`PopulationDeltaMismatch`/`delta-disagreement`) but a different detail
/// message. The overlap check is kept for a clearer diagnostic message and
/// to mirror the native runtime's own `declared_deltas` shape, not because
/// this test independently proves it fires.
#[test]
#[trace("FSpec-FR-046-AC-3")]
fn invocation_refuses_a_declared_delta_that_declares_the_same_identity_created_and_deleted() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);
    let effect = OperationEffect {
        modifies: Vec::new(),
        creates: vec![DeclarationKey::fixture("model.A")],
        deletes: vec![DeclarationKey::fixture("model.A")],
        ..Default::default()
    };
    let declared = InvocationDelta {
        effect: &effect,
        declared_created: &["a2".to_owned()],
        declared_deleted: &["a2".to_owned()],
    };
    let mut pre_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let mut post_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let outcome = admit_invocation(
        invocation_context(&view, &p1_population_key()),
        &p1("test/orders"),
        &p1("test/orders"),
        &declared,
        &mut pre_meter,
        &mut post_meter,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    );
    match outcome {
        AdmissionOutcome::Refused(refusal) => {
            assert_eq!(refusal.code, Code::PopulationDeltaMismatch);
            assert_eq!(
                refusal.cause,
                ModelRefusalCause::DeclaredCreateDeleteOverlap {
                    identity: "a2".to_owned(),
                }
            );
            // PR #168 review round 2, finding 6: pin the overlap check's own
            // detail text too, not just its code/cause -- now that `cause`
            // is the typed `DeclaredCreateDeleteOverlap` variant, the
            // `assert_eq!` above already discriminates this branch from the
            // other `delta_mismatch` call sites on its own, but the detail
            // text stays pinned as well for the message-content guarantee.
            assert!(
                refusal.detail.contains("both created and deleted"),
                "expected the overlap check's own detail text, got {:?}",
                refusal.detail
            );
        }
        other => {
            panic!("expected Refused(population_delta_mismatch/delta-disagreement), got {other:?}")
        }
    }
}

/// TC-291 (FR-089-AC-1): `PopulationId` is the structural key of the
/// `population_key` declaring it. Two independent admissions of the same
/// `population_key` mint the same id; a distinct `population_key` mints a
/// different id.
#[test]
#[trace("TC-291", "FR-089-AC-1")]
fn tc_291_population_id_is_deterministic_over_its_admission_preimage() {
    let domain_package = fixture_f1_with_second_population();
    let view = view_of(&domain_package);

    let admit = |view: &EffectiveView, key: &DeclarationKey| {
        let mut meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
        let model_identity = view.model_selection().identity.clone();
        match admit_binding(
            view,
            &p1(&model_identity),
            key,
            GeneralizationClosure::Closed,
            Some(3),
            &mut meter,
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        ) {
            AdmissionOutcome::Admitted(binding) => binding.population_id(),
            other => panic!("expected an admitted binding, got {other:?}"),
        }
    };

    // Step 1: two independent Direct admissions of the same document,
    // domain package and population_key mint the same identity.
    let direct_1 = admit(&view, &p1_population_key());
    let direct_1_again = admit(&view, &p1_population_key());
    assert_eq!(direct_1, direct_1_again);

    // Step 2: the same document/package, a distinct population_key ->
    // a different identity.
    let direct_second_key = admit(&view, &second_population_key());
    assert_ne!(direct_second_key, direct_1);
}

#[test]
#[trace("TC-291", "FR-084-AC-1")]
fn invalid_population_member_is_refused_before_identity_is_minted() {
    let view = view_of(&fixture_f1());
    let mut document = p1("test/orders");
    document.members[0].type_identity = DeclarationKey::fixture("foreign.Type");
    let outcome = admit_binding(
        &view,
        &document,
        &p1_population_key(),
        GeneralizationClosure::Closed,
        Some(3),
        &mut AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    );
    assert!(matches!(
        outcome,
        AdmissionOutcome::Refused(ModelRefusal {
            code: Code::ForeignReference,
            cause: ModelRefusalCause::ForeignType { member, type_name },
            ..
        }) if member == "a1" && type_name == DeclarationKey::fixture("foreign.Type")
    ));
}

/// Binding admission's member-type conformance walk uses the
/// caller's own `PopulationAdmissionLimits::ancestor_steps`, not a fixed
/// ceiling. A population declaring only `model.A` admits P1's `b1` (a
/// `model.B`, one generalization step below `model.A`) at
/// `ancestor_steps: 1`, and refuses it at `ancestor_steps: 0` with
/// `resource_exhausted` naming that bound.
#[trace("TC-720", "FR-255-AC-1")]
#[test]
#[trace("TC-220", "FR-082-AC-3")]
fn binding_admission_walks_member_types_under_the_callers_ancestor_steps() {
    let domain_package = DomainPackage::new(
        DomainPackageRef::fixture("bundle.n01"),
        vec![
            object_type("model.A", vec![]),
            object_type("model.B", vec!["model.A"]),
            population_record(P1_POPULATION, &["model.A"], Extent::Closed),
        ],
    );
    let view = view_of(&domain_package);
    let admit = |ancestor_steps: u64| {
        admit_binding(
            &view,
            &p1("test/orders"),
            &p1_population_key(),
            GeneralizationClosure::Closed,
            Some(3),
            &mut AdmissionMeter::new(PopulationAdmissionLimits {
                ancestor_steps,
                ..PopulationAdmissionLimits::UNLIMITED
            }),
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        )
    };

    assert!(
        matches!(admit(1), AdmissionOutcome::Admitted(_)),
        "one generalization step must be admitted at ancestor_steps 1"
    );
    match admit(0) {
        AdmissionOutcome::Refused(refusal) => {
            assert_eq!(refusal.code, Code::ResourceExhausted);
            assert_eq!(
                refusal.cause,
                ModelRefusalCause::ancestor_steps(
                    DeclarationKey::fixture("model.B"),
                    0,
                    fsl_foundation::Setting::AdmissionAncestorSteps,
                )
            );
            let exceeded = refusal
                .cause
                .denial()
                .expect("a step ceiling is a denied charge");
            assert_eq!(
                exceeded.setting(),
                fsl_foundation::Setting::AdmissionAncestorSteps
            );
            assert_eq!(
                exceeded.actual(),
                u128::from(match &refusal.cause {
                    ModelRefusalCause::AncestorSteps { limit, .. }
                    | ModelRefusalCause::FamilySteps { limit, .. } => *limit,
                    other => panic!("unexpected {other:?}"),
                }) + 1
            );
        }
        other => panic!("expected Refused(AncestorSteps, limit 0), got {other:?}"),
    }
}

/// TC-198 L12: PA2 declares member types `[A]` only, over P1 where `b1` is a
/// direct subtype `B` of `A`. The identity check covers `a1` and `a2` before
/// any edge, so only `b1`'s coverage walk follows an edge, exactly one.
/// `ancestor_steps: 1` admits. `ancestor_steps: 0` is exactly
/// `incomplete(ancestor_steps, 0, 0, 1, admission.ancestor-edge)` at stage
/// `population-admission` with no binding. With `population_members: 3`,
/// `work_units: 2` and `ancestor_steps: 0`, the `binding.member` charge of
/// `b1` is denied first, so no edge is followed and the result is
/// `incomplete(work_units, 2, 2, 1, binding.member)`.
///
/// Mutation used (derived by reading, not executed): charging the edge
/// before the member's `binding.member` charge turns the third run into an
/// `ancestor_steps` denial; reporting the walk ceiling with a different
/// `consumed`, `next_charge` or charge point fails the field assertions.
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-10")]
fn l12_admission_ancestor_edge_denial_is_the_exact_record_and_the_member_charge_wins_first() {
    let domain_package = DomainPackage::new(
        DomainPackageRef::fixture("bundle.n01"),
        vec![
            object_type("model.A", vec![]),
            object_type("model.B", vec!["model.A"]),
            population_record(P1_POPULATION, &["model.A"], Extent::Closed),
        ],
    );
    let view = view_of(&domain_package);
    let admit = |limits: PopulationAdmissionLimits| {
        admit_binding(
            &view,
            &p1("test/orders"),
            &p1_population_key(),
            GeneralizationClosure::Closed,
            Some(3),
            &mut AdmissionMeter::new(limits),
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        )
    };

    assert!(matches!(
        admit(PopulationAdmissionLimits {
            ancestor_steps: 1,
            ..PopulationAdmissionLimits::UNLIMITED
        }),
        AdmissionOutcome::Admitted(_)
    ));

    let AdmissionOutcome::Refused(refusal) = admit(PopulationAdmissionLimits {
        ancestor_steps: 0,
        ..PopulationAdmissionLimits::UNLIMITED
    }) else {
        panic!("a zero ancestor_steps limit must deny the first followed edge");
    };
    assert_eq!(refusal.code, Code::ResourceExhausted);
    let fields = refusal
        .cause
        .catalog_fields()
        .expect("a walk ceiling carries its denied-charge record");
    for (name, expected) in [
        ("stage", "population-admission"),
        ("limit_kind", "ancestor_steps"),
        ("limit", "0"),
        ("consumed", "0"),
        ("next_charge", "1"),
        ("charge_point", "admission.ancestor-edge"),
    ] {
        assert_eq!(
            fields.get(name).map(String::as_str),
            Some(expected),
            "{name} in {fields:?}"
        );
    }

    match admit(PopulationAdmissionLimits {
        population_members: 3,
        work_units: 2,
        ancestor_steps: 0,
    }) {
        AdmissionOutcome::Incomplete(incomplete) => {
            assert_eq!(incomplete.limit_kind, AdmissionLimitKind::WorkUnits);
            assert_eq!(incomplete.limit, 2);
            assert_eq!(incomplete.consumed, 2);
            assert_eq!(incomplete.next_charge, 1);
            assert_eq!(incomplete.charge_point, AdmissionChargePoint::BindingMember);
        }
        other => {
            panic!("the binding.member charge of b1 must be denied before its edge, got {other:?}")
        }
    }
}

/// Normalizes `domain_package` under `limits` and, only when normalization
/// completes, admits [`p1`] into [`P1_POPULATION`] against the resulting
/// view: the whole admission pipeline, whose one normalization is metered
/// by the caller's own `limits`.
fn admit_p1_under(
    domain_package: &DomainPackage,
    limits: ModelNormalizationLimits,
) -> Result<AdmissionOutcome, Box<NormalizeOutcome>> {
    let view = match crate::kernel::normalize(domain_package, limits) {
        NormalizeOutcome::Completed(view) => view,
        other => return Err(Box::new(other)),
    };
    Ok(admit_binding(
        &view,
        &p1("test/orders"),
        &p1_population_key(),
        GeneralizationClosure::Closed,
        Some(3),
        &mut AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    ))
}

/// Admission is bounded by the caller's own normalization limits.
/// F1 has four declaration records; `declaration_records = 4` admits, and
/// `declaration_records = 3` stops the pipeline before admission with an
/// incomplete result naming `declaration_records` and its limit, where the
/// earlier admission path re-normalized under unlimited limits of its
/// own.
///
/// Mutation used: raising the tight limit to 4 turns the refusal
/// assertion red, since the package then fits.
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-1")]
fn qsl204_an_over_limit_domain_package_refuses_admission_naming_the_limit() {
    let domain_package = fixture_f1();
    assert_eq!(domain_package.records.len(), 4);

    let fits = ModelNormalizationLimits {
        declaration_records: 4,
        ..ModelNormalizationLimits::UNLIMITED
    };
    assert!(
        matches!(
            admit_p1_under(&domain_package, fits),
            Ok(AdmissionOutcome::Admitted(_))
        ),
        "a package within its limits admits"
    );

    let over = ModelNormalizationLimits {
        declaration_records: 3,
        ..ModelNormalizationLimits::UNLIMITED
    };
    match admit_p1_under(&domain_package, over).map_err(|outcome| *outcome) {
        Err(NormalizeOutcome::Incomplete(incomplete)) => {
            assert_eq!(
                incomplete.limit_kind,
                ModelNormalizationLimitKind::DeclarationRecords
            );
            assert_eq!(incomplete.limit, 3);
            assert_eq!(incomplete.next_charge, 4);
        }
        other => panic!("expected an incomplete result naming declaration_records, got {other:?}"),
    }
}

/// A diamond with an edge above its join and one across it: `model.Z`;
/// `model.A -> model.Z`; `model.B -> model.A`; `model.C -> model.A`;
/// `model.D -> model.B, model.C, model.A`, with [`P1_POPULATION`] closed over
/// all five. `D`'s closure holds six distinct `supertypes` edges over five
/// types; its three ancestor paths to `Z` follow eight edges between them,
/// since `A -> Z` lies on all three.
fn fixture_diamond() -> DomainPackage {
    DomainPackage::new(
        DomainPackageRef::fixture("bundle.diamond"),
        vec![
            object_type("model.Z", vec![]),
            object_type("model.A", vec!["model.Z"]),
            object_type("model.B", vec!["model.A"]),
            object_type("model.C", vec!["model.A"]),
            object_type("model.D", vec!["model.B", "model.C", "model.A"]),
            population_record(
                P1_POPULATION,
                &["model.A", "model.B", "model.C", "model.D", "model.Z"],
                Extent::Closed,
            ),
        ],
    )
}

/// The same bound on the build phases themselves. Ancestor-path
/// enumeration is the one part of normalization bounded while it runs
/// (`ancestor_steps`), an edge count over `D`'s whole closure (FR-082,
/// NFR-012), each distinct edge charged once however many paths reach it:
/// the diamond's six distinct edges are admitted at `ancestor_steps = 6`,
/// and `ancestor_steps = 5` refuses `ancestor-steps` naming `model.D` and
/// the bound, before admission runs, although no path is longer than three
/// steps.
///
/// What each bound rules out: counting per path (8 edges) refuses at 6;
/// counting types (5) admits at 5; a chain depth (3) admits at 5.
#[trace("TC-720", "FR-255-AC-1")]
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-1")]
fn qsl204_a_diamond_over_ancestor_steps_refuses_admission_naming_the_limit() {
    let domain_package = fixture_diamond();

    let fits = ModelNormalizationLimits {
        ancestor_steps: 6,
        ..ModelNormalizationLimits::UNLIMITED
    };
    assert!(
        matches!(
            admit_p1_under(&domain_package, fits),
            Ok(AdmissionOutcome::Admitted(_))
        ),
        "a diamond within its ancestor_steps admits"
    );

    let over = ModelNormalizationLimits {
        ancestor_steps: 5,
        ..ModelNormalizationLimits::UNLIMITED
    };
    match admit_p1_under(&domain_package, over).map_err(|outcome| *outcome) {
        Err(NormalizeOutcome::Incomplete(incomplete)) => {
            assert_eq!(
                incomplete,
                fsl_semantics::model::accounting::NormalizationIncomplete {
                    limit_kind: fsl_semantics::model::accounting::NormalizationLimitKind::AncestorSteps,
                    limit: 5,
                    consumed: 5,
                    next_charge: 1,
                    charge_point: fsl_semantics::model::accounting::NormalizationChargePoint::ModelAncestorEdge,
                }
            );
        }
        other => panic!("expected an ancestor-steps denial, got {other:?}"),
    }
}

/// An effective view owns the domain
/// package it was normalized from, and admission takes no other package.
/// So a view can no longer be paired with a package whose content differs
/// under the same `model_selection` header:
///
/// - `B -> A` and `A -> B` under one header each admit into the universe of
///   their own view -- rooted at their own root type, never the other's.
/// - A cyclic package under that header has no view at all: normalization
///   refuses it, and `admit_binding` has no parameter through which the
///   cyclic package could be offered alongside some other package's view.
#[test]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-1")]
fn qsl204_admission_reads_the_domain_package_the_view_was_normalized_from() {
    let forward = fixture_f1();
    let mut reversed = fixture_f1();
    reversed.records[0] = object_type("model.A", vec!["model.B"]);
    reversed.records[1] = object_type("model.B", vec![]);
    assert_eq!(forward.model_selection, reversed.model_selection);

    for domain_package in [&forward, &reversed] {
        let view = view_of(domain_package);
        assert_eq!(view.domain_package(), domain_package);
        let binding = admitted_binding(&view, &p1("test/orders"));
        assert_eq!(binding.model_selection(), view.model_selection());
        assert_eq!(
            binding.universe(),
            &view
                .object_universe()
                .identity(&crate::kernel::bounds(), &crate::kernel::storage())
                .expect("the universe has a root type")
        );
    }
    let forward_root = type_id(&view_of(&forward), "model.A");
    let reversed_root = type_id(&view_of(&reversed), "model.B");
    assert_eq!(
        view_of(&forward).object_universe().root_types,
        vec![forward_root]
    );
    assert_eq!(
        view_of(&reversed).object_universe().root_types,
        vec![reversed_root]
    );
    assert_ne!(
        view_of(&forward)
            .object_universe()
            .identity(&crate::kernel::bounds(), &crate::kernel::storage())
            .expect("the universe has a root type"),
        view_of(&reversed)
            .object_universe()
            .identity(&crate::kernel::bounds(), &crate::kernel::storage())
            .expect("the universe has a root type")
    );

    let mut cyclic = fixture_f1();
    cyclic.records[0] = object_type("model.A", vec!["model.B"]);
    assert_eq!(cyclic.model_selection, forward.model_selection);
    assert!(
        matches!(
            crate::kernel::normalize(&cyclic, ModelNormalizationLimits::UNLIMITED),
            NormalizeOutcome::Refused(_)
        ),
        "a cyclic package yields no view to admit against"
    );
}

/// TC-240 step 3 (FR-084-AC-5, FSpec FR-153-AC-9): a binding admitted with
/// no declared maximum selects all three qualifying members, with no
/// cardinality refusal, and its result carries no bound: the unbounded
/// `Set<Reference<T>>`.
#[test]
#[trace("TC-240", "FR-084-AC-5")]
fn an_unbounded_binding_selects_every_member_with_no_bound() {
    let domain_package = fixture_f1();
    let view = view_of(&domain_package);
    let mut admission = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let binding = match admit_binding(
        &view,
        &p1("test/orders"),
        &p1_population_key(),
        GeneralizationClosure::Closed,
        None,
        &mut admission,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    ) {
        AdmissionOutcome::Admitted(binding) => binding,
        other => panic!("expected an admitted binding, got {other:?}"),
    };
    assert_eq!(binding.declared_maximum(), None);
    let exec = TestExec::roomy();
    let selected = match all_instances(
        &binding,
        &DeclarationKey::fixture("model.A"),
        exec.bounds(),
        exec.storage(),
    ) {
        AllInstancesOutcome::Completed(set) => set,
        other => panic!("expected a completed selection, got {other:?}"),
    };
    assert_eq!(selected.len(), 3);
    assert_eq!(selected.bound(), None);
}

/// TC-410 (FR-084-AC-7): object types `A <- B`, `C, D <- E` and `X` form
/// three supertype components; a member admitted in each component's own
/// population carries that component's universe, distinct from the other
/// components', and its object component is the authored identity.
#[test]
#[trace("TC-410", "FR-084-AC-7")]
fn tc_410_each_connected_component_has_its_own_object_universe() {
    let domain_package = DomainPackage::new(
        DomainPackageRef::fixture("bundle.tc410"),
        vec![
            object_type("model.A", vec![]),
            object_type("model.B", vec!["model.A"]),
            object_type("model.C", vec![]),
            object_type("model.D", vec![]),
            object_type("model.E", vec!["model.C", "model.D"]),
            object_type("model.X", vec![]),
            population_record("model.pop.p1", &["model.A", "model.B"], Extent::Closed),
            population_record("model.pop.p2", &["model.C", "model.E"], Extent::Closed),
            population_record("model.pop.p3", &["model.X"], Extent::Closed),
        ],
    );
    let view = view_of(&domain_package);
    let exec = TestExec::roomy();
    let mut observed = Vec::new();
    for (population, member_type, object, queried) in [
        ("model.pop.p1", "model.B", "b1", "model.A"),
        ("model.pop.p2", "model.E", "e1", "model.C"),
        ("model.pop.p3", "model.X", "x1", "model.X"),
    ] {
        let document = PopulationDocument {
            model_identity: "test/orders".to_owned(),
            members: vec![member(object, member_type)],
        };
        let binding = match admit_binding(
            &view,
            &document,
            &DeclarationKey::fixture(population),
            GeneralizationClosure::Closed,
            Some(1),
            &mut AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED),
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        ) {
            AdmissionOutcome::Admitted(binding) => binding,
            other => panic!("{population}: expected an admitted binding, got {other:?}"),
        };
        let selected = match all_instances(
            &binding,
            &DeclarationKey::fixture(queried),
            exec.bounds(),
            exec.storage(),
        ) {
            AllInstancesOutcome::Completed(set) => set,
            other => panic!("{population}: expected a completed selection, got {other:?}"),
        };
        let [key] = selected.members().iter().collect::<Vec<_>>()[..] else {
            panic!(
                "{population}: one selected member: {:?}",
                selected.members()
            );
        };
        assert_eq!(key.object, object, "{population}");
        assert_eq!(
            key.type_identity,
            type_id(&view, member_type),
            "{population}"
        );
        observed.push(key.universe.clone());
    }
    assert_eq!(
        observed.iter().collect::<BTreeSet<_>>().len(),
        3,
        "three components, three distinct universes"
    );
}

// ---------------------------------------------------------------------------
// FSpec FR-013-AC-7, AC-8 and AC-9: frame accounting and receiver-scoped
// entries, decided over a population invocation.
// ---------------------------------------------------------------------------

/// `model.A`, `model.B <= A`, `model.C <= B`, `model.D <= C`, with `A.x`
/// redefined by `B.x`, `B.x` by `C.x` and `C.x` by `D.x`: a write of `D.x`
/// follows three `redefines` links to reach `A.x`. `model.Plain` is an
/// unrelated type with its own field `model.Plain.x`.
fn four_link_chain_bundle() -> DomainPackage {
    DomainPackage::new(
        DomainPackageRef::fixture("bundle.redef.four"),
        vec![
            object_type("model.A", vec![]),
            object_type("model.B", vec!["model.A"]),
            object_type("model.C", vec!["model.B"]),
            object_type("model.D", vec!["model.C"]),
            object_type("model.Plain", vec![]),
            field_member("model.A.x", "model.A", "model.A"),
            field_member_redefining("model.B.x", "model.B", "model.A", Some("model.A.x"), vec![]),
            field_member_redefining("model.C.x", "model.C", "model.A", Some("model.B.x"), vec![]),
            field_member_redefining("model.D.x", "model.D", "model.A", Some("model.C.x"), vec![]),
            field_member("model.Plain.x", "model.Plain", "model.A"),
            population_record(
                P1_POPULATION,
                &["model.A", "model.B", "model.C", "model.D", "model.Plain"],
                Extent::Closed,
            ),
        ],
    )
}

fn document_of(members: Vec<PopulationMember>) -> PopulationDocument {
    PopulationDocument {
        model_identity: "test/orders".to_owned(),
        members,
    }
}

/// One invocation of `effect` over `pre` and `post` with the given binding
/// and declared deletions, its frame check under `work_units`.
fn run_frame(
    domain_package: &DomainPackage,
    effect: &OperationEffect,
    binding: &InvocationBinding<'_>,
    pre: Vec<PopulationMember>,
    post: Vec<PopulationMember>,
    deleted: &[&str],
    work_units: u64,
) -> AdmissionOutcome {
    let view = view_of(domain_package);
    let declared_deleted: Vec<String> = deleted.iter().map(|object| (*object).to_owned()).collect();
    let declared = InvocationDelta {
        effect,
        declared_created: &[],
        declared_deleted: &declared_deleted,
    };
    let mut pre_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let mut post_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let mut frame_meter = AdmissionMeter::new(PopulationAdmissionLimits {
        work_units,
        ..PopulationAdmissionLimits::UNLIMITED
    });
    admit_invocation_bound(
        invocation_context(&view, &p1_population_key()),
        &document_of(pre),
        &document_of(post),
        &declared,
        binding,
        &mut pre_meter,
        &mut post_meter,
        &mut frame_meter,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    )
}

fn assert_frame_violation(outcome: AdmissionOutcome, object: &str, field: Option<&str>) {
    match outcome {
        AdmissionOutcome::Refused(refusal) => {
            assert_eq!(refusal.code, Code::FrameViolation);
            assert_eq!(refusal.cause.as_str(), "unauthorized-change");
            match (&refusal.cause, field) {
                (
                    ModelRefusalCause::FrameFieldWriteOutsideGrant {
                        object: at,
                        field: key,
                    },
                    Some(name),
                ) => {
                    assert_eq!((at.as_str(), key.node.as_str()), (object, name));
                }
                (ModelRefusalCause::FrameDeleteOutsideGrant { object: at, .. }, None) => {
                    assert_eq!(at.as_str(), object);
                }
                (other, _) => panic!("unexpected cause {other:?}"),
            }
        }
        other => panic!("expected Refused(frame_violation), got {other:?}"),
    }
}

/// FSpec FR-013-AC-7: a write of `model.D.x`, which reaches the granted
/// `model.A.x` through `k = 3` `redefines` links, consumes exactly `1 + k`
/// work units: one `frame.write` then one `frame.redefines-link` per link.
/// With `work_units` at 4 it is permitted. At `k` or fewer, the check ends
/// `Incomplete` at the denied charge with no frame verdict: at 3 on the
/// third link, with `consumed = 3` and `next_charge = 1`, and at 1 and 2 on
/// the first and second link, which fixes the one `frame.write` before them.
#[test]
#[trace("FSpec-V1-EXPR-022", "FSpec-FR-013-AC-7")]
fn a_write_through_k_redefines_links_consumes_one_write_and_k_link_charges() {
    let domain_package = four_link_chain_bundle();
    let effect = OperationEffect {
        modifies: vec![DeclarationKey::fixture("model.A.x")],
        ..Default::default()
    };
    let pre = || {
        vec![member_with_fields(
            "d1",
            "model.D",
            vec![("model.D.x", vec!["a1"])],
        )]
    };
    let post = || {
        vec![member_with_fields(
            "d1",
            "model.D",
            vec![("model.D.x", vec!["a9"])],
        )]
    };

    let admitted = run_frame(
        &domain_package,
        &effect,
        &InvocationBinding::default(),
        pre(),
        post(),
        &[],
        4,
    );
    assert!(
        matches!(admitted, AdmissionOutcome::Admitted(_)),
        "1 + 3 work units admit the write, got {admitted:?}"
    );

    for limit in [1_u64, 2, 3] {
        let outcome = run_frame(
            &domain_package,
            &effect,
            &InvocationBinding::default(),
            pre(),
            post(),
            &[],
            limit,
        );
        let AdmissionOutcome::Incomplete(incomplete) = outcome else {
            panic!("work_units {limit} must end Incomplete, got {outcome:?}");
        };
        assert_eq!(
            incomplete,
            AdmissionIncomplete {
                limit_kind: AdmissionLimitKind::WorkUnits,
                limit,
                consumed: limit,
                next_charge: 1,
                charge_point: AdmissionChargePoint::FrameRedefinesLink,
            },
            "work_units {limit}"
        );
    }

    // The denial record names the stage, the counter and the charge point.
    let outcome = run_frame(
        &domain_package,
        &effect,
        &InvocationBinding::default(),
        pre(),
        post(),
        &[],
        3,
    );
    let AdmissionOutcome::Incomplete(incomplete) = outcome else {
        panic!("expected Incomplete");
    };
    let fields = incomplete.denial().catalog_fields();
    assert_eq!(fields["limit_kind"], "work_units");
    assert_eq!(fields["charge_point"], "frame.redefines-link");
    assert_eq!(fields["consumed"], "3");
    assert_eq!(fields["next_charge"], "1");
    assert_eq!(fields["limit"], "3");
    assert_eq!(fields["stage"], "population-admission");

    // A write that reaches no grant still charges its links and is then a
    // violation: the walk stops only at a granted member or at the end of
    // the chain.
    let unrelated = run_frame(
        &domain_package,
        &OperationEffect::default(),
        &InvocationBinding::default(),
        pre(),
        post(),
        &[],
        4,
    );
    assert_frame_violation(unrelated, "d1", Some("model.D.x"));
}

/// FSpec FR-013-AC-7: a write to the granted member itself follows no link,
/// so it consumes one work unit: it is permitted under `work_units = 1`.
#[test]
#[trace("FSpec-V1-EXPR-022", "FSpec-FR-013-AC-7")]
fn a_write_to_the_granted_member_charges_one_write_and_no_link() {
    let domain_package = four_link_chain_bundle();
    let effect = OperationEffect {
        modifies: vec![DeclarationKey::fixture("model.A.x")],
        ..Default::default()
    };
    let outcome = run_frame(
        &domain_package,
        &effect,
        &InvocationBinding::default(),
        vec![member_with_fields(
            "a1",
            "model.A",
            vec![("model.A.x", vec!["a1"])],
        )],
        vec![member_with_fields(
            "a1",
            "model.A",
            vec![("model.A.x", vec!["a9"])],
        )],
        &[],
        1,
    );
    assert!(
        matches!(outcome, AdmissionOutcome::Admitted(_)),
        "a granted member costs the one frame.write, got {outcome:?}"
    );
}

/// FSpec FR-013-AC-8: under the receiver-scoped entry `self.x`, a write to
/// `model.A.x` on the receiver is permitted and the same write on another
/// object of the same type is `frame_violation`; under the every-object
/// entry `x`, both writes are permitted.
#[test]
#[trace("FSpec-V1-EXPR-022", "FSpec-FR-013-AC-8")]
fn a_receiver_scoped_modifies_entry_grants_the_receiver_only() {
    let domain_package = four_link_chain_bundle();
    let write = |object: &str, value: &str| {
        member_with_fields(object, "model.A", vec![("model.A.x", vec![value])])
    };
    let receiver_only = OperationEffect {
        receiver_modifies: vec![DeclarationKey::fixture("model.A.x")],
        ..Default::default()
    };
    let every_object = OperationEffect {
        modifies: vec![DeclarationKey::fixture("model.A.x")],
        ..Default::default()
    };
    let run = |effect: &OperationEffect, receiver: &str, changed: &[&str]| {
        let objects = ["r1", "o1"];
        let pre = objects.iter().map(|object| write(object, "a1")).collect();
        let post = objects
            .iter()
            .map(|object| write(object, if changed.contains(object) { "a9" } else { "a1" }))
            .collect();
        run_frame(
            &domain_package,
            effect,
            &InvocationBinding {
                receiver: Some(receiver),
                arguments: &[],
            },
            pre,
            post,
            &[],
            u64::MAX,
        )
    };

    assert!(matches!(
        run(&receiver_only, "r1", &["r1"]),
        AdmissionOutcome::Admitted(_)
    ));
    assert_frame_violation(run(&receiver_only, "r1", &["o1"]), "o1", Some("model.A.x"));
    // Both writes at once: the other object's write is the violation.
    assert_frame_violation(
        run(&receiver_only, "r1", &["r1", "o1"]),
        "o1",
        Some("model.A.x"),
    );
    for changed in [&["r1"][..], &["o1"], &["r1", "o1"]] {
        assert!(
            matches!(
                run(&every_object, "r1", changed),
                AdmissionOutcome::Admitted(_)
            ),
            "an every-object entry grants {changed:?}"
        );
    }
    // With no receiver at all, a receiver-scoped entry grants nothing.
    let no_receiver = run_frame(
        &domain_package,
        &receiver_only,
        &InvocationBinding::default(),
        vec![write("r1", "a1")],
        vec![write("r1", "a9")],
        &[],
        u64::MAX,
    );
    assert_frame_violation(no_receiver, "r1", Some("model.A.x"));
}

/// FSpec FR-013-AC-8: a receiver-scoped entry reaches the receiver's
/// `redefines` chain too: the receiver's `model.D.x` write is covered by
/// `self.x` on `model.A.x`, another object's is not, and the receiver-scoped
/// entry for another type's same-named field grants neither.
#[test]
#[trace("FSpec-V1-EXPR-022", "FSpec-FR-013-AC-8")]
fn a_receiver_scoped_entry_reaches_through_redefines_and_by_declaration_not_name() {
    let domain_package = four_link_chain_bundle();
    let effect = OperationEffect {
        receiver_modifies: vec![DeclarationKey::fixture("model.A.x")],
        ..Default::default()
    };
    let d = |object: &str, value: &str| {
        member_with_fields(object, "model.D", vec![("model.D.x", vec![value])])
    };
    let binding = InvocationBinding {
        receiver: Some("r1"),
        arguments: &[],
    };
    let receiver_write = run_frame(
        &domain_package,
        &effect,
        &binding,
        vec![d("r1", "a1"), d("o1", "a1")],
        vec![d("r1", "a9"), d("o1", "a1")],
        &[],
        u64::MAX,
    );
    assert!(matches!(receiver_write, AdmissionOutcome::Admitted(_)));
    let other_write = run_frame(
        &domain_package,
        &effect,
        &binding,
        vec![d("r1", "a1"), d("o1", "a1")],
        vec![d("r1", "a1"), d("o1", "a9")],
        &[],
        u64::MAX,
    );
    assert_frame_violation(other_write, "o1", Some("model.D.x"));
    let same_name_other_type = run_frame(
        &domain_package,
        &effect,
        &binding,
        vec![member_with_fields(
            "r1",
            "model.Plain",
            vec![("model.Plain.x", vec!["a1"])],
        )],
        vec![member_with_fields(
            "r1",
            "model.Plain",
            vec![("model.Plain.x", vec!["a9"])],
        )],
        &[],
        u64::MAX,
    );
    assert_frame_violation(same_name_other_type, "r1", Some("model.Plain.x"));
}

/// TC-1043 step 5, D1 to D4 (FR-154-AC-9): one frame holding entries of both
/// scopes adds them up. D1: the receiver-scoped `x` of `model.A` and the
/// every-object `x` of `model.Plain` grant the receiver's write and a
/// `Plain` object's write together, and D2 still refuses another `model.A`
/// object's write. D3: `deletes self` and `deletes p` grant the receiver and
/// the argument together; D4: a third object's deletion is refused.
#[test]
#[trace("TC-1043", "FR-154-AC-9")]
fn a_frame_holding_both_scopes_adds_them_up() {
    let domain_package = four_link_chain_bundle();
    let write = |object: &str, type_identity: &str, field: &str, value: &str| {
        member_with_fields(object, type_identity, vec![(field, vec![value])])
    };
    let effect = OperationEffect {
        receiver_modifies: vec![DeclarationKey::fixture("model.A.x")],
        modifies: vec![DeclarationKey::fixture("model.Plain.x")],
        ..Default::default()
    };
    let binding = InvocationBinding {
        receiver: Some("r1"),
        arguments: &[],
    };
    let run = |changed: &[&str]| {
        let state = |post: bool| {
            [
                ("r1", "model.A", "model.A.x"),
                ("o1", "model.A", "model.A.x"),
                ("q1", "model.Plain", "model.Plain.x"),
            ]
            .map(|(object, type_identity, field)| {
                let value = if post && changed.contains(&object) {
                    "a9"
                } else {
                    "a1"
                };
                write(object, type_identity, field, value)
            })
            .into_iter()
            .collect()
        };
        run_frame(
            &domain_package,
            &effect,
            &binding,
            state(false),
            state(true),
            &[],
            u64::MAX,
        )
    };
    // D1: the receiver's `x` and the `Plain` object's `x` change.
    assert!(matches!(run(&["r1", "q1"]), AdmissionOutcome::Admitted(_)));
    // D2: another `model.A` object's `x` is outside both entries.
    assert_frame_violation(run(&["r1", "o1", "q1"]), "o1", Some("model.A.x"));

    // D3 and D4: `deletes self` with `deletes p` bound to `p1`.
    let arguments = [("p".to_owned(), "p1".to_owned())];
    let binding = InvocationBinding {
        receiver: Some("r1"),
        arguments: &arguments,
    };
    let deletes = OperationEffect {
        deletes_receiver: true,
        deletes_arguments: vec!["p".to_owned()],
        ..Default::default()
    };
    let objects = || {
        vec![
            member("r1", "model.A"),
            member("p1", "model.A"),
            member("o1", "model.A"),
        ]
    };
    let delete = |gone: &[&str]| {
        run_frame(
            &domain_package,
            &deletes,
            &binding,
            objects(),
            objects()
                .into_iter()
                .filter(|object| !gone.contains(&object.object.as_str()))
                .collect(),
            gone,
            u64::MAX,
        )
    };
    assert!(matches!(
        delete(&["r1", "p1"]),
        AdmissionOutcome::Admitted(_)
    ));
    assert_frame_violation(delete(&["r1", "p1", "o1"]), "o1", None);
}

/// TC-1043 step 5, D1 and D2 (FR-154-AC-9) over one type: `value` is
/// receiver-scoped and `step` is every-object on the same `Counter`, so the
/// receiver's `value` and any counter's `step` are granted, and another
/// counter's `value` is refused.
#[test]
#[trace("TC-1043", "FR-154-AC-9")]
fn one_type_with_a_receiver_scoped_and_an_every_object_field_adds_them_up() {
    let domain_package = DomainPackage::new(
        DomainPackageRef::fixture("bundle.counter"),
        vec![
            object_type("model.Counter", vec![]),
            field_member("model.Counter.value", "model.Counter", "model.Counter"),
            field_member("model.Counter.step", "model.Counter", "model.Counter"),
            population_record(P1_POPULATION, &["model.Counter"], Extent::Closed),
        ],
    );
    let effect = OperationEffect {
        receiver_modifies: vec![DeclarationKey::fixture("model.Counter.value")],
        modifies: vec![DeclarationKey::fixture("model.Counter.step")],
        ..Default::default()
    };
    let binding = InvocationBinding {
        receiver: Some("c1"),
        arguments: &[],
    };
    let run = |changes: &[(&str, &str)]| {
        let state = |post: bool| {
            ["c1", "c2"]
                .map(|object| {
                    let value = |field: &str| {
                        if post && changes.contains(&(object, field)) {
                            "9"
                        } else {
                            "0"
                        }
                    };
                    member_with_fields(
                        object,
                        "model.Counter",
                        vec![
                            ("model.Counter.value", vec![value("value")]),
                            ("model.Counter.step", vec![value("step")]),
                        ],
                    )
                })
                .into_iter()
                .collect()
        };
        run_frame(
            &domain_package,
            &effect,
            &binding,
            state(false),
            state(true),
            &[],
            u64::MAX,
        )
    };
    // D1: the receiver's `value` and another counter's `step`.
    assert!(matches!(
        run(&[("c1", "value"), ("c2", "step")]),
        AdmissionOutcome::Admitted(_)
    ));
    // D2: another counter's `value` is outside the receiver-scoped entry.
    assert_frame_violation(run(&[("c2", "value")]), "c2", Some("model.Counter.value"));
}

/// The two views of an operation's frame agree: `written_fields` lists the
/// receiver-scoped and every-object fields together, and `is_empty` is false
/// as soon as any one member grants something, so an operation with only a
/// receiver-scoped write or a scoped delete is not a query.
#[test]
#[trace("TC-1043", "FR-154-AC-9")]
fn an_operation_effect_reports_scoped_writes_and_deletes() {
    let key = DeclarationKey::fixture;
    let effect = OperationEffect {
        receiver_modifies: vec![key("model.A.x")],
        modifies: vec![key("model.A.y")],
        ..Default::default()
    };
    let written: Vec<&DeclarationKey> = effect.written_fields().collect();
    assert_eq!(written, vec![&key("model.A.y"), &key("model.A.x")]);

    assert!(OperationEffect::default().is_empty());
    let granting = [
        OperationEffect {
            modifies: vec![key("model.A.y")],
            ..Default::default()
        },
        OperationEffect {
            receiver_modifies: vec![key("model.A.x")],
            ..Default::default()
        },
        OperationEffect {
            deletes_receiver: true,
            ..Default::default()
        },
        OperationEffect {
            deletes_arguments: vec!["p".to_owned()],
            ..Default::default()
        },
    ];
    for effect in granting {
        assert!(!effect.is_empty(), "{effect:?}");
    }
}

/// FSpec FR-013-AC-9: under `deletes self` the receiver's deletion is
/// permitted and any other object's is `frame_violation`; under `deletes p`
/// the argument bound to `p` is permitted and any other is `frame_violation`;
/// under the type-wide `deletes model.A`, any subset of the conforming
/// objects is permitted.
#[test]
#[trace("FSpec-V1-EXPR-022", "FSpec-FR-013-AC-9")]
fn a_scoped_deletes_entry_grants_the_receiver_or_the_argument_only() {
    let domain_package = four_link_chain_bundle();
    let objects = || {
        vec![
            member("r1", "model.A"),
            member("p1", "model.A"),
            member("o1", "model.A"),
        ]
    };
    let without = |gone: &[&str]| -> Vec<PopulationMember> {
        objects()
            .into_iter()
            .filter(|object| !gone.contains(&object.object.as_str()))
            .collect()
    };
    let arguments = [("p".to_owned(), "p1".to_owned())];
    let binding = InvocationBinding {
        receiver: Some("r1"),
        arguments: &arguments,
    };
    let run = |effect: &OperationEffect, gone: &[&str]| {
        run_frame(
            &domain_package,
            effect,
            &binding,
            objects(),
            without(gone),
            gone,
            u64::MAX,
        )
    };

    let receiver = OperationEffect {
        deletes_receiver: true,
        ..Default::default()
    };
    assert!(matches!(
        run(&receiver, &["r1"]),
        AdmissionOutcome::Admitted(_)
    ));
    assert_frame_violation(run(&receiver, &["o1"]), "o1", None);
    assert_frame_violation(run(&receiver, &["p1"]), "p1", None);

    let argument = OperationEffect {
        deletes_arguments: vec!["p".to_owned()],
        ..Default::default()
    };
    assert!(matches!(
        run(&argument, &["p1"]),
        AdmissionOutcome::Admitted(_)
    ));
    assert_frame_violation(run(&argument, &["o1"]), "o1", None);
    assert_frame_violation(run(&argument, &["r1"]), "r1", None);

    let type_wide = OperationEffect {
        deletes: vec![DeclarationKey::fixture("model.A")],
        ..Default::default()
    };
    for gone in [&["r1"][..], &["o1"], &["r1", "o1"], &["r1", "p1", "o1"]] {
        assert!(
            matches!(run(&type_wide, gone), AdmissionOutcome::Admitted(_)),
            "a type-wide entry grants any subset: {gone:?}"
        );
    }
}

/// FR-154-AC-2 (TC-572 step 2): `decide_frame` over the `Counter` package
/// with `c1` and `c2` at `value` 0 and a post with `c2.value` 1. Under
/// `modifies self.value` receiver `c1` is refused `frame_violation`
/// /`unauthorized-change` naming `c2` and `value`, and receiver `c2` returns
/// a `FrameDelta` with empty `created` and `deleted`; under `modifies value`
/// both receivers return a `FrameDelta`.
#[test]
#[trace("TC-572", "FR-154-AC-2")]
fn decide_frame_scopes_a_modifies_entry_to_the_receiver() {
    let counter = DeclarationKey::fixture("model.Counter");
    let value = DeclarationKey::fixture("model.Counter.value");
    let index = ModelIndex::build(DomainPackage::new(
        DomainPackageRef::fixture("bundle.counter"),
        vec![
            object_type("model.Counter", vec![]),
            field_member("model.Counter.value", "model.Counter", "model.Counter"),
        ],
    ));
    let state = |c2_value: i64| -> Vec<FrameObject<'static, i64>> {
        [("c1", 0), ("c2", c2_value)]
            .into_iter()
            .map(|(object, field)| FrameObject {
                object,
                type_identity: counter.clone(),
                fields: BTreeMap::from([(value.clone(), field)]),
            })
            .collect()
    };
    let decide = |effect: &OperationEffect, receiver: &str| {
        decide_frame(
            &FrameDecision {
                index: &index,
                ancestor_steps: 64,
                effect,
                declared_created: &[],
                declared_deleted: &[],
                receiver: Some(receiver),
                arguments: &[],
            },
            &state(0),
            &state(1),
            |_, before, after| Ok(before == after),
            &mut |_: FrameCharge| Ok::<(), std::convert::Infallible>(()),
        )
        .map_err(|stop| match stop {
            FrameStop::Refused(refusal) => Box::new(refusal),
            FrameStop::Denied(never) => match never {},
        })
    };
    let empty = |delta: FrameDelta| (delta.created.is_empty(), delta.deleted.is_empty());

    let own = OperationEffect {
        receiver_modifies: vec![value.clone()],
        ..Default::default()
    };
    let Err(refusal) = decide(&own, "c1") else {
        panic!("a write to c2.value is outside `modifies self.value` on c1");
    };
    assert_eq!(refusal.code, Code::FrameViolation);
    assert_eq!(refusal.cause.as_str(), "unauthorized-change");
    assert_eq!(
        refusal.cause,
        ModelRefusalCause::FrameFieldWriteOutsideGrant {
            object: "c2".to_owned(),
            field: value.clone(),
        }
    );
    let Ok(delta) = decide(&own, "c2") else {
        panic!("the receiver c2 may write its own value");
    };
    assert_eq!(empty(delta), (true, true));

    let every = OperationEffect {
        modifies: vec![DeclarationKey::fixture("model.Counter.value")],
        ..Default::default()
    };
    for receiver in ["c1", "c2"] {
        let Ok(delta) = decide(&every, receiver) else {
            panic!("`modifies value` grants the write for receiver {receiver}");
        };
        assert_eq!(empty(delta), (true, true), "receiver {receiver}");
    }
}

fn node_text(key: &filament_exact::NodeKey) -> String {
    crate::kernel::built(key.to_identity_text(&crate::kernel::bounds(), &crate::kernel::storage()))
        .as_str()
        .to_owned()
}

fn root_text(universe: &filament_exact::UniverseId) -> String {
    node_text(universe.root_type())
}

fn copy_member(member: &PopulationMember) -> PopulationMember {
    PopulationMember {
        object: member.object.clone(),
        type_identity: member.type_identity.clone(),
        field_values: member
            .field_values
            .iter()
            .map(
                |values| fsl_semantics::model::population::MemberFieldValues {
                    field: values.field.clone(),
                    values: values
                        .values
                        .iter()
                        .map(|value| {
                            crate::kernel::built(
                                value.checked_copy(
                                    &crate::kernel::bounds(),
                                    &crate::kernel::storage(),
                                ),
                            )
                        })
                        .collect(),
                },
            )
            .collect(),
    }
}

fn copy_document(document: &PopulationDocument) -> PopulationDocument {
    PopulationDocument {
        model_identity: document.model_identity.clone(),
        members: document.members.iter().map(copy_member).collect(),
    }
}
