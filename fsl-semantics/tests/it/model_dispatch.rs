// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-196: dispatch linking (FR-151), the static/link-time subset (D01-D05).
//!
//! D06-D08 need `dispatch.select`/precondition evaluation or the FR-146
//! call graph, both out of scope for `crate::model::dispatch` (see its
//! module docs) — this file does not claim coverage of them.
//!
//! Fixtures follow TC-195/196's own convention: G is F2-shaped (`model.A`,
//! `model.B`, `model.C`, `model.D`; `B`,`C` -> `A`; `D` -> `B`, `D` -> `C`),
//! using this file's own synthetic node identities rather than TC-195's own
//! `test/orders` ground-truth nodes (`tests/model_normalization.rs` owns
//! the exact ground-truth digests; this file only needs G's structure).

use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use filament_checked::model::domain_package::OperationEffect;
use filament_exact::ValueType;
use fsl_forms::Expression;
use fsl_foundation::diagnostic::Code;
use fsl_semantics::check::{
    checked_dispatch_operation, DispatchBridgeRefusal, DispatchRoot, OperationClauses,
};
use fsl_semantics::model::accounting::{
    ModelNormalizationLimits, NormalizationChargePoint, NormalizationLimitKind, NormalizationMeter,
};
use fsl_semantics::model::dispatch::{
    link_dispatch, DispatchLinkOutcome, GeneralizationClosure, LinkCheckOutcome,
};
use fsl_semantics::model::domain_package::{
    DomainPackage, DomainPackageRecord, Multiplicity, ObjectTypeRecord, OperationMemberRecord,
    OperationResult, ValueTypeRef,
};
use fsl_semantics::model::domain_package_fixture::DomainPackageRefFixture as _;
use fsl_semantics::model::normalize::{ModelRefusalCause, NormalizeOutcome};
use ix_trace_rs::trace;

const TEST_PACKAGE_NAME: &str = "fsl-semantics-integration-tests";

/// Value limits no fixture reaches, and a live-byte owner none fills.
fn roomy() -> (filament_exact::Bounds, filament_exact::StorageBudget) {
    let limits = filament_exact::ValueLimits {
        integer_bits: u64::MAX,
        decimal_digits: u64::MAX,
        scale_expansion: u64::MAX,
        text_input_bytes: u64::MAX,
        text_scalars: u64::MAX,
        normalized_scalars: u64::MAX,
        unit_edges: u64::MAX,
        value_occurrences: u64::MAX,
    };
    (
        filament_exact::Bounds::new(limits, filament_exact::Cancel::new()),
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1 << 30),
    )
}

fn normalize(domain_package: &DomainPackage, limits: ModelNormalizationLimits) -> NormalizeOutcome {
    let (bounds, storage) = roomy();
    fsl_semantics::model::normalize::normalize(domain_package, limits, &bounds, &storage)
}

fn model_types(
    view: &fsl_semantics::model::normalize::EffectiveView,
) -> filament_semantic_value::declaration::TypeEnvironment {
    let (bounds, storage) = roomy();
    fsl_semantics::check::model_type_environment("fixture", view, &bounds, &storage).unwrap()
}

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

/// A parameterless, resultless `size`-shaped operation with an empty effect
/// frame, exactly as much signature as dispatch linking itself inspects.
/// `redefines` is `Some(target)` when this operation declares
/// `model-complete.md:162`'s inline `redefines` property (FSpec's own
/// shape, not a separate redefinition record).
fn operation(
    identity: &str,
    owner: &str,
    has_body: bool,
    redefines: Option<&str>,
) -> DomainPackageRecord {
    DomainPackageRecord::OperationMember(OperationMemberRecord {
        key: DeclarationKey::fixture(identity),
        owner: DeclarationKey::fixture(owner),
        parameters: Vec::new(),
        result: None,
        effect: OperationEffect::default(),
        requires: Vec::new(),
        ensures: Vec::new(),
        has_body,
        redefines: redefines.map(DeclarationKey::fixture),
    })
}

/// G: F2's types/generalizations (`model.A`, `model.B` <= `A`, `model.C` <=
/// `A`, `model.D` <= `B`, `D` <= `C`).
fn fixture_g() -> Vec<DomainPackageRecord> {
    vec![
        object_type("model.A", vec![]),
        object_type("model.B", vec!["model.A"]),
        object_type("model.C", vec!["model.A"]),
        object_type("model.D", vec!["model.B", "model.C"]),
    ]
}

fn effective_view(
    domain_package: &DomainPackage,
) -> fsl_semantics::model::normalize::EffectiveView {
    match normalize(domain_package, ModelNormalizationLimits::UNLIMITED) {
        NormalizeOutcome::Completed(view) => view,
        other => panic!("expected a completed effective view, got {other:?}"),
    }
}

fn unlimited_meter() -> fsl_semantics::model::accounting::NormalizationMeter {
    fsl_semantics::model::accounting::NormalizationMeter::new(ModelNormalizationLimits::UNLIMITED)
}

/// D01: `A.size`/`B.size` (`B.size` redefines `A.size`) each have a body.
/// Every subtype links: `D -> B.size`, `C -> A.size`, `B -> B.size`, `A ->
/// A.size`, with one `dispatch.subtype` and one `dispatch.candidate` per
/// (subtype, candidate) pair, and `dispatch.dominance` only where `D`/`B`
/// have two applicable candidates.
// Neither FR-151-AC-1 nor FR-151-AC-3 tags this test (retagged, PR #144
// review finding #1): AC-1 is about an effective member's provenance, which
// this happy-path linking test never inspects; AC-3 is entirely about
// refusals, and this test has none.
#[trace("FSpec-TC-196")]
#[test]
fn d01_a_closed_diamond_links_every_subtype_to_its_unique_undominated_candidate() {
    let mut records = fixture_g();
    records.push(operation("model.A.size", "model.A", true, None));
    records.push(operation(
        "model.B.size",
        "model.B",
        true,
        Some("model.A.size"),
    ));
    let domain_package = DomainPackage::new(DomainPackageRef::fixture("bundle.g"), records);
    let view = effective_view(&domain_package);

    let mut meter = unlimited_meter();
    let outcome = link_dispatch(
        &view,
        &DeclarationKey::fixture("model.A.size"),
        GeneralizationClosure::Closed,
        &mut meter,
    );

    let LinkCheckOutcome::Completed(DispatchLinkOutcome::Linked(table)) = outcome else {
        panic!("expected a linked dispatch table, got {outcome:?}");
    };
    let linked = |subtype: &str| {
        table
            .linked_for(&DeclarationKey::fixture(subtype))
            .map(|c| c.node.clone())
    };
    assert_eq!(linked("model.D"), Some("model.B.size".to_owned()));
    assert_eq!(linked("model.C"), Some("model.A.size".to_owned()));
    assert_eq!(linked("model.B"), Some("model.B.size".to_owned()));
    assert_eq!(linked("model.A"), Some("model.A.size".to_owned()));

    // Eight dispatch.candidate charges (2 candidates x 4 subtypes), one
    // dispatch.subtype per subtype, and dispatch.dominance only for D and B
    // (the two subtypes with more than one applicable candidate).
    let admitted = meter.admitted_charges();
    let candidate_count = admitted
        .iter()
        .filter(|c| **c == NormalizationChargePoint::DispatchCandidate)
        .count();
    let subtype_count = admitted
        .iter()
        .filter(|c| **c == NormalizationChargePoint::DispatchSubtype)
        .count();
    let dominance_count = admitted
        .iter()
        .filter(|c| **c == NormalizationChargePoint::DispatchDominance)
        .count();
    assert_eq!(candidate_count, 8);
    assert_eq!(subtype_count, 4);
    assert_eq!(dominance_count, 2);
}

/// D05 (`model-complete.md:156`, FR-151-AC-3: "an abstract subtype is
/// never a dispatch target"): the same diamond as
/// [`d01_a_closed_diamond_links_every_subtype_to_its_unique_undominated_candidate`],
/// with `model.B` declared abstract. `B` never enters the linked table at
/// all (not even as a no-applicable refusal); `D` still links to
/// `B.size` (an abstract type's own concrete subtypes remain valid
/// candidates and targets), and the charge counts drop by exactly `B`'s own
/// share (one fewer subtype, two fewer candidate checks, one fewer
/// dominance enumeration since only `D` still has two applicable
/// candidates).
#[trace("FSpec-TC-196")]
#[test]
fn an_abstract_subtype_is_never_linked_as_a_dispatch_target() {
    let mut records = fixture_g();
    for record in &mut records {
        if let DomainPackageRecord::ObjectType(object) = record {
            if object.key == DeclarationKey::fixture("model.B") {
                object.abstract_type = true;
            }
        }
    }
    records.push(operation("model.A.size", "model.A", true, None));
    records.push(operation(
        "model.B.size",
        "model.B",
        true,
        Some("model.A.size"),
    ));
    let domain_package = DomainPackage::new(DomainPackageRef::fixture("bundle.g"), records);
    let view = effective_view(&domain_package);

    let mut meter = unlimited_meter();
    let outcome = link_dispatch(
        &view,
        &DeclarationKey::fixture("model.A.size"),
        GeneralizationClosure::Closed,
        &mut meter,
    );

    let LinkCheckOutcome::Completed(DispatchLinkOutcome::Linked(table)) = outcome else {
        panic!("expected a linked dispatch table, got {outcome:?}");
    };
    let linked = |subtype: &str| {
        table
            .linked_for(&DeclarationKey::fixture(subtype))
            .map(|c| c.node.clone())
    };
    assert_eq!(
        linked("model.B"),
        None,
        "abstract B is never a dispatch target"
    );
    assert_eq!(linked("model.D"), Some("model.B.size".to_owned()));
    assert_eq!(linked("model.C"), Some("model.A.size".to_owned()));
    assert_eq!(linked("model.A"), Some("model.A.size".to_owned()));

    let admitted = meter.admitted_charges();
    let candidate_count = admitted
        .iter()
        .filter(|c| **c == NormalizationChargePoint::DispatchCandidate)
        .count();
    let subtype_count = admitted
        .iter()
        .filter(|c| **c == NormalizationChargePoint::DispatchSubtype)
        .count();
    let dominance_count = admitted
        .iter()
        .filter(|c| **c == NormalizationChargePoint::DispatchDominance)
        .count();
    assert_eq!(candidate_count, 6);
    assert_eq!(subtype_count, 3);
    assert_eq!(dominance_count, 1);
}

/// D01's `dispatch_candidates` boundary: the eighth `dispatch.candidate`
/// charge is denied when the counter's limit is `7`.
#[trace("FSpec-TC-196", "FSpec-FR-151-AC-8")]
#[trace("TC-720", "FR-255-AC-1")]
#[test]
fn d01_the_eighth_dispatch_candidate_charge_is_incomplete_at_the_named_limit() {
    let mut records = fixture_g();
    records.push(operation("model.A.size", "model.A", true, None));
    records.push(operation(
        "model.B.size",
        "model.B",
        true,
        Some("model.A.size"),
    ));
    let domain_package = DomainPackage::new(DomainPackageRef::fixture("bundle.g"), records);
    let view = effective_view(&domain_package);

    let mut meter =
        fsl_semantics::model::accounting::NormalizationMeter::new(ModelNormalizationLimits {
            dispatch_candidates: 7,
            ..ModelNormalizationLimits::UNLIMITED
        });
    let outcome = link_dispatch(
        &view,
        &DeclarationKey::fixture("model.A.size"),
        GeneralizationClosure::Closed,
        &mut meter,
    );

    let LinkCheckOutcome::Incomplete(incomplete) = outcome else {
        panic!("expected an incomplete outcome, got {outcome:?}");
    };
    assert_eq!(
        incomplete.limit_kind,
        NormalizationLimitKind::DispatchCandidates
    );
    assert_eq!(
        incomplete.denial().setting(),
        fsl_foundation::Setting::ModelDispatchCandidates
    );
    assert_eq!(incomplete.limit, 7);
    assert_eq!(incomplete.consumed, 7);
    assert_eq!(incomplete.next_charge, 8);
    assert_eq!(
        incomplete.charge_point,
        NormalizationChargePoint::DispatchCandidate
    );
}

/// D01's `dispatch_candidates` boundary, the other half of FR-151-AC-8: the
/// exact bound (`8`, the real count D01 charges) completes.
#[trace("FSpec-TC-196", "FSpec-FR-151-AC-8")]
#[trace("TC-721", "FR-255-AC-4")]
#[test]
fn d01_the_eighth_dispatch_candidate_charge_completes_at_the_exact_limit() {
    let mut records = fixture_g();
    records.push(operation("model.A.size", "model.A", true, None));
    records.push(operation(
        "model.B.size",
        "model.B",
        true,
        Some("model.A.size"),
    ));
    let domain_package = DomainPackage::new(DomainPackageRef::fixture("bundle.g"), records);
    let view = effective_view(&domain_package);

    let mut meter =
        fsl_semantics::model::accounting::NormalizationMeter::new(ModelNormalizationLimits {
            dispatch_candidates: 8,
            ..ModelNormalizationLimits::UNLIMITED
        });
    let outcome = link_dispatch(
        &view,
        &DeclarationKey::fixture("model.A.size"),
        GeneralizationClosure::Closed,
        &mut meter,
    );

    assert!(matches!(
        outcome,
        LinkCheckOutcome::Completed(DispatchLinkOutcome::Linked(_))
    ));
}

/// D02: `C.size`/`D.size` also redefine `A.size`. Without a body for
/// `D.size`, `D` is a three-way tie among `A.size`, `B.size`, `C.size`
/// (`B.size`/`C.size` each dominate `A.size`, but neither dominates the
/// other): `ambiguous_dispatch`/`multiple-undominated` for `D` only, and no
/// dispatch table. With a body for `D.size`, `D.size`'s owner strictly
/// dominates every other owner and the whole operation links, `D ->
/// D.size`.
#[trace("TC-223", "TC-224", "FR-083-AC-2", "FR-083-AC-3")]
#[test]
fn d02_an_undominated_multi_way_tie_refuses_and_a_strict_descendant_resolves_it() {
    let mut records = fixture_g();
    records.push(operation("model.A.size", "model.A", true, None));
    records.push(operation(
        "model.B.size",
        "model.B",
        true,
        Some("model.A.size"),
    ));
    records.push(operation(
        "model.C.size",
        "model.C",
        true,
        Some("model.A.size"),
    ));
    records.push(operation(
        "model.D.size",
        "model.D",
        false,
        Some("model.A.size"),
    ));
    let domain_package = DomainPackage::new(DomainPackageRef::fixture("bundle.g"), records.clone());
    let view = effective_view(&domain_package);

    let mut meter = unlimited_meter();
    let outcome = link_dispatch(
        &view,
        &DeclarationKey::fixture("model.A.size"),
        GeneralizationClosure::Closed,
        &mut meter,
    );
    let LinkCheckOutcome::Completed(DispatchLinkOutcome::Ambiguous(refusals)) = outcome else {
        panic!("expected an ambiguous outcome, got {outcome:?}");
    };
    assert_eq!(refusals.len(), 1);
    let refusal = &refusals[0];
    assert_eq!(refusal.subtype.node, "model.D");
    assert_eq!(refusal.code, Code::AmbiguousDispatch);
    assert_eq!(refusal.cause, ModelRefusalCause::MultipleUndominated);
    let mut candidate_names: Vec<&str> =
        refusal.candidates.iter().map(|c| c.node.as_str()).collect();
    candidate_names.sort_unstable();
    assert_eq!(
        candidate_names,
        vec!["model.A.size", "model.B.size", "model.C.size"]
    );
    let dominance_names: std::collections::HashSet<(String, String)> = refusal
        .dominance_pairs
        .iter()
        .map(|pair| (pair.dominant.node.clone(), pair.dominated.node.clone()))
        .collect();
    assert!(dominance_names.contains(&("model.B.size".to_owned(), "model.A.size".to_owned())));
    assert!(dominance_names.contains(&("model.C.size".to_owned(), "model.A.size".to_owned())));
    assert_eq!(dominance_names.len(), 2);

    // With a body for D.size, D.size's owner (D) strictly dominates A, B
    // and C, so it uniquely wins at every subtype it is applicable for.
    let mut resolved_records = records;
    for record in &mut resolved_records {
        if let DomainPackageRecord::OperationMember(op) = record {
            if op.key.node == "model.D.size" {
                op.has_body = true;
            }
        }
    }
    let resolved_bundle =
        DomainPackage::new(DomainPackageRef::fixture("bundle.g"), resolved_records);
    let resolved_view = effective_view(&resolved_bundle);
    let mut resolved_meter = unlimited_meter();
    let resolved_outcome = link_dispatch(
        &resolved_view,
        &DeclarationKey::fixture("model.A.size"),
        GeneralizationClosure::Closed,
        &mut resolved_meter,
    );
    let LinkCheckOutcome::Completed(DispatchLinkOutcome::Linked(table)) = resolved_outcome else {
        panic!("expected a linked dispatch table, got {resolved_outcome:?}");
    };
    assert_eq!(
        table
            .linked_for(&DeclarationKey::fixture("model.D"))
            .map(|c| c.node.as_str()),
        Some("model.D.size")
    );
}

/// D03: neither `A.size` nor `B.size` has a body. Every subtype has zero
/// applicable candidates: four `ambiguous_dispatch`/`no-applicable`
/// refusals, one per subtype, and no `dispatch.candidate` charge at all
/// (there is nothing to test a subtype against).
#[trace("TC-223", "FR-083-AC-2")]
#[test]
fn d03_no_candidate_with_a_body_refuses_every_subtype_as_no_applicable() {
    let mut records = fixture_g();
    records.push(operation("model.A.size", "model.A", false, None));
    records.push(operation(
        "model.B.size",
        "model.B",
        false,
        Some("model.A.size"),
    ));
    let domain_package = DomainPackage::new(DomainPackageRef::fixture("bundle.g"), records);
    let view = effective_view(&domain_package);

    let mut meter = unlimited_meter();
    let outcome = link_dispatch(
        &view,
        &DeclarationKey::fixture("model.A.size"),
        GeneralizationClosure::Closed,
        &mut meter,
    );
    let LinkCheckOutcome::Completed(DispatchLinkOutcome::Ambiguous(refusals)) = outcome else {
        panic!("expected an ambiguous outcome, got {outcome:?}");
    };
    assert_eq!(refusals.len(), 4);
    let subtypes: Vec<&str> = refusals.iter().map(|r| r.subtype.node.as_str()).collect();
    // The refusals follow the view's own effective-identity order, which is
    // not part of the contract here; the refused set is.
    let mut subtypes = subtypes;
    subtypes.sort_unstable();
    assert_eq!(subtypes, vec!["model.A", "model.B", "model.C", "model.D"]);
    assert!(refusals.iter().all(|r| r.code == Code::AmbiguousDispatch));
    assert!(refusals
        .iter()
        .all(|r| r.cause == ModelRefusalCause::NoApplicable));
    assert!(refusals.iter().all(|r| r.candidates.is_empty()));
    assert!(!meter
        .admitted_charges()
        .contains(&NormalizationChargePoint::DispatchCandidate));
    assert_eq!(
        meter
            .admitted_charges()
            .iter()
            .filter(|c| **c == NormalizationChargePoint::DispatchSubtype)
            .count(),
        4
    );
}

/// D04: D01 with every domain package record supplied in reverse declared order and
/// `B.size` declared before `A.size`. Linking depends only on the
/// `DeclarationKey` (`package`, `node`)-sorted family and the effective
/// view's own ascending-identity subtype order, never on registration or
/// source order (FR-151-AC-5): the same table results.
#[trace("TC-222", "FR-083-AC-1")]
#[test]
fn d04_registration_order_does_not_change_the_linked_table() {
    let mut records = fixture_g();
    records.push(operation(
        "model.B.size",
        "model.B",
        true,
        Some("model.A.size"),
    ));
    records.push(operation("model.A.size", "model.A", true, None));
    records.reverse();
    let domain_package = DomainPackage::new(DomainPackageRef::fixture("bundle.g"), records);
    let view = effective_view(&domain_package);

    let mut meter = unlimited_meter();
    let outcome = link_dispatch(
        &view,
        &DeclarationKey::fixture("model.A.size"),
        GeneralizationClosure::Closed,
        &mut meter,
    );
    let LinkCheckOutcome::Completed(DispatchLinkOutcome::Linked(table)) = outcome else {
        panic!("expected a linked dispatch table, got {outcome:?}");
    };
    let linked = |subtype: &str| {
        table
            .linked_for(&DeclarationKey::fixture(subtype))
            .map(|c| c.node.as_str())
    };
    assert_eq!(linked("model.D"), Some("model.B.size"));
    assert_eq!(linked("model.C"), Some("model.A.size"));
    assert_eq!(linked("model.B"), Some("model.B.size"));
    assert_eq!(linked("model.A"), Some("model.A.size"));
}

/// D05: an open generalization closure has no dispatch table at all — the
/// incomplete outcome `incomplete_population`/`unclosed-method-set`, not a
/// refusal, and no dispatch charge of any kind.
#[trace("FSpec-TC-196", "FSpec-FR-151-AC-3")]
#[test]
fn d05_an_open_generalization_closure_is_incomplete_before_any_dispatch_charge() {
    let mut records = fixture_g();
    records.push(operation("model.A.size", "model.A", true, None));
    records.push(operation(
        "model.B.size",
        "model.B",
        true,
        Some("model.A.size"),
    ));
    let domain_package = DomainPackage::new(DomainPackageRef::fixture("bundle.g"), records);
    let view = effective_view(&domain_package);

    let mut meter = unlimited_meter();
    let outcome = link_dispatch(
        &view,
        &DeclarationKey::fixture("model.A.size"),
        GeneralizationClosure::Open,
        &mut meter,
    );
    let LinkCheckOutcome::OpenClosure(unclosed) = outcome else {
        panic!("expected an open-closure outcome, got {outcome:?}");
    };
    assert_eq!(unclosed.cause, ModelRefusalCause::UnclosedMethodSet);
    assert_eq!(unclosed.operation.node, "model.A.size");
    assert!(meter.admitted_charges().is_empty());
}

/// FR-154: "Two nodes share one identity" refuses
/// `invalid_model_binding`/`conflicting-binding`. Retargets the pre-#131
/// `f2_operation_members_sharing_an_identity_but_differing_in_revision_both_survive`
/// regression test: under the dropped `revision`/`digest` fields, two
/// `OperationMember` records that once differed only in `revision` now
/// share the exact same `DeclarationKey`, and `normalize` -- which every
/// real pipeline runs before `link_dispatch` ever sees a domain package --
/// must refuse before either candidate reaches `link_dispatch`.
#[trace("FSpec-TC-196")]
#[test]
fn two_operation_members_sharing_one_declaration_key_refuse_conflicting_binding() {
    let domain_package = DomainPackage::new(
        DomainPackageRef::fixture("bundle.f2-dispatch-conflict"),
        vec![
            object_type("model.A", vec![]),
            operation("model.A.size", "model.A", true, None),
            operation("model.A.size", "model.A", false, None),
        ],
    );
    match normalize(&domain_package, ModelNormalizationLimits::UNLIMITED) {
        NormalizeOutcome::Refused(refusal) => {
            assert_eq!(
                refusal.len(),
                1,
                "expected exactly one refusal: {refusal:?}"
            );
            let refusal = refusal[0].clone();
            assert_eq!(refusal.code, Code::InvalidModelBinding);
            assert_eq!(
                refusal.cause,
                ModelRefusalCause::ConflictingBinding {
                    key: DeclarationKey::fixture("model.A.size"),
                    member: None,
                }
            );
        }
        other => {
            panic!("expected Refused(invalid_model_binding/conflicting-binding), got {other:?}")
        }
    }
}

/// The object type at `depth` in the chain: a direct subtype of the one at
/// `depth - 1`.
fn chain_type(depth: u64) -> String {
    format!("ix://test/orders/A{depth}")
}

/// The operation [`chain_type`] declares at `depth`, as `<owner>/<member>`.
fn chain_op(depth: u64) -> String {
    format!("{}/op{depth}", chain_type(depth))
}

/// A linear redefinition chain `op0 <- op1 <- ... <- op{edges}` (`op{i}`
/// redefines `op{i-1}`): exactly `edges` `redefines` edges. A redefinition's
/// target is a member of a proper supertype of its owner (FR-082), so each
/// `op{i}` is declared on [`chain_type`]`(i)`. Only the deepest type is
/// concrete and only its operation has a body, so dispatch has one receiver
/// with one applicable candidate. Each operation is a query (a declared
/// result, an empty effect), so the chain also passes the checked-dispatch
/// bridge.
fn redefinition_chain(edges: u64) -> Vec<DomainPackageRecord> {
    (0..=edges)
        .flat_map(|i| {
            let parent = i.checked_sub(1);
            let supertype = parent.map(chain_type);
            let redefines = parent.map(chain_op);
            let owner = object_type(
                &chain_type(i),
                supertype.iter().map(String::as_str).collect(),
            );
            [
                if i == edges { owner } else { abstracted(owner) },
                query_operation(
                    &chain_op(i),
                    &chain_type(i),
                    i == edges,
                    redefines.as_deref(),
                ),
            ]
        })
        .collect()
}

/// `record`, an object type, declared `abstract`.
fn abstracted(mut record: DomainPackageRecord) -> DomainPackageRecord {
    let DomainPackageRecord::ObjectType(object) = &mut record else {
        unreachable!("only an object type is declared abstract");
    };
    object.abstract_type = true;
    record
}

/// [`operation`], with its owner as the declared result so the
/// checked-dispatch bridge admits it as a query.
fn query_operation(
    identity: &str,
    owner: &str,
    has_body: bool,
    redefines: Option<&str>,
) -> DomainPackageRecord {
    let DomainPackageRecord::OperationMember(mut record) =
        operation(identity, owner, has_body, redefines)
    else {
        unreachable!("operation() always builds an operation member");
    };
    record.result = Some(OperationResult {
        value_type: ValueTypeRef::Package(DeclarationKey::fixture(owner)),
        multiplicity: Multiplicity {
            lower: 1,
            upper: Some(1),
            ordered: false,
            unique: true,
        },
    });
    DomainPackageRecord::OperationMember(record)
}

fn link_chain(
    domain_package: &DomainPackage,
    limits: ModelNormalizationLimits,
) -> LinkCheckOutcome {
    link_dispatch(
        &effective_view(domain_package),
        &DeclarationKey::fixture(chain_op(0)),
        GeneralizationClosure::Closed,
        &mut NormalizationMeter::new(limits),
    )
}

fn chain_package(edges: u64) -> DomainPackage {
    DomainPackage::new(
        DomainPackageRef::fixture("bundle.chain"),
        redefinition_chain(edges),
    )
}

/// The chain of `edges` links, with its concrete receiver bound to its
/// deepest operation.
fn assert_links_the_chain(outcome: LinkCheckOutcome, edges: u64) {
    let LinkCheckOutcome::Completed(DispatchLinkOutcome::Linked(table)) = outcome else {
        panic!("expected a linked dispatch table, got {outcome:?}");
    };
    assert_eq!(
        table
            .linked_for(&DeclarationKey::fixture(chain_type(edges)))
            .map(|c| c.node.clone()),
        Some(chain_op(edges)),
    );
}

/// A dispatch family of more than 128 redefinition steps
/// links at default (unlimited) limits. The removed fixed ceiling of 128
/// refused this whatever the caller configured (ADR-011 §7.3; NFR-001 "an
/// implementation ceiling is not a domain bound").
#[trace("TC-225", "FR-083-AC-4")]
#[test]
fn a_dispatch_family_with_more_than_128_redefinition_steps_links_at_default_limits() {
    const EDGES: u64 = 130;
    assert_links_the_chain(
        link_chain(&chain_package(EDGES), ModelNormalizationLimits::UNLIMITED),
        EDGES,
    );
}

/// End to end: the same family of more than 128 redefinition
/// steps also passes the checked-dispatch bridge, whose
/// effective-precondition walk follows the winner's whole `redefines`
/// chain (every operation declares its own precondition, so no link of the
/// chain is skipped).
#[trace("TC-225", "FR-083-AC-4")]
#[test]
fn a_dispatch_family_with_more_than_128_redefinition_steps_passes_the_checked_bridge() {
    const EDGES: u64 = 130;
    let domain_package = chain_package(EDGES);
    let view = effective_view(&domain_package);
    let mut clauses = OperationClauses::default();
    let root = DeclarationKey::fixture(chain_op(0));
    clauses.member.insert(root.clone(), "op".to_owned());
    for i in 0..=EDGES {
        let key = DeclarationKey::fixture(chain_op(i));
        clauses
            .parameters
            .insert(key.clone(), vec![("self".to_owned(), ValueType::Boolean)]);
        clauses.result.insert(key.clone(), ValueType::Boolean);
        clauses
            .own_precondition
            .insert(key.clone(), Expression::boolean(true));
        if i == EDGES {
            clauses.own_body.insert(key, Expression::boolean(true));
        }
    }
    let declarations = checked_dispatch_operation(
        &view,
        model_types(&view),
        &DispatchRoot {
            key: root,
            closure: GeneralizationClosure::Closed,
        },
        &clauses,
        fsl_semantics::check::admitted_source(
            fsl_foundation::SourceIdentity::new("agent-ix", "fsl-semantics"),
            b"",
        ),
        crate::TEST_PACKAGE_NAME.to_owned(),
        &mut NormalizationMeter::new(ModelNormalizationLimits::UNLIMITED),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &roomy().0,
        &roomy().1,
    )
    .unwrap_or_else(|refusal| panic!("expected a checked dispatch family, got {refusal:?}"));
    assert_eq!(declarations.dispatch_tables.len(), 1);
}

/// A 1,000-long `redefines` chain links on a thread with a 512 KiB stack once
/// `family_steps` fits its edges.
#[trace("TC-225")]
#[test]
fn a_thousand_long_redefines_chain_links_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let limits = ModelNormalizationLimits {
                family_steps: 1_000,
                ..ModelNormalizationLimits::UNLIMITED
            };
            let outcome = link_chain(&chain_package(1_000), limits);
            let LinkCheckOutcome::Completed(DispatchLinkOutcome::Linked(table)) = outcome else {
                panic!("expected a linked dispatch table, got {outcome:?}");
            };
            assert_eq!(
                table
                    .linked_for(&DeclarationKey::fixture("ix://test/orders/A1000"))
                    .map(|c| c.node.clone()),
                Some("ix://test/orders/A1000/op1000".to_owned()),
            );
        })
        .expect("spawn a 512 KiB thread")
        .join()
        .expect("linking must not overflow a 512 KiB stack");
}

/// A 10,000-long `redefines` chain links on a thread with a 512 KiB stack
/// once `family_steps` fits its edges: the walks are iterative and the limit
/// counts edges, so no chain depth refuses it.
#[trace("TC-225", "FR-083-AC-4")]
#[test]
fn a_ten_thousand_long_redefines_chain_links_on_a_small_stack() {
    const EDGES: u64 = 10_000;
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let limits = ModelNormalizationLimits {
                family_steps: EDGES,
                ..ModelNormalizationLimits::UNLIMITED
            };
            assert_links_the_chain(link_chain(&chain_package(EDGES), limits), EDGES);
        })
        .expect("spawn a 512 KiB thread")
        .join()
        .expect("linking must not overflow a 512 KiB stack");
}

/// FR-083: `family_steps` charges the effective-precondition walks as well
/// as the family walk, and an edge both follow counts once. Dispatching on
/// `op10` of a chain of 20 edges, the family walk follows the 10 edges below
/// it and the winner's precondition walk follows all 20 up to `op0`, 10 of
/// them the family walk's. At 19 the bridge refuses although the family
/// walk alone fits, so the precondition walk is charged; at 20 it admits,
/// so the 10 shared edges are not charged twice (30). That the walks share
/// one count rather than each having its own is
/// `family_steps_counts_the_edges_of_every_walk_together`'s.
#[trace("TC-225", "FR-083-AC-4")]
#[test]
fn the_checked_bridge_counts_every_walk_against_one_family_steps() {
    const EDGES: u64 = 20;
    const ROOT: u64 = 10;
    let domain_package = chain_package(EDGES);
    let view = effective_view(&domain_package);
    let mut clauses = OperationClauses::default();
    let root = DeclarationKey::fixture(chain_op(ROOT));
    clauses.member.insert(root.clone(), "op".to_owned());
    for i in 0..=EDGES {
        let key = DeclarationKey::fixture(chain_op(i));
        clauses
            .parameters
            .insert(key.clone(), vec![("self".to_owned(), ValueType::Boolean)]);
        clauses.result.insert(key.clone(), ValueType::Boolean);
        clauses
            .own_precondition
            .insert(key.clone(), Expression::boolean(true));
        if i == EDGES {
            clauses.own_body.insert(key, Expression::boolean(true));
        }
    }
    let run = |family_steps: u64| {
        checked_dispatch_operation(
            &view,
            model_types(&view),
            &DispatchRoot {
                key: root.clone(),
                closure: GeneralizationClosure::Closed,
            },
            &clauses,
            fsl_semantics::check::admitted_source(
                fsl_foundation::SourceIdentity::new("agent-ix", "fsl-semantics"),
                b"",
            ),
            crate::TEST_PACKAGE_NAME.to_owned(),
            &mut NormalizationMeter::new(ModelNormalizationLimits {
                family_steps,
                ..ModelNormalizationLimits::UNLIMITED
            }),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &roomy().0,
            &roomy().1,
        )
    };
    assert!(
        run(EDGES).is_ok(),
        "every walk follows the same {EDGES} edges, counted once"
    );
    match run(EDGES - 1) {
        Err(DispatchBridgeRefusal::FamilyStepsExceeded(refusal)) => assert_eq!(
            refusal.cause,
            ModelRefusalCause::family_steps(root, EDGES - 1)
        ),
        other => panic!(
            "expected FamilyStepsExceeded at {}, got {other:?}",
            EDGES - 1
        ),
    }
}

/// TC-225: a family of exactly `family_steps` redefinition steps links with
/// its unique winner. One step more -- a redefiner that, if the walk went on
/// to find it, would make one receiver ambiguous -- stops `Incomplete` naming
/// the configured bound: not a linked table naming a "unique" winner the
/// truncated walk happened to reach, and not an ambiguity result.
///
/// The family at the bound is a chain of `BOUND - 1` edges plus one more from
/// the type `Leaf`, which is below both the chain's deepest type and
/// `Sibling`: `Leaf`'s bodyless operation redefines the second deepest chain
/// operation. The further edge is an operation with a body on `Sibling`
/// redefining that same operation: `Leaf` then has two candidates, and
/// neither owner descends from the other.
#[trace("TC-720", "FR-255-AC-1")]
#[trace("TC-225", "FR-083-AC-4")]
#[test]
fn a_family_at_the_configured_bound_links_and_one_step_more_stops_incomplete() {
    const BOUND: u64 = 50;
    const SIBLING: &str = "ix://test/orders/Sibling";
    const LEAF: &str = "ix://test/orders/Leaf";
    let limits = ModelNormalizationLimits {
        family_steps: BOUND,
        ..ModelNormalizationLimits::UNLIMITED
    };
    let deepest = BOUND - 1;
    let forked = deepest - 1;

    let mut family = chain_package(deepest);
    family.records.extend([
        abstracted(object_type(SIBLING, vec![&chain_type(forked)])),
        object_type(LEAF, vec![&chain_type(deepest), SIBLING]),
        query_operation(&format!("{LEAF}/op"), LEAF, false, Some(&chain_op(forked))),
    ]);
    assert_links_the_chain(link_chain(&family, limits), deepest);

    let mut over = family;
    over.records.push(query_operation(
        &format!("{SIBLING}/op"),
        SIBLING,
        true,
        Some(&chain_op(forked)),
    ));
    let whole_family = ModelNormalizationLimits {
        family_steps: BOUND + 1,
        ..ModelNormalizationLimits::UNLIMITED
    };
    assert!(
        matches!(
            link_chain(&over, whole_family),
            LinkCheckOutcome::Completed(DispatchLinkOutcome::Ambiguous(_))
        ),
        "at exactly the family's edge count it links and reports the ambiguity"
    );
    let LinkCheckOutcome::Incomplete(stop) = link_chain(&over, limits) else {
        panic!("the family walk is denied at the first edge past the bound");
    };
    assert_eq!(stop.limit_kind, NormalizationLimitKind::FamilySteps);
    assert_eq!(
        (stop.limit, stop.consumed, stop.next_charge),
        (BOUND, BOUND, 1)
    );
    assert_eq!(stop.charge_point, NormalizationChargePoint::ModelFamilyEdge);
    let denial = stop.denial();
    assert_eq!(denial.setting(), fsl_foundation::Setting::ModelFamilySteps);
    assert_eq!(denial.actual(), 51);
}

/// TC-196 C10, zero limit: on a nonempty family, `family_steps: 0` denies the
/// first followed `redefines` edge. The record is exactly
/// `incomplete(family_steps, 0, 0, 1, model.family-edge)` at stage
/// `model-normalization`, with consumed 0 and no linked table or ambiguity
/// result.
///
/// Mutation used (derived by reading, not executed): treating a zero limit as
/// "unlimited", or admitting the first edge before comparing, links the
/// family and fails the `Incomplete` match.
#[trace("FSpec-TC-196", "FSpec-FR-150-AC-18")]
#[test]
fn c10_a_zero_family_steps_limit_denies_the_first_followed_edge() {
    let limits = ModelNormalizationLimits {
        family_steps: 0,
        ..ModelNormalizationLimits::UNLIMITED
    };
    let LinkCheckOutcome::Incomplete(stop) = link_chain(&chain_package(3), limits) else {
        panic!("a nonempty family at family_steps 0 must be denied at its first edge");
    };
    let fields = stop.denial().catalog_fields();
    for (name, expected) in [
        ("stage", "model-normalization"),
        ("limit_kind", "family_steps"),
        ("limit", "0"),
        ("consumed", "0"),
        ("next_charge", "1"),
        ("charge_point", "model.family-edge"),
    ] {
        assert_eq!(
            fields.get(name).map(String::as_str),
            Some(expected),
            "{name} in {fields:?}"
        );
    }
}

/// FR-083-AC-5: every published normalization default, the chain's own size.
/// A chain of `n` links holds `n + 1` types and 0 + 1 + ... + n inherited
/// members besides its `n + 1` declared ones, so 1,001 + 501,501 = 502,502
/// effective declarations at `n` = 1,000.
#[trace("FR-083-AC-5", "FR-255-AC-45", "FR-255-AC-46")]
#[test]
fn a_thousand_link_chain_normalizes_and_links_at_every_published_default() {
    const EDGES: u64 = 1_000;
    let package = chain_package(EDGES);
    let at = |facts: u64| ModelNormalizationLimits {
        derivation_facts: facts,
        ..ModelNormalizationLimits::default()
    };
    assert!(matches!(
        normalize(&package, ModelNormalizationLimits::default()),
        NormalizeOutcome::Completed(_)
    ));
    assert_links_the_chain(
        link_chain_at_defaults(&package, ModelNormalizationLimits::default()),
        EDGES,
    );
    assert!(matches!(
        normalize(&package, at(1_504_502)),
        NormalizeOutcome::Completed(_)
    ));
    let NormalizeOutcome::Incomplete(refused) = normalize(&package, at(1_504_501)) else {
        panic!("one fact short refuses");
    };
    assert_eq!(refused.limit_kind, NormalizationLimitKind::DerivationFacts);
    assert_eq!(refused.limit, 1_504_501);
    // A size counter reports the size reached, not consumed + size.
    assert_eq!(refused.denial().actual(), 1_504_502);
}

/// FR-083-AC-6: twice the length is past the default fact budget.
#[trace("FR-083-AC-6")]
#[test]
fn a_two_thousand_link_chain_refuses_the_default_fact_budget() {
    let NormalizeOutcome::Incomplete(refused) =
        normalize(&chain_package(2_000), ModelNormalizationLimits::default())
    else {
        panic!("the default fact budget refuses a 2,000-link chain");
    };
    assert_eq!(refused.limit_kind, NormalizationLimitKind::DerivationFacts);
    assert_eq!(refused.limit, 1_600_000);
}

/// [`link_chain`] over a view normalized under the same limits.
fn link_chain_at_defaults(
    domain_package: &DomainPackage,
    limits: ModelNormalizationLimits,
) -> LinkCheckOutcome {
    let NormalizeOutcome::Completed(view) = normalize(domain_package, limits) else {
        panic!("the chain normalizes within the limits");
    };
    link_dispatch(
        &view,
        &DeclarationKey::fixture(chain_op(0)),
        GeneralizationClosure::Closed,
        &mut NormalizationMeter::new(limits),
    )
}

/// QSL-3573: a 1,000-link `redefines` chain refuses typed at `family_steps`
/// 999, naming the setting, the bound and the count the first edge past it
/// would reach, and links at 1,000. The refusal is a stop, not a crash.
#[trace("FR-255-AC-45", "FR-083-AC-5")]
#[test]
fn a_thousand_link_chain_refuses_typed_one_edge_short_of_family_steps() {
    const EDGES: u64 = 1_000;
    let package = chain_package(EDGES);
    let at = |family_steps: u64| ModelNormalizationLimits {
        family_steps,
        ..ModelNormalizationLimits::UNLIMITED
    };
    assert_links_the_chain(link_chain(&package, at(EDGES)), EDGES);
    let LinkCheckOutcome::Incomplete(stop) = link_chain(&package, at(EDGES - 1)) else {
        panic!("the family walk is denied at the edge past 999");
    };
    assert_eq!(stop.limit_kind, NormalizationLimitKind::FamilySteps);
    assert_eq!((stop.limit, stop.consumed), (EDGES - 1, EDGES - 1));
    let denial = stop.denial();
    assert_eq!(denial.setting(), fsl_foundation::Setting::ModelFamilySteps);
    assert_eq!(denial.actual(), u128::from(EDGES));
}

/// The heap one normalization of the chain of `edges` links takes: what the
/// view keeps and the most held at once, in bytes.
fn normalization_heap(edges: u64) -> (u64, u64) {
    let domain_package = chain_package(edges);
    let mut view = None;
    let heap = allocation_counter::measure(|| view = Some(effective_view(&domain_package)));
    // Types, then type `t`'s `t + 1` operations.
    let types = edges + 1;
    let declarations = types + types * (types + 1) / 2;
    assert_eq!(
        view.expect("measured").declarations().len() as u64,
        declarations
    );
    (
        u64::try_from(heap.bytes_current).expect("the view holds memory"),
        heap.bytes_max,
    )
}

/// A long `redefines` chain's view grows with its effective declarations at a
/// small constant each: one compact row per declaration, with no per-type copy
/// of an identity and no per-pair table in normalization. Without that, the
/// 10,000-type chain does not fit in 12 GB.
#[trace("TC-225")]
#[test]
fn a_redefinition_chain_view_takes_a_constant_few_bytes_per_declaration() {
    // 20,502 and 81,002 declarations.
    const ADDED: u64 = 81_002 - 20_502;
    let (small_kept, small_peak) = normalization_heap(200);
    let (large_kept, large_peak) = normalization_heap(400);
    let kept = (large_kept - small_kept) / ADDED;
    let peak = (large_peak - small_peak) / ADDED;
    assert!(kept <= 120, "{kept} bytes kept per added declaration");
    assert!(peak <= 160, "{peak} bytes at peak per added declaration");
}
