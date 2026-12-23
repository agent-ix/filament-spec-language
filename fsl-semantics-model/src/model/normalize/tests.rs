// SPDX-License-Identifier: AGPL-3.0-or-later
use crate::model::domain_package_fixture::DomainPackageRefFixture as _;
use ix_trace_rs::trace;

use crate::model::key::{RULE_INHERIT, RULE_QUALIFY};

use crate::model::domain_package::{
    AliasTypeRecord, ClauseRecord, FieldMemberRecord, Multiplicity, NamespaceRecord,
    NativeValueType, OperationMemberRecord, OperationParameterRecord, OptionTypeRecord,
    ValueTypeRef,
};
use filament_checked::model::domain_package::OperationEffect;

use super::*;

fn ctx() -> (filament_exact::Bounds, filament_exact::StorageBudget) {
    fsl_semantics_value::test_context::context()
}

#[trace("FSpec-FR-154-AC-40")]
#[test]
fn option_validation_refuses_double_wrapping_and_optional_presence() {
    let option_key = DeclarationKey::fixture("model.OptInt");
    let nested_key = DeclarationKey::fixture("model.OptOptInt");
    let alias_key = DeclarationKey::fixture("model.AliasOptInt");
    let nested_alias_key = DeclarationKey::fixture("model.OptAliasOptInt");
    let self_key = DeclarationKey::fixture("model.OptSelf");
    let clock_key = DeclarationKey::fixture("model.OptClock");
    let field_key = DeclarationKey::fixture("model.Holder/value");
    let operation_key = DeclarationKey::fixture("model.Holder/check");
    let parameter_key = DeclarationKey::fixture("model.Holder/check/value");
    let records = vec![
        DomainPackageRecord::OptionType(OptionTypeRecord {
            key: option_key.clone(),
            inner: ValueTypeRef::Native(NativeValueType::Integer),
        }),
        DomainPackageRecord::OptionType(OptionTypeRecord {
            key: nested_key.clone(),
            inner: ValueTypeRef::Package(option_key.clone()),
        }),
        DomainPackageRecord::AliasType(AliasTypeRecord {
            key: alias_key.clone(),
            target: ValueTypeRef::Package(option_key.clone()),
        }),
        DomainPackageRecord::OptionType(OptionTypeRecord {
            key: nested_alias_key.clone(),
            inner: ValueTypeRef::Package(alias_key),
        }),
        DomainPackageRecord::OptionType(OptionTypeRecord {
            key: self_key.clone(),
            inner: ValueTypeRef::Package(self_key.clone()),
        }),
        DomainPackageRecord::OptionType(OptionTypeRecord {
            key: clock_key.clone(),
            inner: ValueTypeRef::Clock,
        }),
        DomainPackageRecord::FieldMember(FieldMemberRecord {
            key: field_key.clone(),
            owner: DeclarationKey::fixture("model.Holder"),
            value_type: ValueTypeRef::Package(option_key.clone()),
            multiplicity: Multiplicity {
                lower: 1,
                upper: Some(1),
                ordered: false,
                unique: true,
            },
            presence: Presence::Optional,
            subsets: Vec::new(),
            redefines: None,
            position: 0,
        }),
        DomainPackageRecord::OperationMember(OperationMemberRecord {
            key: operation_key,
            owner: DeclarationKey::fixture("model.Holder"),
            parameters: vec![OperationParameterRecord {
                key: parameter_key.clone(),
                value_type: ValueTypeRef::Package(option_key),
                multiplicity: Multiplicity {
                    lower: 1,
                    upper: Some(1),
                    ordered: false,
                    unique: true,
                },
                presence: Presence::Optional,
            }],
            result: None,
            effect: OperationEffect::default(),
            requires: Vec::new(),
            ensures: Vec::new(),
            has_body: false,
            redefines: None,
        }),
    ];
    let package = DomainPackage::new(DomainPackageRef::fixture("model"), records);
    let refusals = validate_option_types(&package);
    assert_eq!(refusals.len(), 6);
    assert!(refusals.iter().any(|refusal| matches!(
        &refusal.cause,
        ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
            if node == &nested_key.node
                && *member == MemberPath::type_definition().name("inner")
    )));
    for invalid_key in [&nested_alias_key, &self_key, &clock_key] {
        assert!(refusals.iter().any(|refusal| matches!(
            &refusal.cause,
            ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
                if node == &invalid_key.node
                    && *member == MemberPath::type_definition().name("inner")
        )));
    }
    assert!(refusals.iter().any(|refusal| matches!(
        &refusal.cause,
        ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
            if node == &field_key.node
                && *member == MemberPath::new(MemberRoot::Field).name("presence")
    )));
    assert!(refusals.iter().any(|refusal| matches!(
        &refusal.cause,
        ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
            if node == &parameter_key.node
                && *member == MemberPath::new(MemberRoot::Operation)
                    .name("params")
                    .index(0)
                    .name("presence")
    )));
}

/// A synthetic type-level [`ViewEntry`] whose own effective identity is
/// `byte` repeated 32 times, for a hand-built [`EffectiveView`] that
/// exercises [`EffectiveView::validate_order`] directly. Unit-test-only:
/// `EffectiveView`'s fields are private outside this module, so a
/// deliberately unsorted view can only be built here, in-module, never
/// by an integration test simulating an external caller.
fn entry(byte: u8) -> ViewEntry {
    ViewEntry {
        effective_id: EffectiveId::construct(
            None,
            filament_exact::OriginalDeclarationKey::construct(
                "test".to_owned(),
                format!("n{byte}"),
                &ctx().0,
                &ctx().1,
            )
            .expect("a fixture identity"),
            &ctx().0,
            &ctx().1,
        )
        .expect("a fixture identity"),
        preimage: EffectiveDeclarationPreimage {
            owner_effective_type: None,
            original: DeclarationKey::fixture("model.A"),
            derivation: Vec::new(),
        },
        visible: true,
    }
}

/// TC-195 N10: a view whose declarations are not ascending by effective
/// identity refuses `invalid_model_binding`/`unsorted-view`, naming the
/// first out-of-order entry's own effective identity.
#[trace("FSpec-TC-195")]
#[test]
fn n10_unsorted_view_refuses_by_the_semantic_check() {
    let view = EffectiveView {
        index: Arc::new(ModelIndex::build(DomainPackage::new(
            DomainPackageRef::fixture("test/orders"),
            Vec::new(),
        ))),
        body: ViewBody {
            declarations: StoredDeclarations::Entries(vec![entry(2), entry(1)]),
            types: Arc::default(),
            universes: ObjectUniverses {
                first: ObjectUniverse {
                    model_selection: DomainPackageRef::fixture("test/orders"),
                    root_types: Vec::new(),
                },
                rest: Vec::new(),
            },
            universe_index_by_type: BTreeMap::new(),
            populations: BTreeMap::new(),
            limits: ModelNormalizationLimits::UNLIMITED,
        },
    };
    let Err(ViewOrderFailure::Refused(refusal)) = view.validate_order(&ctx().0, &ctx().1) else {
        panic!("a view whose declarations are no longer ascending must be refused");
    };
    assert_eq!(
        refusal.cause,
        ModelRefusalCause::UnsortedView {
            at: view
                .declarations()
                .get(1)
                .expect("two entries")
                .effective_id(&ctx().0, &ctx().1)
                .expect("a held identity"),
        }
    );
    assert_eq!(refusal.code, Code::InvalidModelBinding);
}

/// `normalize_shared` puts the caller's
/// own `Arc` into the completed view instead of copying the package, and
/// yields the same view as the borrowing `normalize`.
#[test]
#[trace("FSpec-TC-195")]
fn normalize_shared_keeps_the_callers_package_without_copying() {
    let domain_package = Arc::new(DomainPackage::new(
        DomainPackageRef::fixture("test/orders"),
        vec![DomainPackageRecord::ObjectType(
            crate::model::domain_package::ObjectTypeRecord {
                key: DeclarationKey::fixture("model.A"),
                interface_features: None,
                abstract_type: false,
                supertypes: Vec::new(),
            },
        )],
    ));
    let NormalizeOutcome::Completed(shared) = normalize_shared(
        Arc::clone(&domain_package),
        ModelNormalizationLimits::UNLIMITED,
        &ctx().0,
        &ctx().1,
    ) else {
        panic!("the one-type package normalizes");
    };
    assert!(std::ptr::eq(shared.domain_package(), &*domain_package));
    let NormalizeOutcome::Completed(borrowed) = normalize(
        &domain_package,
        ModelNormalizationLimits::UNLIMITED,
        &ctx().0,
        &ctx().1,
    ) else {
        panic!("the one-type package normalizes");
    };
    assert!(!std::ptr::eq(borrowed.domain_package(), &*domain_package));
    assert_eq!(shared, borrowed);
}

/// Re-indexing a view over resolved member types moves key positions in
/// the new index. The view's declarations still read the keys they were
/// normalized with, and the same identities.
#[trace("FR-081-AC-1", "FSpec-TC-195")]
#[test]
fn resolving_source_member_types_leaves_every_original_and_identity() {
    let package = package(vec![
        object_type("model.A", &[]),
        field("model.A.f", "model.A"),
    ]);
    let NormalizeOutcome::Completed(view) = normalize(
        &package,
        ModelNormalizationLimits::UNLIMITED,
        &ctx().0,
        &ctx().1,
    ) else {
        panic!("one type and one field normalize");
    };
    let read = |view: &EffectiveView| -> Vec<(DeclarationKey, EffectiveId)> {
        view.declarations()
            .iter()
            .map(|declaration| {
                (
                    declaration.original().clone(),
                    declaration
                        .effective_id(&ctx().0, &ctx().1)
                        .expect("an identity within the test bounds"),
                )
            })
            .collect()
    };
    let before = read(&view);
    assert_eq!(
        before
            .iter()
            .map(|(original, _)| original.clone())
            .collect::<Vec<_>>(),
        [
            DeclarationKey::fixture("model.A"),
            DeclarationKey::fixture("model.A.f")
        ]
    );
    // A key sorting before every key of the package, so every position
    // after it moves.
    let resolved = view.with_resolved_source_member_types(
        &BTreeMap::from([(
            DeclarationKey::fixture("model.A.f"),
            (
                crate::model::domain_package::ValueTypeRef::Package(DeclarationKey::fixture(
                    "model.0",
                )),
                crate::model::domain_package::Multiplicity {
                    lower: 1,
                    upper: Some(1),
                    ordered: false,
                    unique: true,
                },
            ),
        )]),
        &BTreeMap::new(),
        Vec::new(),
        Arc::default(),
    );
    assert_ne!(resolved.domain_package(), view.domain_package());
    assert_eq!(read(&resolved), before);
}

fn object_type(name: &str, supertypes: &[String]) -> DomainPackageRecord {
    DomainPackageRecord::ObjectType(crate::model::domain_package::ObjectTypeRecord {
        key: DeclarationKey::fixture(name),
        interface_features: None,
        abstract_type: false,
        supertypes: supertypes.iter().map(DeclarationKey::fixture).collect(),
    })
}

fn field(name: &str, owner: &str) -> DomainPackageRecord {
    DomainPackageRecord::FieldMember(crate::model::domain_package::FieldMemberRecord {
        key: DeclarationKey::fixture(name),
        owner: DeclarationKey::fixture(owner),
        value_type: crate::model::domain_package::ValueTypeRef::Package(DeclarationKey::fixture(
            owner,
        )),
        multiplicity: crate::model::domain_package::Multiplicity {
            lower: 0,
            upper: Some(1),
            ordered: false,
            unique: true,
        },
        presence: filament_exact::Presence::Required,
        subsets: Vec::new(),
        redefines: None,
        position: 0,
    })
}

fn package(records: Vec<DomainPackageRecord>) -> DomainPackage {
    DomainPackage::new(DomainPackageRef::fixture("test/bounded"), records)
}

/// Directed cycles over the same node set remain distinct: A→B→C→A and
/// A→C→B→A have different edge orderings even though their members match.
#[trace("FSpec-TC-196")]
#[test]
fn distinct_directed_cycles_with_the_same_nodes_are_not_deduplicated() {
    let package = DomainPackage::new(
        DomainPackageRef::fixture("test/orders"),
        vec![
            object_type("A", &["B".to_owned(), "C".to_owned()]),
            object_type("B", &["A".to_owned(), "C".to_owned()]),
            object_type("C", &["A".to_owned(), "B".to_owned()]),
        ],
    );
    let NormalizeOutcome::Refused(refusals) = normalize(
        &package,
        ModelNormalizationLimits::UNLIMITED,
        &ctx().0,
        &ctx().1,
    ) else {
        panic!("the directed cycle graph must be refused");
    };
    let details: Vec<_> = refusals
        .iter()
        .filter(|refusal| refusal.cause.as_str() == "specialization-cycle")
        .map(|refusal| refusal.detail.as_str())
        .collect();
    assert!(details.iter().any(|detail| detail.contains("A, B, C")));
    assert!(details.iter().any(|detail| detail.contains("A, C, B")));
}

#[trace("FR-366-AC-12", "FSpec-FR-154-AC-54")]
#[test]
fn public_normalization_refuses_invalid_clause_languages_before_classification() {
    use crate::model::domain_package::OriginalDeclaration;
    use crate::model::type_invariant::ClauseRole;

    let invalid = [
        "quire",
        "fsl",
        "Filament",
        "QUIRE",
        "",
        "unknown",
        "acme:",
        ":tla",
        "acme:tla:extra",
    ];
    for language in invalid {
        for mixed in [false, true] {
            let key = DeclarationKey::fixture("model.Order/Invalid");
            let mut records = vec![object_type("model.Order", &[])];
            if mixed {
                records.push(DomainPackageRecord::Clause(ClauseRecord {
                    key: DeclarationKey::fixture("model.Order/Valid"),
                    owner: DeclarationKey::fixture("model.Order"),
                    language: "filament".to_owned(),
                    text: "true".to_owned(),
                }));
            }
            records.push(DomainPackageRecord::Clause(ClauseRecord {
                key: key.clone(),
                owner: DeclarationKey::fixture("model.Order"),
                language: language.to_owned(),
                text: "  retained text".to_owned(),
            }));
            let mut input = package(records);
            input.originals.insert(key.clone(), OriginalDeclaration {
                    meaning: None,
                    origin: serde_json::json!({"source": {"sourceIdentity": "ix://test/authored", "startLine": 7, "startColumn": 3}}),
                    member_name: Some("Invalid".to_owned()),
                });
            let (outcome, meter) = normalize_with_steps(
                &input,
                ModelNormalizationLimits::UNLIMITED,
                &ctx().0,
                &ctx().1,
            );
            let NormalizeOutcome::Refused(refusals) = outcome else {
                panic!("invalid language {language:?}, mixed={mixed} must refuse");
            };
            assert_eq!(refusals.len(), 1);
            assert_eq!(refusals[0].code, Code::InvalidModelBinding);
            let ModelRefusalCause::IntakeMalformedDeclaration {
                node,
                artifact,
                span,
                member,
            } = &refusals[0].cause
            else {
                panic!("language must retain the typed malformed-declaration refusal");
            };
            assert_eq!(node, &key.node);
            assert_eq!(artifact.as_deref(), Some("ix://test/authored"));
            assert_eq!(span.unwrap().start.line.get(), 7);
            assert_eq!(span.unwrap().start.column.get(), 3);
            assert_eq!(
                member.to_string(),
                format!("TypeDefinition.clauses[{}].language", usize::from(mixed))
            );
            assert_eq!(
                meter.consumed(NormalizationLimitKind::DeclarationRecords),
                input.records.len() as u64
            );
        }
    }
    for language in [
        "filament",
        "ocl",
        "sysml",
        "fretish",
        "acme:tla",
        "ix:native",
        "0.a-b:A_1.z-",
    ] {
        let key = DeclarationKey::fixture("model.Order/Clause");
        let input = package(vec![
            object_type("model.Order", &[]),
            DomainPackageRecord::Clause(ClauseRecord {
                key: key.clone(),
                owner: DeclarationKey::fixture("model.Order"),
                language: language.to_owned(),
                text: "  retained text".to_owned(),
            }),
        ]);
        let NormalizeOutcome::Completed(view) = normalize(
            &input,
            ModelNormalizationLimits::UNLIMITED,
            &ctx().0,
            &ctx().1,
        ) else {
            panic!("admitted language {language:?} must complete");
        };
        assert_eq!(
            view.type_clause_roles().role(&key),
            Some(if language == "filament" {
                ClauseRole::Invariant
            } else {
                ClauseRole::Unevaluated
            })
        );
        assert_eq!(view.domain_package(), &input);
    }
    let invalid = DomainPackageRecord::Clause(ClauseRecord {
        key: DeclarationKey::fixture("model.Absent/Invalid"),
        owner: DeclarationKey::fixture("model.Absent"),
        language: "quire".to_owned(),
        text: "true".to_owned(),
    });
    let input = package(vec![invalid.clone(), invalid]);
    let NormalizeOutcome::Refused(refusals) = normalize(
        &input,
        ModelNormalizationLimits::UNLIMITED,
        &ctx().0,
        &ctx().1,
    ) else {
        panic!("invalid owners, languages and a duplicate must all refuse");
    };
    assert_eq!(refusals.len(), 5);
    assert!(matches!(
        refusals[0].cause,
        ModelRefusalCause::UnknownOwner { .. }
    ));
    assert!(matches!(
        refusals[1].cause,
        ModelRefusalCause::IntakeMalformedDeclaration { .. }
    ));
    assert!(matches!(
        refusals[2].cause,
        ModelRefusalCause::UnknownOwner { .. }
    ));
    assert!(matches!(
        refusals[3].cause,
        ModelRefusalCause::IntakeMalformedDeclaration { .. }
    ));
    assert!(matches!(
        refusals[4].cause,
        ModelRefusalCause::ConflictingBinding { .. }
    ));
}

#[trace("FR-103-AC-14")]
#[test]
fn public_normalization_admits_operation_clause_languages_in_both_lists() {
    use crate::model::domain_package::OperationContractClause;
    use fsl_foundation::source::{SourceCoordinates, SourcePoint};

    let authored_span = SourceCoordinates {
        start: SourcePoint {
            line: core::num::NonZeroU64::new(4).unwrap(),
            column: core::num::NonZeroU64::new(3).unwrap(),
        },
        end: SourcePoint {
            line: core::num::NonZeroU64::new(5).unwrap(),
            column: core::num::NonZeroU64::new(2).unwrap(),
        },
    };

    for language in [
        "quire",
        "fsl",
        "Filament",
        "QUIRE",
        "",
        "unknown",
        "acme:",
        ":tla",
        "acme:tla:extra",
        "filament",
        "ocl",
        "sysml",
        "fretish",
        "acme:tla",
        "ix:native",
    ] {
        for post in [false, true] {
            for mixed in [false, true] {
                let key = DeclarationKey::fixture("model.Order/place");
                let clause = |language: &str, position| OperationContractClause {
                    operation: key.clone(),
                    position,
                    clause: DeclarationKey::fixture(format!("model.Order/Clause{position}")),
                    language: language.to_owned(),
                    text: "  retained text".to_owned(),
                    artifact: Some("ix://test/contract".to_owned()),
                    span: Some(authored_span),
                };
                let mut clauses = Vec::new();
                if mixed {
                    clauses.push(clause("filament", 0));
                }
                clauses.push(clause(language, usize::from(mixed)));
                let input = package(vec![
                    object_type("model.Order", &[]),
                    DomainPackageRecord::OperationMember(OperationMemberRecord {
                        key: key.clone(),
                        owner: DeclarationKey::fixture("model.Order"),
                        parameters: Vec::new(),
                        result: None,
                        effect: OperationEffect::default(),
                        requires: if post { Vec::new() } else { clauses.clone() },
                        ensures: if post { clauses } else { Vec::new() },
                        has_body: false,
                        redefines: None,
                    }),
                ]);
                let (outcome, _) = normalize_with_steps(
                    &input,
                    ModelNormalizationLimits::UNLIMITED,
                    &ctx().0,
                    &ctx().1,
                );
                if matches!(
                    language,
                    "filament" | "ocl" | "sysml" | "fretish" | "acme:tla" | "ix:native"
                ) {
                    let NormalizeOutcome::Completed(view) = outcome else {
                        panic!("admitted operation language must complete");
                    };
                    assert_eq!(view.domain_package(), &input);
                } else {
                    let NormalizeOutcome::Refused(refusals) = outcome else {
                        panic!("invalid operation language must refuse");
                    };
                    assert_eq!(refusals.len(), 1);
                    assert_eq!(refusals[0].code, Code::InvalidModelBinding);
                    let ModelRefusalCause::IntakeMalformedDeclaration {
                        node,
                        artifact,
                        span,
                        member,
                    } = &refusals[0].cause
                    else {
                        panic!("expected malformed-declaration");
                    };
                    assert_eq!(node, &key.node);
                    assert_eq!(artifact.as_deref(), Some("ix://test/contract"));
                    assert_eq!(*span, Some(authored_span));
                    assert_eq!(
                        member.to_string(),
                        format!(
                            "Operation.{}[{}].language",
                            if post { "post" } else { "pre" },
                            usize::from(mixed)
                        )
                    );
                }
            }
        }
    }
}

/// A clause with an absent owner or a field, relationship or population as owner is dangling.
/// A namespace cannot contain another namespace.
#[trace("FR-056-AC-1", "FSpec-TC-235")]
#[test]
fn invalid_clause_owner_and_nested_namespace_are_refused() {
    use crate::model::domain_package::{
        Extent, Multiplicity, RelationshipDirection, RelationshipEnd, RelationshipRecord,
    };
    for owner_name in [
        "model.Absent",
        "model.Order/id",
        "model.Related",
        "model.Orders",
        "model.Interface",
        "model.Number",
    ] {
        let clause_owner = DeclarationKey::fixture(owner_name);
        let clause_key = DeclarationKey::fixture(format!("{owner_name}/InvalidOwner"));
        let clause_package = package(vec![
            object_type("model.Order", &[]),
            DomainPackageRecord::ObjectType(crate::model::domain_package::ObjectTypeRecord {
                key: DeclarationKey::fixture("model.Interface"),
                interface_features: Some(Vec::new()),
                abstract_type: false,
                supertypes: Vec::new(),
            }),
            DomainPackageRecord::ScalarType(crate::model::domain_package::ScalarTypeRecord {
                key: DeclarationKey::fixture("model.Number"),
                domain: ScalarValueDomain::Native(NativeValueType::Integer),
            }),
            field("model.Order/id", "model.Order"),
            DomainPackageRecord::Relationship(RelationshipRecord {
                key: DeclarationKey::fixture("model.Related"),
                declared_at: None,
                source: RelationshipEnd {
                    type_identity: DeclarationKey::fixture("model.Order"),
                    role: Some("source".to_owned()),
                    multiplicity: Some(Multiplicity {
                        lower: 0,
                        upper: None,
                        ordered: false,
                        unique: true,
                    }),
                },
                target: RelationshipEnd {
                    type_identity: DeclarationKey::fixture("model.Order"),
                    role: Some("target".to_owned()),
                    multiplicity: Some(Multiplicity {
                        lower: 0,
                        upper: None,
                        ordered: false,
                        unique: true,
                    }),
                },
                direction: RelationshipDirection::SourceToTarget,
                composite: false,
            }),
            DomainPackageRecord::Population(PopulationRecord {
                key: DeclarationKey::fixture("model.Orders"),
                member_types: vec![DeclarationKey::fixture("model.Order")],
                extent: Extent::Closed,
                symmetric: false,
            }),
            DomainPackageRecord::Clause(ClauseRecord {
                key: clause_key.clone(),
                owner: clause_owner.clone(),
                language: "filament".to_owned(),
                text: "true".to_owned(),
            }),
        ]);
        let NormalizeOutcome::Refused(clause_refusals) = normalize(
            &clause_package,
            ModelNormalizationLimits::UNLIMITED,
            &ctx().0,
            &ctx().1,
        ) else {
            panic!("clause owner {owner_name} must be refused");
        };
        assert!(clause_refusals.iter().any(|refusal| {
            refusal.code == Code::DanglingReference
                && matches!(
                    &refusal.cause,
                    ModelRefusalCause::UnknownOwner { member, owner }
                        if member == &clause_key && owner == &clause_owner
                )
        }));
    }

    let outer = DeclarationKey::fixture("model/Outer");
    let inner = DeclarationKey::fixture("model/Inner");
    let nested_namespaces = package(vec![
        DomainPackageRecord::Namespace(NamespaceRecord {
            key: outer.clone(),
            members: vec![DeclarationKey::fixture("model/Leaf"), inner.clone()],
            vocabulary: Vec::new(),
        }),
        DomainPackageRecord::Namespace(NamespaceRecord {
            key: inner.clone(),
            members: Vec::new(),
            vocabulary: Vec::new(),
        }),
    ]);
    let NormalizeOutcome::Refused(namespace_refusals) = normalize(
        &nested_namespaces,
        ModelNormalizationLimits::UNLIMITED,
        &ctx().0,
        &ctx().1,
    ) else {
        panic!("a namespace containing a namespace must be refused");
    };
    assert!(namespace_refusals.iter().any(|refusal| {
        refusal.code == Code::InvalidModelBinding
            && refusal.cause
                == (ModelRefusalCause::IntakeMalformedDeclaration {
                    node: outer.node.clone(),
                    artifact: None,
                    span: None,
                    member: MemberPath::type_definition().name("members").index(1),
                })
    }));
}

/// A refused relationship is named at the position the reader recorded in
/// its declaring type's `relationships` array, not at a count of the
/// relationships sharing a source end.
#[test]
fn a_refused_relationship_names_its_declared_slot() {
    use crate::model::domain_package::{
        DeclaredSlot, Multiplicity, RelationshipDirection, RelationshipEnd, RelationshipRecord,
    };
    let end = |role: Option<&str>| RelationshipEnd {
        type_identity: DeclarationKey::fixture("model.Number"),
        role: role.map(str::to_owned),
        multiplicity: Some(Multiplicity {
            lower: 0,
            upper: None,
            ordered: false,
            unique: true,
        }),
    };
    let relationship = |name: &str, index: usize| {
        DomainPackageRecord::Relationship(RelationshipRecord {
            key: DeclarationKey::fixture(name),
            declared_at: Some(DeclaredSlot {
                owner: DeclarationKey::fixture("model.Number"),
                index,
            }),
            source: end(Some("source")),
            target: end(None),
            direction: RelationshipDirection::SourceToTarget,
            composite: false,
        })
    };
    let package = package(vec![
        DomainPackageRecord::ScalarType(crate::model::domain_package::ScalarTypeRecord {
            key: DeclarationKey::fixture("model.Number"),
            domain: ScalarValueDomain::Native(NativeValueType::Integer),
        }),
        relationship("model.Number/first", 4),
        relationship("model.Number/second", 7),
    ]);
    let NormalizeOutcome::Refused(refusals) = normalize(
        &package,
        ModelNormalizationLimits::UNLIMITED,
        &ctx().0,
        &ctx().1,
    ) else {
        panic!("a relationship owned by a scalar must be refused");
    };
    let members: Vec<_> = refusals
        .iter()
        .filter_map(|refusal| match &refusal.cause {
            ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
                if member.root() == MemberRoot::TypeDefinition =>
            {
                Some((node.as_str(), member.to_string()))
            }
            _ => None,
        })
        .collect();
    assert!(members.contains(&(
        "model.Number/first",
        "TypeDefinition.relationships[4]".to_owned()
    )));
    assert!(members.contains(&(
        "model.Number/second",
        "TypeDefinition.relationships[7]".to_owned()
    )));
}

/// A refused Filament clause on a namespace names its own position among
/// the owner's clauses, not the first.
#[test]
fn a_refused_clause_names_its_position_among_the_owners_clauses() {
    let scope = DeclarationKey::fixture("model/Scope");
    let package = package(vec![
        object_type("model.Order", &[]),
        DomainPackageRecord::Namespace(NamespaceRecord {
            key: scope.clone(),
            members: vec![DeclarationKey::fixture("model.Order")],
            vocabulary: Vec::new(),
        }),
        DomainPackageRecord::Clause(ClauseRecord {
            key: DeclarationKey::fixture("model/Scope/First"),
            owner: scope.clone(),
            language: "ocl".to_owned(),
            text: "true".to_owned(),
        }),
        DomainPackageRecord::Clause(ClauseRecord {
            key: DeclarationKey::fixture("model/Scope/Second"),
            owner: scope,
            language: "filament".to_owned(),
            text: "true".to_owned(),
        }),
    ]);
    let NormalizeOutcome::Refused(refusals) = normalize(
        &package,
        ModelNormalizationLimits::UNLIMITED,
        &ctx().0,
        &ctx().1,
    ) else {
        panic!("a Filament clause on a namespace must be refused");
    };
    let members: Vec<_> = refusals
        .iter()
        .filter_map(|refusal| match &refusal.cause {
            ModelRefusalCause::UnsupportedDeclarationForm { node, member, .. } => {
                Some((node.as_str(), member.to_string()))
            }
            _ => None,
        })
        .collect();
    assert_eq!(
        members,
        [("model/Scope/Second", "TypeDefinition.clauses[1]".to_owned())]
    );
}

/// The model-complete Invariant row permits an operation owner.
#[trace("FR-056-AC-1")]
#[test]
fn operation_clause_owner_is_admitted() {
    use crate::model::domain_package::OperationMemberRecord;
    use filament_checked::model::domain_package::OperationEffect;
    let owner = DeclarationKey::fixture("model.Order/place");
    let clause_key = DeclarationKey::fixture("model.Order/place/Contract");
    let package = package(vec![
        object_type("model.Order", &[]),
        DomainPackageRecord::OperationMember(OperationMemberRecord {
            key: owner.clone(),
            owner: DeclarationKey::fixture("model.Order"),
            parameters: Vec::new(),
            result: None,
            effect: OperationEffect::default(),
            requires: Vec::new(),
            ensures: Vec::new(),
            has_body: false,
            redefines: None,
        }),
        DomainPackageRecord::Clause(ClauseRecord {
            key: clause_key.clone(),
            owner,
            language: "filament".to_owned(),
            text: "true".to_owned(),
        }),
    ]);
    let NormalizeOutcome::Completed(view) = normalize(
        &package,
        ModelNormalizationLimits::UNLIMITED,
        &ctx().0,
        &ctx().1,
    ) else {
        panic!("the declared operation may own its contract clause");
    };
    assert!(view
        .domain_package()
        .records
        .iter()
        .any(|record| record.key() == &clause_key));
}

/// Quire container clauses refuse even when constructed after intake.
#[trace("FSpec-TC-235")]
#[test]
fn business_container_quire_clause_normalization_is_unsupported() {
    use crate::model::domain_package::PersistenceInterfaceRecord;
    for (owner_name, meaning) in [
        ("model.Scope", crate::model::intake::meaning::NAMESPACE),
        (
            "model.Store",
            crate::model::intake::meaning::PERSISTENCE_INTERFACE,
        ),
    ] {
        let owner = DeclarationKey::fixture(owner_name);
        let clause_key = DeclarationKey::fixture(format!("{owner_name}/Forbidden"));
        let package = package(vec![
            object_type("model.Order", &[]),
            DomainPackageRecord::Namespace(NamespaceRecord {
                key: DeclarationKey::fixture("model.Scope"),
                members: vec![DeclarationKey::fixture("model.Order")],
                vocabulary: Vec::new(),
            }),
            DomainPackageRecord::PersistenceInterface(PersistenceInterfaceRecord {
                key: DeclarationKey::fixture("model.Store"),
                persists: vec![DeclarationKey::fixture("model.Order")],
            }),
            DomainPackageRecord::Clause(ClauseRecord {
                key: clause_key.clone(),
                owner,
                language: "filament".to_owned(),
                text: "true".to_owned(),
            }),
        ]);
        let NormalizeOutcome::Refused(refusals) = normalize(
            &package,
            ModelNormalizationLimits::UNLIMITED,
            &ctx().0,
            &ctx().1,
        ) else {
            panic!("Filament clause on {owner_name} must refuse");
        };
        assert!(refusals.iter().any(|refusal| {
            refusal.code == Code::UnsupportedConstruct
                && matches!(&refusal.cause,
                    ModelRefusalCause::UnsupportedDeclarationForm { node, what, .. }
                    if node == &clause_key.node && what == &format!("{meaning}:clauses"))
        }));
    }
}

/// Record values are operation signature types; declaration members are not.
#[trace("FR-056-AC-22", "FR-103-AC-6", "FSpec-TC-235")]
#[test]
fn operation_signature_admits_records_and_refuses_non_type_names() {
    use crate::model::domain_package::{
        Multiplicity, OperationMemberRecord, OperationParameterRecord, OperationResult,
        RecordValueTypeRecord, RelationshipDirection, RelationshipEnd, RelationshipRecord,
    };
    use filament_checked::model::domain_package::OperationEffect;
    let operation_key = DeclarationKey::fixture("model.Order/change");
    let parameter_key = DeclarationKey::fixture("model.Order/change/value");
    let multiplicity = Multiplicity {
        lower: 1,
        upper: Some(1),
        ordered: false,
        unique: true,
    };
    for type_name in [
        "model.Amount",
        "model.Absent",
        "model.Order/id",
        "model.Related",
        "model.Interface",
    ] {
        let value_type = ValueTypeRef::Package(DeclarationKey::fixture(type_name));
        let end = RelationshipEnd {
            type_identity: DeclarationKey::fixture("model.Order"),
            role: None,
            multiplicity: Some(multiplicity),
        };
        let package = package(vec![
            object_type("model.Order", &[]),
            DomainPackageRecord::ObjectType(crate::model::domain_package::ObjectTypeRecord {
                key: DeclarationKey::fixture("model.Interface"),
                interface_features: Some(Vec::new()),
                abstract_type: false,
                supertypes: Vec::new(),
            }),
            field("model.Order/id", "model.Order"),
            DomainPackageRecord::RecordValueType(RecordValueTypeRecord {
                key: DeclarationKey::fixture("model.Amount"),
                identity_fields: Vec::new(),
                supertypes: Vec::new(),
            }),
            DomainPackageRecord::FieldMember(crate::model::domain_package::FieldMemberRecord {
                key: DeclarationKey::fixture("model.Amount/value"),
                owner: DeclarationKey::fixture("model.Amount"),
                value_type: ValueTypeRef::Native(NativeValueType::Integer),
                multiplicity,
                presence: filament_exact::Presence::Required,
                subsets: Vec::new(),
                redefines: None,
                position: 0,
            }),
            DomainPackageRecord::Relationship(RelationshipRecord {
                key: DeclarationKey::fixture("model.Related"),
                declared_at: None,
                source: end.clone(),
                target: end,
                direction: RelationshipDirection::SourceToTarget,
                composite: false,
            }),
            DomainPackageRecord::OperationMember(OperationMemberRecord {
                key: operation_key.clone(),
                owner: DeclarationKey::fixture("model.Order"),
                parameters: vec![OperationParameterRecord {
                    key: parameter_key.clone(),
                    value_type: value_type.clone(),
                    multiplicity,
                    presence: Presence::Required,
                }],
                result: Some(OperationResult {
                    value_type: value_type.clone(),
                    multiplicity,
                }),
                effect: OperationEffect::default(),
                requires: Vec::new(),
                ensures: Vec::new(),
                has_body: false,
                redefines: None,
            }),
        ]);
        let outcome = normalize(
            &package,
            ModelNormalizationLimits::UNLIMITED,
            &ctx().0,
            &ctx().1,
        );
        if type_name == "model.Amount" {
            let NormalizeOutcome::Completed(view) = outcome else {
                panic!("record-valued parameter and result must normalize: {outcome:?}");
            };
            assert_eq!(view.domain_package().records, package.records);
        } else {
            let NormalizeOutcome::Refused(refusals) = outcome else {
                panic!("signature type {type_name} must refuse");
            };
            if type_name == "model.Interface" {
                assert!(
                    refusals
                        .iter()
                        .filter(|refusal| {
                            matches!(&refusal.cause, ModelRefusalCause::UnknownValueType { .. })
                        })
                        .count()
                        == 0
                );
                assert_eq!(refusals.len(), 2);
                assert!(refusals
                    .iter()
                    .all(|refusal| { refusal.code == Code::InvalidModelBinding }));
                continue;
            }
            for parameter in [Some(parameter_key.clone()), None] {
                assert!(refusals.iter().any(|refusal| {
                        refusal.code == Code::DanglingReference && matches!(&refusal.cause,
                            ModelRefusalCause::UnknownValueType { operation, parameter: actual_parameter, value_type: actual_type, .. }
                            if operation == &operation_key && actual_parameter == &parameter && actual_type == &value_type)
                    }));
            }
        }
    }
}

#[trace("FSpec-TC-235")]
#[test]
fn persistence_interface_owns_its_declared_operations() {
    use crate::model::domain_package::{OperationMemberRecord, PersistenceInterfaceRecord};
    use filament_checked::model::domain_package::OperationEffect;

    let interface = DeclarationKey::fixture("model.Store");
    let order = DeclarationKey::fixture("model.Order");
    let operation = |owner: DeclarationKey| {
        DomainPackageRecord::OperationMember(OperationMemberRecord {
            key: DeclarationKey::fixture("model.Store.get"),
            owner,
            parameters: Vec::new(),
            result: None,
            effect: OperationEffect::default(),
            requires: Vec::new(),
            ensures: Vec::new(),
            has_body: false,
            redefines: None,
        })
    };
    let valid = package(vec![
        object_type("model.Order", &[]),
        DomainPackageRecord::PersistenceInterface(PersistenceInterfaceRecord {
            key: interface.clone(),
            persists: vec![order],
        }),
        operation(interface),
    ]);
    assert!(matches!(
        normalize(
            &valid,
            ModelNormalizationLimits::UNLIMITED,
            &ctx().0,
            &ctx().1
        ),
        NormalizeOutcome::Completed(_)
    ));

    for language in ["filament", "ocl"] {
        let clause_key = DeclarationKey::fixture("model.Store.get/Contract");
        let mut records = valid.records.clone();
        records.push(DomainPackageRecord::Clause(ClauseRecord {
            key: clause_key.clone(),
            owner: DeclarationKey::fixture("model.Store.get"),
            language: language.to_owned(),
            text: "true".to_owned(),
        }));
        let outcome = normalize(
            &package(records),
            ModelNormalizationLimits::UNLIMITED,
            &ctx().0,
            &ctx().1,
        );
        if language == "filament" {
            let NormalizeOutcome::Refused(refusals) = outcome else {
                panic!("a persistence operation declares no Filament contract");
            };
            assert!(refusals.iter().any(|refusal| {
                    refusal.code == Code::UnsupportedConstruct && matches!(&refusal.cause,
                        ModelRefusalCause::UnsupportedDeclarationForm { node, what, .. }
                        if node == &clause_key.node && what == &format!("{}:clauses", crate::model::intake::meaning::PERSISTENCE_INTERFACE))
                }));
        } else {
            let NormalizeOutcome::Completed(view) = outcome else {
                panic!("a foreign-language clause is retained: {outcome:?}");
            };
            assert!(view
                .domain_package()
                .records
                .iter()
                .any(|record| record.key() == &clause_key));
        }
    }

    let unknown_owner = package(vec![operation(DeclarationKey::fixture("model.Missing"))]);
    let NormalizeOutcome::Refused(refusals) = normalize(
        &unknown_owner,
        ModelNormalizationLimits::UNLIMITED,
        &ctx().0,
        &ctx().1,
    ) else {
        panic!("an undeclared operation owner must be refused");
    };
    assert!(refusals.iter().any(|refusal| {
        refusal.code == Code::DanglingReference
            && matches!(
                &refusal.cause,
                ModelRefusalCause::UnknownOwner { owner, .. }
                    if owner == &DeclarationKey::fixture("model.Missing")
            )
            && refusal.detail.contains("not a declared object type")
    }));
}

/// `A` declaring `fields` fields, and `B` generalizing `A`, so `B`
/// inherits every one of them.
fn wide(fields: usize) -> DomainPackage {
    let mut records = vec![
        object_type("model.A", &[]),
        object_type("model.B", &["model.A".to_owned()]),
    ];
    records.extend((0..fields).map(|i| field(&format!("model.A.f{i:05}"), "model.A")));
    package(records)
}

/// `depth` levels of two types each, every type generalizing both types
/// of the level above: the bottom type has `2^depth` ancestor paths.
fn diamond_lattice(depth: usize) -> DomainPackage {
    let name = |level: usize, side: char| format!("model.L{level:03}{side}");
    let mut records = vec![
        object_type(&name(0, 'a'), &[]),
        object_type(&name(0, 'b'), &[]),
    ];
    for level in 1..=depth {
        let parents = [name(level - 1, 'a'), name(level - 1, 'b')];
        records.push(object_type(&name(level, 'a'), &parents));
        records.push(object_type(&name(level, 'b'), &parents));
    }
    package(records)
}

/// Normalizes `domain_package` under `limits` and counts the
/// per-declaration work that normalization did on this thread.
fn incomplete_with_steps(
    domain_package: &DomainPackage,
    limits: ModelNormalizationLimits,
) -> (fsl_foundation::stop_record::StopRecord, u64) {
    let before = work_steps();
    let outcome = normalize(domain_package, limits, &ctx().0, &ctx().1);
    let steps = work_steps() - before;
    match outcome {
        NormalizeOutcome::Incomplete(incomplete) => (incomplete, steps),
        other => panic!("expected Incomplete, got {other:?}"),
    }
}

/// A package past a normalization limit is refused after
/// work bounded by that limit, not by the package. Hashing member
/// identities stops at `effective_declarations`, inheriting members stops
/// at `derivation_facts`, and a diamond lattice's exponentially many
/// ancestor paths are never walked at all. Growing each package tenfold
/// leaves the refusal's work flat.
#[trace("TC-434")]
#[test]
fn a_refused_normalization_does_work_bounded_by_the_limit_not_the_package() {
    let declarations = ModelNormalizationLimits {
        effective_declarations: 6,
        ..ModelNormalizationLimits::UNLIMITED
    };
    let (small, small_steps) = incomplete_with_steps(&wide(100), declarations);
    let (large, large_steps) = incomplete_with_steps(&wide(1_000), declarations);
    assert_eq!(small.setting, Some("model.effective_declarations"));
    assert_eq!(
        small.needed.map(|needed| needed.amount),
        Some(filament_exact::Needed::Exact(7))
    );
    assert_eq!(small, large);
    // One edge step (B to A) and the n inherited members are admitted
    // under unlimited facts; the member hashes are what the limit
    // bounds: two type declarations and four member declarations are
    // admitted, so four member identities are charged, never n.
    assert_eq!(small_steps, 1 + 100 + 4);
    assert_eq!(large_steps, 1 + 1_000 + 4);

    // Phase 2 charges 2 + n facts. Of three more, one admits B's edge
    // and two admit inherited members; the third inherited member is
    // denied. One edge step and three member attempts, whatever n is.
    let facts = |fields: u64| ModelNormalizationLimits {
        derivation_facts: 2 + fields + 3,
        ..ModelNormalizationLimits::UNLIMITED
    };
    let (small, small_steps) = incomplete_with_steps(&wide(100), facts(100));
    let (large, large_steps) = incomplete_with_steps(&wide(1_000), facts(1_000));
    assert_eq!(small.setting, Some("model.derivation_facts"));
    assert_eq!(large.setting, Some("model.derivation_facts"));
    assert_eq!((small_steps, large_steps), (4, 4));

    // A lattice of two types per level, each generalizing both types of
    // the level above, holds one fact per edge: 10 levels are 56 retained
    // facts and 18 levels 104, although the deeper has 2^17 paths from
    // its bottom type.
    let lattice = ModelNormalizationLimits {
        derivation_facts: 200,
        ..ModelNormalizationLimits::UNLIMITED
    };
    let retained = |levels: usize, limits: ModelNormalizationLimits| match normalize(
        &diamond_lattice(levels - 1),
        limits,
        &ctx().0,
        &ctx().1,
    ) {
        NormalizeOutcome::Completed(view) => view
            .declarations()
            .iter()
            .map(|entry| entry.facts().count())
            .sum::<usize>(),
        other => panic!("the lattice completes within its facts, got {other:?}"),
    };
    assert_eq!(retained(10, lattice), 56);
    assert_eq!(retained(18, lattice), 104);
    let (tight, steps) = incomplete_with_steps(
        &diamond_lattice(17),
        ModelNormalizationLimits {
            derivation_facts: 103,
            ..ModelNormalizationLimits::UNLIMITED
        },
    );
    assert_eq!(tight.setting, Some("model.derivation_facts"));
    assert!(steps <= 103, "{steps} steps");
}

/// A chain `C000 <- C001 <- ... <- C{depth}` with `fields` fields
/// declared on the root `C000`: type `Ci` inherits every field.
fn deep_chain_with_wide_root(depth: usize, fields: usize) -> DomainPackage {
    let name = |level: usize| format!("model.C{level:03}");
    let mut records = vec![object_type(&name(0), &[])];
    records.extend((1..=depth).map(|level| object_type(&name(level), &[name(level - 1)])));
    records.extend((0..fields).map(|i| field(&format!("model.C000.f{i:04}"), &name(0))));
    package(records)
}

/// At the default limits, a 120-deep chain whose root declares 20 fields
/// normalizes with 2,661 retained facts (241 for the types, 2,420 for the
/// members), and every inherited member holds exactly one inherit fact,
/// no qualify fact, linked to the same member in the preceding type.
#[trace("TC-434")]
#[test]
fn every_inherited_member_links_to_the_same_member_of_the_preceding_type() {
    let depth = 120;
    let fields = 20;
    let NormalizeOutcome::Completed(view) = normalize(
        &deep_chain_with_wide_root(depth, fields),
        ModelNormalizationLimits::default(),
        &ctx().0,
        &ctx().1,
    ) else {
        panic!("a 120-deep chain over 20 root fields normalizes at the defaults");
    };
    let facts: usize = view
        .declarations()
        .iter()
        .map(|entry| entry.facts().count())
        .sum();
    assert_eq!(facts, 2_661);
    let by_id: HashMap<EffectiveId, ViewEntry> = view
        .declarations()
        .iter()
        .map(|entry| {
            let (bounds, storage) = ctx();
            (
                entry
                    .effective_id(&bounds, &storage)
                    .expect("an identity within the test bounds"),
                entry
                    .to_entry(&bounds, &storage)
                    .expect("an entry within the test bounds"),
            )
        })
        .collect();
    let root = DeclarationKey::fixture("model.C000");
    let mut inherited = 0;
    for entry in view
        .declarations()
        .to_vec(&ctx().0, &ctx().1)
        .expect("entries within the test bounds")
    {
        let Some(owner) = entry.preimage.owner_effective_type.as_ref() else {
            continue;
        };
        if by_id[owner].preimage.original == root {
            assert_eq!(entry.preimage.derivation.len(), 1);
            assert_eq!(entry.preimage.derivation[0].rule, RULE_QUALIFY);
            continue;
        }
        let [fact] = entry.preimage.derivation.as_slice() else {
            panic!("an inherited member holds exactly one fact");
        };
        assert_eq!(fact.rule, RULE_INHERIT);
        let parent = &by_id[fact.parent.as_ref().expect("an inherit fact links")];
        assert_eq!(parent.preimage.original, entry.preimage.original);
        let parent_type = &by_id[parent
            .preimage
            .owner_effective_type
            .as_ref()
            .expect("a member")];
        assert_eq!(fact.inputs[0], parent_type.preimage.original);
        inherited += 1;
    }
    assert_eq!(inherited, depth * fields);
}

/// `ancestor_steps` is read, not charged, so its
/// refusal and a counted limit are ordered by charge order. Every
/// `normalize.record` charge precedes the ancestor walk: one record short
/// of a 10-deep chain's 11 records is incomplete on
/// `declaration_records`, even though the walk would pass
/// `ancestor_steps` 5. With records unlimited, the walk reaches that
/// ceiling and stops at the ancestor-edge ceiling.
#[trace("TC-434")]
#[test]
fn a_counted_limit_denied_first_wins_over_ancestor_steps() {
    let chain = deep_chain_with_wide_root(10, 0);
    let short = ModelNormalizationLimits {
        declaration_records: 10,
        ancestor_steps: 5,
        ..ModelNormalizationLimits::UNLIMITED
    };
    match normalize(&chain, short, &ctx().0, &ctx().1) {
        NormalizeOutcome::Incomplete(incomplete) => {
            assert_eq!(incomplete.setting, Some("model.declaration_records"));
            assert_eq!(incomplete.bound, Some(10));
            assert_eq!(
                incomplete.needed.map(|needed| needed.amount),
                Some(filament_exact::Needed::Exact(11))
            );
        }
        other => panic!("expected Incomplete(DeclarationRecords), got {other:?}"),
    }
    let records_unlimited = ModelNormalizationLimits {
        declaration_records: u64::MAX,
        ..short
    };
    match normalize(&chain, records_unlimited, &ctx().0, &ctx().1) {
        NormalizeOutcome::Incomplete(incomplete) => {
            assert_eq!(incomplete.setting, Some("model.ancestor_steps"));
            assert_eq!(incomplete.bound, Some(5));
            assert_eq!(
                incomplete.needed.map(|needed| needed.amount),
                Some(filament_exact::Needed::Exact(6))
            );
        }
        other => panic!("expected Incomplete(AncestorSteps), got {other:?}"),
    }
}

/// The default limits are the requirement's finite ceilings, and a
/// completed view records the limits it was normalized under: the
/// defaults, or a caller's limits as given.
#[trace("TC-434")]
#[test]
fn the_default_limits_are_finite_and_recorded_with_the_view() {
    assert_eq!(
        ModelNormalizationLimits::default(),
        ModelNormalizationLimits {
            declaration_records: 100_000,
            derivation_facts: 1_600_000,
            effective_declarations: 1_600_000,
            dispatch_candidates: 1_600_000,
            steps: 16_777_216,
            ancestor_steps: 16_777_216,
            family_steps: 16_777_216,
            intake: fsl_foundation::IntakeLimits::default(),
        }
    );
    let NormalizeOutcome::Completed(view) = normalize(
        &wide(3),
        ModelNormalizationLimits::default(),
        &ctx().0,
        &ctx().1,
    ) else {
        panic!("a small package normalizes at the defaults");
    };
    assert_eq!(
        view.effective_limits(),
        &ModelNormalizationLimits::default()
    );
    let raised = ModelNormalizationLimits {
        steps: u64::MAX,
        ..ModelNormalizationLimits::default()
    };
    let NormalizeOutcome::Completed(view) = normalize(&wide(3), raised, &ctx().0, &ctx().1) else {
        panic!("a small package normalizes under raised limits");
    };
    assert_eq!(view.effective_limits(), &raised);
}
