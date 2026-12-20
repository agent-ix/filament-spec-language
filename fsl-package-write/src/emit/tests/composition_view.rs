// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed composition facts through both sealed package views.

use super::*;
use crate::{AnalysisView, BarePackage, CompositionMemberValue, CompositionViewRefusal};

/// Source read-back and independently admitted bytes preserve the declaration,
/// canonical member attribution, authored ordering and foreign target owners.
#[trace("FR-940-AC-1", "FR-530-AC-1", "FSpec-FR-491-AC-6", "FSpec-FR-491-AC-7")]
#[test]
fn composition_views_keep_member_regions_and_owner_bound_targets() {
    let (bounds, storage) = crate::emit::tests::execution();
    let world = World::new();
    let members = format!(
        "{CASE_ONE_MEMBERS}environment Sched by \"scheduler\" fair weak each M::Producer::send;"
    );
    let declaration = declare("interface", &members);
    let source = unit(&declaration);
    let package = world
        .compile(&declaration)
        .expect("the actual source checks");
    let emission = std::sync::Arc::new(emit_checked(&package).expect("the actual package emits"));
    let document = serde_json::to_vec(&fixture::document()).expect("model document");
    let models =
        crate::emit::tests::model_input([document.as_slice()]).expect("the actual model input");
    let read = crate::read_evaluation_emission(
        &package,
        &emission,
        library(),
        &models,
        crate::V2ReadLimits::fixture(),
        crate::EmitLimits::fixture(),
        crate::read::SourceWitnessSupplier::new(&emission),
    )
    .expect("strict source read-back with the genuine dependencies");
    let mut evidence = emission.evidence().clone();
    for (identity, document) in &models {
        evidence
            .insert_domain_package_document(identity.as_str(), document.to_json_bytes())
            .expect("authentic model evidence");
    }
    for dependency in read.admitted().direct_dependencies() {
        evidence
            .insert_dependency_package(dependency.name(), dependency.clone())
            .expect("the actual admitted dependency");
    }
    let mut wire = raw_wire(&emission);
    wire["source_map"]
        .as_array_mut()
        .expect("source map")
        .reverse();
    let bytes = serde_json::to_vec(&wire).expect("byte artifact");
    let Read::Verified { admitted, .. } =
        crate::read::read_v2(&bytes, library(), crate::V2ReadLimits::fixture(), &evidence)
    else {
        panic!("the independently admitted byte artifact");
    };
    let bare = BarePackage::new(&admitted);
    let selected = read.claim_name("Sys").expect("source read-back names Sys");
    let byte_selected = bare.claim_name("Sys").expect("bytes name Sys");
    let source_view = read
        .composition(&selected.declaration, &bounds, &storage)
        .expect("source view");
    let byte_view = bare
        .composition(&byte_selected.declaration, &bounds, &storage)
        .expect("byte view");
    assert_eq!(source_view.name(), byte_view.name());
    assert_eq!(source_view.name().qualified_name, [Box::<str>::from("Sys")]);
    assert_eq!(source_view.rule(), "interface");
    assert_eq!(source_view.rule(), byte_view.rule());
    assert_eq!(source_view.source(), byte_view.source());
    assert_eq!(
        source_view.source().region.start(),
        u64::try_from(source.find("compose Sys").expect("declaration")).expect("start")
    );
    let source_members = source_view
        .members(&bounds, &storage)
        .collect::<Result<Vec<_>, _>>()
        .expect("source members");
    let byte_members = byte_view
        .members(&bounds, &storage)
        .collect::<Result<Vec<_>, _>>()
        .expect("byte members");
    assert_eq!(source_members.len(), 9);
    let mut authored_guarantees = Vec::new();
    let mut canonical_guarantees = Vec::new();
    for (index, (member, byte_member)) in source_members.iter().zip(&byte_members).enumerate() {
        assert_eq!(member.occurrence().role, CheckedOccurrenceRole::Generated);
        assert_eq!(
            member.occurrence().ordinal,
            u64::try_from(index).expect("ordinal")
        );
        assert_eq!(
            member.source(),
            byte_member.source(),
            "source-map row order is immaterial"
        );
        let region = &member.source().region;
        assert!(region.start() > source_view.source().region.start());
        assert!(region.end() < source_view.source().region.end());
        let (component, byte_component, guarantee) = match (member.value(), byte_member.value()) {
            (CompositionMemberValue::Guarantee(left), CompositionMemberValue::Guarantee(right)) => {
                (&left.component, &right.component, Some((left, right)))
            }
            (CompositionMemberValue::Component(left), CompositionMemberValue::Component(right)) => {
                let target = source_view
                    .component_subject(&left.name, &bounds, &storage)
                    .expect("component subject");
                let byte_target = byte_view
                    .component_subject(&right.name, &bounds, &storage)
                    .expect("byte component subject");
                assert_eq!(target.owner().name(), left.package.as_ref());
                assert_eq!(
                    target.owner().structural_key(target.node()),
                    byte_target.owner().structural_key(byte_target.node())
                );
                assert!(target.owner().term(target.node()).is_some());
                continue;
            }
            (CompositionMemberValue::Rely(left), CompositionMemberValue::Rely(right))
            | (
                CompositionMemberValue::LivenessDependency(left),
                CompositionMemberValue::LivenessDependency(right),
            ) => {
                for (left, right) in [(&left.guarantee, &right.guarantee), (&left.on, &right.on)] {
                    let target = source_view
                        .clause(left, &bounds, &storage)
                        .expect("owner-bound premise clause");
                    let byte_target = byte_view
                        .clause(right, &bounds, &storage)
                        .expect("byte premise clause");
                    assert_eq!(
                        target.owner().structural_key(target.node()),
                        byte_target.owner().structural_key(byte_target.node())
                    );
                    assert!(target.owner().term(target.node()).is_some());
                }
                continue;
            }
            (CompositionMemberValue::Supply(left), CompositionMemberValue::Supply(right)) => {
                assert_eq!(left, right);
                let mut budget =
                    filament_contract_model::NativeJoinBudget::new(1_000_000, 1_000_000);
                let targets = source_view
                    .supply_contexts_with_budget(left, &mut budget)
                    .expect("every authenticated context candidate");
                let byte_targets = byte_view
                    .supply_contexts_with_budget(right, &mut budget)
                    .expect("every byte-backed context candidate");
                assert_eq!(
                    targets.len(),
                    2,
                    "both libraries legitimately retain this model declaration"
                );
                assert_eq!(targets.len(), byte_targets.len());
                for (target, byte_target) in targets.iter().zip(&byte_targets) {
                    assert_eq!(target.owner().name(), byte_target.owner().name());
                    assert_eq!(
                        target.owner().structural_key(target.node()),
                        byte_target.owner().structural_key(byte_target.node())
                    );
                    assert!(target.owner().term(target.node()).is_some());
                }
                use crate::read::EvaluationWitnessSupplier;
                let mut witnesses = Vec::new();
                for target in &targets {
                    let source = match target.owner().name() {
                        "test/producer" => &world.producer.package,
                        "test/consumer" => &world.consumer.package,
                        _ => panic!("the actual fixture's authenticated component owner"),
                    };
                    let emitted = std::sync::Arc::new(
                        emit_checked(source).expect("genuine owning source emission"),
                    );
                    let selected = crate::SourceWitnessSupplier::new(&emitted)
                        .supply(target.owner(), &mut budget)
                        .expect("actual owning-stage identity witnesses")
                        .identities
                        .expect("actual complete selected rows");
                    witnesses.push(selected);
                }
                let rows = targets
                    .iter()
                    .zip(&witnesses)
                    .map(|(target, selected)| {
                        let structural = target
                            .owner()
                            .structural_key(target.node())
                            .expect("authentic structural target");
                        selected
                            .declaration_rows()
                            .find(|row| row.structural_node == *structural)
                            .expect("the actual uniquely keyed model declaration row")
                    })
                    .collect::<Vec<_>>();
                let context_locus = filament_contract_model::NativeJoinLocus {
                    source: filament_contract_model::NativeJoinLocusSource::Package,
                    form: "composition_model_context",
                };
                let mut context_budget =
                    filament_contract_model::NativeJoinBudget::new(1_000_000, 1_000_000);
                let common = crate::composition_context::common_rows(
                    &rows,
                    &mut context_budget,
                    context_locus,
                )
                .expect("identical authenticated domain contexts coalesce without a library owner");
                assert_eq!(common.selected_document(), "test/orders");
                let mut reversed = rows.clone();
                reversed.reverse();
                let mut reverse_budget =
                    filament_contract_model::NativeJoinBudget::new(1_000_000, 1_000_000);
                assert_eq!(
                    crate::composition_context::common_rows(
                        &reversed,
                        &mut reverse_budget,
                        context_locus
                    )
                    .expect("candidate order does not select a different context"),
                    common
                );
                let Err(crate::CompositionModelContextRefusal::Native(refusal)) =
                    crate::composition_context::common_rows(
                        &rows,
                        &mut crate::emit::tests::no_storage(),
                        context_locus,
                    )
                else {
                    panic!("context comparison without storage stays native");
                };
                assert_eq!(refusal.code(), crate::NativeRowErrorCode::Stopped);
                // A mixed common-value request over two genuine DIFFERENT
                // object rows is a defensive API control. Strict admission
                // need not permit this candidate set for one supply member.
                let different = witnesses[0]
                    .declaration_rows()
                    .find(|row| {
                        matches!(
                            row.exact_identity,
                            filament_contract_model::SelectedExactIdentity::Object(_)
                        ) && row.structural_node != rows[0].structural_node
                    })
                    .expect("another genuine object declaration of this admitted model");
                let mut ample =
                    filament_contract_model::NativeJoinBudget::new(1_000_000, 1_000_000);
                assert!(matches!(
                    crate::composition_context::common_rows(
                        &[rows[0], different],
                        &mut ample,
                        context_locus
                    ),
                    Err(crate::CompositionModelContextRefusal::ConflictingContexts)
                ));
                assert!(matches!(
                    crate::composition_context::common_rows(&[], &mut ample, context_locus),
                    Err(crate::CompositionModelContextRefusal::MissingObject)
                ));
                let copied = left.clone();
                assert_eq!(
                    source_view
                        .supply_contexts_with_budget(&copied, &mut budget)
                        .err(),
                    Some(CompositionViewRefusal::UnknownTarget)
                );
                continue;
            }
            (
                CompositionMemberValue::Environment(left),
                CompositionMemberValue::Environment(right),
            ) => {
                assert_eq!(left, right);
                continue;
            }
            _ => panic!("the canonical member kinds agree"),
        };
        assert_eq!(component, byte_component);
        let (clause, byte_clause) = guarantee.expect("the guarantee arm");
        let target = source_view
            .clause(clause, &bounds, &storage)
            .expect("authenticated clause target");
        let byte_target = byte_view
            .clause(byte_clause, &bounds, &storage)
            .expect("byte authenticated clause target");
        let expected_owner = match component.as_ref() {
            "Producer" => "test/producer",
            "Consumer" => "test/consumer",
            other => panic!("unexpected component {other}"),
        };
        assert_eq!(target.owner().name(), expected_owner);
        assert_ne!(target.owner().name(), source_view.package().name());
        assert_eq!(
            target.owner().structural_key(target.node()),
            byte_target.owner().structural_key(byte_target.node())
        );
        assert!(target.owner().term(target.node()).is_some());
        let named = target
            .clause_name()
            .expect("the exact unique owning declaration");
        canonical_guarantees.push(format!("{}::{}", component, named.name));
        authored_guarantees.push((region.start(), format!("{}::{}", component, named.name)));
        let forged = clause.clone();
        assert!(
            matches!(
                source_view.clause(&forged, &bounds, &storage),
                Err(CompositionViewRefusal::UnknownTarget)
            ),
            "a copied foreign operand is not authenticated by the composition body"
        );
    }
    authored_guarantees.sort();
    assert_eq!(
        authored_guarantees
            .into_iter()
            .map(|(_, name)| name)
            .collect::<Vec<_>>(),
        ["Producer::Sends", "Consumer::Done", "Producer::Counted"]
    );
    assert_ne!(
        canonical_guarantees[0], "Producer::Sends",
        "canonical component order differs from authored order"
    );
    assert!(matches!(
        source_view.component_subject("Typo", &bounds, &storage),
        Err(CompositionViewRefusal::UnknownComponent)
    ));
    let marker = read
        .declared_names()
        .into_iter()
        .find(|(name, _)| name == "marker")
        .expect("local marker")
        .1;
    assert!(matches!(
        read.composition(marker, &bounds, &storage),
        Err(CompositionViewRefusal::NotComposition)
    ));
}

/// NFR-141-AC-25 (QSL-2854): one graph build per call at increasing numbers
/// of admitted composite nodes, with each fixture declaration's exact shape
/// and structural key retained in the output.
#[trace("NFR-141-AC-25")]
#[test]
fn declared_composites_builds_one_wire_graph_and_preserves_declared_records() {
    let (bounds, storage) = crate::emit::tests::execution();
    use crate::read::{reset_wire_graph_build_count, wire_graph_build_count};

    for count in [250, 500, 1_000] {
        let declarations = (0..count)
            .map(|index| format!("record R{index} {{ amount: Integer; }}\n"))
            .collect::<String>();
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n{declarations}"
        );
        let package = compile_with(&source, &[])
            .unwrap_or_else(|failure| panic!("{count} records compile: {failure:?}"));
        let emission = emit_checked_with_limits(&package, crate::EmitLimits::fixture())
            .unwrap_or_else(|failure| panic!("{count} records emit: {failure:?}"));
        let Read::Verified { admitted, .. } = read_back(&emission) else {
            panic!("{count} records are admitted from the emitted bytes");
        };
        let bare = BarePackage::new(&admitted);
        reset_wire_graph_build_count();
        let actual = bare.declared_composites(&bounds, &storage).unwrap();
        assert_eq!(wire_graph_build_count(), 1, "N = {count}");
        assert_eq!(actual.len(), count, "every declared record is returned");
        let mut expected_names: Vec<_> = (0..count).map(|index| format!("R{index}")).collect();
        expected_names.sort_unstable();
        for (index, (composite, name)) in actual.iter().zip(expected_names).enumerate() {
            assert_eq!(
                composite.shape,
                crate::bare_term::DeclaredShape::Record(vec!["amount".to_owned()]),
                "declared shape at N = {count}, index = {index}"
            );
            assert_eq!(
                composite.key.package(),
                "pkg",
                "key package at index {index}"
            );
            let expected_key = crate::emit::tests::node_key(
                "pkg",
                vec![filament_exact::PathSegment::Text(name.as_str().into())],
                0,
            );
            assert_eq!(
                composite.key, expected_key,
                "structural key at N = {count}, index = {index}"
            );
        }
    }
}

/// Attribution and owner-reference projection continue one finite native
/// ledger, with actual source-map visits and first-unpaid limit refusals.
#[trace("FR-940-AC-1", "FR-531-AC-39", "FSpec-FR-491-AC-7")]
#[test]
fn composition_view_projection_keeps_members_and_refuses_without_storage() {
    let (bounds, storage) = crate::emit::tests::execution();
    use crate::NativeRowErrorCode;
    use filament_contract_model::NativeJoinBudget;

    let world = World::new();
    let package = world.checked("interface", CASE_ONE_MEMBERS);
    let emission = std::sync::Arc::new(emit_checked(&package).expect("the actual source emits"));
    let document = serde_json::to_vec(&fixture::document()).expect("model document");
    let models =
        crate::emit::tests::model_input([document.as_slice()]).expect("the actual model input");
    let read = crate::read_evaluation_emission(
        &package,
        &emission,
        library(),
        &models,
        crate::V2ReadLimits::fixture(),
        crate::EmitLimits::fixture(),
        crate::read::SourceWitnessSupplier::new(&emission),
    )
    .expect("the actual dependency packages and source read-back are admitted");
    let claim = read.claim_name("Sys").expect("composition name");
    let view = read
        .composition(&claim.declaration, &bounds, &storage)
        .expect("legacy view");
    let mut budget = NativeJoinBudget::new(1_000_000, 1_000_000);
    let projected = read
        .composition_with_budget(&claim.declaration, &mut budget)
        .expect("metered declaration");
    assert_eq!(view.name(), projected.name());
    assert_eq!(view.source(), projected.source());
    let members = projected
        .members_with_budget(&mut budget)
        .collect::<Result<Vec<_>, _>>()
        .expect("metered member attributions");
    assert_eq!(members.len(), 8);
    for member in members {
        match member.value() {
            CompositionMemberValue::Component(component) => {
                let target = projected
                    .component_subject_with_budget(&component.name, &mut budget)
                    .expect("metered owner-bound subject");
                assert!(target.owner().term(target.node()).is_some());
            }
            CompositionMemberValue::Guarantee(clause) => {
                let target = projected
                    .clause_with_budget(clause, &mut budget)
                    .expect("metered owner-bound clause");
                assert!(target.owner().term(target.node()).is_some());
            }
            CompositionMemberValue::Rely(premise)
            | CompositionMemberValue::LivenessDependency(premise) => {
                for clause in [&premise.guarantee, &premise.on] {
                    let target = projected
                        .clause_with_budget(clause, &mut budget)
                        .expect("metered owner-bound premise");
                    assert!(target.owner().term(target.node()).is_some());
                }
            }
            CompositionMemberValue::Supply(_) | CompositionMemberValue::Environment(_) => {}
        }
    }

    let first = view
        .members(&bounds, &storage)
        .next()
        .expect("first member")
        .expect("attribution");
    let actual = view
        .members_with_budget(&mut budget)
        .next()
        .expect("first member")
        .expect("the caller's storage admits the attribution");
    assert_eq!(actual.source(), first.source());

    let refused = [
        view.members_with_budget(&mut crate::emit::tests::no_storage())
            .next()
            .expect("first member")
            .err(),
        view.component_subject_with_budget("Producer", &mut crate::emit::tests::no_storage())
            .err(),
        read.composition_with_budget(&claim.declaration, &mut crate::emit::tests::no_storage())
            .err(),
    ];
    for refusal in refused {
        let Some(CompositionViewRefusal::Native(refusal)) = refusal else {
            panic!("projection preserves the native denial");
        };
        assert_eq!(refusal.code(), NativeRowErrorCode::Stopped);
    }
}

/// A composition NodeRef must not choose the first naming occurrence when
/// two real dependency declarations share its semantic clause node.
#[trace("FR-530-AC-1", "FR-940-AC-1", "FSpec-FR-491-AC-6")]
#[test]
fn composition_view_refuses_an_ambiguous_owning_clause_occurrence() {
    let (bounds, storage) = crate::emit::tests::execution();
    let producer = dependency(
        "test/producer",
        "temporal First using t over (p: M::Producer) clock \"model-steps\" on origin { always holds(p.sent_count >= 0) }\n temporal Second using t over (p: M::Producer) clock \"model-steps\" on origin { always holds(p.sent_count >= 0) }\n",
    );
    let consumer = dependency("test/consumer", CONSUMER);
    let source = unit(&format!(
        "compose Sys rule interface {{ {COMPONENTS} guarantee Producer::Second; guarantee Consumer::Done; }}"
    ));
    let package = compile_with(&source, &[&producer, &consumer]).expect("the actual source checks");
    let emission = std::sync::Arc::new(emit_checked(&package).expect("the actual source emits"));
    let document = serde_json::to_vec(&fixture::document()).expect("model document");
    let models = crate::emit::tests::model_input([document.as_slice()]).expect("model input");
    let read = crate::read_evaluation_emission(
        &package,
        &emission,
        library(),
        &models,
        crate::V2ReadLimits::fixture(),
        crate::EmitLimits::fixture(),
        crate::SourceWitnessSupplier::new(&emission),
    )
    .expect("the genuine composition with its dependency packages is admitted");
    let found = read.claim_name("Sys").expect("admitted Sys name");
    let view = read
        .composition(&found.declaration, &bounds, &storage)
        .expect("composition view");
    let member = view.members(&bounds, &storage).map(|member| member.expect("actual attribution"))
        .find(|member| matches!(member.value(), CompositionMemberValue::Guarantee(clause) if clause.component.as_ref() == "Producer"))
        .expect("the Producer guarantee");
    let CompositionMemberValue::Guarantee(clause) = member.value() else {
        panic!("guarantee");
    };
    let mut budget = filament_contract_model::NativeJoinBudget::new(1_000_000, 1_000_000);
    for refusal in [
        view.clause(clause, &bounds, &storage),
        view.clause_with_budget(clause, &mut budget),
    ] {
        let Err(CompositionViewRefusal::AmbiguousClause {
            component,
            clause: target,
        }) = refusal
        else {
            panic!("the target requires a claim occurrence instead of first-row selection");
        };
        assert_eq!(component, "Producer");
        let owner = read
            .admitted()
            .direct_dependencies()
            .find(|owner| owner.name() == "test/producer")
            .expect("authentic owner");
        let key = owner
            .structural_key(&target)
            .expect("authentic owner-held target");
        let mut names: Vec<_> = owner
            .temporal_clause_names()
            .expect("own naming rows")
            .iter()
            .filter(|row| owner.structural_key(&row.declaration) == Some(key))
            .map(|row| (row.occurrence, row.name.as_ref()))
            .collect();
        names.sort();
        assert_eq!(names, [(0, "First"), (1, "Second")]);
    }
}

/// Model-operation fairness survives real source emission/read-back with
/// exact effective identities, first occurrence order and finite ledgers.
#[trace("FR-940-AC-1", "FR-530-AC-1", "FSpec-FR-491-AC-6")]
#[test]
fn fair_clause_readback_preserves_constraints_and_key_fairness() {
    let (bounds, storage) = crate::emit::tests::execution();
    use crate::{BareFairnessRefusal, BareSupply, NativeRowErrorCode};
    use filament_contract_model::NativeJoinBudget;
    let dependency = dependency(
        "test/producer",
        "temporal Fair using t over (p: M::Producer) clock \"model-steps\" on origin { fair strong whole M::Producer::send; fair weak each M::Producer::send; fair strong each M::Producer::send; fair weak whole M::Producer::send; fair strong whole M::Producer::send; always eventually holds(p.sent) }\ntemporal Calm using t over (p: M::Producer) clock \"model-steps\" on origin { always holds(p.sent) }\n",
    );
    let emission =
        std::sync::Arc::new(emit_checked(&dependency.package).expect("the actual source emits"));
    let document = serde_json::to_vec(&fixture::document()).expect("model document");
    let models = crate::emit::tests::model_input([document.as_slice()]).expect("model input");
    let read = crate::read_evaluation_emission(
        &dependency.package,
        &emission,
        dependency.identity.clone(),
        &models,
        crate::V2ReadLimits::fixture(),
        crate::EmitLimits::fixture(),
        crate::SourceWitnessSupplier::new(&emission),
    )
    .expect("the actual fair clause is strictly admitted");
    let mut budget = NativeJoinBudget::new(1_000_000, 1_000_000);
    let rows = crate::emit::identity_rows::identity_rows(&emission, read.admitted(), &mut budget)
        .expect("authentic identity rows");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &rows,
                equality: None,
            },
            &mut budget,
        )
        .expect("the original caller budget joins the owning identity rows");
    let named = read
        .claim_name("Fair")
        .expect("the actual fair clause name");
    let source_position = dependency
        .package
        .checked()
        .temporal_clauses()
        .iter()
        .position(|clause| clause.clause().name() == "Fair")
        .expect("source clause");
    let source = &dependency.package.checked().temporal_clauses()[source_position];
    let source_facts =
        &dependency.package.checker_record().temporal_clause_facts()[source_position];
    let claim = filament_semantic_value::provenance::OccurrenceKey::new(
        source.identity().clone(),
        filament_exact::Origin::construct(
            filament_exact::Role::construct("claim".to_owned(), &bounds, &storage).unwrap(),
            named.occurrence.ordinal,
            &bounds,
            &storage,
        )
        .unwrap(),
    );
    // The production metadata seam indexes this authentic owner once and
    // expands only the requested clause through the existing formula walker.
    let body_projection = |owner: &NativeJoinBudget| {
        let mut ledger = fsl_package_base::NativeLedger::of(owner).expect("an empty reservation");
        let bodies = crate::checked_views::ClauseBodies::new(read.admitted(), &mut ledger)?;
        bodies.body(&named.declaration, &mut ledger)
    };
    let body = body_projection(&budget).expect("owner body");
    let old_view = crate::checked_views::temporal_subject(
        read.admitted(),
        &named.declaration,
        &bounds,
        &storage,
    )
    .unwrap()
    .expect("legacy subject");
    assert_eq!(body.formula, old_view.formula_graph());
    assert_eq!(body.over, old_view.over());
    assert_eq!(body.profile, old_view.profile());
    assert_eq!(&body.activation, old_view.activation());
    assert_eq!(body.captures, old_view.captures());
    assert_eq!(body.capture_names, old_view.capture_names());
    let Err(crate::checked_views::ClauseBodyRefusal::Native(refusal)) =
        body_projection(&crate::emit::tests::no_storage())
    else {
        panic!("the body read without storage remains typed");
    };
    assert_eq!(refusal.code(), crate::NativeRowErrorCode::Stopped);
    let calm = read.claim_name("Calm").expect("a second genuine clause");
    let batch_owner = NativeJoinBudget::new(1_000_000, 1_000_000);
    let mut batch_budget =
        fsl_package_base::NativeLedger::of(&batch_owner).expect("an empty reservation");
    let bodies = crate::checked_views::ClauseBodies::new(read.admitted(), &mut batch_budget)
        .expect("one owner index");
    assert_eq!(
        bodies
            .node(&named.declaration)
            .expect("document-held lookup")
            .node_id,
        named.declaration
    );
    let first = bodies
        .body(&named.declaration, &mut batch_budget)
        .expect("first body");
    let second = bodies
        .body(&calm.declaration, &mut batch_budget)
        .expect("second body reuses the owner index");
    let separate_owner = NativeJoinBudget::new(1_000_000, 1_000_000);
    let mut separate_budget =
        fsl_package_base::NativeLedger::of(&separate_owner).expect("an empty reservation");
    let separate = crate::checked_views::ClauseBodies::new(read.admitted(), &mut separate_budget)
        .expect("separate owner index")
        .body(&calm.declaration, &mut separate_budget)
        .expect("same second body");
    assert_eq!(first.formula, body.formula);
    assert_eq!(second.formula, separate.formula);
    let fairness = bare
        .temporal_clause_fairness_with_budget(&named.declaration, &mut budget)
        .expect("the admitted operation fairness projects");
    assert_eq!(fairness, source.clause().fairness());
    assert_eq!(
        fairness
            .iter()
            .map(|constraint| (constraint.kind(), constraint.granularity()))
            .collect::<Vec<_>>(),
        [
            (FairnessKind::Strong, FairnessGranularity::Whole),
            (FairnessKind::Weak, FairnessGranularity::Each),
            (FairnessKind::Strong, FairnessGranularity::Each),
            (FairnessKind::Weak, FairnessGranularity::Whole),
        ],
        "first authored occurrence is retained; duplicate constraints are not reintroduced"
    );
    let canonical = |constraints: &[filament_semantic_value::fairness::FairnessConstraint]| {
        constraints
            .iter()
            .map(|constraint| {
                filament_canonical::to_vec(constraint, filament_canonical::Limits::new(1_000_000))
                    .expect("canonical fairness key member")
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(canonical(&fairness), canonical(source.clause().fairness()));
    let form = bare
        .temporal_clause_form(&claim, &bounds, &storage)
        .expect("a fair clause is no longer a Pending fairness form");
    assert_eq!(form.fairness, fairness);
    let names = read
        .admitted()
        .temporal_clause_names()
        .expect("owning temporal names");
    let fair_row = names
        .iter()
        .find(|row| row.name.as_ref() == "Fair")
        .expect("authentic Fair row");
    let calm_row = names
        .iter()
        .find(|row| row.name.as_ref() == "Calm")
        .expect("authentic Calm row");
    let forms = bare
        .temporal_clause_forms_with_budget(&[fair_row, calm_row], &mut budget)
        .expect("one owner batch creates actual package forms");
    assert_eq!(forms.len(), 2);
    let actual = &forms[0];
    assert_eq!(actual.name, form.name);
    assert_eq!(actual.span, form.span);
    assert_eq!(actual.profile, form.profile);
    assert_eq!(actual.package_name, form.package_name);
    assert_eq!(actual.over, form.over);
    assert_eq!(actual.clock, form.clock);
    assert_eq!(actual.activation, form.activation);
    assert_eq!(actual.trigger, form.trigger);
    assert_eq!(actual.captures, form.captures);
    assert_eq!(actual.fairness, form.fairness);
    assert_eq!(
        format!("{:?}", actual.formula),
        format!("{:?}", form.formula)
    );
    assert_eq!(forms[1].name, "Calm");
    assert!(forms[1].fairness.is_empty());
    let Err(crate::BareClauseFormRefusal::Native(refusal)) = bare
        .temporal_clause_forms_with_budget(
            &[fair_row, calm_row],
            &mut crate::emit::tests::no_storage(),
        )
    else {
        panic!("full batch projection keeps native denial typed");
    };
    assert_eq!(refusal.code(), NativeRowErrorCode::Stopped);
    let copied_row = fair_row.clone();
    let mut ample = NativeJoinBudget::new(1_000_000, 1_000_000);
    assert!(matches!(
        bare.temporal_clause_forms_with_budget(&[&copied_row], &mut ample),
        Err(crate::BareClauseFormRefusal::View(
            crate::checked_views::ViewRefusal::UnresolvedClause
        ))
    ));
    let world = bare.world(&bounds, &storage).expect("owning world");
    let mut bounded = bare
        .temporal_clause_form(&claim, &bounds, &storage)
        .expect("the same clause projects again");
    bounded.profile =
        filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension;
    assert!(
        matches!(
            fsl_semantics::source::package_run_clause(
                bounded,
                world.types(),
                1_000_000,
                &bounds,
                &storage
            ),
            Err(fsl_semantics::source::PackageClauseRefusal::Profile(
                filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension
            ))
        ),
        "read-back does not admit operation fairness under a bounded profile"
    );
    let (rebuilt, rebuilt_facts) =
        fsl_semantics::source::package_clause(form, world.types(), 1_000_000, &bounds, &storage)
            .expect("the checked package clause retains its actual fairness");
    assert_eq!(rebuilt.fairness(), source.clause().fairness());
    assert_eq!(rebuilt.property_form(), source.clause().property_form());
    assert_eq!(
        fsl_semantics::source::claim_requirements_over(
            rebuilt.claim(),
            rebuilt_facts.unsupported_punctual(),
            fsl_semantics::family::ClaimExtent::Bounded
        ),
        fsl_semantics::source::claim_requirements_over(
            source.clause().claim(),
            source_facts.unsupported_punctual(),
            fsl_semantics::family::ClaimExtent::Bounded
        )
    );
    let Err(BareFairnessRefusal::Native(refusal)) = bare.temporal_clause_fairness_with_budget(
        &named.declaration,
        &mut crate::emit::tests::no_storage(),
    ) else {
        panic!("the fairness read refuses without storage");
    };
    assert_eq!(refusal.code(), NativeRowErrorCode::Stopped);
}
