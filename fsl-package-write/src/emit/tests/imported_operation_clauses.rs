// SPDX-License-Identifier: AGPL-3.0-or-later
//! Selected-model operation clauses use the ordinary checked state-clause writer.

use super::receiver_frames::fixture;
use super::*;

const BEFORE: &str = "true and // é\nself.value >= amount";
const AFTER: &str = "result >= amount and self.value >= pre(self.value)";

/// Native child ordinals and authored slices are fixed by these two expression trees.
fn authored_regions(after: bool) -> std::collections::BTreeMap<Vec<u64>, (u64, u64)> {
    let text = if after { AFTER } else { BEFORE };
    let range = |needle: &str| {
        let start = text.find(needle).unwrap() as u64;
        (start, start + needle.len() as u64)
    };
    let field = range("self.value");
    let mut entries = if after {
        let inner = text.rfind("self.value").unwrap() as u64;
        vec![
            (vec![], (0, text.len() as u64)),
            (vec![0], range("result >= amount")),
            (vec![0, 0], range("result")),
            (vec![0, 1], range("amount")),
            (vec![1], (field.0, text.len() as u64)),
            (vec![1, 0], field),
            (vec![1, 0, 0], (field.0, field.0 + 4)),
            (vec![1, 1], range("pre(self.value)")),
            (vec![1, 1, 0], (inner, inner + 10)),
            (vec![1, 1, 0, 0], (inner, inner + 4)),
        ]
    } else {
        vec![
            (vec![], (0, text.len() as u64)),
            (vec![0], range("true")),
            (vec![1], (field.0, text.len() as u64)),
            (vec![1, 0], field),
            (vec![1, 0, 0], (field.0, field.0 + 4)),
            (vec![1, 1], range("amount")),
        ]
    };
    entries.drain(..).collect()
}

fn assert_imported_use_oracle(
    wire: &Value,
    admitted: &filament_contract_model::CheckedPackage,
) -> Result<(), String> {
    use filament_contract_model::{
        CheckedKeyOrdinal, CheckedUseLocationRoot, CheckedUseLocationSlot,
    };
    let mut roots = 0;
    for node in wire["semantic_graph"]["nodes"].as_array().unwrap() {
        let member = &node["body"]["operation"]["member"];
        let Some(position) = member["imported_operation"]["position"].as_u64() else {
            continue;
        };
        let (name, after) = match (member["clause"].as_str(), position) {
            (Some("precondition"), 1) => ("ZBefore", false),
            (Some("precondition"), 2) => ("ABefore", false),
            (Some("postcondition"), 0) => ("After", true),
            other => return Err(format!("unexpected imported membership {other:?}")),
        };
        roots += 1;
        let root = CheckedUseLocationRoot {
            declaration: serde_json::from_value(node["node_id"].clone()).unwrap(),
            occurrence: 0,
            slot: CheckedUseLocationSlot::StateCondition,
        };
        let expected = authored_regions(after);
        let declaration_region = wire["source_map"]
            .as_array()
            .unwrap()
            .iter()
            .find(|entry| {
                entry["node_id"] == node["node_id"]
                    && entry["role"] == "claim"
                    && entry["ordinal"] == 0
            })
            .expect("the imported root has its own claim occurrence");
        if !declaration_region["regions"]
            .as_array()
            .unwrap()
            .iter()
            .any(|region| {
                region["source"]["authority"] == fixture::PACKAGE
                    && region["source"]["identity"] == fixture::id(&format!("Counter/{name}"))
                    && region["start"] == 0
                    && region["end"] == if after { AFTER.len() } else { BEFORE.len() }
            })
        {
            return Err(format!("{name}: missing exact whole-body root region"));
        }
        let mut seen = std::collections::BTreeSet::new();
        let mut cursor = admitted.use_locations(&root, 1_000_000).unwrap();
        while let Some(visit) = cursor.next_location().unwrap() {
            let path = visit
                .path
                .iter()
                .map(|ordinal| match ordinal {
                    CheckedKeyOrdinal::Safe(value) => *value,
                    CheckedKeyOrdinal::BeyondSafe(_) => panic!("fixture ordinals are small"),
                })
                .collect::<Vec<_>>();
            let Some(wanted) = expected.get(&path) else {
                return Err(format!("{name}: unexpected native child path {path:?}"));
            };
            let region = &visit.row.region;
            if region.source.authority.as_ref() != fixture::PACKAGE
                || region.source.identity.as_ref() != fixture::id(&format!("Counter/{name}")).as_str()
                || (region.start, region.end) != *wanted
            {
                return Err(format!("{name} {path:?}: {region:?}, expected {wanted:?}"));
            }
            seen.insert(path);
        }
        for path in if after {
            vec![vec![0], vec![1], vec![1, 0], vec![1, 1], vec![1, 1, 0]]
        } else {
            vec![vec![1], vec![1, 0]]
        } {
            if !seen.contains(&path) {
                return Err(format!(
                    "{name}: missing native application path {path:?}; {seen:?}"
                ));
            }
        }
    }
    if roots != 3 {
        return Err(format!("expected three independent roots, got {roots}"));
    }
    Ok(())
}

fn document() -> Value {
    let mut document = fixture::document(&["bump"], &[]);
    let counter = document["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|ty| ty["identity"] == fixture::id("Counter"))
        .unwrap();
    counter["clauses"] = json!([
        fixture::base::clause("Counter", "ZBefore", BEFORE),
        fixture::base::clause("Counter", "ABefore", BEFORE),
        fixture::base::clause("Counter", "After", AFTER),
        {"identity": fixture::id("Counter/Foreign"), "language": "ocl",
         "clauseId": "Foreign", "text": "true", "origin": fixture::base::origin("Counter/Foreign")}
    ]);
    for clause in counter["clauses"].as_array_mut().unwrap() {
        let source = json!({
            "sourceIdentity":fixture::id("spec"), "path":"orders.fspec",
            "startLine":27, "startColumn":9
        });
        clause["origin"] = json!({"source": source.clone()});
        clause["sourceSpan"] = source;
    }
    counter["operations"][0]["pre"] = json!(["Foreign", "ZBefore", "ABefore"]);
    counter["operations"][0]["post"] = json!(["After"]);
    counter["operations"][0]["params"] = json!([{
        "identity": fixture::id("Counter/bump/amount"), "name": "amount",
        "typeRef": "ix://filament/native/Integer", "presence": "required",
        "nullable": false, "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": fixture::base::origin("Counter/bump/amount")
    }]);
    counter["operations"][0]["returns"] = json!({
        "typeRef": "ix://filament/native/Integer", "nullable": false,
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true}
    });
    document
}

fn declarations(capture: bool, named: bool) -> (PackageDeclarations, Vec<u8>) {
    declarations_from(document(), capture, named.then_some(BEFORE))
}

fn declarations_from(
    document: Value,
    capture: bool,
    named: Option<&str>,
) -> (PackageDeclarations, Vec<u8>) {
    let document = wire_bytes(&document).unwrap();
    let packages = fsl_model_intake::package_input([document.as_slice()]).unwrap();
    let mut text = format!("language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nmodel M = {:?};\nfunction marker using v(): Boolean pure {{ true }}", fixture::PACKAGE);
    if let Some(body) = named {
        text.push_str(&format!(
            "\npre Named using v on M::Counter::bump {{ {body} }}\n"
        ));
    }
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("test", "imported-operation"),
        "program.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .unwrap();
    assert!(parsed.diagnostics().is_empty());
    let source = parsed.source().reference().clone();
    let unit = fsl_forms::build_unit(&parsed).unwrap();
    let context = fsl_cst::ParserContext::new();
    let models = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
    )
    .unwrap();
    let models = if capture {
        models
            .with_parsed_operation_clauses(|text| {
                let form = fsl_forms::parse_clause_form(
                    &context,
                    text,
                    fsl_cst::SyntaxLimits::default(),
                    &filament_exact::Cancel::new(),
                )?;
                Ok::<_, fsl_forms::ClauseTextRefusal>(form)
            })
            .unwrap()
    } else {
        let owner = filament_checked::key::DeclarationKey {
            package: fixture::PACKAGE.to_owned(),
            node: fixture::id("Counter"),
        };
        let mut models = models;
        for (name, text) in [("ZBefore", BEFORE), ("ABefore", BEFORE), ("After", AFTER)] {
            let body =
                fsl_forms::parse_clause_text(&context, text, fsl_cst::SyntaxLimits::default())
                    .unwrap();
            models = models.with_inventory_clause(&owner, name, body).unwrap();
        }
        models
    };
    (
        PackageDeclarations::assemble(source, "pkg".into(), unit, models, Vec::new()).unwrap(),
        document,
    )
}

#[test]
#[trace(
    "FR-105-AC-20",
    "FR-105-AC-21",
    "FSpec-FR-341-AC-21",
    "FSpec-FR-341-AC-24",
    "FSpec-FR-341-AC-25",
    "FSpec-FR-341-AC-26"
)]
fn imported_operation_clauses_emit_exact_membership_and_real_clause_text_locations() {
    let (declarations, document) = declarations(true, false);
    let location = filament_semantic_value::location::ExpressionLocation::root(
        filament_semantic_value::location::ExpressionOwner::ModelOperationClause {
            operation: fixture::id("Counter/bump"),
            kind: filament_semantic_value::location::OperationClauseKind::Requires,
            position: 1,
        },
    );
    let region = declarations
        .region(&location)
        .expect("pre-check diagnostics use clause-text bytes");
    assert_eq!(region.source().authority(), fixture::PACKAGE);
    assert_eq!(region.source().identity(), fixture::id("Counter/ZBefore"));
    assert_eq!((region.start(), region.end()), (0, BEFORE.len() as u64));
    assert_eq!(
        declarations.regions().region(&location),
        Some(region.clone())
    );
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap();
    assert_eq!(graph.region(&location), Some(region));
    for clause in graph.checked().operation_clauses() {
        let coordinates = graph.operation_clause_span(clause).unwrap();
        assert_eq!(coordinates.start.line.get(), 27);
        assert_eq!(coordinates.start.column.get(), 9);
        assert_eq!(coordinates.end, coordinates.start);
        assert_eq!(
            graph.operation_clause_artifact(clause),
            Some(fixture::id("spec").as_str())
        );
        let after =
            clause.kind() == filament_semantic_value::location::OperationClauseKind::Ensures;
        let origin = fsl_semantics::source::operation_clause_origin(clause);
        for (path, expected) in authored_regions(after) {
            let native = path.iter().fold(
                filament_semantic_value::location::ExpressionLocation::root(origin.clone()),
                |location, ordinal| location.child(*ordinal as usize),
            );
            let region = graph
                .region(&native)
                .unwrap_or_else(|| panic!("native {native:?}"));
            assert_eq!(
                (region.start(), region.end()),
                expected,
                "native {native:?}"
            );
        }
    }
    let post = graph
        .checked()
        .operation_clauses()
        .iter()
        .find(|clause| {
            clause.kind() == filament_semantic_value::location::OperationClauseKind::Ensures
        })
        .unwrap();
    assert!(post.has_result());
    assert_eq!(post.slots(), 3);
    let post_parameters = post
        .parameters()
        .iter()
        .map(|(name, _)| name.clone())
        .collect::<Vec<_>>();
    assert_eq!(post_parameters, ["self", "result", "amount"]);
    assert!(post.reads().any(|(_, observation)| {
        observation == filament_checked::model::observation::Observation::Pre
    }));
    assert!(post.reads().any(|(_, observation)| {
        observation == filament_checked::model::observation::Observation::Post
    }));
    let emission =
        emit_checked(&CheckedPackage::link(graph)).expect("checked imported clauses emit");
    assert!(emission.omitted().is_empty());
    super::source_objects::assert_published_checked_package_schema(emission.package().bytes());
    let wire = wire(&emission);
    let clauses = super::owners::node_where(&wire, "state", "state_clause");
    assert_eq!(
        clauses.len(),
        3,
        "equal checked bodies at distinct positions remain distinct clauses"
    );
    let mut membership = clauses
        .iter()
        .map(|node| {
            let member = &node["body"]["operation"]["member"];
            (
                member["clause"].as_str().unwrap().to_owned(),
                member["imported_operation"]["position"].as_u64().unwrap(),
            )
        })
        .collect::<Vec<_>>();
    membership.sort();
    assert_eq!(
        membership,
        [
            ("postcondition".into(), 0),
            ("precondition".into(), 1),
            ("precondition".into(), 2)
        ]
    );
    let post = clauses
        .iter()
        .find(|node| node["body"]["operation"]["member"]["clause"] == "postcondition")
        .unwrap();
    let parameters = post["body"]["arguments"][0]["members"].as_array().unwrap();
    assert_eq!(parameters.len(), post_parameters.len());
    let nodes = wire["semantic_graph"]["nodes"].as_array().unwrap();
    for (level, (parameter, expected)) in parameters.iter().zip(&post_parameters).enumerate() {
        let node = nodes
            .iter()
            .find(|node| node["node_id"] == parameter["target"])
            .unwrap();
        assert_eq!(node["semantic_form"], "parameter");
        assert_eq!(
            super::clock_places::member(&node["body"], "name")["value"],
            *expected
        );
        assert_eq!(
            super::clock_places::member(&node["body"], "level")["value"],
            level.to_string()
        );
    }
    let mut pending = vec![post["body"]["arguments"][2]["target"].clone()];
    let mut visited = Vec::new();
    let mut pre_read = false;
    while let Some(id) = pending.pop() {
        if visited.contains(&id) {
            continue;
        }
        visited.push(id.clone());
        let node = nodes.iter().find(|node| node["node_id"] == id).unwrap();
        pre_read |= node["body"]["operation"]["identity"] == "filament.op.state.pre";
        pending.extend(node["dependencies"].as_array().unwrap().iter().cloned());
    }
    assert!(
        pre_read,
        "the postcondition body retains its checked pre-state read"
    );
    assert!(wire
        .get("claim_names")
        .is_none_or(|rows| rows.as_array().is_some_and(Vec::is_empty)));
    for (name, text) in [("ZBefore", BEFORE), ("ABefore", BEFORE), ("After", AFTER)] {
        let identity = fixture::id(&format!("Counter/{name}"));
        let roots = wire["source_map"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|row| {
                row["regions"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|region| region["source"]["identity"] == identity)
            })
            .collect::<Vec<_>>();
        assert!(!roots.is_empty(), "{name} has its own clause-text source");
        for root in roots {
            for region in root["regions"].as_array().unwrap() {
                assert_eq!(region["source"]["authority"], fixture::PACKAGE);
                assert!(region["end"].as_u64().unwrap() <= text.len() as u64);
            }
        }
    }
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    evidence
        .insert_domain_package_document(package_identity(&document), document.as_slice())
        .unwrap();
    let bytes = jcs(&wire);
    let admitted =
        crate::read::read_checked_package_fixture(&bytes, library(), V2ReadLimits::fixture(), &evidence)
            .expect("the reader admits the emitted membership and locations")
            .into_value()
            .admitted;
    assert_imported_use_oracle(&wire, &admitted)
        .expect("each imported root preserves native paths and bytes");
    assert_imported_projection(&emission, &admitted, &document);
    let mut wrong_child = wire.clone();
    let row = wrong_child["checked_term_data"]["use_locations"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| {
            row["region"]["source"]["identity"] == fixture::id("Counter/ZBefore")
                && row["region"]["end"].as_u64().unwrap() - row["region"]["start"].as_u64().unwrap()
                    == 10
                && row["location"]["down"]
                    .as_array()
                    .is_some_and(|path| path.last() == Some(&json!(0)))
        })
        .expect("the independent field-read child is captured");
    *row["location"]["down"]
        .as_array_mut()
        .unwrap()
        .last_mut()
        .unwrap() = json!(1);
    let wrong_bytes = jcs(&wrong_child);
    let wrong_admitted = crate::read::read_checked_package_fixture(
        &wrong_bytes,
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    )
    .expect("the changed ordinal remains a structurally admitted delta walk")
    .into_value()
    .admitted;
    assert!(
        assert_imported_use_oracle(&wrong_child, &wrong_admitted).is_err(),
        "the native path/byte oracle rejects a valid but wrong child ordinal"
    );
    let removed = clauses
        .iter()
        .find(|node| node["body"]["operation"]["member"]["clause"] == "postcondition")
        .unwrap()["node_id"]
        .clone();
    let mut missing = wire.clone();
    missing["semantic_graph"]["nodes"]
        .as_array_mut()
        .unwrap()
        .retain(|node| node["node_id"] != removed);
    missing["source_map"]
        .as_array_mut()
        .unwrap()
        .retain(|row| row["node_id"] != removed);
    missing["checked_term_data"]["use_locations"]
        .as_array_mut()
        .unwrap()
        .retain(|row| row["root"]["declaration"] != removed);
    let selected_root = missing["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .position(|node| node["semantic_form"] == "model_root")
        .unwrap();
    match filament_contract_model::CheckedPackage::read(
        &jcs(&missing),
        filament_contract_model::CheckedPackageReadLimits::bounded(),
        &evidence,
    ) {
        filament_contract_model::CheckedPackageReadResult::Refused(refusal) => {
            assert_eq!(
                refusal.code,
                filament_contract_model::CheckedPackageRefusalCode::InvalidModelBinding
            );
            assert_eq!(
                refusal.cause,
                Some(filament_contract_model::CheckedPackageRefusalCause::MalformedDeclaration)
            );
            assert_eq!(refusal.loci.len(), 1);
            assert_eq!(
                refusal.loci[0].path.as_ref().map(|path| path.as_str()),
                Some(format!("/semantic_graph/nodes/{selected_root}").as_str())
            );
        }
        other => panic!("removing a whole required postcondition group refuses: {other:?}"),
    }
}

#[test]
#[trace("FR-105-AC-21")]
fn imported_operation_clauses_check_refusals_use_genuine_clause_text_coordinates() {
    let mut document = document();
    let text = "self = String#\"\"";
    let counter = document["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|ty| ty["identity"] == fixture::id("Counter"))
        .unwrap();
    counter["clauses"][0]["text"] = json!(text);
    let (declarations, _) = declarations_from(document, true, None);
    let regions = declarations.regions();
    let refusals = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .expect_err("a reference literal cannot name the native String scalar");
    assert_eq!(refusals.len(), 1);
    let refusal = &refusals[0];
    assert!(
        matches!(
            refusal.cause.as_ref(),
            fsl_semantics::check::CheckCause::ReferenceLiteralTypeMismatch { .. }
        ),
        "the native check refuses the authored scalar reference: {refusal:?}"
    );
    let region = regions
        .refusal_region(refusal)
        .expect("the explicit check span is source-located");
    assert_eq!(region.source().authority(), fixture::PACKAGE);
    assert_eq!(region.source().identity(), fixture::id("Counter/ZBefore"));
    let start = text.find("String").unwrap() as u64;
    assert_eq!((region.start(), region.end()), (start, start + 6));
}

#[test]
#[trace("FR-105-AC-21")]
fn imported_operation_clauses_refuse_unavailable_source_capture() {
    let (valid, valid_document) = declarations(true, false);
    let valid = valid
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap();
    let valid = emit_checked(&CheckedPackage::link(valid)).expect("the complete fixture emits");
    super::source_objects::assert_published_checked_package_schema(valid.package().bytes());
    let wire = wire(&valid);
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    evidence
        .insert_domain_package_document(
            package_identity(&valid_document),
            valid_document.as_slice(),
        )
        .unwrap();
    crate::read::read_checked_package_fixture(
        valid.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    )
    .expect("the same complete fixture independently admits before removing capture");
    for capture in [true, false] {
        let (declarations, document) = declarations(capture, false);
        assert_eq!(document, valid_document, "only source capture changes");
        let regions = declarations.regions();
        let graph = declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .unwrap();
        let imported_occurrences = graph
            .occurrences()
            .filter(|(_, _, location)| {
                matches!(
                    location.origin,
                    filament_semantic_value::location::ExpressionOwner::ModelOperationClause { .. }
                )
            })
            .map(|(node, origin, _)| (node.clone(), checked_occurrence(&origin).unwrap()))
            .collect::<Vec<_>>();
        let package = CheckedPackage::link(graph);
        let result = if capture {
            emit_package(&package, |location| {
                if matches!(
                    location.origin,
                    filament_semantic_value::location::ExpressionOwner::ModelOperationClause { .. }
                ) {
                    None
                } else {
                    regions.region(location)
                }
            })
        } else {
            emit_checked(&package)
        };
        let refusal = result.expect_err("missing source capture refuses");
        assert_eq!(refusal.code(), fsl_foundation::Code::UnsupportedProjection);
        assert_eq!(refusal.cause(), None);
        let EmitRefusal::UnlocatedOccurrence {
            node,
            role,
            ordinal,
        } = refusal
        else {
            panic!("the capture failure has its typed occurrence locus: {refusal:?}");
        };
        assert!(
            imported_occurrences.iter().any(|(candidate, occurrence)| {
                candidate == &node && occurrence.role == role && occurrence.ordinal == ordinal
            }),
            "the refused occurrence belongs to the imported clause, capture={capture}"
        );
    }
}

#[test]
#[trace("FR-105-AC-21", "FSpec-FR-341-AC-25")]
fn imported_operation_clauses_preserve_only_the_authored_claim_name() {
    let (declarations, document) = declarations(true, true);
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap();
    let emission = emit_checked(&CheckedPackage::link(graph)).unwrap();
    super::source_objects::assert_published_checked_package_schema(emission.package().bytes());
    let wire = wire(&emission);
    let clauses = super::owners::node_where(&wire, "state", "state_clause");
    assert_eq!(
        clauses.len(),
        4,
        "the authored clause remains distinct from equal imported bodies"
    );
    let names = wire["claim_names"].as_array().unwrap();
    assert_eq!(names.len(), 1);
    assert_eq!(names[0]["name"], "Named");
    let named = clauses
        .iter()
        .find(|node| node["node_id"] == names[0]["declaration"])
        .unwrap();
    assert!(named["body"]["operation"]["member"]
        .get("imported_operation")
        .is_none());
    assert_eq!(
        clauses
            .iter()
            .filter(|node| node["body"]["operation"]["member"]
                .get("imported_operation")
                .is_some())
            .count(),
        3
    );
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    evidence
        .insert_domain_package_document(package_identity(&document), document.as_slice())
        .unwrap();
    let read = crate::read::read_checked_package_fixture(
        &jcs(&wire),
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    )
    .unwrap();
    let admitted = read.into_value().admitted;
    let names = admitted.claim_names().unwrap();
    assert_eq!(names.len(), 1);
    assert_eq!(names[0].name.as_ref(), "Named");
}

#[test]
#[trace("FR-105-AC-20", "FR-105-AC-21")]
fn imported_operation_clauses_preserve_string_equality_facts_and_generated_type_regions() {
    const STRING_BODY: &str = "\"é\" = \"é\" and self.value >= amount";
    for (imported, named) in [(false, true), (true, false), (true, true)] {
        let mut document = document();
        let counter = document["types"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|ty| ty["identity"] == fixture::id("Counter"))
            .unwrap();
        if imported {
            counter["clauses"][0]["text"] = json!(STRING_BODY);
            counter["clauses"][1]["text"] = json!(STRING_BODY);
        } else {
            counter["clauses"] = json!([]);
            counter["operations"][0]["pre"] = json!([]);
            counter["operations"][0]["post"] = json!([]);
        }
        let (declarations, document) =
            declarations_from(document, true, named.then_some(STRING_BODY));
        let graph = declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .unwrap();
        let emission = emit_checked(&CheckedPackage::link(graph)).unwrap_or_else(|refusal| {
            panic!("string equality emits, imported={imported}, named={named}: {refusal:?}")
        });
        assert!(emission.omitted().is_empty());
        super::source_objects::assert_published_checked_package_schema(emission.package().bytes());
        let wire = wire(&emission);
        let mut evidence = CheckedPackageEvidence::new();
        for feature in wire["lock"]["required_features"].as_array().unwrap() {
            evidence.support_feature(feature.as_str().unwrap());
        }
        evidence
            .insert_domain_package_document(package_identity(&document), document.as_slice())
            .unwrap();
        crate::read::read_checked_package_fixture(
            emission.package().bytes(),
            library(),
            V2ReadLimits::fixture(),
            &evidence,
        )
        .unwrap_or_else(|refusal| {
            panic!("strict string equality intake, imported={imported}, named={named}: {refusal:?}")
        });
    }
}

/// Equal bodies with distinct roots keep both original locations.
fn assert_imported_projection(
    emission: &Emission,
    admitted: &filament_contract_model::CheckedPackage,
    document: &[u8],
) {
    use filament_contract_model::{
        CheckedTraversalBudgetError, NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus,
        NativeJoinLocusSource,
    };
    use filament_exact::{Cancel, CancelCause};
    use filament_semantic_value::location::{ExpressionOwner, OperationClauseKind};
    use fsl_package_read::input_preparation::{InputPreparation, InputPreparationStop};
    use fsl_package_read::ImportedClauseFailure;
    use fsl_semantics::model::observation::ModelSelections;

    let mut budget = NativeJoinBudget::new(1_000_000, 1_000_000);
    let identities =
        crate::emit::identity_rows::identity_rows(emission, admitted, &mut budget).unwrap();
    let equality =
        crate::emit::equality_reader::equality_witness(emission, admitted, &mut budget).unwrap();
    let bare = crate::BarePackage::new(admitted)
        .with_supply(
            crate::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut budget,
        )
        .unwrap();
    let world = bare.world().unwrap();
    let selections = crate::AnalysisView::model_selections(&bare);
    let packages = fsl_model_intake::package_input([document]).unwrap();
    let model = fsl_semantics::model::state::StateModel::new(
        ModelSelections::new(&selections, &[]),
        world.types(),
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
    )
    .unwrap();
    let graph = admitted.resolved_graph();
    let ids = graph
        .nodes
        .iter()
        .map(|node| node.node_id.clone())
        .collect::<Vec<_>>();
    let keys = WireGraph::with_operand_rows(&ids, &graph.operand_rows).unwrap();
    let read = |budget: Option<&mut NativeJoinBudget>, cancel: &Cancel| {
        let mut preparation = InputPreparation::new(
            budget,
            cancel,
            NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form: "imported-operation-clauses",
            },
        );
        bare.imported_operation_clauses(&model, &world, &keys, &mut preparation)
    };
    let cancel = Cancel::new();
    let mut funded = NativeJoinBudget::new(u64::MAX, u64::MAX);
    NODE_PREFIX.set(None);
    let clauses = filament_contract_model::with_native_budget_observer(observe_projection, || {
        read(Some(&mut funded), &cancel)
    })
    .unwrap();
    assert_eq!(clauses.len(), 3);
    for (kind, position, name) in [
        (OperationClauseKind::Requires, 1, "ZBefore"),
        (OperationClauseKind::Requires, 2, "ABefore"),
        (OperationClauseKind::Ensures, 0, "After"),
    ] {
        let row = clauses
            .iter()
            .find(|row| row.kind == kind && row.position == position)
            .unwrap();
        assert_eq!(row.operation.package, fixture::PACKAGE);
        assert_eq!(row.operation.node, fixture::id("Counter/bump"));
        assert_eq!(
            model
                .declaration_key_with_work(&row.declaring, &mut |_| Ok::<_, ()>(()))
                .unwrap()
                .unwrap()
                .node,
            fixture::id("Counter")
        );
        let projection = row.clause.projection();
        let location = projection.location(projection.root()).unwrap();
        assert_eq!(
            location.origin,
            ExpressionOwner::ModelOperationClause {
                operation: fixture::id("Counter/bump"),
                kind,
                position
            }
        );
        let region = projection
            .source_at_location(&bare, location)
            .unwrap()
            .unwrap();
        assert_eq!(
            region.source().identity(),
            fixture::id(&format!("Counter/{name}"))
        );
        assert_eq!(row.has_result, kind == OperationClauseKind::Ensures);
        if row.has_result {
            assert!(!projection.pre_read_locations().is_empty());
            assert_eq!(
                row.clause.parameters(),
                &[
                    ("self".to_owned(), 0),
                    ("result".to_owned(), 1),
                    ("amount".to_owned(), 2)
                ]
            );
        }
    }
    let (work, storage) = NODE_PREFIX
        .take()
        .expect("the slot builder projects a real body node");
    for (work_limit, storage_limit, expected, amount) in [
        (work, u64::MAX, NativeJoinChargeKind::Work, 1),
        (
            u64::MAX,
            storage,
            NativeJoinChargeKind::Storage,
            PROJECTED_BYTES,
        ),
    ] {
        let mut limited = NativeJoinBudget::new(work_limit, storage_limit);
        let Err(ImportedClauseFailure::Preparation(failure)) = read(Some(&mut limited), &cancel)
        else {
            panic!("an unpaid body node cannot enter the projection")
        };
        let Some(InputPreparationStop::Native(CheckedTraversalBudgetError::Exhausted {
            denied,
            paid,
            locus,
            ..
        })) = failure.stop()
        else {
            panic!("the node refusal retains the original owner")
        };
        assert_eq!(locus.form, "imported-clause-projection");
        assert_eq!(denied.kind, expected);
        assert_eq!(denied.amount, amount);
        assert_eq!(limited.first_unpaid(), Some(denied));
        assert_eq!(paid, limited.consumed());
        assert_eq!(
            paid.work,
            work + u64::from(expected == NativeJoinChargeKind::Storage)
        );
        assert_eq!(paid.storage, storage);
    }
    for (work, storage, expected) in [
        (0, u64::MAX, NativeJoinChargeKind::Work),
        (u64::MAX, 0, NativeJoinChargeKind::Storage),
    ] {
        let mut limited = NativeJoinBudget::new(work, storage);
        let Err(ImportedClauseFailure::Preparation(failure)) = read(Some(&mut limited), &cancel)
        else {
            panic!("unpaid preparation must stop before returning clauses")
        };
        let Some(InputPreparationStop::Native(CheckedTraversalBudgetError::Exhausted {
            denied,
            paid,
            ..
        })) = failure.stop()
        else {
            panic!("original denial expected")
        };
        assert_eq!(denied.kind, expected);
        assert_eq!(paid, limited.consumed());
    }
    cancel.cancel(CancelCause::Requested);
    let Err(ImportedClauseFailure::Preparation(failure)) = read(None, &cancel) else {
        panic!("the direct reader must observe cancellation")
    };
    assert_eq!(
        failure.stop(),
        Some(InputPreparationStop::Cancelled(CancelCause::Requested))
    );
}

const PROJECTED_BYTES: u128 = std::mem::size_of::<
    fsl_package_read::reader_protocol_projection::ReaderProjectedNode,
>() as u128;

thread_local! {
    static NODE_PREFIX: std::cell::Cell<Option<(u64, u64)>> = const { std::cell::Cell::new(None) };
    static LAST_WORK: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Observe the original builder's work immediately preceding its first body
/// node storage request. Index construction and binder setup have succeeded.
fn observe_projection(event: filament_contract_model::NativeBudgetEvent) {
    use filament_contract_model::NativeBudgetResource;
    if !event.admitted
        || NODE_PREFIX.get().is_some()
        || event
            .locus
            .is_none_or(|locus| locus.form != "imported-clause-projection")
    {
        return;
    }
    match event.resource {
        NativeBudgetResource::Work if event.amount == 1 => LAST_WORK.set(event.consumed_before),
        NativeBudgetResource::LogicalStorage if event.amount == PROJECTED_BYTES => {
            NODE_PREFIX.set(Some((LAST_WORK.get(), event.consumed_before)));
        }
        _ => {}
    }
}
