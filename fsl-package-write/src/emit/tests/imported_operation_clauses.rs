// SPDX-License-Identifier: AGPL-3.0-or-later
//! Selected-model operation clauses use the ordinary checked state-clause writer.

use super::receiver_frames::fixture;
use super::*;

const BEFORE: &str = "true and // é\nself.value >= amount";
const AFTER: &str = "result >= amount and self.value >= pre(self.value)";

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
        assert!(
            graph.operation_clause_span(clause).is_none(),
            "model line/column metadata cannot become an original-artifact byte zero"
        );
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
    let uses = wire["checked_term_data"]["use_locations"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|row| row["root"]["slot"]["kind"] == "state_condition")
        .collect::<Vec<_>>();
    assert!(
        !uses.is_empty(),
        "field applications have captured StateCondition paths"
    );
    assert!(
        uses.iter().any(|row| row["location"]["down"]
            .as_array()
            .is_some_and(|path| !path.is_empty())),
        "at least one captured application descends within its original body"
    );
    let mut saw_exact_field_region = false;
    for row in uses {
        assert_eq!(row["region"]["source"]["authority"], fixture::PACKAGE);
        let identity = row["region"]["source"]["identity"].as_str().unwrap();
        let text = if identity.ends_with("/After") {
            AFTER
        } else {
            BEFORE
        };
        let start = row["region"]["start"].as_u64().unwrap() as usize;
        let end = row["region"]["end"].as_u64().unwrap() as usize;
        assert!(start < end && end <= text.len());
        let authored = text
            .get(start..end)
            .expect("captured byte offsets remain on UTF-8 boundaries");
        saw_exact_field_region |= authored == "self.value";
        assert!(row["location"]["up"].as_u64().is_some());
        assert!(row["location"]["down"].is_array());
    }
    assert!(
        saw_exact_field_region,
        "a captured field application has its exact authored bytes after the UTF-8 prefix"
    );
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    evidence
        .insert_domain_package_document(package_identity(&document), document.as_slice())
        .unwrap();
    let bytes = jcs(&wire);
    crate::read::read_checked_package_v2(&bytes, library(), V2ReadLimits::fixture(), &evidence)
        .expect("the reader admits the emitted membership and locations");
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
    match filament_contract_model::CheckedPackageV2::read(
        &jcs(&missing),
        filament_contract_model::CheckedPackageReadLimits::bounded(),
        &evidence,
    ) {
        filament_contract_model::CheckedPackageV2ReadResult::Refused(refusal) => {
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
    crate::read::read_checked_package_v2(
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
    let read = crate::read::read_checked_package_v2(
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
        crate::read::read_checked_package_v2(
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
