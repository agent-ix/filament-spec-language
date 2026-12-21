// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1908 (FR-702): the `frame` run of an operation over one invocation also
//! evaluates the domain operation's own `requires` (at the pre snapshot) and
//! `ensures` (over pre and post), and reports a false clause as a violation
//! naming it. The invocation is the frame tests' changed-version one:
//! `child.versionNumber` moves from 2 to 3 inside `attemptUpdate`'s frame.

use super::frame::{frame_input, object, run};
use super::*;
use filament_semantic_value::catalog::Category;
use fsl_replay_spine::spine::clause_request::ClauseRunSourceExt as _;

/// Declares `requires` and `ensures` as `quire` clauses of the type that owns
/// `attemptUpdate`, found anywhere under `value`, and names them by clause id
/// in the operation's `pre` and `post` lists (FR-103).
fn set_contract(value: &mut serde_json::Value, requires: &[&str], ensures: &[&str]) -> bool {
    match value {
        serde_json::Value::Object(map) => {
            let owner = map
                .get("identity")
                .and_then(serde_json::Value::as_str)
                .map(str::to_owned);
            let mut declared = Vec::new();
            let operation = map
                .get_mut("operations")
                .and_then(serde_json::Value::as_array_mut)
                .and_then(|operations| {
                    operations
                        .iter_mut()
                        .find(|operation| operation["name"] == "attemptUpdate")
                });
            if let (Some(owner), Some(operation)) = (owner, operation) {
                for (member, kind, texts) in
                    [("pre", "requires", requires), ("post", "ensures", ensures)]
                {
                    let mut ids = Vec::new();
                    for (position, text) in texts.iter().enumerate() {
                        let id = format!("{kind}{position}");
                        declared.push(json!({
                            "identity": format!("{owner}/{id}"),
                            "clauseId": id,
                            "language": "filament",
                            "text": text,
                            // A source-originated clause carries its span.
                            "sourceSpan": operation["origin"]["source"].clone(),
                            "origin": operation["origin"].clone(),
                        }));
                        ids.push(id);
                    }
                    operation[member] = json!(ids);
                }
                map.insert("clauses".to_owned(), json!(declared));
                return true;
            }
            map.values_mut()
                .any(|child| set_contract(child, requires, ensures))
        }
        serde_json::Value::Array(items) => items
            .iter_mut()
            .any(|child| set_contract(child, requires, ensures)),
        _ => false,
    }
}

/// The config-version request over a domain package whose `attemptUpdate`
/// carries `requires` and `ensures`.
fn contract_request(
    requires: &[&str],
    ensures: &[&str],
    selection: ClauseRunSelection,
) -> ClauseRunRequest {
    contract_request_with_origin(requires, ensures, selection, None)
}

fn contract_request_with_origin(
    requires: &[&str],
    ensures: &[&str],
    selection: ClauseRunSelection,
    origin: Option<serde_json::Value>,
) -> ClauseRunRequest {
    let mut document: serde_json::Value =
        serde_json::from_slice(&config_version_domain_document()).expect("the fixture is JSON");
    assert!(
        set_contract(&mut document, requires, ensures),
        "attemptUpdate is in the fixture"
    );
    if let Some(origin) = origin {
        fn replace(value: &mut serde_json::Value, origin: &serde_json::Value) {
            match value {
                serde_json::Value::Object(map) if map.contains_key("clauseId") => {
                    map.insert("origin".into(), origin.clone());
                    if let Some(source) = origin.get("source") {
                        map.insert("sourceSpan".into(), source.clone());
                    } else {
                        map.remove("sourceSpan");
                    }
                }
                serde_json::Value::Object(map) => {
                    map.values_mut().for_each(|child| replace(child, origin))
                }
                serde_json::Value::Array(items) => {
                    items.iter_mut().for_each(|child| replace(child, origin))
                }
                _ => {}
            }
        }
        replace(&mut document, &origin);
    }
    let (unit, packages) = config_version_unit_and_packages_for(document.to_string().into_bytes());
    config_version_request_for(unit, packages, "operation-contract.native", selection)
}

fn ensures_unchanged(selection: ClauseRunSelection) -> ClauseRunRequest {
    contract_request(
        &[],
        &["self.versionNumber = pre(self.versionNumber)"],
        selection,
    )
}

fn ensures_increased(selection: ClauseRunSelection) -> ClauseRunRequest {
    contract_request(
        &[],
        &["pre(self.versionNumber) < self.versionNumber"],
        selection,
    )
}

fn requires_above_five(selection: ClauseRunSelection) -> ClauseRunRequest {
    contract_request(
        &["self.versionNumber > 5"],
        &["self.versionNumber = pre(self.versionNumber)"],
        selection,
    )
}

fn requires_below_five(selection: ClauseRunSelection) -> ClauseRunRequest {
    contract_request(
        &["self.versionNumber < 5"],
        &["self.versionNumber = pre(self.versionNumber)"],
        selection,
    )
}

/// The changed-version `attemptUpdate` run over `builder`'s package.
fn changed_version_run(
    builder: fn(ClauseRunSelection) -> ClauseRunRequest,
) -> super::super::ClauseRunReport {
    run(frame_input(
        builder,
        "attemptUpdate",
        &[object("root", 1, None), object("child", 2, Some("root"))],
        &[object("root", 1, None), object("child", 3, Some("root"))],
        |_| {},
    ))
}

/// The report is a stage-`evaluate` violation, `truth: false`, exit 10, whose
/// disposition names `kind` (`requires` or `ensures`).
fn assert_contract_violation(report: &super::super::ClauseRunReport, kind: &str) {
    let disposition = &report.disposition;
    assert_eq!(
        disposition.stage(),
        ClauseRunStage::Evaluate,
        "{disposition:?}"
    );
    assert_eq!(
        disposition.category(),
        Category::Violation,
        "{disposition:?}"
    );
    assert_eq!(disposition.truth(), Some(false), "{disposition:?}");
    assert_eq!(disposition.category().exit_code(), 10);
    let text = format!("{disposition:?}").to_lowercase();
    assert!(
        text.contains(kind),
        "the violation names `{kind}`: {disposition:?}"
    );
    assert!(
        text.contains("attemptupdate"),
        "the violation names the operation: {disposition:?}"
    );

    let bytes =
        fsl_replay_spine::spine::write_clause_run_result(report).expect("the violation serializes");
    let document: serde_json::Value = serde_json::from_slice(&bytes).expect("valid result JSON");
    let contract = &document["disposition"]["operation_contract"];
    let operation = format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/ConfigVersion/attemptUpdate");
    let member = if kind == "requires" { "pre" } else { "post" };
    assert_eq!(contract["operation"]["node"], operation);
    assert_eq!(contract["kind"], kind);
    assert_eq!(contract["position"], 0);
    assert_eq!(
        contract["artifact"],
        format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/spec")
    );
    assert_eq!(contract["span"]["start"]["line"], 1);
    assert_eq!(contract["span"]["start"]["column"], 1);
    assert_eq!(contract["span"]["end"]["line"], 1);
    assert_eq!(contract["span"]["end"]["column"], 1);
    assert!(contract["span"]["start"].get("byte").is_none());
    assert!(contract["span"]["end"].get("byte").is_none());
    assert_eq!(contract["member"], format!("Operation.{member}[0]"));
    assert_eq!(
        contract["location"]["origin"]["kind"],
        "model-operation-clause"
    );
    assert_eq!(contract["location"]["origin"]["operation"], operation);
    assert_eq!(contract["location"]["origin"]["clause"], kind);
    assert_eq!(contract["location"]["origin"]["position"], 0);
    assert_eq!(contract["location"]["path"], json!([]));
    assert!(matches!(
        fsl_replay_spine::spine::read_native_run_result(&bytes),
        Ok(fsl_replay_spine::spine::NativeRunResult::Clause(_))
    ));
}

/// TC-1908 step 1 (FR-702-AC-1): a false `ensures` is an evaluate-stage
/// violation naming the operation contract.
#[trace("TC-1908", "FR-702-AC-1")]
#[test]
fn a_false_ensures_is_a_violation() {
    assert_contract_violation(&changed_version_run(ensures_unchanged), "ensures");
}

/// TC-1908 step 1 (FR-702-AC-1; W17): a true `ensures` that says the version
/// increased leaves the run successful.
#[trace("TC-1908", "FR-702-AC-1")]
#[test]
fn a_true_ensures_succeeds_when_post_exceeds_pre() {
    let report = changed_version_run(ensures_increased);
    assert_eq!(
        report.disposition.category(),
        Category::Success,
        "{:?}",
        report.disposition
    );
    assert_eq!(report.disposition.truth(), Some(true));
}

/// TC-1908 step 2 (FR-702-AC-2): a false `requires` is reported before any
/// `ensures`; a true `requires` lets the run reach the false `ensures`.
#[trace("TC-1908", "FR-702-AC-2")]
#[test]
fn a_false_requires_is_reported_before_any_ensures() {
    assert_contract_violation(&changed_version_run(requires_above_five), "requires");
    assert_contract_violation(&changed_version_run(requires_below_five), "ensures");
}

fn ensures_with_original_coordinates(selection: ClauseRunSelection) -> ClauseRunRequest {
    contract_request_with_origin(
        &[],
        &["false"],
        selection,
        Some(json!({"source": {
            "sourceIdentity": format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/contracts"),
            "path": "contracts.fspec", "startLine": 47, "startColumn": 9,
            "endLine": 48, "endColumn": 12
        }})),
    )
}

fn generated_ensures(selection: ClauseRunSelection) -> ClauseRunRequest {
    contract_request_with_origin(
        &[],
        &["false"],
        selection,
        Some(json!({"generated": {
            "generatorIdentity": format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/generator"),
            "generatorVersion": "1.0.0",
            "inputIdentities": [format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/ConfigVersion")]
        }})),
    )
}

#[trace("FR-103-AC-13", "FR-702-AC-1", "FR-105-AC-21")]
#[test]
fn operation_contract_violation_preserves_original_coordinates_and_rejects_bytes() {
    let report = changed_version_run(ensures_with_original_coordinates);
    let ClauseDisposition::OperationContractViolation(witness) = &report.disposition else {
        panic!("a false sourced clause violates: {:?}", report.disposition);
    };
    assert_eq!(
        witness.artifact.as_deref(),
        Some(format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/contracts").as_str())
    );
    let span = witness.span.unwrap();
    assert_eq!((span.start.line.get(), span.start.column.get()), (47, 9));
    assert_eq!((span.end.line.get(), span.end.column.get()), (48, 12));
    let bytes = fsl_replay_spine::spine::write_clause_run_result(&report).unwrap();
    fsl_replay_spine::spine::read_native_run_result(&bytes).unwrap();
    let document: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    let encoded = &document["disposition"]["operation_contract"]["span"];
    assert_eq!(
        encoded,
        &json!({"start":{"line":47,"column":9},"end":{"line":48,"column":12}})
    );
    for endpoint in ["start", "end"] {
        let mut wrong = document.clone();
        wrong["disposition"]["operation_contract"]["span"][endpoint]["byte"] = json!(0);
        let error = match fsl_replay_spine::spine::read_native_run_result(
            &serde_json::to_vec(&wrong).unwrap(),
        ) {
            Ok(_) => panic!("the byte member must be refused"),
            Err(error) => error,
        };
        let fsl_replay_spine::spine::NativeRunReadError::MalformedMember { member, source } = error
        else {
            panic!("the closed coordinate object rejects its byte member: {error:?}");
        };
        assert!(
            member.starts_with("disposition.operation_contract.span"),
            "{member}"
        );
        assert!(
            source.to_string().contains("unknown field `byte`"),
            "{source}"
        );
    }
}

#[trace("FR-103-AC-13", "FR-702-AC-1", "FR-105-AC-21")]
#[test]
fn generated_operation_contract_violation_has_no_original_artifact_or_coordinates() {
    let report = changed_version_run(generated_ensures);
    let ClauseDisposition::OperationContractViolation(witness) = &report.disposition else {
        panic!(
            "the generated clause still evaluates: {:?}",
            report.disposition
        );
    };
    assert!(witness.artifact.is_none());
    assert!(witness.span.is_none());
    let bytes = fsl_replay_spine::spine::write_clause_run_result(&report).unwrap();
    let wire: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    assert!(wire["disposition"]["operation_contract"]
        .get("artifact")
        .is_none());
    assert!(wire["disposition"]["operation_contract"]
        .get("span")
        .is_none());
    fsl_replay_spine::spine::read_native_run_result(&bytes).unwrap();
}

#[trace("FR-105-AC-21", "FR-096-AC-8")]
#[test]
fn imported_operation_refusal_uses_retained_compiled_clause_source() {
    const BODY: &str = "true and // é\nself.versionNumber >= 0";
    let input = frame_input(
        |selection| contract_request(&[], &[BODY], selection),
        "attemptUpdate",
        &[object("root", 1, None), object("child", 2, Some("root"))],
        &[object("root", 1, None), object("child", 3, Some("root"))],
        |_| {},
    );
    let request = input.request;
    let unit = request.source.unit();
    let colliding_identity = fsl_foundation::SourceIdentity::new(
        CONFIG_VERSION_PACKAGE_IDENTITY,
        format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/ConfigVersion/ensures0"),
    );
    let compiled = crate::composition_fixture::compose(
        colliding_identity,
        unit.path,
        unit.bytes,
        &request.packages,
        &request.dependencies,
        request.limits,
    )
    .unwrap_or_else(|failure| std::panic::panic_any(failure));
    let sources = super::super::compiled_sources(&compiled.checked);
    assert_eq!(sources[0].text().as_bytes(), unit.bytes);
    let graph = compiled.package.checker_record();
    let clause = &graph.checked().operation_clauses()[0];
    let location = filament_semantic_value::location::ExpressionLocation::root(
        fsl_semantics::source::operation_clause_origin(clause),
    )
    .child(1)
    .child(0);
    let region = graph
        .region(&location)
        .expect("the checked field has a captured region");
    let start = BODY.find("self.versionNumber").unwrap();
    let end = start + "self.versionNumber".len();
    assert_eq!((region.start(), region.end()), (start as u64, end as u64));
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let evaluation_at = |location| {
        let interval = filament_exact::IntegerInterval::construct(
            filament_exact::Integer::from(0_i64),
            filament_exact::Integer::from(9_i64),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the fixture interval is bounded");
        let target =
            filament_exact::StorageBox::admitted(interval, fixture.bounds(), fixture.storage())
                .expect("the fixture interval is retained");
        filament_eval::Evaluation {
            outcome: FamilyOutcome::Evaluated(Outcome::Stopped(filament_exact::Stop::Semantic(
                filament_exact::SemanticStop::Refused(
                    filament_exact::Refusal::IntegerOutOfDomain { target },
                ),
            ))),
            location: Some(location),
            losses: Vec::new(),
            stop: None,
            peak_live_occurrences: 0,
        }
    };
    let converted = super::super::convert_operation_outcome(
        evaluation_at(location.clone()),
        graph,
        clause,
        &sources,
        &fixture.exec(),
    )
    .unwrap();
    let fsl_replay_spine::spine::CallOutcome::Refused(
        fsl_replay_spine::spine::CallRefusal::Record {
            code,
            fields,
            locus: Some(locus),
            location: Some(actual),
        },
    ) = converted
    else {
        panic!("the original record survives source rendering: {converted:?}");
    };
    assert_eq!(code.code(), "integer_out_of_domain");
    assert_eq!(code.cause(), "outside-domain");
    assert_eq!(
        fields,
        BTreeMap::from([("expected", "Int[0, 9]".to_owned())])
    );
    assert_eq!(actual, location);
    assert_eq!(locus.file, region.source().identity());
    assert_eq!((locus.span.start.byte, locus.span.end.byte), (start, end));
    assert_eq!((locus.span.start.line, locus.span.start.column), (2, 1));
    assert_eq!((locus.span.end.line, locus.span.end.column), (2, 19));

    let function = &graph.checked().functions().functions()[0];
    let ordinary = filament_semantic_value::location::ExpressionLocation::root(
        filament_semantic_value::location::ExpressionOwner::Body {
            function: function.name().to_owned(),
            index: 0,
        },
    );
    let ordinary_region = graph
        .region(&ordinary)
        .expect("the compiled unit body has a region");
    assert_eq!(ordinary_region.source(), region.source());
    let expected = sources[0].render(&ordinary_region).unwrap();
    let converted = super::super::convert_operation_outcome(
        evaluation_at(ordinary.clone()),
        graph,
        clause,
        &sources,
        &fixture.exec(),
    )
    .unwrap();
    let fsl_replay_spine::spine::CallOutcome::Refused(
        fsl_replay_spine::spine::CallRefusal::Record {
            locus: Some(locus),
            location: Some(actual),
            ..
        },
    ) = converted
    else {
        panic!("the ordinary record survives: {converted:?}");
    };
    assert_eq!(actual, ordinary);
    assert_eq!(locus.file, unit.path);
    assert_eq!(locus.span, expected);
}
