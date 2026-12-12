// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1040 steps 1 to 4 (FR-107-AC-7 to AC-11): a clause evaluation's receiver
//! path and the runtime value path of each field read, over FR-108's `Config`
//! unit. A path is `(observation, subject, steps)`.

use super::clause_set::{admit, documents, Documents};
use super::frame_replay::{config_version_unit, unit_for, Unit};
use super::*;
use crate::spine::clause::ClauseRunReport;
use fsl_replay_spine::spine::{CallOutcome, CallRefusal};
use filament_semantic_value::value_path::{
    ObservationIdentity, RuntimeValuePath, ValuePathStep, ValuePathSubject,
};
use fsl_eval::value::ClauseEvaluation;

const UNLIMITED: u64 = 1_000_000;

/// The identity of the document `name` (`config_version_document_ref`).
fn identity(name: &str) -> ObservationIdentity {
    ObservationIdentity {
        authority: "test".to_owned(),
        identity: name.to_owned(),
    }
}

fn path(
    observation: &str,
    subject: &ValuePathSubject,
    steps: Vec<ValuePathStep>,
) -> RuntimeValuePath {
    RuntimeValuePath {
        observation: identity(observation),
        subject: subject.clone(),
        steps,
    }
}

fn member(name: &str) -> ValuePathStep {
    ValuePathStep::Member(name.to_owned())
}

fn evaluate(
    unit: &Unit,
    clause: &str,
    observations: &AdmittedObservations,
    work_units: u64,
) -> ClauseEvaluation {
    unit.compiled
        .package
        .evaluate_clause(
            &QualifiedName::unqualified(clause).unwrap(),
            observations,
            &mut Meter::new(default_accounting(work_units)),
        )
        .expect("the clause evaluates")
}

fn read_paths(evaluation: &ClauseEvaluation) -> Vec<Option<RuntimeValuePath>> {
    evaluation
        .reads()
        .iter()
        .map(|read| read.path.clone())
        .collect()
}

fn object(observations: &AdmittedObservations) -> ValuePathSubject {
    ValuePathSubject::Object(observations.self_object.clone())
}

/// TC-1040 steps 1 and 2: `ParentOrder` over `H` (root 1, child 2 naming
/// root) and `A` (root alone).
#[trace("TC-1040", "FR-107-AC-7", "FR-107-AC-8", "FR-107-AC-9")]
#[test]
fn an_object_receivers_reads_are_located_at_its_declared_identity() {
    let mut comparison_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 1_000_000,
            output_bytes: 16_777_216,
        },
    );
    let unit = config_version_unit();
    let mut docs = documents();
    let h = docs.current_snapshot("H", 1, Some(2));
    let a = docs.current_snapshot("A", 1, None);
    let over = |docs: &Documents, snapshot: &DocumentRef, key: &str| {
        admit(
            &unit,
            docs,
            "ParentOrder",
            config_version_current_selection("ParentOrder", snapshot.clone(), key),
        )
    };
    let child = over(&docs, &h, "child");
    let root = over(&docs, &h, "root");
    let (child, root) = (object(&child), object(&root));

    let evaluation = evaluate(&unit, "ParentOrder", &over(&docs, &h, "child"), UNLIMITED);
    assert_path_option(
        evaluation.receiver_path(),
        Some(&path("H", &child, vec![])),
        &mut comparison_owner,
    );
    let parent = path("H", &child, vec![member("parent")]);
    assert_path_list(
        &(read_paths(&evaluation)),
        &(vec![
            Some(parent.clone()),
            Some(parent),
            Some(path(
                "H",
                &child,
                vec![
                    member("parent"),
                    ValuePathStep::OptionValue,
                    ValuePathStep::Reference(match &root {
                        ValuePathSubject::Object(reference) => reference.clone(),
                        other => panic!("root is an object subject: {other:?}"),
                    }),
                    member("versionNumber"),
                ],
            )),
            Some(path("H", &child, vec![member("versionNumber")])),
        ]),
        &mut comparison_owner,
    );
    let locations: Vec<_> = evaluation.reads().iter().map(|r| &r.location).collect();
    assert_ne!(locations[0], locations[1], "two different selection nodes");

    // Over `A`, `implies` skips its right operand.
    let absent = over(&docs, &a, "root");
    let evaluation = evaluate(&unit, "ParentOrder", &absent, UNLIMITED);
    assert_path_list(
        &(read_paths(&evaluation)),
        &(vec![Some(path("A", &object(&absent), vec![member("parent")]))]),
        &mut comparison_owner,
    );

    // A zero work budget denies a charge before any read.
    let evaluation = evaluate(&unit, "ParentOrder", &over(&docs, &h, "child"), 0);
    assert!(evaluation.reads().is_empty());
}

/// TC-1040 step 3: `VersionUnchanged` over changed-version.
#[trace("TC-1040", "FR-107-AC-9")]
#[test]
fn a_read_under_pre_is_located_in_the_pre_observation() {
    let mut comparison_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 1_000_000,
            output_bytes: 16_777_216,
        },
    );
    let unit = config_version_unit();
    let mut docs = documents();
    let invocation = docs.invocation("changed", 2, 3);
    let observations = admit(
        &unit,
        &docs,
        "VersionUnchanged",
        config_version_invocation_selection("VersionUnchanged", invocation),
    );
    let child = object(&observations);
    let evaluation = evaluate(&unit, "VersionUnchanged", &observations, UNLIMITED);
    assert_path_list(
        &(read_paths(&evaluation)),
        &(vec![
            Some(path("changed-post", &child, vec![member("versionNumber")])),
            Some(path("changed-pre", &child, vec![member("versionNumber")])),
        ]),
        &mut comparison_owner,
    );
}

/// TC-1040 step 4: `ProbeOrdered` over an invocation and over a pre-call
/// observation.
#[trace("TC-1040", "FR-107-AC-7", "FR-107-AC-10")]
#[test]
fn a_parameter_read_is_rooted_at_the_invocation_and_absent_without_one() {
    let mut comparison_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 1_000_000,
            output_bytes: 16_777_216,
        },
    );
    let (base, _) = config_version_step3_unit_and_packages();
    let unit = unit_for(
        format!(
            "{base}pre ProbeOrdered using v on Config::ConfigVersion::probe {{ \
             self.versionNumber < target.versionNumber }}\n"
        ),
        config_version_step3_domain_document(),
    );
    let version = |key: &str, version: &str| {
        let mut object = config_version_step3_object(key, None);
        object["fields"]["versionNumber"] = json!({"integer": version});
        object
    };
    let objects = [version("a", "1"), version("b", "2")];
    let (w, w_bytes) = document_ref_and_bytes("W", |label| {
        config_version_step3_snapshot(label, "pre", &objects)
    });
    let (post, post_bytes) = document_ref_and_bytes("W-post", |label| {
        config_version_step3_snapshot(label, "post", &objects)
    });
    let (i1, i1_bytes) = document_ref_and_bytes("i1", |label| {
        config_version_probe_invocation_bytes(label, &w, &post, "a", "b")
    });
    let mut docs = documents();
    docs.snapshots.insert(w.clone(), w_bytes);
    docs.snapshots.insert(post.clone(), post_bytes);
    docs.invocations.insert(i1.clone(), i1_bytes);

    let by_invocation = admit(
        &unit,
        &docs,
        "ProbeOrdered",
        config_version_invocation_selection("ProbeOrdered", i1),
    );
    let by_pre_call = admit(
        &unit,
        &docs,
        "ProbeOrdered",
        ClauseSelection {
            name: "ProbeOrdered".to_owned(),
            input: ClauseSelectionInput::PreCall {
                snapshot: w,
                self_object: Some(SelectedObject {
                    population: fsl_semantics::model::key::PopulationKey::decode(
                        config_version_population_identity(),
                    ),
                    key: "a".to_owned(),
                }),
                parameters: BTreeMap::from([(
                    filament_exact::Identifier::new("target").unwrap(),
                    fsl_semantics::model::observation::SnapshotValue::reference(SelectedObject {
                        population: fsl_semantics::model::key::PopulationKey::decode(
                            config_version_population_identity(),
                        ),
                        key: "b".to_owned(),
                    }),
                )]),
            },
        },
    );
    let a = object(&by_invocation);
    let Some((_, Value::Reference(b))) = by_invocation.parameters.first() else {
        panic!("target is a reference parameter");
    };
    let own = path("W", &a, vec![member("versionNumber")]);

    let evaluation = evaluate(&unit, "ProbeOrdered", &by_invocation, UNLIMITED);
    assert_path_option(
        evaluation.receiver_path(),
        Some(&path("W", &a, vec![])),
        &mut comparison_owner,
    );
    assert_path_list(
        &(read_paths(&evaluation)),
        &(vec![
            Some(own.clone()),
            Some(path(
                "W",
                &ValuePathSubject::Invocation {
                    invocation:
                        filament_semantic_value::value_path::InvocationIdentity::Observation(
                            identity("i1"),
                        ),
                    binding: filament_semantic_value::value_path::InvocationBinding::Parameter(
                        "target".to_owned(),
                    ),
                },
                vec![ValuePathStep::Reference(b.clone()), member("versionNumber")],
            )),
        ]),
        &mut comparison_owner,
    );

    let evaluation = evaluate(&unit, "ProbeOrdered", &by_pre_call, UNLIMITED);
    assert_path_option(
        evaluation.receiver_path(),
        Some(&path("W", &a, vec![])),
        &mut comparison_owner,
    );
    assert_path_list(
        &(read_paths(&evaluation)),
        &(vec![Some(own), None]),
        &mut comparison_owner,
    );
}

/// FR-766-AC-5 (TC-2195): the `AtMostOne` unit, whose `count<One>` over a
/// two-element sequence can reach 2, with `One` spelled `one`.
fn at_most_one(one: &str) -> (String, fsl_semantics::model::intake::ModelPackageInput) {
    let (base, packages) = config_version_unit_and_packages();
    let unit = format!(
        "{base}type One = {one};\n\
         function pair using v(a: Int[0, 1000]): Sequence<Int[0, 1000]>[0, 2] pure {{ sequence[a, a] }}\n\
         invariant AtMostOne using v on Config::ConfigVersion at current \
         {{ count<One>(m in pair(self.versionNumber): m >= 0) <= 1 }}\n"
    );
    (unit, packages)
}

/// The run item a clause run of `clause` builds from `report`, as JSON.
fn run_item(clause: &str, report: &ClauseRunReport) -> serde_json::Value {
    let item = crate::OutcomeItem::from_clause_run(crate::RequestIndex::new(0), clause, report)
        .expect("a refusal is an item");
    serde_json::to_value(&item).expect("the item serializes")
}

fn report(disposition: ClauseDisposition) -> ClauseRunReport {
    ClauseRunReport {
        binding: None,
        disposition,
        usage: Default::default(),
        basis: fsl_replay_base::proof_result::SettlementBasis::Unavailable,
        witness: None,
        state_clause_counterexample: None,
        frame_field_values: None,
        consequent_source_events: Default::default(),
        ledger: None,
        finite_window: None,
        counterexample: None,
        decisive: None,
        authenticated_temporal_selection: None,
        refused_at: None,
    }
}

fn sum_out_of_domain_report() -> ClauseRunReport {
    let compiled = super::compiled();
    let mapped = fsl_replay_spine::spine::call::convert_outcome(
        filament_eval::Evaluation {
            outcome: FamilyOutcome::Evaluated(Outcome::Undefined(
                filament_exact::Undefined::SumOutOfDomain,
            )),
            location: None,
            losses: Vec::new(),
            frame_depth: 0,
            peak_live_occurrences: 0,
        },
        compiled.package.checker_record(),
        std::slice::from_ref(&compiled.source),
    )
    .expect("a typed undefined outcome maps to a clause outcome");
    report(ClauseDisposition::Evaluate(mapped))
}

/// TC-2830 step 1: the typed `sum-out-of-domain` outcome is
/// a refuted claim in a clause run, with its cause retained on the item.
#[trace("TC-2830", "FR-109-AC-14")]
#[test]
fn sum_out_of_domain_is_undefined_in_clause_run() {
    let report = sum_out_of_domain_report();
    assert_eq!(report.disposition.stage(), ClauseRunStage::Evaluate);
    assert_eq!(
        report.category(),
        filament_semantic_value::catalog::Category::Violation
    );
    assert_eq!(report.disposition.truth(), Some(false));
    assert_eq!(report.category().exit_code(), 10);

    let item = run_item("S", &report);
    assert_eq!(item["result"], "refuted", "{item}");
    assert_eq!(item["cause"]["kind"], "undefined-evaluation", "{item}");
    assert_eq!(item["cause"]["cause"], "sum-out-of-domain", "{item}");
}

/// TC-2830: a typed evaluator halt always supplies an item
/// cause, including the non-null cause for a kernel undefined result.
#[trace("TC-2830", "FR-109-AC-14")]
#[test]
fn clause_item_cause_never_null_for_typed_halt() {
    let item = run_item("S", &sum_out_of_domain_report());
    assert!(
        item["cause"].is_object(),
        "typed halt must carry a cause: {item}"
    );
    assert_eq!(item["cause"]["cause"], "sum-out-of-domain", "{item}");
}

fn run_sum_clause(domain: &str) -> ClauseRunReport {
    let (mut unit, packages) = super::config_version_unit_and_packages();
    unit.push_str(&format!(
        "type SumDomain = {domain};\n\
         invariant S using v on Config::ConfigVersion at current {{ \
         sum<SumDomain>(x in seq(i in 0 .. 1: i): x) >= 1 }}\n"
    ));
    let label = super::config_version_document_ref("sum-domain");
    let snapshot = super::config_version_snapshot(&label, 1, None);
    let selection = super::config_version_current_selection("S", label, "root");
    let mut request = super::config_version_request_for(
        unit,
        packages,
        "sum-domain.native",
        ClauseRunSelection::Clause(selection),
    );
    request.snapshots.insert(
        fsl_semantics::model::observation::document_reference(&snapshot)
            .expect("the snapshot names itself"),
        snapshot,
    );
    run_clause(request).expect("a well-formed request reports")
}

/// TC-2830 steps 2 and 3: Linked refuses a sum whose prefix
/// may leave its domain, while a domain that admits every prefix holds.
#[trace("TC-2830", "FR-109-AC-14")]
#[test]
fn sum_domain_clause_refuses_unproved_prefix_and_accepts_in_domain_prefix() {
    let outside = run_sum_clause("Int[1, 9]");
    assert_eq!(outside.disposition.stage(), ClauseRunStage::Compile);
    let ClauseDisposition::Compile(refusal) = &outside.disposition else {
        panic!(
            "an unproved sum prefix is refused at compile: {:?}",
            outside.disposition
        );
    };
    assert_eq!(refusal.code().as_str(), "undefined_expression");
    assert_eq!(refusal.cause(), Some("unproved-range"));
    assert_eq!(outside.category().exit_code(), 20);

    let inside = run_sum_clause("Int[0, 9]");
    assert_eq!(inside.disposition.stage(), ClauseRunStage::Evaluate);
    assert_eq!(
        inside.category(),
        filament_semantic_value::catalog::Category::Success
    );
    assert_eq!(inside.disposition.truth(), Some(true));
    assert_eq!(inside.category().exit_code(), 0);
}

/// FR-766-AC-5 (TC-2195): a clause run compiles its unit under
/// `CheckMode::Linked`, so an invariant whose `count<One>` can exceed `One`
/// is refused at compile with a named cause, never run to a null-cause
/// refusal; with a domain that holds the count it compiles.
#[trace("TC-2195", "FR-766-AC-5")]
#[test]
fn count_out_of_domain_names_its_cause() {
    let compile = |one: &str| {
        let (unit, packages) = at_most_one(one);
        compose(
            source(),
            super::frame_replay::IDENTITY,
            unit.as_bytes(),
            &packages,
            &DependencyInput::default(),
            SpineLimits::default(),
        )
    };
    let refusal = compile("Int[0, 1]").expect_err("the count can reach 2, outside Int[0, 1]");
    assert_eq!(refusal.code().as_str(), "undefined_expression");
    assert_eq!(refusal.cause(), Some("unproved-range"));
    assert_eq!(refusal.code().category().exit_code(), 20);
    assert!(
        compile("Int[0, 2]").is_ok(),
        "a domain holding [0, 2] proves the count"
    );
}

/// FR-766-AC-6 (TC-2195): the clause run of that unit reports a compile
/// disposition whose run item names `unproved-range`.
#[trace("TC-2195", "FR-766-AC-6")]
#[test]
fn a_count_refused_at_compile_is_a_declined_run_item_with_its_cause() {
    let (unit, packages) = at_most_one("Int[0, 1]");
    let selection = ClauseSelection {
        name: "AtMostOne".to_owned(),
        input: ClauseSelectionInput::Current {
            snapshot: config_version_document_ref("snap"),
            anchor: SelectedAnchor {
                kind: fsl_semantics::model::observation::AnchorKind::Initialization,
                name: "init".to_owned(),
            },
            self_object: None,
        },
    };
    let request = config_version_request_for(
        unit,
        packages,
        "at-most-one.native",
        ClauseRunSelection::Clause(selection),
    );
    let report = run_clause(request).expect("a report");
    assert_eq!(report.disposition.stage(), ClauseRunStage::Compile);
    let item = run_item("AtMostOne", &report);
    assert_eq!(item["category"], "refusal", "{item}");
    assert_eq!(item["result"], "declined", "{item}");
    assert_eq!(item["cause"]["code"], "undefined_expression", "{item}");
    assert_eq!(item["cause"]["kind"], "unproved-range", "{item}");
}

/// FR-766-AC-7 (TC-2195): a clause-run report whose S6a outcome is a kernel
/// refusal record projects that record's code and cause onto its run item.
#[trace("TC-2195", "FR-766-AC-7")]
#[test]
fn a_kernel_refusal_record_names_its_cause_on_the_run_item() {
    use filament_semantic_value::catalog::CatalogCode;
    let report = ClauseRunReport {
        binding: None,
        usage: Default::default(),
        basis: fsl_replay_base::proof_result::SettlementBasis::Unavailable,
        witness: None,
        state_clause_counterexample: None,
        frame_field_values: None,
        consequent_source_events: Default::default(),
        finite_window: None,
        counterexample: None,
        decisive: None,
        authenticated_temporal_selection: None,
        refused_at: None,
        ledger: None,
        disposition: ClauseDisposition::Evaluate(CallOutcome::Refused(CallRefusal::Record {
            code: CatalogCode::new("integer_out_of_domain", "outside-domain"),
            fields: [("expected", "Int[0, 1]".to_owned())].into_iter().collect(),
            locus: None,
            location: None,
        })),
    };
    let item = run_item("AtMostOne", &report);
    assert_eq!(item["category"], "refusal", "{item}");
    assert_eq!(item["result"], "declined", "{item}");
    assert_eq!(item["cause"]["code"], "integer_out_of_domain", "{item}");
    assert_eq!(item["cause"]["kind"], "outside-domain", "{item}");
}

fn assert_path_option(
    actual: Option<&RuntimeValuePath>,
    expected: Option<&RuntimeValuePath>,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    match (actual, expected) {
        (None, None) => {}
        (Some(actual), Some(expected)) => assert!(
            fsl_foundation::runtime_value_path::runtime_value_path_equal_with_funding(
                actual, expected, owner
            )
            .expect("the fixture path comparison is funded")
        ),
        (actual, expected) => panic!("path presence differs: {actual:?}, {expected:?}"),
    }
}
fn assert_path_list(
    actual: &[Option<RuntimeValuePath>],
    expected: &[Option<RuntimeValuePath>],
    owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    assert_eq!(actual.len(), expected.len());
    for (actual, expected) in actual.iter().zip(expected) {
        assert_path_option(actual.as_ref(), expected.as_ref(), owner);
    }
}
