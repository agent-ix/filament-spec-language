// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1040 steps 1 to 4 (FR-107-AC-7 to AC-11): a clause evaluation's receiver
//! path and the runtime value path of each field read, over FR-108's `Config`
//! unit. A path is `(observation, subject, steps)`.

use super::clause_set::{admit, documents, Documents};
use super::frame_replay::{config_version_unit, unit_for, Unit};
use super::*;
use crate::clause_request_fixture::at_most_one;
use crate::spine::clause::ClauseRunReport;
use filament_semantic_value::value_path::{
    ObservationIdentity, RuntimeValuePath, ValuePathStep, ValuePathSubject,
};
use fsl_eval::value::ClauseEvaluation;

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
) -> ClauseEvaluation {
    evaluate_under(unit, clause, observations, &filament_exact::Cancel::new())
}

fn evaluate_under(
    unit: &Unit,
    clause: &str,
    observations: &AdmittedObservations,
    cancel: &filament_exact::Cancel,
) -> ClauseEvaluation {
    let bounds = fsl_replay_spine::route::route_bounds(fsl_replay_spine::route::test_limits(), cancel);
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    unit.compiled
        .package
        .evaluate_clause(
            &QualifiedName::unqualified(clause).unwrap(),
            observations,
            &exec,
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

    let evaluation = evaluate(&unit, "ParentOrder", &over(&docs, &h, "child"));
    assert_path_option(
        evaluation.receiver_path(),
        Some(&path("H", &child, vec![])),
        &mut comparison_owner,
    );
    let parent = path("H", &child, vec![member("parent")]);
    assert_path_list(
        &(read_paths(&evaluation)),
        &[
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
        ],
        &mut comparison_owner,
    );
    let locations: Vec<_> = evaluation.reads().iter().map(|r| &r.location).collect();
    assert_ne!(locations[0], locations[1], "two different selection nodes");

    // Over `A`, `implies` skips its right operand.
    let absent = over(&docs, &a, "root");
    let evaluation = evaluate(&unit, "ParentOrder", &absent);
    assert_path_list(
        &(read_paths(&evaluation)),
        &[Some(path("A", &object(&absent), vec![member("parent")]))],
        &mut comparison_owner,
    );

    // A cancelled handle stops the clause before any read.
    let cancel = filament_exact::Cancel::new();
    cancel.cancel(filament_exact::CancelCause::Requested);
    let evaluation = evaluate_under(&unit, "ParentOrder", &over(&docs, &h, "child"), &cancel);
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
    let evaluation = evaluate(&unit, "VersionUnchanged", &observations);
    assert_path_list(
        &(read_paths(&evaluation)),
        &[
            Some(path("changed-post", &child, vec![member("versionNumber")])),
            Some(path("changed-pre", &child, vec![member("versionNumber")])),
        ],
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
                    crate::kernel_fixture::identifier("target"),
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

    let evaluation = evaluate(&unit, "ProbeOrdered", &by_invocation);
    assert_path_option(
        evaluation.receiver_path(),
        Some(&path("W", &a, vec![])),
        &mut comparison_owner,
    );
    assert_path_list(
        &(read_paths(&evaluation)),
        &[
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
        ],
        &mut comparison_owner,
    );

    let evaluation = evaluate(&unit, "ProbeOrdered", &by_pre_call);
    assert_path_option(
        evaluation.receiver_path(),
        Some(&path("W", &a, vec![])),
        &mut comparison_owner,
    );
    assert_path_list(
        &(read_paths(&evaluation)),
        &[Some(own), None],
        &mut comparison_owner,
    );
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
