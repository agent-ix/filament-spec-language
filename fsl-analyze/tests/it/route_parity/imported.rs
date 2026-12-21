// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-3310. Observe the deciding member inside each real evaluation.

use filament_exact::{ObjectReference, StorageBox, Value};
use filament_semantic_value::location::OperationClauseKind;
use fsl_eval::simulation::model::{
    operation_clause_probe::{observe, Failure},
    AbstractApplication, Judgement, ModelSystem, PackageModelInput, Rejection,
};
use fsl_eval::simulation::TransitionSystem;
use fsl_replay_base::test_support::{fixture_bounds, fixture_integer_value, fixture_storage};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use serde_json::{json, Value as Json};

use super::{counter, with_package, CounterStarts, ModelDocuments, CONTRACT};

#[derive(Clone, Copy, Debug)]
pub(super) enum Expected {
    Blocked(OperationClauseKind, usize),
    Advances,
    EmptyResult,
}

fn empty_result(document: &mut Json) {
    let id = "ix://test/counter/Empty";
    let mut empty = document["types"][1].clone();
    empty["identity"] = id.into();
    empty["displayName"] = id.into();
    empty["origin"]["generated"]["generatorIdentity"] = id.into();
    empty["origin"]["generated"]["inputIdentities"] = json!([id]);
    empty["fields"] = json!([]);
    empty["operations"] = json!([]);
    document["types"].as_array_mut().unwrap().push(empty);
    document["populations"][0]["members"] = json!(["ix://test/counter/Counter", id]);
    document["types"][1]["operations"][0]["returns"] = json!({
        "typeRef": id, "nullable": false,
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true}
    });
}

fn document(pre: &[&str], post: &[&str], uninhabited: bool) -> Vec<u8> {
    let mut model: Json = serde_json::from_slice(&counter::document(false)).expect("Counter model");
    if uninhabited {
        empty_result(&mut model);
    }
    let counter = &mut model["types"][1];
    assert_eq!(counter["identity"], "ix://test/counter/Counter");
    let mut clauses = Vec::new();
    for (kind, bodies) in [("pre", pre), ("post", post)] {
        let mut names = Vec::new();
        for (position, body) in bodies.iter().enumerate() {
            // Reverse name order so sorting by clause name changes the failing member.
            let name = format!("Condition{kind}{}", bodies.len() - position);
            let source = json!({
                "sourceIdentity": "ix://test/counter/spec", "path": "counter.fspec",
                "startLine": clauses.len() + 3, "startColumn": 1
            });
            clauses.push(json!({
                "identity": format!("ix://test/counter/Counter/{name}"), "clauseId": name,
                "language": "filament", "text": body,
                "origin": {"source": source}, "sourceSpan": source
            }));
            names.push(name);
        }
        counter["operations"][0][kind] = json!(names);
    }
    counter["clauses"] = json!(clauses);
    serde_json::to_vec(&model).expect("model bytes")
}

pub(super) fn check(pre: &[&str], post: &[&str], expected: Expected) {
    let document = document(pre, post, matches!(expected, Expected::EmptyResult));
    let (source, _) = counter::package_with_clauses(&document, CONTRACT, &[]);
    assert_eq!(
        source.checked().operation_clauses().len(),
        pre.len() + post.len()
    );
    let mut documents = ModelDocuments::new(document);
    let start = documents.start("start", &[("c", 0)]);
    let subject = counter::subject(&source, &documents, vec![start], &["c"]);
    let receiver = counter::reference(&source, &documents, "c");
    with_package(&source, &documents, |package| {
        let owned = PackageModelInput::of(
            package,
            &documents.packages,
            ModelNormalizationLimits::default(),
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("package admits the imported contract model");
        let mut request = subject.simulation.clone();
        request.input = owned.input();
        let source = ModelSystem::new(
            subject.simulation.clone(),
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("source model");
        let package = ModelSystem::new(request, &mut crate::route::TestRoot::new().exec())
            .expect("package model");
        check_system("source", &source, &receiver, expected);
        check_system("package", &package, &receiver, expected);
    });
}

fn check_member(route: &str, failures: &[Failure], expected: Expected) {
    match expected {
        Expected::Blocked(kind, position) => assert_eq!(
            failures,
            &[(counter::key("Counter/inc"), kind, position)],
            "{route} decisive member"
        ),
        Expected::Advances | Expected::EmptyResult => {
            assert!(
                failures.is_empty(),
                "{route} unexpected failure {failures:?}"
            );
        }
    }
}

fn check_system(
    route: &str,
    system: &ModelSystem<'_>,
    receiver: &ObjectReference,
    expected: Expected,
) {
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let initial = system
        .try_initial(&mut exec)
        .expect("initial domain");
    assert_eq!(initial.len(), 1);
    let start = &initial[0];
    let (expansion, failures) = observe(|| {
        system
            .successors(start, &mut exec)
            .expect("engine expands")
    });
    check_member(route, &failures, expected);
    if matches!(expected, Expected::Advances) {
        assert_eq!(expansion.successors.len(), 1, "{route}");
        assert_eq!(
            counter::value(&expansion.successors[0].1, "c"),
            1,
            "{route}"
        );
    } else {
        assert!(expansion.successors.is_empty(), "{route} {expected:?}");
    }

    let mut post = start.state().clone();
    post.object_mut(&counter::key("counters"), "c")
        .expect("the receiver")
        .fields
        .insert(
            counter::key("Counter/value"),
            StorageBox::admitted(Value::Integer(fixture_integer_value(1)), fixture_bounds(), fixture_storage())
                .expect("the fixture post value fits"),
        );
    let application = AbstractApplication {
        pre: start.state(),
        receiver,
        operation: &counter::key("Counter/inc"),
        arguments: &[],
        post: &post,
        result: None,
    };
    let (judged, failures) = observe(|| {
        system
            .judge_application(&application, &mut exec)
            .expect("judge inc")
    });
    check_member(route, &failures, expected);
    assert_eq!(judged.len(), 1, "{route}");
    match (&judged[0].judgement, expected) {
        (Judgement::Accepted, Expected::Advances)
        | (
            Judgement::Rejected(Rejection::Precondition { .. }),
            Expected::Blocked(OperationClauseKind::Requires, _),
        )
        | (
            Judgement::Rejected(Rejection::Postcondition),
            Expected::Blocked(OperationClauseKind::Ensures, _) | Expected::EmptyResult,
        ) => {}
        (actual, _) => panic!("{route} expected {expected:?}, judged {actual:?}"),
    }
}
