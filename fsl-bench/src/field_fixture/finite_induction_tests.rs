// SPDX-License-Identifier: AGPL-3.0-or-later

use super::{fixture, Family, Variant};
use crate::{external_examples::Supported, world::Model};
use filament_exact::Cancel;
use serde_json::{json, Value};
use std::fs;

fn analyze(model: &Model, initial: &[Option<i64>], mut request: Value) -> Value {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("commit.fsl"), model.unit()).unwrap();
    fs::write(dir.path().join("commit-model.json"), model.document()).unwrap();
    let mut documents = Vec::new();
    for (index, participant) in initial.iter().enumerate() {
        let mut snapshot: Value = serde_json::from_slice(&model.snapshot()).unwrap();
        if let Some(value) = participant {
            snapshot["populations"][0]["objects"][0]["fields"]["participant0"]["integer"] =
                json!(value.to_string());
        }
        let name = format!("initial-{index}");
        snapshot["identity"]["identity"] = json!(name);
        let file = format!("{name}.json");
        fs::write(
            dir.path().join(&file),
            serde_json::to_vec(&snapshot).unwrap(),
        )
        .unwrap();
        documents.push(json!({"file": file}));
    }
    request["documents"] = json!(documents);
    request["program"] = json!({"source": {
        "file": "commit.fsl", "authority": "bench", "identity": "commit-control",
        "document": "Commit", "formal_revision": 1
    }});
    request["models"] = json!([{"format": "semantic-ir/2.0.0", "source": {
        "file": "commit-model.json", "authority": "bench", "identity": "commit-domain",
        "document": "CommitDomain", "formal_revision": 1
    }}]);
    let path = dir.path().join("analyze.json");
    fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-analyze/1", "request": request})).unwrap(),
    )
    .unwrap();
    let result = fsl_command::command::analyze(&path, &mut Supported, &Cancel::new()).unwrap();
    result.value.as_value()["items"][0].clone()
}

fn request(claim: &str) -> Value {
    json!({"engine_set": "linked", "items": [{"claim": claim}]})
}

fn assert_induction(item: &Value) {
    assert_eq!(item["record"]["result"], "proved", "{item}");
    assert_eq!(
        item["record"]["basis"],
        json!({"type": "finite-induction"}),
        "{item}"
    );
    assert_eq!(item["record"]["certification"], "uncertified", "{item}");
    assert_eq!(item["checking"], "not-checked", "{item}");
    for field in ["certificate", "counterexample", "exploration", "replay"] {
        assert!(item.get(field).is_none(), "{field}: {item}");
    }
}

fn assert_explored(item: &Value) {
    assert_ne!(
        item["record"]["basis"]["type"], "finite-induction",
        "{item}"
    );
    assert!(item.get("exploration").is_some(), "{item}");
}

#[test]
fn public_commit_finite_induction_and_fallback_controls() {
    let split_commit = || fixture(Family::TwoPhaseCommit, 3, Variant::Split);
    let model = split_commit();
    assert_induction(&analyze(&model, &[None], request("TypeSafety")));

    // TypeSafety permits a zero participant in coordinator phase 2. The
    // strengthened claim exposes the dependency on the complete guard.
    let mut readiness = split_commit();
    readiness.body.push_str(
        "invariant CommitReady using v on M::System at current { self.coordinator != 2 or (self.participant0 != 0 and self.participant1 != 0 and self.participant2 != 0) }\n",
    );
    assert_induction(&analyze(&readiness, &[None], request("CommitReady")));
    let original = readiness.body.clone();
    readiness.body = readiness
        .body
        .replace(" and pre(self.participant2) = 1", "");
    assert_ne!(readiness.body, original);
    let weak_guard = analyze(&readiness, &[None], request("CommitReady"));
    assert_explored(&weak_guard);
    assert_eq!(weak_guard["record"]["result"], "refuted", "{weak_guard}");
    assert!(
        weak_guard["counterexample"]["prefix"].as_array().is_some(),
        "{weak_guard}"
    );

    let mut update = split_commit();
    update.body = update.body.replacen(
        "pre(self.participant0) = 0 and self.participant0 = 1",
        "pre(self.participant0) = 0 and self.participant0 = 2",
        1,
    );
    assert_ne!(update.body, model.body);
    let invalid_update = analyze(&update, &[None], request("TypeSafety"));
    assert_explored(&invalid_update);
    assert_eq!(
        invalid_update["record"]["result"], "refuted",
        "{invalid_update}"
    );
    let extra_root = analyze(&model, &[None, Some(2)], request("TypeSafety"));
    assert_explored(&extra_root);
    assert_eq!(extra_root["record"]["result"], "refuted", "{extra_root}");

    let mut changed_noop = split_commit();
    changed_noop.body = changed_noop
        .body
        .replace("::step12 { true }", "::step12 { self.coordinator + 0 = 0 }");
    assert_ne!(changed_noop.body, model.body);
    let noop = analyze(&changed_noop, &[None], request("TypeSafety"));
    assert_explored(&noop);
    assert_eq!(noop["record"]["result"], "proved", "{noop}");

    let mut undefined = split_commit();
    undefined.body.push_str(
        "function q using v(x: Integer): Integer pure { 6 mod x }\n\
         pre Guard using v on M::System::step0 { q(self.coordinator) >= 0 }\n",
    );
    let mut division = request("TypeSafety");
    division["integer_division"] = json!("floor");
    let undefined = analyze(&undefined, &[None], division);
    assert_explored(&undefined);
    assert_eq!(
        undefined["counterexample"]["kind"], "undefined-evaluation",
        "{undefined}"
    );

    let mut unsupported = split_commit();
    unsupported.body.push_str(
        "invariant Arithmetic using v on M::System at current { self.coordinator + 1 >= 1 }\n",
    );
    let unsupported = analyze(&unsupported, &[None], request("Arithmetic"));
    assert_explored(&unsupported);
    assert_eq!(unsupported["record"]["result"], "proved", "{unsupported}");

    for option in [
        json!({"engine_set": "linked", "items": [{"claim": "TypeSafety", "temporal": {"max_depth": 1}}]}),
        json!({"engine_set": "linked", "items": [{"claim": "TypeSafety"}], "evidence": "checked"}),
    ] {
        assert_explored(&analyze(&model, &[None], option));
    }
}
