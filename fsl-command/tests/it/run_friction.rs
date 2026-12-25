// SPDX-License-Identifier: AGPL-3.0-or-later
//! `fsl run` of a clause on observed facts: what a refusal and a violation tell the caller.

use filament_semantic_value::catalog::Category;
use fsl_command::command;
use fsl_inspect::{render_outcome, RenderForm};
use fsl_replay::RenderLimits;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::path::Path;

const MODEL: &str = "language \"ix:native\" edition \"1-draft\";\n\
    domain \"t/b\";\n\
    object Change {\n\
      merged: Boolean;\n\
      closed: Boolean;\n\
      last_push_at: Integer;\n\
      closed_at: Integer?;\n\
      rate: String?;\n\
      operation touch(n: Integer) modifies self.last_push_at;\n\
    }\n\
    population changes: Change;\n";

const RULES: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile P = \"filament.model.complete/v1\";\n\
    model M = \"t/b\";\n\
    invariant CloseAfterMerge using P on M::Change at current {\n\
      self.closed implies self.merged\n\
    }\n\
    invariant PushIsPositive using P on M::Change at current {\n\
      self.last_push_at >= 0\n\
    }\n\
    invariant ClosedPushIsPositive using P on M::Change at current {\n\
      self.closed implies self.last_push_at >= 0\n\
    }\n\
    pre PushBefore using P on M::Change::touch {\n\
      self.last_push_at >= 0\n\
    }\n\
    post PushAfter using P on M::Change::touch {\n\
      self.last_push_at >= 0\n\
    }\n\
    invariant RateIsSet using P on M::Change at current {\n\
      present(self.rate)\n\
    }\n\
    function nonNegative using P(n: Integer): Boolean pure { n >= 0 }\n\
    invariant ClosedAtIsSet using P on M::Change at current {\n\
      present(self.closed_at)\n\
    }\n\
    invariant PushThroughFunction using P on M::Change at current {\n\
      nonNegative(self.last_push_at)\n\
    }\n\
    invariant SomeChangeIsMerged using P on M::Change at current {\n\
      self.closed implies exists(o in M::changes : o.merged)\n\
    }\n";

pub(crate) fn source(file: &str) -> Value {
    json!({"file": file, "authority": "t", "identity": format!("t:{file}"),
           "document": file, "formal_revision": 1})
}

pub(crate) fn selection(clause: &str, key: &str) -> Value {
    json!({"clause": {
        "name": clause,
        "observation": "current",
        "self": {"population": "ix://t/b/changes", "key": key},
        "anchor": {"kind": "handler", "name": "validate"}
    }})
}

pub(crate) fn write_request(
    directory: &Path,
    snapshot: String,
    member: &str,
    body: Value,
) -> std::path::PathBuf {
    std::fs::write(directory.join("model.fsl"), MODEL).unwrap();
    std::fs::write(directory.join("rules.fsl"), RULES).unwrap();
    std::fs::write(directory.join("snap.json"), snapshot).unwrap();
    let request = json!({
        "format": "native-run/1",
        "request": {
            "models": [{"format": "native-model-unit/1", "source": source("model.fsl")}],
            "program": {"source": source("rules.fsl")},
            member: body
        }
    });
    let path = directory.join("run.json");
    std::fs::write(&path, request.to_string()).unwrap();
    path
}

pub(crate) fn request(directory: &Path, clause: &str, fields: Value) -> std::path::PathBuf {
    write_request(
        directory,
        snapshot(&[("c", fields)]),
        "clause",
        json!({"selection": selection(clause, "c"),
               "observations": {"current": "snap.json"}}),
    )
}

pub(crate) fn run_text(path: &Path) -> (u8, String, Value) {
    let result = command::run(&mut command::RunRequest::new(
        path,
        &mut crate::negotiation::Fr290,
    ))
    .expect("the run completes with an outcome");
    let document = result.outcome.as_ref().expect("outcome");
    let context = fsl_replay::test_support::FixtureContext::new();
    let text = render_outcome(
        document,
        RenderForm::Text,
        &fsl_command::render_sources(result.sources()),
        RenderLimits::default(),
        context.bounds(),
        context.storage(),
    )
    .expect("text renders");
    let outcome = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(document).expect("outcome encodes"),
    )
    .expect("outcome is JSON");
    (result.exit_code, text.value().as_str().to_owned(), outcome)
}

pub(crate) fn boolean(value: bool) -> Value {
    json!({"boolean": value})
}

pub(crate) fn integer(value: i64) -> Value {
    json!({"integer": value.to_string()})
}

/// QSL-4970: a snapshot object that lacks a declared member refuses, and the
/// text output names the member and the object that lacks it.
#[test]
#[trace("FR-285-AC-13")]
fn text_output_names_the_missing_member_and_its_object() {
    let directory = tempfile::tempdir().unwrap();
    let path = request(
        directory.path(),
        "PushIsPositive",
        json!({"merged": boolean(true), "closed": boolean(true)}),
    );
    let (_, text, outcome) = run_text(&path);
    assert!(text.contains("last_push_at"), "{text}");
    assert!(text.contains("object c"), "{text}");
    assert_eq!(
        outcome["items"][0]["cause"]["fields"]["member"],
        "last_push_at"
    );
}

/// QSL-4970: a clause evaluates on an object that lacks an optional member it
/// never reads; only a member the clause reads refuses.
#[test]
#[trace("FR-285-AC-15")]
fn a_clause_runs_over_an_object_missing_an_optional_member_it_never_reads() {
    let directory = tempfile::tempdir().unwrap();
    let path = request(
        directory.path(),
        "CloseAfterMerge",
        json!({"merged": boolean(true), "closed": boolean(true), "last_push_at": integer(1)}),
    );
    let (exit, _, outcome) = run_text(&path);
    assert_eq!(exit, Category::Success.exit_code(), "{outcome}");
}

/// QSL-4970: the other clauses of FR-285-AC-15. An optional member the clause
/// reads, a required member, and every member of a clause that calls a
/// function are each required of the object, and each missing one is named.
#[test]
#[trace("FR-285-AC-15")]
fn a_member_the_clause_reads_or_a_called_function_may_read_is_required() {
    let complete =
        || json!({"merged": boolean(true), "closed": boolean(true), "last_push_at": integer(1)});
    for (clause, fields, missing) in [
        // An optional member the clause reads.
        ("ClosedAtIsSet", complete(), "closed_at"),
        // A required member the clause reads.
        (
            "PushIsPositive",
            json!({"merged": boolean(true), "closed": boolean(true)}),
            "last_push_at",
        ),
        // A clause that calls a function requires every declared member,
        // the optional one it does not read included.
        ("PushThroughFunction", complete(), "closed_at"),
    ] {
        let directory = tempfile::tempdir().unwrap();
        let path = request(directory.path(), clause, fields);
        let (exit, text, outcome) = run_text(&path);
        let cause = &outcome["items"][0]["cause"];
        assert_eq!(
            exit,
            Category::Incomplete.exit_code(),
            "{clause}: {outcome}"
        );
        assert_eq!(
            cause["code"], "invalid_runtime_input",
            "{clause}: {outcome}"
        );
        assert_eq!(cause["kind"], "missing-member", "{clause}: {outcome}");
        assert_eq!(cause["fields"]["member"], missing, "{clause}: {outcome}");
        assert_eq!(cause["fields"]["object"], "c", "{clause}: {outcome}");
        assert!(text.contains(missing), "{clause}: {text}");
    }
}

/// QSL-4972: a member that is present with a malformed value is a refusal
/// (exit 20), not a fact the data lacks (exit 22).
#[test]
#[trace("FR-285-AC-14")]
fn a_present_but_malformed_value_is_a_refusal_not_a_missing_fact() {
    let directory = tempfile::tempdir().unwrap();
    let path = request(
        directory.path(),
        "RateIsSet",
        json!({"merged": boolean(true), "closed": boolean(true), "last_push_at": integer(1),
               "rate": {"kind": "string"}}),
    );
    let (exit, _, outcome) = run_text(&path);
    assert_eq!(exit, Category::Refusal.exit_code(), "{outcome}");
    assert_eq!(outcome["items"][0]["category"], "refusal", "{outcome}");
}

/// The cause an incomplete clause run names: the population, the object, the
/// first missing member and every missing member.
fn assert_names_missing_member(outcome: &Value, member: &str) {
    assert_eq!(outcome["category"], "incomplete", "{outcome}");
    let fields = &outcome["items"][0]["cause"]["fields"];
    assert_eq!(fields["population"], "ix://t/b/changes", "{outcome}");
    assert_eq!(fields["object"], "c", "{outcome}");
    assert_eq!(fields["member"], member, "{outcome}");
    assert_eq!(fields["missing"], member, "{outcome}");
}

/// QSL-4972: a precondition over a `pre` snapshot whose object lacks a
/// declared member is incomplete like a state clause over a current one, and
/// names the member and the object.
#[test]
#[trace("FR-285-AC-14")]
fn a_precondition_over_a_pre_snapshot_missing_a_member_is_incomplete() {
    let directory = tempfile::tempdir().unwrap();
    let mut results = Vec::new();
    for fields in [
        json!({"merged": boolean(true), "closed": boolean(true), "last_push_at": integer(1)}),
        json!({"merged": boolean(true), "closed": boolean(true)}),
    ] {
        let path = write_request(
            directory.path(),
            snapshot(&[("c", fields)]).replace("\"current\"", "\"pre\""),
            "clause",
            json!({"selection": {"clause": {
                "name": "PushBefore", "observation": "pre",
                "parameters": {"n": integer(4)},
                "self": {"population": "ix://t/b/changes", "key": "c"}}},
                "observations": {"pre": "snap.json"}}),
        );
        results.push(run_text(&path).2);
    }
    assert_eq!(results[0]["category"], "success", "{}", results[0]);
    assert_names_missing_member(&results[1], "last_push_at");
}

/// Runs the pre or post condition `clause` selected by an `invocation`
/// document over objects `c` carrying `pre` and `post` fields.
fn run_invocation(clause: &str, pre: Value, post: Value) -> Value {
    let directory = tempfile::tempdir().unwrap();
    let identity = |name: &str| json!({"authority": "t", "identity": format!("t:{name}")});
    let side = |name: &str, fields: Value| {
        snapshot(&[("c", fields)])
            .replace("\"current\"", &format!("\"{name}\""))
            .replace("\"t:b\"", &format!("\"t:{name}\""))
    };
    let invocation = json!({
        "format": "filament.state.invocation/v1",
        "identity": identity("invocation"),
        "model": {"identity": "t/b"},
        "context": "ix://t/b/Change",
        "operation": "touch",
        "self": {"population": "ix://t/b/changes", "key": "c"},
        "pre": {"identity": identity("pre")},
        "post": {"identity": identity("post")},
        "parameters": {"n": integer(4)},
        "result": null,
        "created": [],
        "deleted": [],
    });
    std::fs::write(
        directory.path().join("invocation.json"),
        invocation.to_string(),
    )
    .unwrap();
    std::fs::write(directory.path().join("pre.json"), side("pre", pre)).unwrap();
    std::fs::write(directory.path().join("post.json"), side("post", post)).unwrap();
    let path = write_request(
        directory.path(),
        String::new(),
        "clause",
        json!({"selection": {"clause": {"name": clause, "observation": "i"}},
               "observations": {"i": "invocation.json", "pre": "pre.json", "post": "post.json"}}),
    );
    run_text(&path).2
}

fn change(with_last_push: bool) -> Value {
    let mut fields =
        json!({"merged": boolean(true), "closed": boolean(true), "last_push_at": integer(1)});
    if !with_last_push {
        fields.as_object_mut().unwrap().remove("last_push_at");
    }
    fields
}

/// QSL-4972: a precondition selected by an `invocation` document reads its
/// pre snapshot, and an object there that lacks a declared member is incomplete
/// too, naming the member and the object.
#[test]
#[trace("FR-285-AC-14")]
fn a_precondition_selected_by_an_invocation_missing_a_member_is_incomplete() {
    let held = run_invocation("PushBefore", change(true), change(true));
    assert_eq!(held["category"], "success", "{held}");
    let missing = run_invocation("PushBefore", change(false), change(true));
    assert_names_missing_member(&missing, "last_push_at");
}

/// QSL-4972: a postcondition reads its post snapshot: a required member the
/// object lacks is incomplete and named, and an optional member the clause
/// never reads may be left out (FR-285-AC-15).
#[test]
#[trace("FR-285-AC-14", "FR-285-AC-15")]
fn a_postcondition_missing_a_member_is_incomplete_unless_it_is_optional_and_unread() {
    let held = run_invocation("PushAfter", change(true), change(true));
    assert_eq!(held["category"], "success", "{held}");
    let missing = run_invocation("PushAfter", change(true), change(false));
    assert_names_missing_member(&missing, "last_push_at");
}

/// QSL-4970: every member the clause reads and the object lacks is named, not
/// only the first.
#[test]
#[trace("FR-285-AC-13")]
fn every_missing_member_is_named_in_one_run() {
    let directory = tempfile::tempdir().unwrap();
    let path = request(
        directory.path(),
        "ClosedPushIsPositive",
        json!({"merged": boolean(true)}),
    );
    let (_, text, _) = run_text(&path);
    assert!(text.contains("closed, last_push_at"), "{text}");
}

/// QSL-4972: a fact the snapshot lacks and a clause the program lacks exit
/// differently, so a caller that maps exit codes can tell data from request.
#[test]
#[trace("FR-285-AC-14")]
fn a_missing_fact_and_a_missing_clause_exit_differently() {
    let directory = tempfile::tempdir().unwrap();
    let missing_fact = request(
        directory.path(),
        "PushIsPositive",
        json!({"merged": boolean(true), "closed": boolean(true)}),
    );
    let (fact_exit, _, fact) = run_text(&missing_fact);
    let missing_clause = request(
        directory.path(),
        "NoSuchClause",
        json!({"merged": boolean(true), "closed": boolean(true), "last_push_at": integer(1)}),
    );
    let (clause_exit, _, clause) = run_text(&missing_clause);
    assert_eq!(fact_exit, Category::Incomplete.exit_code(), "{fact}");
    assert_eq!(clause_exit, Category::Refusal.exit_code(), "{clause}");
    assert_ne!(fact_exit, clause_exit);
}

pub(crate) fn snapshot(objects: &[(&str, Value)]) -> String {
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "t", "identity": "t:b"},
        "observation": "current",
        "anchor": {"kind": "handler", "name": "validate"},
        "model": {"identity": "t/b"},
        "populations": [{
            "population": "ix://t/b/changes",
            "complete": true,
            "objects": objects.iter().map(|(key, fields)| {
                json!({"key": key, "type": "ix://t/b/Change", "fields": fields})
            }).collect::<Vec<_>>()
        }]
    })
    .to_string()
}

/// QSL-4967: the frame compares a left-out optional member and an explicit
/// `absent` as the same value, in either order; a present value that becomes
/// either is still an unauthorized change.
#[test]
#[trace("FR-106-AC-40")]
fn a_left_out_optional_member_equals_an_explicit_absent_in_the_frame() {
    let with_rate = |value: Option<Value>| {
        let mut fields = change(true);
        if let Some(value) = value {
            fields
                .as_object_mut()
                .unwrap()
                .insert("rate".to_owned(), value);
        }
        fields
    };
    let absent = || Some(json!({"absent": {}}));
    let present = || Some(json!({"present": {"kind": "string", "text": "x"}}));
    for (name, pre, post, unchanged) in [
        ("both omitted", None, None, true),
        ("both absent", absent(), absent(), true),
        ("absent then omitted", absent(), None, true),
        ("omitted then absent", None, absent(), true),
        ("both present", present(), present(), true),
        ("present then omitted", present(), None, false),
        ("omitted then present", None, present(), false),
        ("present then absent", present(), absent(), false),
    ] {
        let outcome = run_invocation("PushAfter", with_rate(pre), with_rate(post));
        if unchanged {
            assert_eq!(outcome["category"], "success", "{name}: {outcome}");
        } else {
            assert!(
                outcome.to_string().contains("unauthorized-change"),
                "{name}: {outcome}"
            );
        }
    }
}
