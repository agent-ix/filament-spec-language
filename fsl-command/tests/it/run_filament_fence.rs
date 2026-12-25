// SPDX-License-Identifier: AGPL-3.0-or-later
//! `fsl run` of a clause a Quire record authors in a `filament` fence.

use fsl_command::command;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::path::Path;

const MODULE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../tests/fixtures/quire-fences/modules/fixture-domain"
);

const ACCOUNT: &str = "---\nid: account\ntitle: Account\nobject: entity\ntype: entity\nname: Account\n---\n# Account\n\n## Properties\n\n| Field | Type | Multiplicity | Constraints |\n|-------|------|--------------|-------------|\n| account_id | Integer | 1 | identity |\n\n## Invariants\n\n### display\n\n```filament\nself.account_id > 0\n```\n";

fn write_bundle(root: &Path) {
    write_bundle_as(root, "fixture", "domain");
}

/// The bundle under the identity `org/name`, whatever its module's package.
fn write_bundle_as(root: &Path, org: &str, name: &str) {
    std::fs::create_dir_all(root.join("spec/functional")).unwrap();
    std::fs::write(
        root.join("spec/spec.md"),
        format!("---\norg: {org}\nname: {name}\ntitle: Account test bundle\n---\n# Account test bundle\n"),
    )
    .unwrap();
    std::fs::write(root.join("spec/functional/account.md"), ACCOUNT).unwrap();
    std::fs::write(
        root.join("spec/functional/accounts.md"),
        "---\nid: accounts\ntitle: Accounts\nobject: population\ntype: population\nextent: closed\n---\n# Accounts\n\n## Members\n\n| Type |\n|------|\n| Account |\n",
    )
    .unwrap();
}

/// The artifacts of the bundle `write_bundle` writes.
const ARTIFACTS: [&str; 3] = [
    "spec/spec.md",
    "spec/functional/account.md",
    "spec/functional/accounts.md",
];

/// The identity of the population the bundle's lowering declares, read from
/// the package file `check --fences --output` writes.
fn population_of(package: &Path) -> String {
    let package: Value = serde_json::from_slice(&std::fs::read(package).unwrap()).unwrap();
    package["documents"][0]["populations"][0]["identity"]
        .as_str()
        .unwrap_or_else(|| panic!("no population in {}", package["documents"][0]))
        .to_owned()
}

/// `check --fences --output package.json` over `artifacts` in `root`.
fn check_document(root: &Path, artifacts: &[&str]) -> (u8, String) {
    let check = root.join("check.json");
    let mut argv = vec![
        "check".to_owned(),
        "--fences".to_owned(),
        "--root".to_owned(),
        ".".to_owned(),
        "--module-root".to_owned(),
        MODULE.to_owned(),
        "--alias".to_owned(),
        "Accounts".to_owned(),
        "--output".to_owned(),
        "package.json".to_owned(),
    ];
    argv.extend(artifacts.iter().map(|path| (*path).to_owned()));
    std::fs::write(&check, json!({"argv": argv}).to_string()).unwrap();
    let (code, document) = run(&check).unwrap_or_else(|error| panic!("{error}"));
    (code, document.to_string())
}

/// [`check_document`] that must succeed.
fn check_artifacts(root: &Path, artifacts: &[&str]) {
    let (code, document) = check_document(root, artifacts);
    assert_eq!(code, 0, "{document}");
}

/// The check of the bundle `write_bundle` writes, returning the population its
/// lowering declares.
fn check_into_package(root: &Path) -> String {
    check_artifacts(root, &ARTIFACTS);
    population_of(&root.join("package.json"))
}

fn snapshot(population: &str, account_id: i64) -> String {
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "t", "identity": "t:accounts"},
        "observation": "current",
        "anchor": {"kind": "handler", "name": "validate"},
        "model": {"identity": "fixture/domain"},
        "populations": [{
            "population": population,
            "complete": true,
            "objects": [{
                "key": "a",
                "type": "ix://fixture/domain/account",
                "fields": {"account_id": {"integer": account_id.to_string()}}
            }]
        }]
    })
    .to_string()
}

fn request(root: &Path, population: &str, inventory: Value) -> std::path::PathBuf {
    request_of(
        root,
        population,
        inventory,
        ("spec/functional/account.md", "Account", "display"),
    )
}

/// A run request for the clause `clause` of the record `document` in `file`.
fn request_of(
    root: &Path,
    population: &str,
    inventory: Value,
    (file, document, clause): (&str, &str, &str),
) -> std::path::PathBuf {
    let request = json!({
        "format": "native-run/1",
        "request": {
            "models": [],
            "program": {
                "source": {
                    "file": file,
                    "authority": "t", "identity": "t:account",
                    "document": document, "formal_revision": 1
                },
                "extraction": {"body": {
                    "authority": "t", "identity": format!("t:account#{clause}"), "document": clause
                }},
                "clauses": [{"clause": clause, "package": "fixture/domain"}],
                "inventory": inventory
            },
            "clause": {
                "selection": {"clause": {
                    "name": clause,
                    "observation": "current",
                    "self": {"population": population, "key": "a"},
                    "anchor": {"kind": "handler", "name": "validate"}
                }},
                "observations": {"current": "snapshot.json"}
            }
        }
    });
    let path = root.join("run.json");
    std::fs::write(&path, request.to_string()).unwrap();
    path
}

fn inventory() -> Value {
    json!({
        "root": ".",
        "alias": "Accounts",
        "module_roots": [MODULE],
        "artifacts": ARTIFACTS
    })
}

fn run(path: &Path) -> Result<(u8, Value), String> {
    command::run(&mut command::RunRequest::new(
        path,
        &mut crate::negotiation::Fr290,
    ))
    .map(|result| {
        (
            result.exit_code,
            serde_json::to_value(result.value).unwrap(),
        )
    })
    .map_err(|error| error.to_string())
}

/// QSL-4967: a clause a record authors in a `filament` fence runs over a
/// snapshot, with the outcomes a `.fsl` rule gives.
#[test]
#[trace("FR-355-AC-13")]
fn a_filament_fence_clause_runs_over_a_snapshot() {
    let directory = tempfile::tempdir().unwrap();
    write_bundle(directory.path());
    let population = check_into_package(directory.path());
    let population = population.as_str();
    for (account_id, exit) in [(5, 0), (-1, 10)] {
        std::fs::write(
            directory.path().join("snapshot.json"),
            snapshot(population, account_id),
        )
        .unwrap();
        let path = request(directory.path(), population, inventory());
        let (code, document) = run(&path).unwrap_or_else(|error| panic!("{error}"));
        assert_eq!(code, exit, "{document}");
    }
}

/// QSL-4967: a bundle whose lowering is blocked refuses naming the blocking
/// diagnostic, not only its count.
#[test]
#[trace("FR-355-AC-13")]
fn a_blocked_lowering_names_its_diagnostic() {
    let directory = tempfile::tempdir().unwrap();
    write_bundle(directory.path());
    std::fs::write(
        directory.path().join("spec/functional/account.md"),
        ACCOUNT
            .replace("title: Account\n", "title: Two Words\n")
            .replace("name: Account\n", ""),
    )
    .unwrap();
    std::fs::write(
        directory.path().join("snapshot.json"),
        snapshot("ix://fixture/domain/accounts", 1),
    )
    .unwrap();
    let path = request(
        directory.path(),
        "ix://fixture/domain/accounts",
        inventory(),
    );
    let error = run(&path).expect_err("a blocked lowering refuses");
    assert!(error.contains("program.inventory"), "{error}");
}

/// QSL-4967: `check --fences --output` writes the checked package, and a run
/// reads it instead of lowering the bundle again.
#[test]
#[trace("FR-355-AC-14")]
fn a_package_file_written_by_check_runs_the_clause() {
    let directory = tempfile::tempdir().unwrap();
    write_bundle(directory.path());
    let population = check_into_package(directory.path());
    let population = population.as_str();
    for (account_id, exit) in [(5, 0), (-1, 10)] {
        std::fs::write(
            directory.path().join("snapshot.json"),
            snapshot(population, account_id),
        )
        .unwrap();
        let path = request(
            directory.path(),
            population,
            json!({"alias": "Accounts", "package": "package.json"}),
        );
        let (code, document) = run(&path).unwrap_or_else(|error| panic!("{error}"));
        assert_eq!(code, exit, "{document}");
    }
}

const LIFECYCLE: &str = "---\nid: lifecycle\ntitle: Lifecycle\nobject: state_machine\ntype: state_machine\n---\n# Lifecycle\n\n## Properties\n\n| Field | Type | Multiplicity | Constraints |\n|-------|------|--------------|-------------|\n| ready | Boolean | 1 | |\n\n## Invariants\n\n### Ready\n\n```filament\nself.ready\n```\n\n## Operations\n\n### finish\n\nFinish the lifecycle.\n\nPost: Ready\n\n## States\n\n| State | Description |\n|-------|-------------|\n| Open | Open |\n| Closed | Closed |\n\n## Transitions\n\n| From | To | Trigger | Guard | Emits |\n|------|----|---------|-------|-------|\n| Open | Closed | finish | Ready | |\n";

/// QSL-4967: a state machine record owns its clause: the clause compiles as
/// an invariant of the record's machine, as an entity's compiles on its
/// object type.
#[test]
#[trace("FR-355-AC-15")]
fn a_state_machine_record_resolves_as_the_clause_owner() {
    let directory = tempfile::tempdir().unwrap();
    write_bundle(directory.path());
    std::fs::write(
        directory.path().join("spec/functional/lifecycle.md"),
        LIFECYCLE,
    )
    .unwrap();
    std::fs::write(
        directory.path().join("snapshot.json"),
        snapshot("ix://fixture/domain/accounts", 1),
    )
    .unwrap();
    let population = check_into_package(directory.path());
    let file = request_of(
        directory.path(),
        &population,
        json!({
            "root": ".", "alias": "Accounts", "module_roots": [MODULE],
            "artifacts": ["spec/spec.md", "spec/functional/account.md", "spec/functional/accounts.md", "spec/functional/lifecycle.md"]
        }),
        ("spec/functional/lifecycle.md", "Lifecycle", "Ready"),
    );
    let outcome = run(&file);
    let message = match &outcome {
        Ok((_, document)) => document.to_string(),
        Err(error) => error.clone(),
    };
    // The clause compiles as the machine's invariant; a machine's invariant
    // is selected by `context` with an invocation, so this object selection
    // stops at snapshot admission, not at compilation.
    assert!(
        message.contains("\"state_machine\",\"ix://fixture/domain/lifecycle\""),
        "{message}"
    );
    assert!(message.contains("\"stage\":\"admit\""), "{message}");
}

/// The invocation of the machine's `finish` operation and its two snapshots,
/// with the machine's `ready` property `pre` before and `post` after.
fn write_invocation(root: &Path, machine: &str, pre: bool, post: bool) {
    let identity =
        |name: &str| json!({"authority": "t", "identity": format!("t:lifecycle:{name}")});
    let side = |name: &str, ready: bool| {
        json!({
            "format": "filament.state.snapshot/v1",
            "identity": identity(name),
            "observation": name,
            "invocation": identity("invocation"),
            "anchor": {"kind": "handler", "name": "finish"},
            "model": {"identity": "fixture/domain"},
            "populations": [],
            "contexts": [{"machine": machine, "fields": {"ready": {"boolean": ready}}}]
        })
    };
    let invocation = json!({
        "format": "filament.state.invocation/v1",
        "identity": identity("invocation"),
        "model": {"identity": "fixture/domain"},
        "context": machine,
        "operation": "finish",
        "self": null,
        "pre": {"identity": identity("pre")},
        "post": {"identity": identity("post")},
        "parameters": {},
        "result": null,
        "created": [],
        "deleted": []
    });
    for (file, document) in [
        ("invocation.json", invocation),
        ("pre.json", side("pre", pre)),
        ("post.json", side("post", post)),
    ] {
        std::fs::write(root.join(file), document.to_string()).unwrap();
    }
}

/// The run request for the `Ready` clause of the lifecycle record, selected by
/// `context` over the invocation `write_invocation` wrote.
fn lifecycle_request(root: &Path, inventory: Value, side: &str) -> std::path::PathBuf {
    let path = request_of(
        root,
        "ix://fixture/domain/accounts",
        inventory,
        ("spec/functional/lifecycle.md", "Lifecycle", "Ready"),
    );
    let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    request["request"]["clause"] = json!({
        "selection": {"context": {"name": "Ready", "invocation": "i", "side": side}},
        "observations": {"i": "invocation.json", "pre": "pre.json", "post": "post.json"}
    });
    std::fs::write(&path, request.to_string()).unwrap();
    path
}

fn lifecycle_inventory() -> Value {
    json!({
        "root": ".", "alias": "Accounts", "module_roots": [MODULE],
        "artifacts": ["spec/spec.md", "spec/functional/account.md", "spec/functional/accounts.md", "spec/functional/lifecycle.md"]
    })
}

/// QSL-4967: a state machine record's clause runs over an invocation, selected
/// by `context`, to success, violation and refusal.
#[test]
#[trace("FR-355-AC-16", "FR-652-AC-1")]
fn a_state_machine_clause_runs_over_its_invocation() {
    let directory = tempfile::tempdir().unwrap();
    write_bundle(directory.path());
    std::fs::write(
        directory.path().join("spec/functional/lifecycle.md"),
        LIFECYCLE,
    )
    .unwrap();
    let machine = "ix://fixture/domain/lifecycle";
    for (ready, side, exit) in [(true, "post", 0), (false, "post", 10), (false, "pre", 10)] {
        write_invocation(directory.path(), machine, ready, ready);
        let path = lifecycle_request(directory.path(), lifecycle_inventory(), side);
        let (code, document) = run(&path).unwrap_or_else(|error| panic!("{error}"));
        assert_eq!(code, exit, "{side} ready={ready}: {document}");
    }
    // A clause the machine does not declare is refused.
    write_invocation(directory.path(), machine, true, true);
    let path = lifecycle_request(directory.path(), lifecycle_inventory(), "post");
    let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    request["request"]["clause"]["selection"]["context"]["name"] = json!("NoSuchClause");
    std::fs::write(&path, request.to_string()).unwrap();
    let (code, document) = run(&path).unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(code, 20, "{document}");
}

/// The lifecycle record with two clauses over its transition table.
fn lifecycle_with_moves() -> String {
    LIFECYCLE.replace(
        "self.ready\n```\n\n## Operations",
        "self.ready\n```\n\n### Moves\n\n```filament\nexists(t in lifecycle_transitions(): t.fromState = \"Open\" and t.toState = \"Closed\" and t.trigger = \"finish\")\n```\n\n### Backwards\n\n```filament\nexists(t in lifecycle_transitions(): t.fromState = \"Closed\" and t.toState = \"Open\")\n```\n\n## Operations",
    )
}

/// Runs the `Moves` and `Backwards` clauses of the bundle `(org, name)`, whose
/// package identity is `package`: the first holds, the second is violated.
fn run_moves(directory: &Path, package: &str) {
    let machine = format!("ix://{package}/lifecycle");
    write_invocation(directory, &machine, true, true);
    for file in ["invocation.json", "pre.json", "post.json"] {
        let path = directory.join(file);
        let text = std::fs::read_to_string(&path).unwrap();
        std::fs::write(&path, text.replace("fixture/domain", package)).unwrap();
    }
    for (clause, exit) in [("Moves", 0), ("Backwards", 10)] {
        let path = lifecycle_request(directory, lifecycle_inventory(), "post");
        let text = std::fs::read_to_string(&path).unwrap();
        let mut request: Value =
            serde_json::from_str(&text.replace("fixture/domain", package)).unwrap();
        request["request"]["program"]["clauses"][0]["clause"] = json!(clause);
        request["request"]["program"]["extraction"]["body"]["document"] = json!(clause);
        request["request"]["clause"]["selection"]["context"]["name"] = json!(clause);
        std::fs::write(&path, request.to_string()).unwrap();
        let (code, document) = run(&path).unwrap_or_else(|error| panic!("{clause}: {error}"));
        assert_eq!(code, exit, "{clause}: {document}");
    }
}

/// QSL-4967: a clause reads the state machine's transitions as data, to check
/// a move against the table.
#[test]
#[trace("FR-355-AC-17")]
fn a_clause_checks_a_move_against_the_machines_transition_table() {
    let directory = tempfile::tempdir().unwrap();
    write_bundle(directory.path());
    std::fs::write(
        directory.path().join("spec/functional/lifecycle.md"),
        lifecycle_with_moves(),
    )
    .unwrap();
    run_moves(directory.path(), "fixture/domain");
}

/// QSL-4967: the transition rows resolve in a bundle whose own identity is not
/// its module's package.
#[test]
#[trace("FR-355-AC-17")]
fn the_transition_table_reads_in_a_bundle_with_its_own_identity() {
    let directory = tempfile::tempdir().unwrap();
    write_bundle_as(directory.path(), "other", "bundle");
    std::fs::write(
        directory.path().join("spec/functional/lifecycle.md"),
        lifecycle_with_moves(),
    )
    .unwrap();
    run_moves(directory.path(), "other/bundle");
}

/// QSL-4967: a bundle that declares its own `<machine>_transition` type gets no
/// generated table for that machine, and a clause that reads no transitions
/// still runs.
#[test]
#[trace("FR-355-AC-17")]
fn a_bundle_with_its_own_transition_type_keeps_it_and_its_clauses_run() {
    let directory = tempfile::tempdir().unwrap();
    write_bundle(directory.path());
    std::fs::write(
        directory.path().join("spec/functional/lifecycle.md"),
        LIFECYCLE,
    )
    .unwrap();
    std::fs::write(
        directory
            .path()
            .join("spec/functional/lifecycle_transition.md"),
        ACCOUNT
            .replace("id: account", "id: lifecycle_transition")
            .replace("title: Account", "title: LifecycleTransition")
            .replace("name: Account", "name: LifecycleTransition"),
    )
    .unwrap();
    write_invocation(
        directory.path(),
        "ix://fixture/domain/lifecycle",
        true,
        true,
    );
    let inventory = json!({
        "root": ".", "alias": "Accounts", "module_roots": [MODULE],
        "artifacts": ["spec/spec.md", "spec/functional/account.md", "spec/functional/accounts.md",
            "spec/functional/lifecycle.md", "spec/functional/lifecycle_transition.md"]
    });
    let path = lifecycle_request(directory.path(), inventory, "post");
    let (code, document) = run(&path).unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(code, 0, "{document}");
}

/// QSL-4967: in a bundle that declares its own `<machine>_transition` type, a
/// clause that calls `<machine>_transitions()` meets an undeclared function,
/// not a type error inside generated text.
#[test]
#[trace("FR-355-AC-17")]
fn calling_the_transitions_function_of_a_machine_with_its_own_row_type_is_undeclared() {
    let directory = tempfile::tempdir().unwrap();
    write_bundle(directory.path());
    std::fs::write(
        directory.path().join("spec/functional/lifecycle.md"),
        lifecycle_with_moves(),
    )
    .unwrap();
    std::fs::write(
        directory
            .path()
            .join("spec/functional/lifecycle_transition.md"),
        ACCOUNT
            .replace("id: account", "id: lifecycle_transition")
            .replace("title: Account", "title: LifecycleTransition")
            .replace("name: Account", "name: LifecycleTransition"),
    )
    .unwrap();
    write_invocation(
        directory.path(),
        "ix://fixture/domain/lifecycle",
        true,
        true,
    );
    let inventory = json!({
        "root": ".", "alias": "Accounts", "module_roots": [MODULE],
        "artifacts": ["spec/spec.md", "spec/functional/account.md", "spec/functional/accounts.md",
            "spec/functional/lifecycle.md", "spec/functional/lifecycle_transition.md"]
    });
    let path = lifecycle_request(directory.path(), inventory, "post");
    let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    request["request"]["program"]["clauses"][0]["clause"] = json!("Moves");
    request["request"]["program"]["extraction"]["body"]["document"] = json!("Moves");
    request["request"]["clause"]["selection"]["context"]["name"] = json!("Moves");
    std::fs::write(&path, request.to_string()).unwrap();
    let (code, document) = run(&path).unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(code, 20, "{document}");
    let refusal = &document["disposition"]["refusal"];
    assert_ne!(refusal["code"], "ill_typed", "{document}");
    assert_eq!(refusal["code"], "missing_declaration", "{document}");
}

const TICKET: &str = "---\nid: ticket\ntitle: Ticket\nobject: entity\ntype: entity\nname: Ticket\n---\n# Ticket\n\n## Properties\n\n| Field | Type | Multiplicity | Constraints |\n|-------|------|--------------|-------------|\n| ticket_id | Integer | 1 | identity |\n| label | String | 1 | |\n| token | UUID | 1 | |\n| same_token | UUID | 1 | |\n| opened | Timestamp | 1 | |\n| closed | Timestamp | 1 | |\n\n## Invariants\n\n### LabelReady\n\n```filament\nself.label = \"ready\"\n```\n\n### TokensAgree\n\n```filament\nself.token = self.same_token\n```\n\n### StampsAgree\n\n```filament\nself.opened = self.closed\n```\n";

const TICKET_ARTIFACTS: [&str; 3] = [
    "spec/spec.md",
    "spec/functional/ticket.md",
    "spec/functional/tickets.md",
];

const UUID_A: &str = "00112233-4455-6677-8899-aabbccddeeff";
const UUID_B: &str = "ffeeddcc-bbaa-9988-7766-554433221100";

/// A ticket snapshot object in the wire encodings of FR-106: a String, a UUID
/// and a Timestamp are each an object with a `kind`.
fn ticket_fields(label: &str, same_token: &str, closed_nanoseconds: &str) -> Value {
    json!({
        "ticket_id": {"integer": "1"},
        "label": {"kind": "string", "text": label},
        "token": {"kind": "uuid", "text": UUID_A},
        "same_token": {"kind": "uuid", "text": same_token},
        "opened": {"kind": "timestamp", "nanoseconds": "1000"},
        "closed": {"kind": "timestamp", "nanoseconds": closed_nanoseconds}
    })
}

/// Runs the clause `clause` of the ticket record over a snapshot of one ticket
/// with `fields`, returning its exit code and outcome.
fn run_ticket(clause: &str, fields: &Value, omit: Option<&str>) -> (u8, Value) {
    let directory = tempfile::tempdir().unwrap();
    let root = directory.path();
    write_bundle(root);
    std::fs::write(root.join("spec/functional/ticket.md"), TICKET).unwrap();
    std::fs::write(
        root.join("spec/functional/tickets.md"),
        "---\nid: tickets\ntitle: Tickets\nobject: population\ntype: population\nextent: closed\n---\n# Tickets\n\n## Members\n\n| Type |\n|------|\n| Ticket |\n",
    )
    .unwrap();
    let mut fields = fields.clone();
    if let Some(member) = omit {
        fields.as_object_mut().unwrap().remove(member);
    }
    let inventory = json!({
        "root": ".", "alias": "Tickets", "module_roots": [MODULE],
        "artifacts": TICKET_ARTIFACTS
    });
    let population = "ix://fixture/domain/tickets";
    std::fs::write(
        root.join("snapshot.json"),
        json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "t", "identity": "t:tickets"},
            "observation": "current",
            "anchor": {"kind": "handler", "name": "validate"},
            "model": {"identity": "fixture/domain"},
            "populations": [{
                "population": population,
                "complete": true,
                "objects": [{"key": "a", "type": "ix://fixture/domain/ticket", "fields": fields}]
            }]
        })
        .to_string(),
    )
    .unwrap();
    let path = request_of(
        root,
        population,
        inventory,
        ("spec/functional/ticket.md", "Ticket", clause),
    );
    run(&path).unwrap_or_else(|error| panic!("{clause}: {error}"))
}

/// QSL-4967: a String, a UUID and a Timestamp fact in a snapshot are read in
/// the FR-106 object encodings, each through a fence clause, to success and
/// violation.
#[test]
#[trace("FR-355-AC-18")]
fn string_uuid_and_timestamp_facts_read_in_their_wire_encodings() {
    let cases = [
        ("LabelReady", ticket_fields("ready", UUID_A, "1000"), 0),
        ("LabelReady", ticket_fields("blocked", UUID_A, "1000"), 10),
        ("TokensAgree", ticket_fields("ready", UUID_A, "1000"), 0),
        ("TokensAgree", ticket_fields("ready", UUID_B, "1000"), 10),
        ("StampsAgree", ticket_fields("ready", UUID_A, "1000"), 0),
        ("StampsAgree", ticket_fields("ready", UUID_A, "500"), 10),
    ];
    for (clause, fields, exit) in cases {
        let (code, document) = run_ticket(clause, &fields, None);
        assert_eq!(code, exit, "{clause}: {document}");
    }
    // The bare `{"string": ...}` form is not a value form.
    let mut bare = ticket_fields("ready", UUID_A, "1000");
    bare["label"] = json!({"string": "ready"});
    bare["token"] = json!({"uuid": UUID_A});
    bare["opened"] = json!({"timestamp": "1000"});
    for clause in ["LabelReady", "TokensAgree", "StampsAgree"] {
        let (code, document) = run_ticket(clause, &bare, None);
        assert_eq!(code, 20, "{clause}: {document}");
        assert!(
            document.to_string().contains("wrong-value-kind"),
            "{document}"
        );
    }
}

/// QSL-4967: a fact a fence clause reads and the snapshot lacks is named in the
/// refusal, in the item cause's fields.
#[test]
#[trace("FR-285-AC-13")]
fn a_fence_clause_names_the_missing_fact() {
    let fields = ticket_fields("ready", UUID_A, "1000");
    let (code, document) = run_ticket("LabelReady", &fields, Some("label"));
    assert_eq!(code, 22, "{document}");
    assert!(document.to_string().contains("label"), "{document}");
}

/// QSL-4967: a machine context that lacks a fact the clause reads is incomplete
/// and names the machine and the fact, as an object of a population does. Side
/// `post` admits the `pre` snapshot and then the `post` one, so a fact either
/// lacks is incomplete, and the cause and its locus name the same document.
#[test]
#[trace("FR-285-AC-13", "FR-285-AC-14")]
fn a_state_machine_clause_names_a_missing_context_fact() {
    let directory = tempfile::tempdir().unwrap();
    write_bundle(directory.path());
    std::fs::write(
        directory.path().join("spec/functional/lifecycle.md"),
        LIFECYCLE,
    )
    .unwrap();
    let cases: [(&str, &[&str], Option<&str>); 5] = [
        ("post", &["pre"], Some("pre")),
        ("post", &["post"], Some("post")),
        ("post", &["pre", "post"], Some("pre")),
        ("pre", &["pre"], Some("pre")),
        ("pre", &["post"], None),
    ];
    for (side, lacking, named) in cases {
        write_invocation(
            directory.path(),
            "ix://fixture/domain/lifecycle",
            true,
            true,
        );
        for name in lacking {
            let path = directory.path().join(format!("{name}.json"));
            let mut snapshot: Value =
                serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
            snapshot["contexts"][0]["fields"] = json!({});
            std::fs::write(&path, snapshot.to_string()).unwrap();
        }
        let path = lifecycle_request(directory.path(), lifecycle_inventory(), side);
        let (code, document) = run(&path).unwrap_or_else(|error| panic!("{error}"));
        let text = document.to_string();
        let case = format!("side {side} lacking {lacking:?}: {text}");
        let Some(named) = named else {
            assert_eq!(code, 0, "{case}");
            continue;
        };
        assert_eq!(code, 22, "{case}");
        assert!(text.contains("\"member\":\"ready\""), "{case}");
        assert!(
            text.contains("\"machine\":\"ix://fixture/domain/lifecycle\""),
            "{case}"
        );
        let other = if named == "pre" { "post" } else { "pre" };
        assert!(text.contains(&format!("t:lifecycle:{named}")), "{case}");
        assert!(!text.contains(&format!("t:lifecycle:{other}")), "{case}");
    }
}

/// An enumeration record and a state machine record with two properties of it,
/// both under hyphenated ids, and a domain that lists them. `SameState` compares
/// the properties; `IsOpen` names a case through the domain.
const STATE_ENUMERATION: &str = "---\nid: ENUM-LIFE-STATE\ntitle: LifeState\nobject: enumeration\ntype: enumeration\n---\n# LifeState\n\n## Values\n\n| Value | Description |\n|-------|-------------|\n| Open | Open |\n| Closed | Closed |\n";
const SHOP_DOMAIN: &str = "---\nid: Shop\ntitle: Shop\nobject: domain\ntype: domain\n---\n# Shop\n\n## Bounded Context\n\nThe shop.\n\n## Relationships\n\n| Name | Verb | Target | Multiplicity |\n|---|---|---|---|\n| state | contains | ENUM-LIFE-STATE | 0..* |\n| machine | contains | SM-LIFE | 0..* |\n";
const ENUMERATION_MACHINE: &str = "---\nid: SM-LIFE\ntitle: Lifecycle\nobject: state_machine\ntype: state_machine\n---\n# Lifecycle\n\n## Properties\n\n| Field | Type | Multiplicity | Constraints |\n|-------|------|--------------|-------------|\n| current_state | LifeState | 1 | |\n| previous_state | LifeState | 1 | |\n\n## Invariants\n\n### SameState\n\n```filament\nself.current_state = self.previous_state\n```\n\n### IsOpen\n\n```filament\nself.current_state = Shop::LifeState::Open\n```\n\n## Operations\n\n### finish\n\nFinish the lifecycle.\n\nPost: SameState\n\n## States\n\n| State | Description |\n|-------|-------------|\n| Open | Open |\n| Closed | Closed |\n\n## Transitions\n\n| From | To | Trigger | Guard | Emits |\n|------|----|---------|-------|-------|\n| Open | Closed | finish | | |\n";

/// QSL-4967: an enumeration under a hyphenated id keeps its values when it is
/// renamed, so the bundle checks and the clauses that read them run. `run`
/// resolves a domain-qualified case as `check --fences` does, and refuses the
/// same case qualified by the model alias.
#[test]
#[trace("FR-355-AC-13", "FR-355-AC-19", "FR-366-AC-13")]
fn a_hyphenated_enumeration_property_checks_and_runs() {
    let directory = tempfile::tempdir().unwrap();
    let root = directory.path();
    write_bundle(root);
    std::fs::write(root.join("spec/functional/state.md"), STATE_ENUMERATION).unwrap();
    std::fs::write(
        root.join("spec/functional/lifecycle.md"),
        ENUMERATION_MACHINE,
    )
    .unwrap();
    std::fs::write(root.join("spec/functional/shop.md"), SHOP_DOMAIN).unwrap();
    let artifacts = [
        "spec/spec.md",
        "spec/functional/account.md",
        "spec/functional/accounts.md",
        "spec/functional/state.md",
        "spec/functional/lifecycle.md",
        "spec/functional/shop.md",
    ];
    check_artifacts(root, &artifacts);
    let inventory = json!({
        "root": ".", "alias": "Accounts", "module_roots": [MODULE], "artifacts": artifacts
    });
    let state =
        |case: &str| json!({"variant": {"type": "ix://fixture/domain/LifeState", "case": case}});
    let run_clause = |clause: &str, current: &str, previous: &str| {
        write_invocation(root, "ix://fixture/domain/Lifecycle", true, true);
        for file in ["pre.json", "post.json"] {
            let path = root.join(file);
            let mut side: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
            side["contexts"][0]["fields"] =
                json!({"current_state": state(current), "previous_state": state(previous)});
            std::fs::write(&path, side.to_string()).unwrap();
        }
        let path = lifecycle_request(root, inventory.clone(), "post");
        let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
        request["request"]["program"]["clauses"][0]["clause"] = json!(clause);
        request["request"]["program"]["extraction"]["body"]["document"] = json!(clause);
        request["request"]["clause"]["selection"]["context"]["name"] = json!(clause);
        std::fs::write(&path, request.to_string()).unwrap();
        run(&path).unwrap_or_else(|error| panic!("{error}"))
    };
    for (clause, current, previous, exit) in [
        ("SameState", "Open", "Open", 0),
        ("SameState", "Closed", "Closed", 0),
        ("SameState", "Closed", "Open", 10),
        ("IsOpen", "Open", "Open", 0),
        ("IsOpen", "Closed", "Closed", 10),
    ] {
        let (code, document) = run_clause(clause, current, previous);
        assert_eq!(code, exit, "{clause} {current} {previous}: {document}");
    }
    std::fs::write(
        root.join("spec/functional/lifecycle.md"),
        ENUMERATION_MACHINE.replace("Shop::", "Accounts::"),
    )
    .unwrap();
    let (code, document) = run_clause("IsOpen", "Open", "Open");
    assert!(![0, 10].contains(&code), "{document}");
    assert!(document.to_string().contains("missing-name"), "{document}");
}

/// QSL-4967: a display name another declaration holds is not taken: the record
/// is declared under its sanitized id, and when that is held too the bundle is
/// refused naming both records.
#[test]
#[trace("FR-355-AC-19")]
fn a_taken_display_name_falls_back_to_the_sanitized_id() {
    let entity = |id: &str, title: &str| {
        ACCOUNT
            .replace("id: account", &format!("id: {id}"))
            .replace("title: Account", &format!("title: {title}"))
            .replace("name: Account", &format!("name: {title}"))
    };
    for held_by in ["population", "entity"] {
        let directory = tempfile::tempdir().unwrap();
        let root = directory.path();
        write_bundle(root);
        // `Account` stays the display name; `Ledger` is the title only this
        // record carries, which the population lists it by.
        std::fs::write(
            root.join("spec/functional/account.md"),
            ACCOUNT
                .replace("id: account", "id: ACC-MAIN")
                .replace("title: Account", "title: Ledger"),
        )
        .unwrap();
        let path = root.join("spec/functional/accounts.md");
        let members = std::fs::read_to_string(&path)
            .unwrap()
            .replace("| Account |", "| Ledger |");
        std::fs::write(&path, &members).unwrap();
        let mut artifacts = ARTIFACTS.to_vec();
        if held_by == "population" {
            std::fs::write(&path, members.replace("id: accounts", "id: Account")).unwrap();
        } else {
            std::fs::write(
                root.join("spec/functional/other.md"),
                entity("Account", "Other"),
            )
            .unwrap();
            artifacts.push("spec/functional/other.md");
        }
        check_artifacts(root, &artifacts);
        let population = population_of(&root.join("package.json"));
        std::fs::write(
            root.join("snapshot.json"),
            snapshot(&population, 5).replace("domain/account\"", "domain/ACC_MAIN\""),
        )
        .unwrap();
        let inventory = json!({
            "root": ".", "alias": "Accounts", "module_roots": [MODULE], "artifacts": artifacts
        });
        let path = request(root, &population, inventory);
        let (code, document) = run(&path).unwrap_or_else(|error| panic!("{error}"));
        assert_eq!(code, 0, "{held_by}: {document}");

        std::fs::write(
            root.join("spec/functional/held_too.md"),
            entity("ACC_MAIN", "Third"),
        )
        .unwrap();
        artifacts.push("spec/functional/held_too.md");
        let (code, document) = check_document(root, &artifacts);
        assert_eq!(code, 20, "{held_by}: {document}");
        assert!(
            document.contains("record `ACC-MAIN` needs the FSL identifier `ACC_MAIN`"),
            "{held_by}: {document}"
        );
    }
}

/// QSL-4967: a record whose id is not an FSL identifier (a hyphenated id)
/// runs its clause: the machine's FSL identifier is the lowered type's display
/// name, not the record id.
#[test]
#[trace("FR-355-AC-19")]
fn a_record_with_a_hyphenated_id_runs_its_clause() {
    let directory = tempfile::tempdir().unwrap();
    let root = directory.path();
    write_bundle(root);
    std::fs::write(
        root.join("spec/functional/account.md"),
        ACCOUNT.replace("id: account", "id: ACC-MAIN-ACCOUNT"),
    )
    .unwrap();
    let population = check_into_package(root);
    let package: Value =
        serde_json::from_slice(&std::fs::read(root.join("package.json")).unwrap()).unwrap();
    let shape = format!(
        "types {} populations {}",
        package["documents"][0]["types"]
            .as_array()
            .unwrap()
            .iter()
            .map(|t| t["identity"].to_string())
            .collect::<Vec<_>>()
            .join(","),
        package["documents"][0]["populations"]
    );
    for route in [
        inventory(),
        json!({"alias": "Accounts", "package": "package.json"}),
    ] {
        for (account_id, exit) in [(5, 0), (-1, 10)] {
            std::fs::write(
                root.join("snapshot.json"),
                snapshot(&population, account_id).replace("domain/account\"", "domain/Account\""),
            )
            .unwrap();
            let path = request(root, &population, route.clone());
            let (code, document) = run(&path).unwrap_or_else(|error| panic!("{error}"));
            assert_eq!(code, exit, "{shape} {document}");
        }
    }
}

/// `check --fences --output` creates its file and replaces none.
#[test]
#[trace("FR-355-AC-14")]
fn check_fences_output_replaces_no_existing_file() {
    let directory = tempfile::tempdir().unwrap();
    write_bundle(directory.path());
    let output = directory.path().join("package.json");
    std::fs::write(&output, b"kept").unwrap();
    let check = std::panic::catch_unwind(|| check_document(directory.path(), &ARTIFACTS));
    assert_eq!(std::fs::read(&output).unwrap(), b"kept");
    assert!(!matches!(check, Ok((0, _))));
}
