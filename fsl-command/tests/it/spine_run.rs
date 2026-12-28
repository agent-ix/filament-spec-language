// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-100: `command::run` in process routes a `1-draft` program through the spine.

use crate::command_harness::{run_file, Output};
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::path::Path;

/// `command::run` in process over `<directory>/request.json`.
fn run(directory: &Path) -> Output {
    run_file(&directory.join("request.json"))
}

/// The `seven`/`px` fixture (FR-027-AC-5), reused here since `seven` is
/// exactly TC-450 step 1's fixture.
const SEVEN_FIXTURE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../tests/fixtures/spine-compile.native"
);

/// The TC-451 fixture: `lt`, `flag`, `id`, `px`, `corner` and `seven`.
const RUN_FIXTURE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../tests/fixtures/spine-run.native"
);

fn program_source() -> Value {
    json!({"file":"program.native","authority":"agent-ix","identity":"test:spine-run",
        "document":"SpineRun","formal_revision":1})
}

/// FR-289-AC-1 / TC-773 step 1: the front end has no registry input, so
/// compiling the same source alongside an empty registry and alongside a
/// populated three-manifest registry produces the same package bytes and
/// the same successful check outcome.
#[test]
#[trace("TC-773", "FR-289-AC-1")]
fn front_end_package_is_independent_of_provider_registry() {
    use fsl_foundation::BackendId;
    use fsl_route::{
        descriptor_from_manifest, Candidate, ManifestMembers, ProviderOrigin, Registry,
    };

    let program = std::fs::read(SEVEN_FIXTURE).unwrap();
    let source = fsl_foundation::SourceIdentity::new("agent-ix", "test:fr-289-front-end");
    let empty = Registry::new();
    let mut populated = Registry::new();
    for (identity, capability, mode, origin, party) in [
        (
            "provider-a",
            "value-validity",
            "unbounded",
            ProviderOrigin::Linked,
            fsl_route::ProviderParty::FirstParty,
        ),
        (
            "provider-b",
            "operation-contract",
            "bounded",
            ProviderOrigin::Process,
            fsl_route::ProviderParty::ThirdParty,
        ),
        (
            "provider-c",
            "finite-replay",
            "bounded",
            ProviderOrigin::Linked,
            fsl_route::ProviderParty::FirstParty,
        ),
    ] {
        populated
            .register(
                descriptor_from_manifest(
                    Candidate::new(BackendId::new(identity)),
                    origin,
                    party,
                    [(Some(capability), Some(mode))],
                    ManifestMembers {
                        domains: Some(&["collection"]),
                        fairness_kinds: None,
                        evidence_kinds: None,
                        memory_models: None,
                        reductions: None,
                    },
                )
                .unwrap(),
            )
            .unwrap();
    }
    assert_eq!(empty.backends().count(), 0);
    assert_eq!(populated.backends().count(), 3);

    // The registry values are intentionally built but cannot be passed to
    // any front-end operation: parse/select/check/package do not accept one.
    let empty_result = crate::support::front_end::emitted(
        source.clone(),
        "spine-compile.native",
        &program,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &fsl_replay::spine::DependencyInput::default(),
    );
    let populated_result = crate::support::front_end::emitted(
        source,
        "spine-compile.native",
        &program,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &fsl_replay::spine::DependencyInput::default(),
    );
    assert_eq!(empty_result.is_ok(), populated_result.is_ok());
    assert_eq!(
        empty_result.unwrap().package().bytes(),
        populated_result.unwrap().package().bytes()
    );
}

/// Write `program` as `program.native` and a native-run/1 request selecting
/// it with `call`, no models and no libraries.
fn spine_run_request(directory: &Path, program: &[u8], call: Value) {
    std::fs::write(directory.join("program.native"), program).unwrap();
    let request = json!({"format":"native-run/1","request":{
        "models":[],
        "program":{"source":program_source()},
        "call":call,
    }});
    std::fs::write(
        directory.join("request.json"),
        serde_json::to_vec(&request).unwrap(),
    )
    .unwrap();
}

fn call(function: &str, arguments: Value) -> Value {
    json!({"function": function, "arguments": arguments})
}

fn assert_ieee_same_operand_holds(body: &str) {
    assert_ieee_boolean(body, true);
}

fn assert_ieee_boolean(body: &str, expected: bool) {
    let program = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         function example using v(): Boolean pure {{ {body} }}\n"
    );
    let directory = tempfile::tempdir().unwrap();
    spine_run_request(
        directory.path(),
        program.as_bytes(),
        call("example", json!([])),
    );
    let output = run(directory.path());
    assert_eq!(
        output.status.code(),
        Some(0),
        "{body}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.stderr.is_empty(), "{body}: {output:?}");
    let document: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(
        document["outcome"],
        json!({"kind": "completed", "value": {"type": "boolean", "value": expected}}),
        "{body}: {document}"
    );
}

#[test]
#[trace("FSpec-FR-148-AC-1", "FSpec-FR-148-AC-12")]
fn float64_less_equal_same_operand() {
    assert_ieee_same_operand_holds(
        "let one: Float64[nearest-even] = float64(bits: 0x3ff0000000000000) in one <= one",
    );
}

#[test]
#[trace("FSpec-FR-148-AC-1", "FSpec-FR-148-AC-12")]
fn float64_less_than_same_operand() {
    assert_ieee_same_operand_holds(
        "let one: Float64[nearest-even] = float64(bits: 0x3ff0000000000000) in not (one < one)",
    );
}

#[test]
#[trace("FSpec-FR-148-AC-1", "FSpec-FR-148-AC-12")]
fn float32_greater_equal_same_operand() {
    assert_ieee_same_operand_holds(
        "let one: Float32[nearest-even] = float32(bits: 0x3f800000) in one >= one",
    );
}

#[test]
#[trace("FSpec-FR-148-AC-1", "FSpec-FR-148-AC-12")]
fn float64_infinity_less_equal_same_operand() {
    assert_ieee_same_operand_holds(
        "let pinf: Float64[nearest-even] = float64(bits: 0x7ff0000000000000) in pinf <= pinf",
    );
}

#[test]
#[trace("FSpec-FR-148-AC-1", "FSpec-FR-148-AC-12")]
fn ieee_ordering_same_operand_and_distinct_operand_controls() {
    for (width, bits) in [(32, "0x3f800000"), (64, "0x3ff0000000000000")] {
        let declaration =
            format!("let one: Float{width}[nearest-even] = float{width}(bits: {bits}) in");
        for (operator, expected) in [("<", false), ("<=", true), (">", false), (">=", true)] {
            assert_ieee_boolean(&format!("{declaration} one {operator} one"), expected);
            assert_ieee_boolean(
                &format!(
                    "{declaration} let other: Float{width}[nearest-even] = \
                     float{width}(bits: {bits}) in one {operator} other"
                ),
                expected,
            );
        }
        assert_ieee_boolean(&format!("{declaration} one = one"), true);
    }
}

#[test]
#[trace("TC-3063", "FR-680-AC-8")]
fn matching_map_key_guards_evaluate_present_and_absent_keys() {
    for body in [
        "if contains(m,1) then m[1] else -1",
        "if not contains(m,1) then -1 else m[1]",
        "if contains(m,1) or contains(m,1) then m[1] else -1",
        "if contains(m,k) then m[k] else -1",
    ] {
        let program = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             function f using v(m: Map<Int[0,9],Integer>[0,3], k: Int[0,9]): Integer pure {{ {body} }}"
        );
        for (entries, expected) in [
            (
                json!([{ "key": {"type":"integer","value":"1"}, "value": {"type":"integer","value":"8"}}]),
                "8",
            ),
            (json!([]), "-1"),
            (
                json!([{ "key": {"type":"integer","value":"2"}, "value": {"type":"integer","value":"9"}}]),
                "-1",
            ),
        ] {
            let directory = tempfile::tempdir().unwrap();
            spine_run_request(
                directory.path(),
                program.as_bytes(),
                call(
                    "f",
                    json!([
                        {"parameter":"m", "value":{"type":"map","entries":entries}},
                        {"parameter":"k", "value":{"type":"integer","value":"1"}}
                    ]),
                ),
            );
            let output = run(directory.path());
            assert_eq!(output.status.code(), Some(0), "{body}: {output:?}");
            let value: Value = serde_json::from_slice(&output.stdout).unwrap();
            assert_eq!(
                value["outcome"],
                json!({"kind":"completed", "value":{"type":"integer","value":expected}}),
                "{body}: {value}"
            );
        }
    }
}

/// FR-267-AC-3: the clause-run transition changes command failures to the
/// closed /2 envelope, including failures before the source can compile.
#[test]
#[trace("TC-742", "FR-267-AC-3", "FR-267-AC-37")]
fn unknown_edition_uses_native_run_result_two_command_error() {
    let program = std::fs::read_to_string(SEVEN_FIXTURE)
        .unwrap()
        .replacen("1-draft", "9-draft", 1);
    let directory = tempfile::tempdir().unwrap();
    spine_run_request(
        directory.path(),
        program.as_bytes(),
        call("seven", json!([])),
    );

    let output = run(directory.path());
    assert_eq!(output.status.code(), Some(20), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    let error: Value = serde_json::from_slice(&output.stderr).unwrap();
    assert_eq!(error["format"], "native-run-result/2");
    assert_eq!(error["stage"], "profile");
    assert_eq!(error["code"], "unknown_edition");
    assert_eq!(error["cause"], "unsupported-selection");
    assert_eq!(error["basis"], "unavailable");
    let members = error
        .as_object()
        .unwrap()
        .keys()
        .map(String::as_str)
        .collect::<Vec<_>>();
    assert_eq!(
        members,
        ["basis", "cause", "code", "details", "format", "message", "stage"]
    );
    let read = fsl_replay::spine::read_native_run_result(&output.stderr).unwrap();
    let fsl_replay::spine::NativeRunResult::CommandError(read) = read else {
        panic!("the command error must read as its own typed variant");
    };
    assert_eq!(read.stage(), "profile");
    assert_eq!(read.code(), "unknown_edition");
    assert!(matches!(
        read.details().get("phase").unwrap().node(),
        filament_canonical::Node::String("profile")
    ));
    assert!(matches!(
        read.details().get("path").unwrap().node(),
        filament_canonical::Node::String("program.native")
    ));
    let literal = program.find("\"9-draft\"").unwrap();
    assert_eq!(error["details"]["span"]["start"]["byte"], literal);

    let edits: &[fn(&mut Value)] = &[
        |details| {
            details.as_object_mut().unwrap().remove("span");
        },
        |details| details["extra"] = json!(1),
        |details| details["message"] = json!(1),
        |details| details["source"] = json!("agent-ix"),
        |details| details["span"]["end"]["byte"] = json!("1"),
        |details| details["upstream"] = json!({}),
    ];
    for edit in edits {
        let mut changed = error.clone();
        edit(&mut changed["details"]);
        let bytes = serde_json::to_vec(&changed).unwrap();
        assert!(
            fsl_replay::spine::read_native_run_result(&bytes).is_err(),
            "{changed}"
        );
    }
    let mut absent = error.clone();
    absent.as_object_mut().unwrap().remove("cause");
    let mut other = error.clone();
    other["cause"] = json!("wrong-selection-role");
    for changed in [absent, other] {
        let bytes = serde_json::to_vec(&changed).unwrap();
        assert!(
            fsl_replay::spine::read_native_run_result(&bytes).is_err(),
            "{changed}"
        );
    }
}

/// FR-267-AC-10: command errors have their own closed shape and cannot be
/// selected by changing any non-format member of a `/2` document.
#[test]
#[trace("TC-742", "FR-267-AC-10")]
fn native_result_two_reader_refuses_invalid_command_error_members() {
    let valid = json!({
        "format": "native-run-result/2", "stage": "profile",
        "code": "unknown_edition", "cause": "unsupported-selection", "message": "unknown edition in program.native",
        "details": {"phase": "profile", "code": "unknown_edition", "path": "program.native"},
        "basis": "unavailable"
    });
    assert!(matches!(
        fsl_replay::spine::read_native_run_result(&serde_json::to_vec(&valid).unwrap()).unwrap(),
        fsl_replay::spine::NativeRunResult::CommandError(_)
    ));
    type MemberEdit = (&'static str, fn(&mut Value));
    let edits: &[MemberEdit] = &[
        ("stage", |v: &mut Value| {
            v.as_object_mut().unwrap().remove("stage");
        }),
        ("disposition", |v: &mut Value| {
            v["disposition"] = json!({});
        }),
        ("basis", |v: &mut Value| {
            v["basis"] = json!("decisive-witness");
        }),
        ("witness", |v: &mut Value| {
            v["witness"] = json!({});
        }),
        ("cause", |v: &mut Value| {
            v["cause"] = json!("unknown-edition");
        }),
        ("details", |v: &mut Value| {
            v["details"] = json!({"phase":"profile"});
        }),
        ("format", |v: &mut Value| {
            v["format"] = json!("native-run-result/1");
        }),
        ("format", |v: &mut Value| {
            v["format"] = json!("native-run-result/3");
        }),
    ];
    for &(member, edit) in edits {
        let mut candidate = valid.clone();
        edit(&mut candidate);
        let error = match fsl_replay::spine::read_native_run_result(
            &serde_json::to_vec(&candidate).unwrap(),
        ) {
            Ok(_) => panic!("accepted invalid {member}: {candidate}"),
            Err(error) => error.to_string(),
        };
        assert!(error.contains(member), "{member}: {error}");
    }
}

/// FR-100-AC-1 (TC-450 step 1): `seven()` completes integer `7`, and the
/// document's `source` agrees with a
/// composition of the `fsl_replay::spine` operations.
#[test]
#[trace("TC-450", "FR-100-AC-1")]
fn tc_450_step_1_seven_completes_through_the_spine() {
    let program = std::fs::read(SEVEN_FIXTURE).unwrap();
    let directory = tempfile::tempdir().unwrap();
    spine_run_request(directory.path(), &program, call("seven", json!([])));
    let output = run(directory.path());
    assert_eq!(
        output.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.stderr.is_empty());
    assert!(output.stdout.ends_with(b"\n"), "{output:?}");
    let document: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(document["format"], "spine-run-result/1");
    assert_eq!(document["source"]["authority"], "agent-ix");
    assert_eq!(document["source"]["identity"], "test:spine-run");
    assert!(document["source"].get("revision_namespace").is_none());
    assert!(document["source"].get("revision").is_none());
    assert_eq!(document["source"]["path"], "program.native");
    assert_eq!(document["function"], "seven");
    assert_eq!(
        document["outcome"],
        json!({"kind": "completed", "value": {"type": "integer", "value": "7"}})
    );
    // FND-008: the whole document, not only its members individually --
    // catches a stray extra member the per-field assertions above would
    // miss.
    assert_eq!(
        document,
        json!({
            "format": "spine-run-result/1",
            "source": {
                "authority": "agent-ix",
                "identity": "test:spine-run",
                "path": "program.native",
            },
            "function": "seven",
            "backend": "interpreter",
            "outcome": {"kind": "completed", "value": {"type": "integer", "value": "7"}},
        })
    );
}

/// FR-100-AC-2 (TC-450 step 3): a program declaring `edition "7-draft"`
/// refuses `unknown_edition` at stage `profile`, exit 20, empty stdout,
/// naming the file and the edition.
#[test]
#[trace("TC-450", "FR-100-AC-2")]
fn tc_450_step_3_unknown_edition_refuses_at_profile() {
    let program = std::fs::read_to_string(SEVEN_FIXTURE)
        .unwrap()
        .replacen("1-draft", "7-draft", 1)
        .into_bytes();
    let directory = tempfile::tempdir().unwrap();
    spine_run_request(directory.path(), &program, call("seven", json!([])));
    let output = run(directory.path());
    assert_eq!(output.status.code(), Some(20));
    assert!(output.stdout.is_empty());
    let failure: Value = serde_json::from_slice(&output.stderr).unwrap();
    assert_eq!(failure["code"], "unknown_edition", "{failure}");
    assert_eq!(failure["cause"], "unsupported-selection", "{failure}");
    assert_eq!(failure["stage"], "profile");
    let message = failure["message"].as_str().unwrap();
    assert!(message.contains("program.native"), "{failure}");
    assert!(message.contains("7-draft"), "{failure}");
    assert!(
        message.contains("this command reads \"1-draft\""),
        "{failure}"
    );
    assert!(!message.contains("compile reads"), "{failure}");
}

/// FR-100-AC-3 (TC-450 step 4): a `1-draft` request carrying each of the
/// refusal table's earlier-order members (`selection`, `snapshots`,
/// `invocations`, `package`, the two `limits` keys, `clauses`) refuses
/// `invalid-request` at stage `request`, exit 20, empty stdout, whatever
/// state its model files are in -- no model file is read. Each mutation
/// alone still carries a `native-rule-model/1` model and a `call`, but those
/// two later-order checks are exercised in isolation by
/// `tc_450_step_4_native_model_refuses_alone` and
/// `tc_450_step_5_no_call_refuses_before_dependent_reads` below, since the
/// base request here always carries a model that would refuse first.
#[test]
#[trace("TC-450", "FR-100-AC-3")]
fn tc_450_step_4_native_only_members_refuse_before_any_model_is_read() {
    let program = std::fs::read(SEVEN_FIXTURE).unwrap();
    let base = |directory: &Path| {
        std::fs::write(directory.join("program.native"), &program).unwrap();
        json!({"format":"native-run/1","request":{
        "models":[{"format":"native-rule-model/1","source":{
                "file":"missing-model.json","authority":"agent-ix","identity":"acme/model",
                "document":"M","formal_revision":1}}],
            "program":{"source":program_source()},
            "call":call("seven", json!([])),
        }})
    };
    type Mutation = fn(&mut Value);
    let mutations: Vec<(&str, Mutation)> = vec![
        (
            "selection",
            (|job: &mut Value| {
                job["request"]["selection"] = json!({"owner":{"package":"p","requirement":"r","revision":1},
                    "clause":"c","observation":{"kind":"invocation","invocation":{"identity":"x"}}});
            }) as Mutation,
        ),
        (
            "snapshots",
            (|job: &mut Value| job["request"]["snapshots"] = json!([])) as Mutation,
        ),
        (
            "invocations",
            (|job: &mut Value| job["request"]["invocations"] = json!([])) as Mutation,
        ),
        (
            "package",
            (|job: &mut Value| job["request"]["package"] = json!({"file":"p.bin"})) as Mutation,
        ),
        (
            "limits.validation_work",
            (|job: &mut Value| job["request"]["limits"] = json!({"validation_work": 1}))
                as Mutation,
        ),
        (
            "limits.expression_steps",
            (|job: &mut Value| job["request"]["limits"] = json!({"expression_steps": 1}))
                as Mutation,
        ),
        (
            "clauses",
            (|job: &mut Value| {
                job["request"]["program"]["clauses"] = json!([{
                    "name":"c","owner":{"package":"p","requirement":"r","revision":1},
                    "clause":"c","point":{"kind":"initialization","name":"n"}}]);
            }) as Mutation,
        ),
        (
            // FND-002: any `clauses` key at all -- including an empty array
            // -- is "carrying" `clauses` for a `1-draft` program.
            "clauses (empty array)",
            (|job: &mut Value| {
                job["request"]["program"]["clauses"] = json!([]);
            }) as Mutation,
        ),
    ];
    for (label, mutate) in mutations {
        let directory = tempfile::tempdir().unwrap();
        let mut job = base(directory.path());
        mutate(&mut job);
        std::fs::write(
            directory.path().join("request.json"),
            serde_json::to_vec(&job).unwrap(),
        )
        .unwrap();
        let output = run(directory.path());
        assert_eq!(output.status.code(), Some(20), "{label}");
        assert!(output.stdout.is_empty(), "{label}");
        let failure: Value = serde_json::from_slice(&output.stderr).unwrap();
        assert_eq!(failure["code"], "invalid-request", "{label}: {failure}");
        assert_eq!(failure["stage"], "request", "{label}: {failure}");
    }
}

/// FR-100-AC-3 (TC-450 step 4, FND-005): a `1-draft` request selecting a
/// `native-rule-model/1` model, with every other named member absent and a
/// valid `call` present, refuses `invalid-request` "... selects a native
/// rule-model source" at stage `request`, exit 20, empty stdout.
#[test]
#[trace("TC-450", "FR-100-AC-3")]
fn tc_450_step_4_native_model_refuses_alone() {
    let program = std::fs::read(SEVEN_FIXTURE).unwrap();
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(directory.path().join("program.native"), &program).unwrap();
    let job = json!({"format":"native-run/1","request":{
            "models":[{"format":"native-rule-model/1","source":{
            "file":"missing-model.json","authority":"agent-ix","identity":"acme/model",
            "document":"M","formal_revision":1}}],
        "program":{"source":program_source()},
        "call":call("seven", json!([])),
    }});
    std::fs::write(
        directory.path().join("request.json"),
        serde_json::to_vec(&job).unwrap(),
    )
    .unwrap();
    let output = run(directory.path());
    assert_eq!(output.status.code(), Some(20));
    assert!(output.stdout.is_empty());
    let failure: Value = serde_json::from_slice(&output.stderr).unwrap();
    assert_eq!(failure["code"], "invalid-request", "{failure}");
    assert_eq!(failure["stage"], "request", "{failure}");
    assert_eq!(
        failure["message"],
        "a 1-draft program runs through the spine; the request selects a native rule-model source",
        "{failure}"
    );
}

/// FR-100-AC-3 and FR-100-AC-25 (TC-450 step 5): program- and package-selected
/// requests with no `call` or FR-031 clause-run form refuse before opening
/// model, library or package files, with the exact no-call message.
#[test]
#[trace("TC-450", "FR-100-AC-3", "FR-100-AC-25")]
fn tc_450_step_5_no_call_refuses_before_dependent_reads() {
    let program = std::fs::read(SEVEN_FIXTURE).unwrap();
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(directory.path().join("program.native"), &program).unwrap();
    let selections = json!({
        "models":[{"format":"native-model-unit/1","source":{
            "file":"missing-model.json","authority":"agent-ix","identity":"unused/model",
            "document":"UnusedModel","formal_revision":1
        }}],
        "libraries":[{"identity":"unused/library","source":{
            "file":"missing-library.native","authority":"agent-ix","identity":"unused/library",
            "document":"UnusedLibrary","formal_revision":1
        }}]
    });
    let assert_no_call_refusal = |request: Value| {
        let job = json!({"format":"native-run/1","request":request});
        std::fs::write(
            directory.path().join("request.json"),
            serde_json::to_vec(&job).unwrap(),
        )
        .unwrap();
        let output = run(directory.path());
        assert_eq!(output.status.code(), Some(20));
        assert!(output.stdout.is_empty());
        let failure: Value = serde_json::from_slice(&output.stderr).unwrap();
        assert_eq!(failure["code"], "invalid-request", "{failure}");
        assert_eq!(failure["stage"], "request", "{failure}");
        assert_eq!(
            failure["message"],
            "a 1-draft program runs through the spine; the request selects no call",
            "{failure}"
        );
    };

    assert_no_call_refusal(json!({
        "models":selections["models"],
        "libraries":selections["libraries"],
        "program":{"source":program_source()},
    }));
    assert_no_call_refusal(json!({
        "models":[],
        "package":{"file":"missing-package.json"},
    }));
}

/// FR-1039-AC-13 (TC-3019): a package member conflict takes precedence over
/// the no-call refusal and is reported before any selected file is opened.
#[test]
#[trace("TC-3019", "FR-1039-AC-13")]
fn package_member_conflicts_precede_no_call_before_file_reads() {
    let directory = tempfile::tempdir().unwrap();
    for (member, expected) in [
        (
            json!({
                "libraries":[{"identity":"unused/library","source":{
                    "file":"missing-library.native","authority":"agent-ix",
                    "identity":"unused/library","document":"UnusedLibrary",
                    "formal_revision":1
                }}]
            }),
            "libraries",
        ),
        (json!({"refinement_internals": []}), "refinement_internals"),
    ] {
        let mut request = json!({
            "models":[{"format":"native-model-unit/1","source":{
                "file":"missing-model.json","authority":"agent-ix",
                "identity":"unused/model","document":"UnusedModel",
                "formal_revision":1
            }}],
            "package":{"file":"missing-package.json"}
        });
        for (key, value) in member.as_object().unwrap() {
            request[key] = value.clone();
        }
        std::fs::write(
            directory.path().join("request.json"),
            serde_json::to_vec(&json!({"format":"native-run/1","request":request})).unwrap(),
        )
        .unwrap();
        let output = run(directory.path());
        assert_eq!(output.status.code(), Some(20));
        assert!(output.stdout.is_empty());
        let failure: Value = serde_json::from_slice(&output.stderr).unwrap();
        assert_eq!(failure["code"], "invalid-request", "{failure}");
        assert_eq!(failure["stage"], "request", "{failure}");
        assert!(
            failure["message"].as_str().unwrap().contains(expected),
            "{failure}"
        );
    }
}

/// FR-100-AC-4 (TC-451 step 1): `lt` binds `b` before `a` by declared name;
/// `flag`/`id` complete their declared kind.
#[test]
#[trace("TC-451", "FR-100-AC-4")]
fn tc_451_step_1_arguments_bind_by_declared_name() {
    let program = std::fs::read(RUN_FIXTURE).unwrap();
    let directory = tempfile::tempdir().unwrap();
    spine_run_request(
        directory.path(),
        &program,
        call(
            "lt",
            json!([{"parameter":"b","value":{"type":"integer","value":"3"}}, {"parameter":"a","value":{"type":"integer","value":"5"}}]),
        ),
    );
    let output = run(directory.path());
    assert_eq!(
        output.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let document: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(
        document["outcome"],
        json!({"kind": "completed", "value": {"type": "boolean", "value": false}})
    );

    // FND-008: CLI-level coverage for `flag` and `id`, not only `lt`.
    let directory = tempfile::tempdir().unwrap();
    spine_run_request(
        directory.path(),
        &program,
        call(
            "flag",
            json!([{"parameter": "b", "value": {"type": "boolean", "value": true}}]),
        ),
    );
    let output = run(directory.path());
    assert_eq!(output.status.code(), Some(0));
    let document: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(
        document["outcome"],
        json!({"kind": "completed", "value": {"type": "boolean", "value": true}})
    );

    let directory = tempfile::tempdir().unwrap();
    spine_run_request(
        directory.path(),
        &program,
        call(
            "id",
            json!([{"parameter": "x", "value": {"type": "integer", "value": "4"}}]),
        ),
    );
    let output = run(directory.path());
    assert_eq!(output.status.code(), Some(0));
    let document: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(
        document["outcome"],
        json!({"kind": "completed", "value": {"type": "integer", "value": "4"}})
    );
}

/// FR-100-AC-4 (TC-451 step 2): a value outside the parameter's kind or
/// declared domain refuses `invalid_runtime_input` at stage `call`, exit
/// 20, empty stdout, `details` `{"position": 0}`.
#[test]
#[trace("TC-451", "FR-100-AC-4")]
fn tc_451_step_2_wrong_value_kind_refuses_at_call() {
    let program = std::fs::read(RUN_FIXTURE).unwrap();
    for (function, arguments) in [
        (
            "flag",
            json!([{"parameter": "b", "value": {"type": "integer", "value": "2"}}]),
        ),
        (
            "id",
            json!([{"parameter": "x", "value": {"type": "integer", "value": "12"}}]),
        ),
        (
            "px",
            json!([{"parameter": "p", "value": {"type": "integer", "value": "1"}}]),
        ),
    ] {
        let directory = tempfile::tempdir().unwrap();
        spine_run_request(directory.path(), &program, call(function, arguments));
        let output = run(directory.path());
        assert_eq!(output.status.code(), Some(20), "{function}");
        assert!(output.stdout.is_empty(), "{function}");
        let failure: Value = serde_json::from_slice(&output.stderr).unwrap();
        assert_eq!(
            failure["code"], "invalid_runtime_input",
            "{function}: {failure}"
        );
        assert_eq!(failure["stage"], "call", "{function}: {failure}");
        assert_eq!(failure["details"]["position"], 0, "{function}: {failure}");
    }
}

/// FR-100-AC-4 (TC-451 step 3): an argument naming no parameter, a
/// parameter bound twice, and a parameter left unbound each refuse
/// `invalid_runtime_input` at stage `call`, naming the parameter.
#[test]
#[trace("TC-451", "FR-100-AC-4")]
fn tc_451_step_3_argument_binding_names_the_parameter() {
    let program = std::fs::read(RUN_FIXTURE).unwrap();
    for (arguments, parameter) in [
        (
            json!([{"parameter": "y", "value": {"type": "integer", "value": "4"}}]),
            "y",
        ),
        (
            json!([{"parameter": "x", "value": {"type": "integer", "value": "1"}}, {"parameter": "x", "value": {"type": "integer", "value": "2"}}]),
            "x",
        ),
        (json!([]), "x"),
    ] {
        let directory = tempfile::tempdir().unwrap();
        spine_run_request(directory.path(), &program, call("id", arguments));
        let output = run(directory.path());
        assert_eq!(output.status.code(), Some(20), "{parameter}");
        assert!(output.stdout.is_empty(), "{parameter}");
        let failure: Value = serde_json::from_slice(&output.stderr).unwrap();
        assert_eq!(
            failure["code"], "invalid_runtime_input",
            "{parameter}: {failure}"
        );
        assert_eq!(failure["stage"], "call", "{parameter}: {failure}");
        assert_eq!(
            failure["details"]["parameter"], parameter,
            "{parameter}: {failure}"
        );
    }
}

/// FR-100-AC-5 (TC-451 step 6): a `1-draft` source with a syntax error
/// refuses at stage `source` (`invalid_syntax`), and one declaring
/// `inv(x: Digit): Boolean { 1 / x > 0 }` refuses at stage `check` with
/// `ill_typed`; each exits 20 with empty stdout.
#[test]
#[trace("TC-451", "FR-100-AC-5")]
fn tc_451_step_6_compile_refusals_carry_their_own_stage() {
    let syntax_error = b"language \"ix:native\" edition \"1-draft\";\nfunction (".to_vec();
    let ill_typed = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        type Digit = Int[0, 9];\n\
        function inv using v(x: Digit): Boolean pure { 1 / x > 0 }\n"
        .to_owned()
        .into_bytes();
    for (program, function, stage, code) in [
        (syntax_error, "f", "source", "invalid_syntax"),
        (ill_typed, "inv", "check", "ill_typed"),
    ] {
        let directory = tempfile::tempdir().unwrap();
        spine_run_request(
            directory.path(),
            &program,
            call(
                function,
                json!([{"parameter": "x", "value": {"type": "integer", "value": "1"}}]),
            ),
        );
        let output = run(directory.path());
        assert_eq!(
            output.status.code(),
            Some(20),
            "{function}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(output.stdout.is_empty(), "{function}");
        let failure: Value = serde_json::from_slice(&output.stderr).unwrap();
        assert_eq!(failure["code"], code, "{function}: {failure}");
        assert_eq!(failure["stage"], stage, "{function}: {failure}");
    }
}

/// FR-100-AC-5 (TC-451 step 5): `function` shapes that malform or fail
/// lookup refuse `missing_declaration` at stage `call`, and `corner`, whose
/// record result has a run value form, completes with the record it was given.
#[test]
#[trace("TC-451", "FR-100-AC-5")]
fn tc_451_step_5_function_shape_and_lookup_refusals() {
    let program = std::fs::read(RUN_FIXTURE).unwrap();
    for name in ["nope", "module.seven", "", "seven.", "7x"] {
        let directory = tempfile::tempdir().unwrap();
        spine_run_request(directory.path(), &program, call(name, json!([])));
        let output = run(directory.path());
        assert_eq!(output.status.code(), Some(20), "{name}");
        assert!(output.stdout.is_empty(), "{name}");
        let failure: Value = serde_json::from_slice(&output.stderr).unwrap();
        assert_eq!(failure["code"], "missing_declaration", "{name}: {failure}");
        assert_eq!(failure["stage"], "call", "{name}: {failure}");
        assert_eq!(failure["details"]["function"], name, "{name}: {failure}");
    }
    let directory = tempfile::tempdir().unwrap();
    let record = json!({"type": "record", "name": r#"{"node":"Point","package":"test:spine-run"}"#, "fields": [
        {"name": "x", "value": {"type": "integer", "value": "3"}},
        {"name": "y", "value": {"type": "integer", "value": "4"}}]});
    spine_run_request(
        directory.path(),
        &program,
        call("corner", json!([{"parameter":"p","value":record}])),
    );
    let output = run(directory.path());
    assert_eq!(output.status.code(), Some(0));
    let document: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(
        document["outcome"],
        json!({"kind": "completed", "value": record})
    );
}

/// Environment switch that makes the test below act as its own child process.
const COMMAND_CHILD: &str = "FSL_TC771_COMMAND_CHILD";

/// FR-287-AC-2 (TC-771 step 2): `command` called in process, with no driver
/// binary, maps a compile of `spine-compile.native` and a completed `seven`
/// run to FR-285 exit 0, and
/// neither call writes a byte to stdout or stderr.  The test re-runs itself
/// as a child process; the child prints a marker line before and after the
/// two calls, and the parent asserts nothing sits between the markers on
/// either stream (no in-process fd redirection, so no race with other tests).
#[test]
#[trace("TC-771", "FR-287-AC-2")]
fn command_library_outcomes_carry_the_exit_function_codes() {
    const BEGIN: &str = "TC771-BEGIN";
    const END: &str = "TC771-END";
    if std::env::var_os(COMMAND_CHILD).is_some() {
        let directory = tempfile::tempdir().unwrap();
        let compile = json!({"format":"native-compile/1","request":{"models":[],"program":{
            "source":program_source()}}});
        std::fs::write(
            directory.path().join("program.native"),
            std::fs::read(SEVEN_FIXTURE).unwrap(),
        )
        .unwrap();
        std::fs::write(
            directory.path().join("compile.json"),
            serde_json::to_vec(&compile).unwrap(),
        )
        .unwrap();
        let program = std::fs::read(RUN_FIXTURE).unwrap();
        let request = call("seven", json!([]));
        spine_run_request(directory.path(), &program, request);

        println!("{BEGIN}");
        eprintln!("{BEGIN}");
        let compiled = fsl_command::command::compile(&fsl_command::command::CompileRequest::new(
            &directory.path().join("compile.json"),
        ))
        .map(|outcome| outcome.package_bytes().to_vec());
        let ran = fsl_command::command::run(&mut fsl_command::command::RunRequest::new(
            &directory.path().join("request.json"),
            &mut crate::negotiation::Fr290,
        ));
        println!("{END}");
        eprintln!("{END}");

        // `compile` returns bytes and calls no exit function, so `Ok` with
        // package bytes is the FR-285 success (exit 0).
        let bytes = compiled.unwrap_or_else(|refusal| panic!("compile refused: {refusal}"));
        assert!(!bytes.is_empty());
        let result = ran.unwrap_or_else(|refusal| panic!("run refused: {refusal}"));
        assert_eq!(result.exit_code, 0);
        assert_eq!(
            result.value.as_value()["outcome"],
            json!({"kind": "completed", "value": {"type": "integer", "value": "7"}})
        );
        return;
    }

    let output = std::process::Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "spine_run::command_library_outcomes_carry_the_exit_function_codes",
            "--nocapture",
            "--test-threads=1",
        ])
        .env(COMMAND_CHILD, "1")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    for (name, stream) in [("stdout", &output.stdout), ("stderr", &output.stderr)] {
        let text = String::from_utf8_lossy(stream);
        let begin = text
            .find(BEGIN)
            .unwrap_or_else(|| panic!("{name}: no begin marker"));
        let end = text
            .find(END)
            .unwrap_or_else(|| panic!("{name}: no end marker"));
        assert_eq!(
            text[begin + BEGIN.len()..end].trim(),
            "",
            "{name} written between the calls"
        );
    }
}

/// FR-100-AC-13 (TC-921 step 1): the call's `integer_bits` value bound
/// reaches evaluation. Over a type whose bounds need three bits, `7` completes
/// at three bits and is incomplete at two, and arithmetic that passes through
/// `8` is incomplete at three. Each stop names `value.integer_bits`.
#[test]
#[trace("TC-921", "FR-100-AC-13")]
fn native_run_integer_bits_limit_reaches_evaluation() {
    let recorded = std::fs::read_to_string(RUN_FIXTURE).unwrap();
    let fixture = recorded.replace("type Digit = Int[0, 9];", "type Digit = Int[0, 7];");
    assert_ne!(fixture, recorded, "the fixture's Digit bounds must be updated");
    let sum = fixture.replace(
        "function seven using v(): Digit pure { 7 }",
        "function seven using v(): Digit pure { 4 + 4 - 1 }",
    );
    assert_ne!(sum, fixture, "the fixture's seven body must be updated");
    let completed = json!({"kind": "completed", "value": {"type": "integer", "value": "7"}});
    let stopped = |bound: &str| {
        json!({
            "kind": "incomplete", "limit": "value-limit", "value": bound,
            "setting": "value.integer_bits"
        })
    };
    for (program, bits, exit, outcome) in [
        (&fixture, 3, 0, completed),
        (&fixture, 2, 22, stopped("2")),
        (&sum, 3, 22, stopped("3")),
    ] {
        let directory = tempfile::tempdir().unwrap();
        let mut request = call("seven", json!([]));
        request["bounds"] = json!({"integer_bits": bits});
        spine_run_request(directory.path(), program.as_bytes(), request);
        let output = run(directory.path());
        assert_eq!(
            output.status.code(),
            Some(exit),
            "{bits}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        let document: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(document["outcome"], outcome, "{bits}");
    }
}

/// FR-100-AC-13: the storage and live-occurrence members bound the run and
/// name their settings; a limit stated twice, an unknown member and a value
/// that is no count refuse `invalid-request`.
#[test]
#[trace("TC-921", "FR-100-AC-13")]
fn native_run_bounds_reach_storage_and_frames_and_refuse_malformed_members() {
    let fixture = std::fs::read_to_string(RUN_FIXTURE).unwrap();
    let run_with = |bounds: Value, evaluation: Option<Value>| {
        let directory = tempfile::tempdir().unwrap();
        let mut request = call("seven", json!([]));
        request["bounds"] = bounds;
        if let Some(evaluation) = evaluation {
            request["evaluation"] = evaluation;
        }
        spine_run_request(directory.path(), fixture.as_bytes(), request);
        let output = run(directory.path());
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        (output.status.code(), text)
    };
    let (exit, text) = run_with(
        json!({"builder_bytes": 1 << 20, "live_occurrences": 64}),
        None,
    );
    assert_eq!(exit, Some(0), "{text}");
    let (exit, text) = run_with(json!({"live_occurrences": 0}), None);
    assert_eq!(exit, Some(22), "{text}");
    assert!(text.contains("evaluation.live_occurrences"), "{text}");
    for (bounds, evaluation) in [
        (
            json!({"live_occurrences": 8}),
            Some(json!({"live_occurrences": 8})),
        ),
        (json!({"max_states": 1}), None),
        (json!({"integer_bits": -1}), None),
        (json!({"integer_bits": null}), None),
        (json!([]), None),
    ] {
        let (exit, text) = run_with(bounds.clone(), evaluation);
        assert_eq!(exit, Some(20), "{bounds}: {text}");
        assert!(text.contains("invalid-request"), "{bounds}: {text}");
    }
}

/// FR-100-AC-4 (TC-451 step 4): an argument `value` of `true`, `"7"`, `1.5`
/// or `9223372036854775808` (above `i64::MAX`) refuses `invalid-request` at
/// stage `request`, exit 20.
#[test]
#[trace("TC-451", "FR-100-AC-4")]
fn tc_451_step_4_malformed_argument_value_refuses() {
    let program = std::fs::read(RUN_FIXTURE).unwrap();
    for value in [
        json!(true),
        json!("7"),
        json!(1.5),
        json!(9223372036854775808u64),
    ] {
        let directory = tempfile::tempdir().unwrap();
        spine_run_request(
            directory.path(),
            &program,
            call("id", json!([{"parameter": "x", "value": value}])),
        );
        let output = run(directory.path());
        assert_eq!(output.status.code(), Some(20), "{value}");
        assert!(output.stdout.is_empty(), "{value}");
        let failure: Value = serde_json::from_slice(&output.stderr).unwrap();
        assert_eq!(failure["code"], "invalid-request", "{value}: {failure}");
        assert_eq!(failure["stage"], "request", "{value}: {failure}");
    }
}

/// FR-100-AC-3 (TC-450 step 6): a `1-draft` request whose `libraries`
/// supplies an imported library and whose `models` supplies a domain
/// package the program selects runs, exit 0. Neither the imported function
/// nor the model type is called: this is FR-100's own text ("supplies ...
/// and ... selects"), not a claim that the call itself touches them.
#[test]
#[trace("TC-450", "FR-100-AC-3")]
fn tc_450_step_6_libraries_and_models_both_present_runs() {
    const HEADER: &str =
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n";
    const LIBRARY: &str = "function f using v(x: Int[0, 9]): Boolean pure { x < 5 }\n";
    let library = format!("{HEADER}{LIBRARY}").into_bytes();
    let document = std::fs::read(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../tests/fixtures/spine-model.semantic-ir.json"
    ))
    .unwrap();
    let program = format!(
        "{HEADER}\
         import \"test/geometry\" as g;\n\
         model M = \"acme/orders\";\n\
         function seven using v(): Integer pure {{ 7 }}\n"
    )
    .into_bytes();

    let directory = tempfile::tempdir().unwrap();
    std::fs::write(directory.path().join("program.native"), &program).unwrap();
    std::fs::write(directory.path().join("geometry.native"), &library).unwrap();
    std::fs::write(directory.path().join("orders.json"), &document).unwrap();
    let request = json!({"format":"native-run/1","request":{
        "models":[{"format":"semantic-ir/2.0.0","source":{
            "file":"orders.json","authority":"agent-ix","identity":"acme/orders",
            "document":"Orders","formal_revision":1}}],
        "libraries":[{"identity":"test/geometry","source":{
            "file":"geometry.native","authority":"agent-ix","identity":"test:geometry",
            "document":"Geometry","formal_revision":1}}],
        "program":{"source":program_source()},
        "call":call("seven", json!([])),
    }});
    std::fs::write(
        directory.path().join("request.json"),
        serde_json::to_vec(&request).unwrap(),
    )
    .unwrap();
    let output = run(directory.path());
    assert_eq!(
        output.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.stderr.is_empty());
    let document: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(
        document["outcome"],
        json!({"kind": "completed", "value": {"type": "integer", "value": "7"}})
    );
}

#[test]
#[trace("FSpec-FR-478-AC-13", "FR-100-AC-3")]
fn malformed_number_keeps_reached_conversion_across_equal_import_locations() {
    const HEADER: &str =
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n";
    let directory = tempfile::tempdir().unwrap();
    let root = directory.path();
    let program = format!(
        "{HEADER}\
         import \"test/text\" as t;\n\
         import \"test/string\" as s;\n\
         function from_text using v(x: Text[0, 8; nfc]): Integer pure {{ t::parse(x) }}\n\
         function from_string using v(x: String): Integer pure {{ s::parse(x) }}\n"
    );
    std::fs::write(root.join("program.native"), program).unwrap();
    for (file, ty) in [
        ("text.native", "Text[0, 8; nfc]"),
        ("string.native", "String"),
    ] {
        let library = format!(
            "{HEADER}function parse using v(x: {ty}): Integer pure {{ convert<Integer>(x) }}\n"
        );
        std::fs::write(root.join(file), library).unwrap();
    }
    let mut location = None;
    for (function, kind, operation) in [
        ("from_text", "text", "filament.op.text.to_integer"),
        ("from_string", "string", "filament.op.string.to_integer"),
    ] {
        let request = json!({"format":"native-run/1", "request": {
            "models": [],
            "libraries": [
                {"identity":"test/text", "source":{"file":"text.native","authority":"agent-ix",
                    "identity":"test:text", "document":"TextLibrary", "formal_revision":1}},
                {"identity":"test/string", "source":{"file":"string.native","authority":"agent-ix",
                    "identity":"test:string", "document":"StringLibrary", "formal_revision":1}}
            ],
            "program": {"source":program_source()},
            "call": call(function, json!([{"parameter":"x", "value":{"type":kind, "value":"x"}}]))
        }});
        std::fs::write(
            root.join("request.json"),
            serde_json::to_vec(&request).unwrap(),
        )
        .unwrap();
        let output = run(root);
        assert_eq!(
            output.status.code(),
            Some(10),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let document: Value = serde_json::from_slice(&output.stdout).unwrap();
        let outcome = &document["outcome"];
        assert_eq!(outcome["reason"], "malformed-number");
        assert_eq!(outcome["detail"]["scalar_index"], "0");
        assert_eq!(outcome["operation"], operation);
        let reached = &outcome["location"];
        assert_eq!(reached["origin"]["function"], "parse");
        if let Some(first) = &location {
            assert_eq!(first, reached);
        }
        location = Some(reached.clone());
    }
}

/// FR-100-AC-11 (TC-786 steps 2 and 3): each `run` exit status is FR-285's
/// exit code of the outcome's category, and `fsl_replay::spine::run` over
/// the same input reports a category whose exit code equals the command's:
/// `invalid_runtime_input` 20 (an integer for the record parameter `p` included).
/// The 21 of FR-650-AC-6 is the unit test of
/// `run_value::Forms` over types with no run value form.
#[test]
#[trace("TC-786", "FR-100-AC-11")]
fn tc_786_run_exit_statuses_come_from_the_exit_function() {
    use fsl_replay::spine::{Call, CallArgument};
    let program = std::fs::read(RUN_FIXTURE).unwrap();
    for (function, parameter, value, expected) in [
        ("flag", Some("b"), 2_i64, 20),
        ("id", Some("x"), 12_i64, 20),
        ("corner", Some("p"), 0_i64, 20),
    ] {
        let arguments: Vec<CallArgument> = parameter
            .map(|parameter| CallArgument {
                parameter: parameter.to_owned(),
                value: filament_exact::Value::Integer(
                    fsl_replay_base::test_support::fixture_integer_value(i128::from(value)),
                ),
            })
            .into_iter()
            .collect();
        let mut request = call(
            function,
            Value::Array(
                arguments
                    .iter()
                    .map(|argument| json!({"parameter": argument.parameter, "value": {"type": "integer", "value": value.to_string()}}))
                    .collect(),
            ),
        );
        let directory = tempfile::tempdir().unwrap();
        spine_run_request(directory.path(), &program, request);
        let output = run(directory.path());
        assert_eq!(output.status.code(), Some(expected), "{function}");

        let direct = fsl_replay::spine::run(fsl_replay::RunRequest::new(
            fsl_replay::CompileUnit {
                source: fsl_foundation::SourceIdentity::new("agent-ix", "test:spine-run"),
                package_name: crate::TEST_PACKAGE_NAME.to_owned(),
                path: "program.native",
                bytes: &program,
            },
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &fsl_replay::spine::DependencyInput::default(),
            fsl_replay::spine::SpineLimits::default(),
            &Call::new(
                function.to_owned(),
                arguments,
                fsl_foundation::default_value_limits(),
                Default::default(),
            ),
            &fsl_semantics::model::object_environment::ObjectEnvironment::default(),
            &filament_exact::Cancel::new(),
        ))
        .map(|execution| execution.outcome);
        let category = match direct {
            Ok(outcome) => outcome.category(),
            Err(refusal) => refusal.category(),
        };
        assert_eq!(
            i32::from(category.exit_code()),
            expected,
            "{function}: {category}"
        );
    }
}

/// Environment member naming the request file the child process runs.
const CWD_CHILD_REQUEST: &str = "FSL_CWD_CHILD_REQUEST";

/// Child half of `run_outcome_is_independent_of_working_directory`: when the
/// parent sets the request path, run it from this process's working
/// directory and print the exit status and stdout. Without it, a no-op.
#[test]
fn cwd_child_runs_request() {
    if let Some(request) = std::env::var_os(CWD_CHILD_REQUEST) {
        let output = run_file(Path::new(&request));
        println!(
            "child-result {} {}",
            output.status.code().unwrap(),
            String::from_utf8(output.stdout).unwrap().trim_end()
        );
    }
}

/// Run `request` from `directory` in a fresh process and return the child's
/// result line.
fn run_from(directory: &Path, request: &str) -> String {
    run_child(directory, request, None)
}

/// Run `request` from `directory` in a fresh process whose libtest thread
/// count is `threads` (the parent's own count is never inherited), and return
/// the child's result line.
///
/// QSL-2276: a single-threaded libtest writes `test <name> ... ` before the
/// test body runs, so under `--nocapture` the body's `child-result` text can
/// share that line. The marker is found anywhere in a line.
fn run_child(directory: &Path, request: &str, threads: Option<&str>) -> String {
    let mut command = std::process::Command::new(std::env::current_exe().unwrap());
    command
        .args([
            "--exact",
            "spine_run::cwd_child_runs_request",
            "--nocapture",
        ])
        .env_remove("RUST_TEST_THREADS")
        .env(CWD_CHILD_REQUEST, request)
        .current_dir(directory);
    if let Some(threads) = threads {
        command.env("RUST_TEST_THREADS", threads);
    }
    let output = command.output().unwrap();
    assert!(output.status.success(), "{output:?}");
    String::from_utf8_lossy(&output.stdout)
        .lines()
        .find_map(|line| {
            line.find("child-result ")
                .map(|start| line[start..].to_owned())
        })
        .unwrap_or_else(|| panic!("no child result: {output:?}"))
}

/// QSL-2276 regression: the child result is read whether the child's libtest
/// runs on one thread (the full gate's `RUST_TEST_THREADS=1`) or the default
/// count, and both reads agree.
#[test]
#[trace("TC-104", "FR-026-AC-5")]
fn child_result_is_read_under_single_threaded_libtest() {
    let directory = tempfile::tempdir().unwrap();
    let program = std::fs::read(SEVEN_FIXTURE).unwrap();
    spine_run_request(directory.path(), &program, call("seven", json!([])));
    let single = run_child(directory.path(), "request.json", Some("1"));
    assert!(single.starts_with("child-result 0 "), "{single}");
    assert!(
        single.contains("\"type\":\"integer\",\"value\":\"7\""),
        "{single}"
    );
    assert_eq!(run_child(directory.path(), "request.json", None), single);
}

/// FR-026-AC-5: one request file given by its relative, parent-relative and
/// absolute path from three working directories returns equal outcomes, its
/// relative program path resolving against the request's directory, and an
/// absolute program path as written.
#[test]
#[trace("TC-104", "FR-026-AC-5")]
fn run_outcome_is_independent_of_working_directory() {
    let root = tempfile::tempdir().unwrap();
    let request_directory = root.path().join("req");
    let other_directory = root.path().join("other");
    std::fs::create_dir(&request_directory).unwrap();
    std::fs::create_dir(&other_directory).unwrap();
    let program = std::fs::read(SEVEN_FIXTURE).unwrap();
    spine_run_request(&request_directory, &program, call("seven", json!([])));

    let absolute_program = root.path().join("absolute.native");
    std::fs::write(&absolute_program, &program).unwrap();
    let mut source = program_source();
    source["file"] = json!(absolute_program.to_str().unwrap());
    let absolute_request = json!({"format":"native-run/1","request":{
        "models":[], "program":{"source":source}, "call":call("seven", json!([]))}});
    std::fs::write(
        request_directory.join("absolute.json"),
        serde_json::to_vec(&absolute_request).unwrap(),
    )
    .unwrap();

    for name in ["request.json", "absolute.json"] {
        let absolute = request_directory.join(name);
        let from_request_directory = run_from(&request_directory, name);
        assert!(
            from_request_directory.starts_with("child-result 0 "),
            "{from_request_directory}"
        );
        assert!(from_request_directory.contains("\"type\":\"integer\",\"value\":\"7\""));
        assert_eq!(
            run_from(root.path(), &format!("req/{name}")),
            from_request_directory
        );
        assert_eq!(
            run_from(&other_directory, &format!("../req/{name}")),
            from_request_directory
        );
        assert_eq!(
            run_from(&other_directory, absolute.to_str().unwrap()),
            from_request_directory
        );
    }
}

/// NFR-130: a unit whose `d` recurses `n` frames deep, each frame holding
/// one frame occurrence and one argument occurrence.
const RECURSION: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.value.complete/v1\";\n\
     function d using v(n: Int[0, 1000000]): Integer pure decreases(n) { if n > 0 then d(n - 1) else 0 }\n";

/// Run `d(n)` with the call members `members` added, returning the exit code,
/// stdout and stderr as JSON (`Value::Null` when empty).
fn run_recursion(n: i64, members: Value) -> (Option<i32>, Value, Value) {
    let directory = tempfile::tempdir().unwrap();
    let mut request = call(
        "d",
        json!([{"parameter": "n", "value": {"type": "integer", "value": n.to_string()}}]),
    );
    for (member, value) in members.as_object().expect("an object") {
        request[member] = value.clone();
    }
    spine_run_request(directory.path(), RECURSION.as_bytes(), request);
    let output = run(directory.path());
    let parse = |bytes: &[u8]| serde_json::from_slice(bytes).unwrap_or(Value::Null);
    (
        output.status.code(),
        parse(&output.stdout),
        parse(&output.stderr),
    )
}

const ZERO: &str = "0";

/// NFR-130-AC-3 (TC-2164): the default live-occurrence limit stops a
/// million-frame recursion; raising the limit lets it finish.
#[trace("TC-2164", "NFR-130-AC-3")]
#[test]
fn native_run_live_occurrence_limit_stops_deep_recursion() {
    let (code, document, stderr) = run_recursion(1_000_000, json!({}));
    assert_eq!(code, Some(22), "{stderr}");
    assert_eq!(
        document["outcome"],
        json!({
            "kind": "incomplete", "limit": "live-frames", "value": "1048576",
            "setting": "evaluation.live_occurrences"
        })
    );
    // Each storage owner has its own limit (NFR-130-AC-1): a million live
    // frames also need more than the default builder and pending bytes.
    let (code, document, stderr) = run_recursion(
        1_000_000,
        json!({
            "evaluation": {"live_occurrences": 4_000_000},
            "bounds": {"builder_bytes": 4_294_967_296_u64, "pending_bytes": 4_294_967_296_u64},
        }),
    );
    assert_eq!(code, Some(0), "{document} {stderr}");
    assert_eq!(
        document["outcome"],
        json!({"kind": "completed", "value": {"type": "integer", "value": ZERO}})
    );
}

/// NFR-130-AC-4 (TC-2165): a shallow recursion completes under the defaults,
/// zero is a real limit, and a malformed `call.evaluation` refuses.
#[trace("TC-2165", "NFR-130-AC-4")]
#[test]
fn native_run_live_occurrence_limit_defaults_and_refusals() {
    let (code, document, stderr) = run_recursion(1000, json!({}));
    assert_eq!(code, Some(0), "{stderr}");
    assert_eq!(
        document["outcome"],
        json!({"kind": "completed", "value": {"type": "integer", "value": ZERO}})
    );
    let (code, document, _) = run_recursion(1000, json!({"evaluation": {"live_occurrences": 0}}));
    assert_eq!(code, Some(22));
    assert_eq!(
        document["outcome"],
        json!({
            "kind": "incomplete", "limit": "live-frames", "value": "0",
            "setting": "evaluation.live_occurrences"
        })
    );
}

/// NFR-130-AC-4 (TC-2165) refusals: a `call.evaluation` whose
/// `live_occurrences` is `-1`, `1.5` or `"x"`, or which holds an unknown
/// member, refuses `invalid-request` at stage `request`, exit 20, naming the
/// member.
#[trace("TC-2165", "NFR-130-AC-4")]
#[test]
fn native_run_live_occurrence_limit_malformed_refuses() {
    for (evaluation, member) in [
        (json!({"live_occurrences": -1}), "live_occurrences"),
        (json!({"live_occurrences": 1.5}), "live_occurrences"),
        (json!({"live_occurrences": "x"}), "live_occurrences"),
        (json!({"live_occurrences": 1, "depth": 1}), "depth"),
    ] {
        let (code, document, failure) = run_recursion(1, json!({"evaluation": evaluation}));
        assert_eq!(code, Some(20), "{evaluation}: {failure}");
        assert_eq!(document, Value::Null, "{evaluation}");
        assert_eq!(
            failure["code"], "invalid-request",
            "{evaluation}: {failure}"
        );
        assert_eq!(failure["stage"], "request", "{evaluation}: {failure}");
        assert!(
            failure.to_string().contains(member),
            "{evaluation}: {failure} names no `{member}`"
        );
    }
}

/// NFR-130-AC-4 request-boundary slice: omitted settings use the request
/// default, and zero is accepted as an explicit limit value before execution.
#[trace("TC-2165", "NFR-130-AC-4")]
#[test]
fn native_run_live_occurrence_limit_default_and_zero_are_accepted() {
    let (code, document, stderr) = run_recursion(1000, json!({}));
    assert_eq!(code, Some(0), "{stderr}");
    assert_eq!(
        document["outcome"],
        json!({"kind": "completed", "value": {"type": "integer", "value": ZERO}})
    );

    let directory = tempfile::tempdir().unwrap();
    let mut selected = call(
        "d",
        json!([{"parameter": "n", "value": {"type": "integer", "value": "1"}}]),
    );
    selected["evaluation"] = json!({"live_occurrences": 0});
    spine_run_request(directory.path(), RECURSION.as_bytes(), selected);
    let prepared = fsl_command::command::prepare_run(&fsl_command::command::RunRequest {
        limits: fsl_command::command::RunLimits::default(),
        ..fsl_command::command::RunRequest::new(
            &directory.path().join("request.json"),
            &mut crate::negotiation::Fr290,
        )
    });
    assert!(prepared.is_ok());
}
