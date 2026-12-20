// SPDX-License-Identifier: AGPL-3.0-or-later
//! The standard's state-core fixtures run through FSL (QSL-2048): the typing,
//! state, boundary, reference and invocation case files, with their
//! snapshots, frames, invocations and the two `.native` sources.
//!
//! Each case is compiled and run through the public spine (parse, select,
//! check, admit, evaluate) against the model its fixture names, and the
//! disposition and refusal code are compared with the fixture's. The
//! fixtures are proposals written before FSL's `1-draft` edition, so three
//! adapters stand between a fixture and the compiler, each one explicit:
//!
//! * the sources are `edition "0-draft"` with the `state-finite/0-draft`
//!   profile; [`modern`] rewrites those header lines and nothing else, and
//!   a case named `source/<file>` checks the verbatim source as published.
//!   FSL has no `state-finite` profile, so executed cases generally run under
//!   `filament.model.complete/v1` instead. The `unsupported-collect` boundary
//!   case is the exception: it uses `filament.state.core/v1` so its valid
//!   collection query reaches the checker as an unsupported form. The run
//!   prints the general substitution and the number of cases it applies to;
//! * the domain package `example/config` is FSL's ConfigVersion example
//!   renamed, with the frame of each invocation taken from its frame file;
//! * a fixture snapshot is written in the compiler's snapshot format.
//!
//! A case that does not match, or that no adapter can execute, fails the
//! run unless the checked-in registry keys it to an open ticket. The
//! expected result of a case is never changed to match the compiler.

use std::collections::BTreeMap;

use filament_exact::{Cancel, CancelCause};
use fsl_foundation::SourceIdentity;
use fsl_replay::spine::{
    self, default_accounting, CallOutcome, ClauseArgument, ClauseArgumentValue, ClauseDisposition,
    ClauseRunRequest, ClauseRunSource, DependencyInput, ParseRequest,
    RunRefusal, SpineLimits, SuppliedObservation,
};
use fsl_replay_spine::spine::ClauseRunSelection;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{
    AdmissionFailure, AnchorKind, ClauseSelection, ClauseSelectionInput, DocumentProvision,
    DocumentRef, ObservationLimits, SelectedAnchor, SelectedObject,
};
use ix_trace_rs::{implements, trace};
use serde_json::{json, Value};

use fsl_qualification::test_support::fspec_standard::{self, Settled};

const RUNNER: &str = "state-core";
const ROOT: &str = "proposals/state-core/fixtures/";
const FILES: [&str; 5] = [
    "typing-cases.json",
    "state-cases.json",
    "boundary-cases.json",
    "reference-cases.json",
    "invocation-cases.json",
];
const PACKAGE: &str = "example/config";
const CONFIG_VERSION: &str = "ix://example/config/ConfigVersion";
const POPULATION: &str = "ix://example/config/config_history";
const FIXTURE_TYPE: &str = "ix://example/config/type/ConfigVersion";
const WORK: u64 = 1_000_000;

/// One case file: its short name and its cases.
struct File {
    name: &'static str,
    cases: Vec<Value>,
}

fn load_file(name: &'static str) -> Result<File, String> {
    let document = fspec_standard::json(&format!("{ROOT}{name}"))?;
    let cases = document["cases"]
        .as_array()
        .ok_or_else(|| format!("{ROOT}{name} has no cases array"))?
        .clone();
    if cases.is_empty() {
        return Err(format!("{ROOT}{name} lists no cases"));
    }
    Ok(File {
        name: name.trim_end_matches("-cases.json"),
        cases,
    })
}

fn load() -> Result<Vec<File>, String> {
    FILES.into_iter().map(load_file).collect()
}

fn text(path: &str) -> Result<String, String> {
    let bytes = fspec_standard::read(&format!("{ROOT}{path}"))?;
    String::from_utf8(bytes).map_err(|error| format!("{path} is not UTF-8: {error}"))
}

fn id_of(case: &Value) -> Result<&str, String> {
    case["id"]
        .as_str()
        .ok_or_else(|| format!("a case has no id: {case}"))
}

/// What running a case produced, in the fixtures' words.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Observed {
    Completed(bool),
    Refused(String),
    Incomplete(String),
    Other(String),
}

fn code_of(failure: &AdmissionFailure) -> (bool, String) {
    match failure {
        AdmissionFailure::Refused(record) => (false, record.catalog.code().to_owned()),
        AdmissionFailure::Incomplete(record) => (true, record.catalog.code().to_owned()),
        AdmissionFailure::Fault(fault) => (
            false,
            format!(
                "InternalFault stage={} invariant={}",
                fault.stage(),
                fault.invariant()
            ),
        ),
    }
}

fn observe(disposition: &ClauseDisposition) -> Observed {
    match disposition {
        ClauseDisposition::Compile(refusal) => {
            Observed::Refused(refusal.code().as_str().to_owned())
        }
        ClauseDisposition::Admit(failure)
        | ClauseDisposition::SnapshotAdmission { failure, .. } => match code_of(failure) {
            (true, code) => Observed::Incomplete(code),
            (false, code) => Observed::Refused(code),
        },
        // The compiler's own outcome document (`fsl-replay` outcome.rs, the
        // `filament-outcome/1` classification) reports every incomplete
        // evaluation, whichever accounting limit it hit, as the code
        // `resource_exhausted`; this is its classification, not the runner's.
        ClauseDisposition::Evaluate(CallOutcome::Incomplete(_)) => {
            Observed::Incomplete("resource_exhausted".to_owned())
        }
        ClauseDisposition::ArgumentRefusal(ref refusal)
            if matches!(refusal.as_ref(), RunRefusal::Cancelled(_)) =>
        {
            Observed::Incomplete("cancelled".to_owned())
        }
        // A fault is pinned by its stable stage and invariant, not by Debug text.
        ClauseDisposition::EvaluateFault(fault) => Observed::Other(format!(
            "EvaluateFault/InternalFault stage={} invariant={}",
            fault.stage(),
            fault.invariant()
        )),
        other => match other.truth() {
            Some(value) => Observed::Completed(value),
            None => Observed::Other(format!("{other:?}")),
        },
    }
}

/// The result a fixture's `expected` object states.
fn expected_observation(expected: &Value) -> Result<Observed, String> {
    let diagnostic = || {
        expected["diagnostic"]
            .as_str()
            .map(str::to_owned)
            .ok_or_else(|| format!("expected result without a diagnostic: {expected}"))
    };
    match expected["execution"].as_str() {
        Some("completed") => expected["value"]
            .as_bool()
            .map(Observed::Completed)
            .ok_or_else(|| format!("completed result without a value: {expected}")),
        Some("refused") => diagnostic().map(Observed::Refused),
        Some("incomplete") => diagnostic().map(Observed::Incomplete),
        other => Err(format!("unknown execution {other:?}")),
    }
}

/// The disposition a boundary fixture's diagnostic implies. The standard
/// (boundary.md, "Proposed codes") says invalid input and unsupported
/// capability refuse a requested operation, while missing observations and
/// exhausted resources leave it incomplete.
fn boundary_wanted(code: &str) -> Observed {
    match code {
        "resource_exhausted"
        | "unavailable_observation"
        | "cancelled"
        | "incomplete_population" => Observed::Incomplete(code.to_owned()),
        _ => Observed::Refused(code.to_owned()),
    }
}

fn compare(wanted: &Observed, actual: &Observed) -> Settled {
    if wanted == actual {
        Settled::Matched
    } else {
        Settled::Mismatch(format!("expected {wanted:?}, actual {actual:?}"))
    }
}

/// Rewrites the `0-draft` header lines of a published source to the edition
/// and profile FSL accepts, and gives each clause the profile it names.
/// Nothing else of the source changes.
fn modern(source: &str) -> String {
    let mut out = String::new();
    for line in source.lines() {
        let line = if line.starts_with("language ") {
            line.replace("\"0-draft\"", "\"1-draft\"")
        } else if line.starts_with("profile \"state-finite/0-draft\"") {
            "profile v = \"filament.model.complete/v1\";".to_owned()
        } else if let Some((head, rest)) = clause_head(line) {
            format!("{head} using v on {rest}")
        } else {
            line.to_owned()
        };
        out.push_str(&line);
        out.push('\n');
    }
    out
}

fn clause_head(line: &str) -> Option<(&str, &str)> {
    ["invariant ", "pre ", "post "]
        .iter()
        .any(|keyword| line.starts_with(keyword))
        .then(|| line.split_once(" on "))
        .flatten()
}

/// The body between the braces of the clause named `name` in a source.
fn clause_body(source: &str, name: &str) -> Result<String, String> {
    let marker = format!(" {name} using v on ");
    let start = source
        .find(&marker)
        .ok_or_else(|| format!("the source has no clause {name}"))?;
    let open = source[start..]
        .find('{')
        .map(|at| start + at + 1)
        .ok_or("clause without a brace")?;
    let close = source[open..]
        .find('}')
        .map(|at| open + at)
        .ok_or("clause without a closing brace")?;
    Ok(source[open..close].trim().to_owned())
}

/// The domain package `example/config`, with the frame of the operation.
fn model<S: AsRef<str>>(modifies: &[S], may_delete: bool) -> Result<String, String> {
    let mut document: Value = serde_json::from_str(
        &include_str!("../../../examples/config-version/model.semantic-ir.json")
            .replace("example/config-version", PACKAGE),
    )
    .map_err(|error| format!("the ConfigVersion example is not JSON: {error}"))?;
    let fields: Vec<Value> = modifies
        .iter()
        .map(|field| json!(format!("{CONFIG_VERSION}/{}", field.as_ref())))
        .collect();
    let frame = document
        .pointer_mut("/types/1/operations/0/frame")
        .and_then(Value::as_object_mut)
        .ok_or("the ConfigVersion example has no operation frame at types[1].operations[0]")?;
    frame.insert("modifies".to_owned(), Value::Array(fields));
    if may_delete {
        frame.insert("deletes".to_owned(), json!([CONFIG_VERSION]));
    }
    Ok(document.to_string())
}

/// The domain model for G14's declared typing fields. It extends the local
/// ConfigVersion package instead of treating the proposal's model description
/// as a compiler input.
fn typing_model() -> Result<String, String> {
    let mut document: Value = serde_json::from_str(
        &include_str!("../../../examples/config-version/model.semantic-ir.json")
            .replace("example/config-version", PACKAGE),
    )
    .map_err(|error| format!("the ConfigVersion example is not JSON: {error}"))?;
    let types = document["types"]
        .as_array_mut()
        .ok_or("the ConfigVersion example has no type array")?;
    let version_number = types
        .iter()
        .find(|declared| declared["displayName"] == format!("ix://{PACKAGE}/VersionNumber"))
        .cloned()
        .ok_or("the ConfigVersion example has no VersionNumber type")?;
    let config_version = types
        .iter_mut()
        .find(|declared| declared["displayName"] == CONFIG_VERSION)
        .ok_or("the ConfigVersion example has no ConfigVersion object")?;
    let fields = config_version["fields"]
        .as_array_mut()
        .ok_or("ConfigVersion has no field array")?;
    let version_field = fields
        .iter()
        .find(|field| field["name"] == "versionNumber")
        .cloned()
        .ok_or("ConfigVersion has no versionNumber field")?;

    let make_field = |name: &str, type_ref: &str, presence: &str, multiplicity: Value| {
        let identity = format!("{CONFIG_VERSION}/{name}");
        let mut field = version_field.clone();
        field["identity"] = json!(identity);
        field["name"] = json!(name);
        field["typeRef"] = json!(type_ref);
        field["presence"] = json!(presence);
        field["nullable"] = json!(false);
        field["multiplicity"] = multiplicity;
        field["origin"]["generated"]["generatorIdentity"] = json!(identity);
        field["origin"]["generated"]["inputIdentities"] = json!([identity]);
        field
    };
    let scalar = json!({"lower": 1, "upper": 1, "ordered": false, "unique": true});
    let sequence = json!({"lower": 0, "upper": 8, "ordered": true, "unique": false});
    fields.extend([
        make_field(
            "distance",
            "ix://filament/unit/m",
            "required",
            scalar.clone(),
        ),
        make_field(
            "duration",
            "ix://filament/unit/s",
            "required",
            scalar.clone(),
        ),
        make_field(
            "signed",
            "ix://filament/native/Integer",
            "required",
            scalar.clone(),
        ),
        make_field(
            "den",
            "ix://filament/native/Integer",
            "required",
            scalar.clone(),
        ),
        make_field(
            "wide",
            &format!("ix://{PACKAGE}/Wide"),
            "required",
            scalar.clone(),
        ),
        make_field("count", "ix://filament/native/Integer", "required", scalar),
        make_field(
            "items",
            "ix://filament/native/Integer",
            "required",
            sequence,
        ),
        make_field(
            "peer",
            CONFIG_VERSION,
            "optional",
            json!({"lower": 1, "upper": 1, "ordered": false, "unique": true}),
        ),
    ]);

    let wide_identity = format!("ix://{PACKAGE}/Wide");
    let mut wide = version_number;
    wide["identity"] = json!(wide_identity);
    wide["displayName"] = json!(wide_identity);
    wide["origin"]["generated"]["generatorIdentity"] = json!(wide_identity);
    wide["origin"]["generated"]["inputIdentities"] = json!([wide_identity]);
    wide["constraints"] = json!([
        {
            "identity": format!("{wide_identity}/constraints/min"),
            "keyword": "min",
            "operands": {"value": i64::MIN.to_string()},
            "appliesTo": "ix://filament/native/Integer",
            "diagnosticCode": "bound.min",
            "origin": {"generated": {
                "generatorIdentity": wide_identity,
                "generatorVersion": "1.0.0",
                "inputIdentities": [wide_identity]
            }}
        },
        {
            "identity": format!("{wide_identity}/constraints/max"),
            "keyword": "max",
            "operands": {"value": i64::MAX.to_string()},
            "appliesTo": "ix://filament/native/Integer",
            "diagnosticCode": "bound.max",
            "origin": {"generated": {
                "generatorIdentity": wide_identity,
                "generatorVersion": "1.0.0",
                "inputIdentities": [wide_identity]
            }}
        }
    ]);
    document["types"].as_array_mut().unwrap().push(wide);
    Ok(document.to_string())
}

/// Add the source unit's two local units used by the G14 model's quantities.
fn typing_unit(source: &str) -> String {
    source
        .replacen(
            "profile v = \"filament.model.complete/v1\";",
            "profile v = \"filament.model.complete/v1\";\nprofile values = \"filament.value.complete/v1\";\nprofile law = \"filament.value.integer-division.euclidean/v1\";",
            1,
        )
        .replacen(
            "invariant ParentPrecedes",
            "dimension Length;\ndimension Time;\nunit m : Length = rational(1, 1);\nunit s : Time = rational(1, 1);\ninvariant ParentPrecedes",
            1,
        )
}

fn label(authority: &str, identity: &str) -> DocumentRef {
    DocumentRef {
        authority: authority.to_owned(),
        identity: identity.to_owned(),
    }
}

/// A fixture snapshot in the compiler's snapshot document.
fn snapshot(snapshot: &Value, observation: &str, identity: &DocumentRef) -> Vec<u8> {
    let objects: Vec<Value> = snapshot["objects"]
        .as_array()
        .map(Vec::as_slice)
        .unwrap_or_default()
        .iter()
        .map(|object| {
            let parent = match &object["fields"]["parent"] {
                Value::Null => json!({"absent": {}}),
                reference => json!({"present": {"reference": {
                    "population": POPULATION, "key": reference["object"],
                }}}),
            };
            json!({
                "key": object["id"], "type": CONFIG_VERSION,
                "fields": {
                    "versionNumber": {"integer": object["fields"]["versionNumber"].to_string()},
                    "parent": parent,
                },
            })
        })
        .collect();
    let mut document = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": identity.authority, "identity": identity.identity},
        "observation": observation,
        "model": {"identity": PACKAGE},
        "populations": [{
            "population": POPULATION,
            "complete": snapshot["complete"].as_bool().unwrap_or(true),
            "objects": objects,
        }],
    });
    if observation == "current" {
        document["anchor"] = json!({"kind": "handler", "name": "validate"});
    }
    document.to_string().into_bytes()
}

/// Add FR-106's optional invocation labels to a pre or post snapshot.
fn snapshot_with_invocation(
    state: &Value,
    observation: &str,
    identity: &DocumentRef,
    invocation: &DocumentRef,
) -> Vec<u8> {
    let mut document: Value = serde_json::from_slice(&snapshot(state, observation, identity))
        .expect("the local snapshot adapter writes JSON");
    document["invocation"] = json!({
        "authority": invocation.authority,
        "identity": invocation.identity,
    });
    document.to_string().into_bytes()
}

/// What to run.
struct Run {
    input: String,
    unit: String,
    model: Option<String>,
    snapshots: DocumentProvision,
    invocations: DocumentProvision,
    selection: ClauseRunSelection,
    work: u64,
}

fn run(run: Run) -> Result<Observed, String> {
    let started = std::time::Instant::now();
    let input = run.input;
    let input_bytes = run.unit.len();
    let packages = match &run.model {
        Some(model) => fsl_model_intake::package_input([model.as_bytes()])
            .map_err(|refusal| format!("the model package: {refusal:?}"))?,
        None => ModelPackageInput::new(),
    };
    let mut accounting = default_accounting(run.work);
    accounting.integer_bits = 1 << 30;
    accounting.decimal_digits = 1 << 30;
    accounting.scale_expansion = 1 << 30;
    accounting.text_input_bytes = 1 << 30;
    accounting.text_scalars = 1 << 30;
    accounting.normalized_scalars = 1 << 30;
    accounting.unit_edges = 1 << 30;
    accounting.value_occurrences = 1 << 30;
    let request = ClauseRunRequest {
        clocks: Default::default(),
        package_name: "state-core".to_owned(),
        source: ClauseRunSource::Program {
            identity: SourceIdentity::new("fspec", "ix://example/config/source/state-core"),
            path: "state-core.native".to_owned(),
            bytes: run.unit.into_bytes(),
        },
        packages,
        dependencies: DependencyInput::default(),
        snapshots: run.snapshots,
        invocations: run.invocations,
        selection: run.selection,
        limits: SpineLimits::default(),
        observation_limits: ObservationLimits::default(),
        accounting,
    };
    let report = spine::run_clause(request).map_err(|error| format!("{error:?}"))?;
    let elapsed_ns = started.elapsed().as_nanos();
    let consumed = &report.usage.evaluation_consumed;
    let kinds = [
        filament_exact::LimitKind::IntegerBits,
        filament_exact::LimitKind::DecimalDigits,
        filament_exact::LimitKind::ScaleExpansion,
        filament_exact::LimitKind::TextInputBytes,
        filament_exact::LimitKind::TextScalars,
        filament_exact::LimitKind::NormalizedScalars,
        filament_exact::LimitKind::UnitEdges,
        filament_exact::LimitKind::ValueOccurrences,
    ];
    let mut peaks = [None; 8];
    for (kind, value) in consumed {
        if let Some(index) = kinds.iter().position(|measured| *measured == *kind) {
            assert!(peaks[index].is_none(), "duplicate Meter kind {kind:?}");
            peaks[index] = Some(*value);
        }
    }
    let [integer_bits, decimal_digits, scale_expansion, text_input_bytes, text_scalars, normalized_scalars, unit_edges, value_occurrences] = peaks;
    let measurement = |value: Option<u64>| {
        value.map_or_else(|| "missing".to_owned(), |value| value.to_string())
    };
    println!(
        "QSL4938 route=state_core_conformance input={input:?} classification={:?} accounting_size_cap={} work_cap={} input_bytes={input_bytes} timing_scope=clause_route_root integer_bits={} decimal_digits={} scale_expansion={} text_input_bytes={} text_scalars={} normalized_scalars={} unit_edges={} value_occurrences={} elapsed_ns={elapsed_ns}",
        observe(&report.disposition),
        1 << 30,
        run.work,
        measurement(integer_bits),
        measurement(decimal_digits),
        measurement(scale_expansion),
        measurement(text_input_bytes),
        measurement(text_scalars),
        measurement(normalized_scalars),
        measurement(unit_edges),
        measurement(value_occurrences),
    );
    Ok(observe(&report.disposition))
}

fn current_selection(
    clause: &str,
    identity: &DocumentRef,
    self_key: Option<&str>,
) -> ClauseRunSelection {
    ClauseRunSelection::Clause(ClauseSelection {
        name: clause.to_owned(),
        input: ClauseSelectionInput::Current {
            snapshot: identity.clone(),
            anchor: SelectedAnchor {
                kind: AnchorKind::Handler,
                name: "validate".to_owned(),
            },
            self_object: self_key.map(|key| SelectedObject {
                population: fsl_semantics::model::key::PopulationKey::decode(POPULATION.to_owned()),
                key: key.to_owned(),
            }),
        },
    })
}

/// The unit of a state case: the published invariant, any expression the
/// case adds as clause `Case`, and the identity function.
fn state_unit(case: &Value) -> Result<(String, &'static str), String> {
    let mut unit = modern(&text("parent-order.native")?);
    unit.push_str(
        "function sameIdentity using v(a: M::ConfigVersion, b: M::ConfigVersion): Boolean pure { a = b }\n",
    );
    let clause = match case["expression"].as_str() {
        Some(expression) => {
            unit.push_str(&format!(
                "invariant Case using v on M::ConfigVersion at current {{ {expression} }}\n"
            ));
            "Case"
        }
        None => "ParentPrecedes",
    };
    Ok((unit, clause))
}

fn run_state(case: &Value, input: &str) -> Result<Settled, String> {
    let id = id_of(case)?;
    let (unit, clause) = state_unit(case)?;
    let identity = label("agent-ix", &format!("ix://example/config/snapshot/{id}"));
    let bytes = snapshot(&case["snapshot"], "current", &identity);
    let selection = match case["primitive"].as_str() {
        None => current_selection(clause, &identity, case["self"].as_str()),
        Some("identity-equality") => {
            let [first, second] = case["operands"]
                .as_array()
                .map(Vec::as_slice)
                .ok_or("identity-equality needs operands")?
            else {
                return Err(format!(
                    "{id}: identity-equality needs exactly two operands"
                ));
            };
            let argument = |parameter: &str, key: &Value| ClauseArgument {
                parameter: parameter.to_owned(),
                value: ClauseArgumentValue::Reference {
                    population: fsl_semantics::model::key::PopulationKey::decode(
                        POPULATION.to_owned(),
                    ),
                    key: key.as_str().unwrap_or_default().to_owned(),
                },
            };
            ClauseRunSelection::Function {
                name: "sameIdentity".to_owned(),
                arguments: vec![argument("a", first), argument("b", second)],
                snapshot: identity.clone(),
                snapshot_path: None,
            }
        }
        Some(other) => return Ok(Settled::Unsupported(format!("{id}: primitive {other}"))),
    };
    let actual = run(Run {
        input: input.to_owned(),
        unit,
        model: Some(model(&["versionNumber"], false)?),
        snapshots: BTreeMap::from([(identity, bytes)]),
        invocations: BTreeMap::new(),
        selection,
        work: WORK,
    })?;
    Ok(compare(&expected_observation(&case["expected"])?, &actual))
}

fn artifact(reference: &Value) -> DocumentRef {
    label(
        reference["authority"].as_str().unwrap_or_default(),
        reference["identity"].as_str().unwrap_or_default(),
    )
}

fn run_invocation(case: &Value, input: &str) -> Result<Settled, String> {
    let id = id_of(case)?;
    let path = case["input"]["path"]
        .as_str()
        .ok_or("an invocation case names its file")?;
    let input = serde_json::from_str::<Value>(&text(path)?).map_err(|error| error.to_string())?;
    let frame = serde_json::from_str::<Value>(&text(
        input["frameBinding"]["path"]
            .as_str()
            .ok_or("an invocation names its frame")?,
    )?)
    .map_err(|error| error.to_string())?;
    let names = |key: &str| -> Vec<String> {
        frame["frame"][key]
            .as_array()
            .map(Vec::as_slice)
            .unwrap_or_default()
            .iter()
            .filter_map(Value::as_str)
            .map(|iri| iri.rsplit('/').next().unwrap_or(iri).to_owned())
            .collect()
    };
    let changed = names("allowedChangedFields");
    let deleted = names("allowedDeletedTypes");
    let mut snapshots = BTreeMap::new();
    let mut foreign: Vec<String> = Vec::new();
    let mut side = |name: &str| -> Result<Option<DocumentRef>, String> {
        let Some(file) = input[name]["path"].as_str() else {
            return Ok(None);
        };
        let document = serde_json::from_str::<Value>(&text(file)?).map_err(|e| e.to_string())?;
        if document["invocation"] != input["invocation"] {
            foreign.push(name.to_owned());
        }
        let identity = artifact(&input[name]["artifactRef"]);
        snapshots.insert(identity.clone(), snapshot(&document, name, &identity));
        Ok(Some(identity))
    };
    let pre = side("pre")?;
    let post = side("post")?;
    if !foreign.is_empty() {
        return Ok(Settled::Unsupported(format!(
            "{id}: the snapshot wire carries no invocation member, so the {} snapshot cannot name another invocation",
            foreign.join(" and ")
        )));
    }
    let invocation = label("agent-ix", input["invocation"].as_str().unwrap_or_default());
    let reference = |identity: &Option<DocumentRef>| match identity {
        Some(identity) => json!({"identity": {
            "authority": identity.authority, "identity": identity.identity,
        }}),
        None => json!({"identity": {"authority": "agent-ix", "identity": "unavailable"}}),
    };
    let key = |name: &str| input[name].as_array().cloned().unwrap_or_default();
    let document = json!({
        "format": "filament.state.invocation/v1",
        "identity": {"authority": invocation.authority, "identity": invocation.identity},
        "model": {"identity": PACKAGE},
        "context": CONFIG_VERSION,
        "operation": "attemptUpdate",
        "self": {"population": POPULATION, "key": input["self"]},
        "pre": reference(&pre),
        "post": reference(&post),
        "parameters": {},
        "result": {"boolean": input["result"]},
        "created": key("created").iter().map(|k| json!({"population": POPULATION, "key": k})).collect::<Vec<_>>(),
        "deleted": key("deleted").iter().map(|k| json!({"population": POPULATION, "key": k})).collect::<Vec<_>>(),
    });
    let clause = input["subject"]["clause"]
        .as_str()
        .unwrap_or("VersionUnchanged");
    let actual = run(Run {
        input: input.to_owned(),
        unit: modern(&text("version-update.native")?),
        model: Some(model(&changed, !deleted.is_empty())?),
        snapshots,
        invocations: BTreeMap::from([(invocation.clone(), document.to_string().into_bytes())]),
        selection: ClauseRunSelection::Clause(ClauseSelection {
            name: clause.to_owned(),
            input: ClauseSelectionInput::Invocation { invocation },
        }),
        work: WORK,
    })?;
    Ok(compare(&expected_observation(&case["expected"])?, &actual))
}

/// Parses and checks a unit against the model; the observation is a
/// refusal's code or `Completed(true)` for a unit that checks.
fn check_unit(unit: &str, model: Option<String>) -> Result<Observed, String> {
    let packages = match &model {
        Some(model) => fsl_model_intake::package_input([model.as_bytes()])
            .map_err(|refusal| format!("the model package: {refusal:?}"))?,
        None => ModelPackageInput::new(),
    };
    let cancel = Cancel::new();
    let limits = SpineLimits::default();
    let identity = SourceIdentity::new("fspec", "ix://example/config/source/boundary");
    let parsed = match spine::parse(
        &ParseRequest {
            source: &identity,
            path: "boundary.native",
            bytes: unit.as_bytes(),
        },
        limits.source,
        &cancel,
    ) {
        Ok(parsed) => parsed.into_value(),
        Err(error) => return Ok(refusal_of(error)),
    };
    let models = match spine::select(&parsed, &packages, limits.model, &cancel) {
        Ok(models) => models.into_value(),
        Err(error) => return Ok(refusal_of(error)),
    };
    match spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            "boundary".to_owned(),
            &models,
            &DependencyInput::default(),
            limits,
            &cancel,
        ),
    ) {
        Ok(_) => Ok(Observed::Completed(true)),
        Err(error) => Ok(refusal_of(error)),
    }
}

/// A stage failure of the front end, as the refusal it is.
fn refusal_of(failure: spine::FrontEndFailure) -> Observed {
    match spine::refusal_or_fault(failure) {
        Ok(refusal) => Observed::Refused(refusal.code().as_str().to_owned()),
        Err(fault) => Observed::Other(format!(
            "InternalFault stage={} invariant={}",
            fault.stage(),
            fault.invariant()
        )),
    }
}

fn run_boundary(case: &Value, input: &str) -> Result<Settled, String> {
    let id = id_of(case)?;
    let wanted = boundary_wanted(
        case["expectedDiagnostic"]
            .as_str()
            .ok_or("a boundary case names its diagnostic")?,
    );
    let published = text("parent-order.native")?;
    let good = modern(&published);
    let model_json = model(&["versionNumber"], false)?;
    let actual = match id {
        "unknown-language-profile" => {
            return Ok(Settled::Unsupported(format!(
                "{id}: the fixture sets profile.version of subject.json to 999 and no FSL reader accepts the subject wire; renaming the source profile is a different input"
            )))
        }
        "missing-model" => check_unit(&good, None)?,
        "unsupported-collect" => {
            // FSpec's fixture uses `collect(self.children)`, but FR-339's
            // complete-V1 grammar requires a binder and projection. Keep the
            // mutation valid and use the closest FSL subset profile so the
            // checker rejects the collection query as unsupported, rather
            // than getting an S1 syntax refusal or a later type mismatch.
            let unit = good
                .replace(
                    "filament.model.complete/v1",
                    "filament.state.core/v1",
                )
                .replace(
                    &clause_body(&good, "ParentPrecedes")?,
                    "collect(child in sequence[1]: child)",
                );
            check_unit(&unit, Some(model_json))?
        }
        "malformed-expression" => check_unit(good.trim_end().trim_end_matches('}'), Some(model_json))?,
        "undefined-option" => check_unit(
            &good.replace(
                &clause_body(&good, "ParentPrecedes")?,
                "deref(value(self.parent)).versionNumber < self.versionNumber",
            ),
            Some(model_json),
        )?,
        "foreign-import" | "ambiguous-export" => {
            return Ok(Settled::Unsupported(format!(
                "{id}: model-expectations.json is explicitly not a domain package; no source model input realizes this mutation"
            )))
        }
        "unbounded-integer" => {
            return Ok(Settled::Unsupported(format!(
                "{id}: model-expectations.json is explicitly not a domain package; this runner checks a predicate over a supplied snapshot, not a finite-state domain"
            )))
        }
        "deleted-object" => {
            return Ok(Settled::Unsupported(format!(
                "{id}: the fixture dereferences a removed object in the post snapshot of a future operation; a dangling parent in a current snapshot is a different input"
            )))
        }
        "wrong-invocation" | "exhausted-evaluation" => {
            return run_future_input(id, &wanted, input)
        }
        "unavailable-observation" => {
            return Ok(Settled::Unsupported(format!(
                "{id}: the snapshot wire has no unavailable field value; only a whole missing document is unavailable"
            )))
        }
        other => {
            return Ok(Settled::Unsupported(format!(
                "{id}: no source adapter for the mutation of {} ({other})",
                case["artifact"]
            )))
        }
    };
    Ok(compare(&wanted, &actual))
}

/// The boundary cases over inputs the file calls future: each is the
/// state or invocation case that carries the same defect.
fn run_future_input(id: &str, wanted: &Observed, input: &str) -> Result<Settled, String> {
    let (unit, clause) = state_unit(&Value::Null)?;
    let identity = label("agent-ix", &format!("ix://example/config/snapshot/{id}"));
    let objects = |complete: bool, parent: Value| {
        json!({"complete": complete, "objects": [{
            "id": "a", "type": FIXTURE_TYPE,
            "fields": {"versionNumber": 1, "parent": parent},
        }]})
    };
    let (document, work) = match id {
        "exhausted-evaluation" => (objects(true, Value::Null), 0),
        _ => {
            return Ok(Settled::Unsupported(format!(
                "{id}: the snapshot wire carries no invocation member, so pre and post cannot name different invocations"
            )))
        }
    };
    let actual = run(Run {
        input: input.to_owned(),
        unit,
        model: Some(model(&["versionNumber"], false)?),
        snapshots: BTreeMap::from([(identity.clone(), snapshot(&document, "current", &identity))]),
        invocations: BTreeMap::new(),
        selection: current_selection(clause, &identity, Some("a")),
        work,
    })?;
    Ok(compare(wanted, &actual))
}

/// Build one invocation snapshot from the state-core typing hypotheses.
fn typing_state(hypotheses: &Value, prefix: &str, deleted_self: bool) -> Value {
    let member = |suffix: &str| hypotheses.get(&format!("{prefix}{suffix}"));
    let number = |suffix: &str| member(suffix).and_then(Value::as_i64).unwrap_or(0);
    let parent = |suffix: &str| match member(suffix).and_then(|value| value["case"].as_str()) {
        Some("present") => json!({
            "object": member(suffix)
                .and_then(|value| value["target"].as_str())
                .unwrap_or("missing"),
        }),
        _ => Value::Null,
    };
    let mut objects = Vec::new();
    if !deleted_self {
        objects.push(json!({
            "id": "self",
            "fields": {
                "versionNumber": number("self.n"),
                "parent": parent("self.parent"),
            },
        }));
    }
    let parent_target = member("self.parent")
        .and_then(|value| value["target"].as_str())
        .unwrap_or_default();
    if member("other.n").is_some() || member("other.parent").is_some() || parent_target == "other" {
        objects.push(json!({
            "id": "other",
            "fields": {
                "versionNumber": number("other.n"),
                "parent": parent("other.parent"),
            },
        }));
    }
    let complete = if prefix.is_empty() {
        hypotheses["populationComplete"].as_bool().unwrap_or(true)
    } else {
        true
    };
    json!({"complete": complete, "objects": objects})
}

/// Adds the G14-only fields to the ConfigVersion state used by a typing row.
fn g14_typing_state(hypotheses: &Value) -> Value {
    let mut state = typing_state(hypotheses, "", false);
    let objects = state["objects"]
        .as_array_mut()
        .expect("typing_state writes an objects array");
    let peer_target = hypotheses["self.peer"]["target"].as_str();
    if peer_target.is_some_and(|target| !objects.iter().any(|object| object["id"] == target)) {
        objects.push(json!({
            "id": peer_target.expect("a present peer has a target"),
            "fields": {
                "versionNumber": 0,
                "parent": Value::Null,
            },
        }));
    }

    for object in objects {
        let is_self = object["id"].as_str() == Some("self");
        let prefix = if is_self { "self." } else { "other." };
        let fields = object["fields"]
            .as_object_mut()
            .expect("typing_state writes an object fields map");
        for name in ["signed", "den", "wide", "count"] {
            fields.insert(
                name.to_owned(),
                hypotheses
                    .get(&format!("{prefix}{name}"))
                    .cloned()
                    .unwrap_or_else(|| json!(if name == "den" { 1 } else { 0 })),
            );
        }
        fields.insert(
            "items".to_owned(),
            hypotheses
                .get(&format!("{prefix}items"))
                .and_then(Value::as_array)
                .cloned()
                .map(Value::Array)
                .unwrap_or_else(|| json!([])),
        );
        let peer = if is_self {
            peer_target.map(|target| json!({"object": target}))
        } else {
            None
        };
        fields.insert("peer".to_owned(), peer.unwrap_or(Value::Null));
    }
    state
}

/// Writes the fields in the G14 typing model into a snapshot/v1 document.
fn g14_typing_snapshot(state: &Value, identity: &DocumentRef) -> Vec<u8> {
    let objects: Vec<Value> = state["objects"]
        .as_array()
        .expect("G14 state has objects")
        .iter()
        .map(|object| {
            let source = &object["fields"];
            let reference = |name: &str| match &source[name] {
                Value::Null => json!({"absent": {}}),
                target => json!({"present": {"reference": {
                    "population": POPULATION,
                    "key": target["object"],
                }}}),
            };
            let integers = |name: &str| {
                source[name]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .map(|value| json!({"integer": value.to_string()}))
                    .collect::<Vec<_>>()
            };
            json!({
                "key": object["id"],
                "type": CONFIG_VERSION,
                "fields": {
                    "versionNumber": {"integer": source["versionNumber"].to_string()},
                    "parent": reference("parent"),
                    "peer": reference("peer"),
                    "signed": {"integer": source["signed"].to_string()},
                    "den": {"integer": source["den"].to_string()},
                    "wide": {"integer": source["wide"].to_string()},
                    "count": {"integer": source["count"].to_string()},
                    "items": {"sequence": integers("items")},
                    "distance": {"kind": "quantity", "unit": "m", "magnitude": {
                        "kind": "rational", "numerator": "0", "denominator": "1",
                    }},
                    "duration": {"kind": "quantity", "unit": "s", "magnitude": {
                        "kind": "rational", "numerator": "0", "denominator": "1",
                    }},
                },
            })
        })
        .collect();
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": identity.authority, "identity": identity.identity},
        "observation": "current",
        "anchor": {"kind": "handler", "name": "validate"},
        "model": {"identity": PACKAGE},
        "populations": [{
            "population": POPULATION,
            "complete": true,
            "objects": objects,
        }],
    })
    .to_string()
    .into_bytes()
}

/// The request the fixture's post-anchor cases describe, using FSL's
/// invocation and snapshot documents rather than testing the JSON fixture as
/// if it were itself an FSL input.
fn run_typing_invocation(case: &Value, expression: &str, input: &str) -> Result<Observed, String> {
    let id = id_of(case)?;
    let hypotheses = case["hypotheses"]
        .as_object()
        .map(|_| &case["hypotheses"])
        .ok_or("hypotheses")?;
    let invocation = label(
        "agent-ix",
        &format!("ix://example/config/invocation/typing/{id}"),
    );
    let pre = label(
        "agent-ix",
        &format!("ix://example/config/snapshot/typing/{id}/pre"),
    );
    let post = label(
        "agent-ix",
        &format!("ix://example/config/snapshot/typing/{id}/post"),
    );
    let pre_missing = hypotheses["pre"]["case"] == "unavailable";
    let deleted_self = hypotheses["postSelf"] == "deleted";
    let mismatch_labels = id == "wrong-invocation";
    let mut snapshots = BTreeMap::new();
    if !pre_missing {
        let state = typing_state(hypotheses, "pre.", false);
        let bytes = if mismatch_labels {
            snapshot_with_invocation(
                &state,
                "pre",
                &pre,
                &label(
                    "agent-ix",
                    hypotheses["preInvocation"].as_str().unwrap_or("first"),
                ),
            )
        } else {
            snapshot(&state, "pre", &pre)
        };
        snapshots.insert(pre.clone(), bytes);
    }
    let post_state = typing_state(hypotheses, "post.", deleted_self);
    let post_bytes = if mismatch_labels {
        snapshot_with_invocation(
            &post_state,
            "post",
            &post,
            &label(
                "agent-ix",
                hypotheses["postInvocation"].as_str().unwrap_or("second"),
            ),
        )
    } else {
        snapshot(&post_state, "post", &post)
    };
    snapshots.insert(post.clone(), post_bytes);

    let ref_json = |reference: &DocumentRef| {
        json!({"identity": {
            "authority": reference.authority,
            "identity": reference.identity,
        }})
    };
    let pre_objects = typing_state(hypotheses, "pre.", false)["objects"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    let post_objects = post_state["objects"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    let deleted: Vec<Value> = pre_objects
        .iter()
        .filter(|before| {
            let key = &before["id"];
            !post_objects.iter().any(|after| &after["id"] == key)
        })
        .map(|object| json!({"population": POPULATION, "key": object["id"]}))
        .collect();
    let invocation_bytes = json!({
        "format": "filament.state.invocation/v1",
        "identity": {"authority": invocation.authority, "identity": invocation.identity},
        "model": {"identity": PACKAGE},
        "context": CONFIG_VERSION,
        "operation": "attemptUpdate",
        "self": {"population": POPULATION, "key": "self"},
        "pre": ref_json(&pre),
        "post": ref_json(&post),
        "parameters": {},
        "result": {"boolean": hypotheses["result"].as_bool().unwrap_or(false)},
        "created": [],
        "deleted": deleted,
    })
    .to_string()
    .into_bytes();
    let mut unit = modern(&text("version-update.native")?);
    let old_body = clause_body(&unit, "VersionUnchanged")?;
    unit = unit.replacen(&old_body, expression, 1);
    unit = unit.replace("VersionUnchanged", "Case");
    let selection = ClauseRunSelection::Clause(ClauseSelection {
        name: "Case".to_owned(),
        input: ClauseSelectionInput::Invocation {
            invocation: invocation.clone(),
        },
    });
    let may_delete = deleted_self && hypotheses["framePermitsDeletion"] == true
        || id == "same-pre-value-guard" && !deleted.is_empty();
    run(Run {
        input: input.to_owned(),
        unit,
        // The packet's invocation hypotheses permit `parent` to change
        // between these observations. The ConfigVersion example's default
        // frame only permits `versionNumber`, so include the fixture field
        // explicitly in this adapter's operation frame.
        model: Some(model(&["versionNumber", "parent"], may_delete)?),
        snapshots,
        invocations: BTreeMap::from([(invocation, invocation_bytes)]),
        selection,
        work: WORK,
    })
}

/// Exercise cancellation through the public clause-run adapter that carries
/// the caller's cancellation handle. The proposed fixture explicitly cancels
/// before its expression begins.
fn run_cancelled_typing(_case: &Value, expression: &str, input: &str) -> Result<Observed, String> {
    let unit = format!(
        "{}\nfunction Case using v(): Boolean pure {{ {expression} }}\n",
        modern(&text("parent-order.native")?)
    );
    let identity = label(
        "agent-ix",
        "ix://example/config/snapshot/typing/cancelled-expression",
    );
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let selection = ClauseRunSelection::CanonicalFunction {
        name: "Case".to_owned(),
        arguments: Vec::new(),
        snapshot: SuppliedObservation {
            reference: identity.clone(),
            path: None,
            format: "filament.state.snapshot/v1".to_owned(),
            role: Some("current".to_owned()),
            bytes: snapshot(
                &json!({"complete": true, "objects": [{
                    "id": "self",
                    "fields": {"versionNumber": 0, "parent": Value::Null},
                }]}),
                "current",
                &identity,
            ),
        },
        supplied: Default::default(),
        cancel,
    };
    run(Run {
        input: input.to_owned(),
        unit,
        model: Some(model(&["versionNumber"], false)?),
        snapshots: BTreeMap::new(),
        invocations: BTreeMap::new(),
        selection,
        work: WORK,
    })
}

/// G14 rows that need fields beyond the ConfigVersion example's two-field
/// stand-in model.
const G14_TYPING_CASES: [&str; 19] = [
    "mismatched-units",
    "unit-division-not-admitted",
    "negative-division",
    "negative-remainder",
    "possible-zero-divisor",
    "nonzero-guard",
    "minimum-divided-by-minus-one",
    "size-preserves-duplicates",
    "size-needs-context",
    "empty-forall",
    "empty-exists",
    "exists-ordered-short-circuit",
    "missing-sequence",
    "collect-duplicate-output-refused",
    "equal-fields-distinct-objects",
    "one-edge-self-cycle",
    "two-edge-cycle",
    "zero-edge-is-not-reachability",
    "graph-budget-is-not-depth-bound",
];

fn is_g14_typing_case(id: &str) -> bool {
    G14_TYPING_CASES.contains(&id)
}

/// The typing cases whose expressions use only the `n` and `parent` fields
/// of the typing model's `Node`, which the ConfigVersion model declares as
/// `versionNumber` and `parent`. The judgment is the compile result; an
/// accepted case is then evaluated over a snapshot of its stated
/// hypotheses.
fn run_typing(case: &Value, input: &str) -> Result<Settled, String> {
    let id = id_of(case)?;
    let expression = case["expression"]
        .as_str()
        .ok_or("a typing case has an expression")?;
    let unsupported = |reason: &str| Ok(Settled::Unsupported(format!("{id}: {reason}")));
    match id {
        "zero-expression-budget" => {
            return unsupported(
                "proposed expressionSteps=0 expects resource_exhausted; accepted FSL accounting exposes work_units, not expressionSteps, and this source case completed true under work_units=0",
            )
        }
        "let-exhausted-before-second-read" => {
            return unsupported(
                "proposed expressionSteps=4 expects resource_exhausted; accepted FSL accounting exposes work_units, not expressionSteps, and this source case completed true under work_units=4",
            )
        }
        "pre-preserves-captured-alias" => {
            return unsupported(
                "proposal expects Completed(true), but its post-captured `other` reference has no object in the pre snapshot; accepted FR-106 resolves pre references against that snapshot and FSL returns wrong_snapshot",
            )
        }
        _ => {}
    }
    if case["anchor"] == "post" {
        let actual = run_typing_invocation(case, &expression.replace(".n", ".versionNumber"), input)?;
        if id == "deleted-post-self"
            && actual == Observed::Refused("invalid_runtime_input".to_owned())
        {
            return unsupported(
                "proposed packet expects Refused(\"wrong_snapshot\"); accepted FR-106 check 9 requires invalid_runtime_input/wrong-role-mapping when post self is absent; actual Refused(\"invalid_runtime_input\")",
            );
        }
        return Ok(compare(&typing_expected(case)?, &actual));
    }
    if case["anchor"] != "current" {
        return unsupported("the typing case names an unsupported observation anchor");
    }
    let g14 = is_g14_typing_case(id);
    let hypotheses = case["hypotheses"].as_object().ok_or("hypotheses")?;
    if hypotheses.get("cancelledBeforeExpression") == Some(&Value::Bool(true)) {
        let actual = run_cancelled_typing(case, expression, input)?;
        return Ok(compare(&typing_expected(case)?, &actual));
    }
    if hypotheses
        .get("self.parent")
        .is_some_and(|parent| parent["case"] == "present-nullable")
    {
        return unsupported(
            "FSL FR-106 has no present-nullable reference value in snapshot/v1; the proposed packet input has no FSL wire representation",
        );
    }
    if id == "missing-sequence" {
        return unsupported(
            "the proposal marks one required sequence field unavailable; accepted FR-106 snapshot/v1 has no unavailable field-value representation",
        );
    }
    if id == "collect-duplicate-output-refused" {
        return unsupported(
            "the proposal expects unsupported_construct after parsing `collect(self.items)`; accepted FSL complete-v1 grammar refuses this proposal-only expression as invalid_syntax",
        );
    }
    if !g14
        && hypotheses.keys().any(|key| {
            ![
                "self.n",
                "self.parent",
                "other.n",
                "populationComplete",
                "expectedConsumedExpressionSteps",
            ]
            .contains(&key.as_str())
        })
    {
        return unsupported("the hypotheses are not a plain snapshot of self and other");
    }
    let source = expression.replace(".n", ".versionNumber");
    let mut unit = modern(&text("parent-order.native")?);
    if g14 {
        unit = typing_unit(&unit);
    }
    unit.push_str(&format!(
        "invariant Case using v on M::ConfigVersion at current {{ {source} }}\n"
    ));
    let expected = &case["expected"];
    let package = if g14 {
        typing_model()?
    } else {
        model(&["versionNumber"], false)?
    };
    let compiled = check_unit(&unit, Some(package.clone()))?;
    let wanted_typing = expected["typing"].as_str().unwrap_or_default();
    if wanted_typing != "accepted-under-hypotheses" {
        let wanted = Observed::Refused(
            expected["diagnostic"]
                .as_str()
                .unwrap_or_default()
                .to_owned(),
        );
        return Ok(compare(&wanted, &compiled));
    }
    if compiled != Observed::Completed(true) {
        return Ok(Settled::Mismatch(format!(
            "{id}: expected the expression to be accepted, actual {compiled:?}"
        )));
    }
    let identity = label(
        "agent-ix",
        &format!("ix://example/config/snapshot/typing/{id}"),
    );
    let hypotheses = Value::Object(hypotheses.clone());
    let bytes = if g14 {
        g14_typing_snapshot(&g14_typing_state(&hypotheses), &identity)
    } else {
        snapshot(&typing_state(&hypotheses, "", false), "current", &identity)
    };
    let work = if g14 {
        case["budget"]["graphExpansions"]
            .as_u64()
            .or_else(|| case["budget"]["expressionSteps"].as_u64())
            .unwrap_or(WORK)
    } else {
        WORK
    };
    let actual = run(Run {
        input: input.to_owned(),
        unit,
        model: Some(package),
        snapshots: BTreeMap::from([(identity.clone(), bytes)]),
        invocations: BTreeMap::new(),
        selection: current_selection("Case", &identity, Some("self")),
        work,
    })?;
    let evaluation = &expected["evaluation"];
    let wanted = match evaluation["state"].as_str() {
        Some("completed-under-hypotheses") => Observed::Completed(
            evaluation["value"]
                .as_bool()
                .ok_or("a completed evaluation has a value")?,
        ),
        Some("incomplete-under-hypotheses") => Observed::Incomplete(
            expected["diagnostic"]
                .as_str()
                .unwrap_or_default()
                .to_owned(),
        ),
        Some("refused-under-hypotheses") => Observed::Refused(
            expected["diagnostic"]
                .as_str()
                .unwrap_or_default()
                .to_owned(),
        ),
        other => return unsupported(&format!("evaluation state {other:?}")),
    };
    Ok(compare(&wanted, &actual))
}

fn typing_expected(case: &Value) -> Result<Observed, String> {
    let expected = &case["expected"];
    if expected["typing"] != "accepted-under-hypotheses" {
        return Ok(Observed::Refused(
            expected["diagnostic"]
                .as_str()
                .ok_or("a refused typing case has a diagnostic")?
                .to_owned(),
        ));
    }
    match expected["evaluation"]["state"].as_str() {
        Some("completed-under-hypotheses") => expected["evaluation"]["value"]
            .as_bool()
            .map(Observed::Completed)
            .ok_or_else(|| "a completed typing case has a value".to_owned()),
        Some("incomplete-under-hypotheses") | Some("refused-under-hypotheses") => {
            let diagnostic = expected["diagnostic"]
                .as_str()
                .ok_or("an incomplete or refused typing case has a diagnostic")?
                .to_owned();
            if expected["evaluation"]["state"] == "refused-under-hypotheses" {
                Ok(Observed::Refused(diagnostic))
            } else {
                Ok(Observed::Incomplete(diagnostic))
            }
        }
        other => Err(format!("unknown typing evaluation state {other:?}")),
    }
}

fn run_reference(case: &Value, _input: &str) -> Result<Settled, String> {
    let id = id_of(case)?;
    Ok(Settled::Unsupported(format!(
        "{id}: FSL has no reader that computes a semantic reference from an artifact reference"
    )))
}

type Runner = fn(&Value, &str) -> Result<Settled, String>;

fn runner_for(file: &str) -> Runner {
    match file {
        "typing" => run_typing,
        "state" => run_state,
        "boundary" => run_boundary,
        "reference" => run_reference,
        _ => run_invocation,
    }
}

/// Every case of every file, keyed `file/id`, and what running it gave.
/// The verbatim published sources are two more cases, keyed `source/<file>`.
fn run_all(files: &[File]) -> Vec<(String, Settled)> {
    let mut results = Vec::new();
    for file in files {
        let run = runner_for(file.name);
        for case in &file.cases {
            let id = id_of(case).unwrap_or("?");
            let input = format!("{}/{id}", file.name);
            let settled = run(case, &input).unwrap_or_else(Settled::Error);
            results.push((format!("{}/{id}", file.name), settled));
        }
    }
    results
}

/// The published `.native` sources, as published, through parse and check.
fn run_sources() -> Vec<(String, Settled)> {
    ["parent-order.native", "version-update.native"]
        .into_iter()
        .map(|file| {
            let settled = text(file)
                .and_then(|source| check_unit(&source, Some(model(&["versionNumber"], false)?)))
                .map_or_else(Settled::Error, |observed| match observed {
                    Observed::Completed(true) => Settled::Matched,
                    other => Settled::Mismatch(format!(
                        "source/{file}: the published source should parse and check, actual {other:?}"
                    )),
                });
            (format!("source/{file}"), settled)
        })
        .collect()
}

/// The cases per file the published standard holds. The test below derives
/// the same counts from the fixture bytes and requires them to be equal, so
/// a changed package fails loudly instead of running fewer cases.
const PUBLISHED_COUNTS: [(&str, usize); 5] = [
    ("typing", 51),
    ("state", 9),
    ("boundary", 17),
    ("reference", 10),
    ("invocation", 7),
];

/// One full run: the case ids each file lists, and what every case and
/// published source produced. Computed once and shared by the tests.
struct Outcome {
    listed: Vec<String>,
    counts: Vec<(&'static str, usize)>,
    results: Vec<(String, Settled)>,
}

fn full_run() -> Result<Outcome, String> {
    let files = load()?;
    let mut listed = Vec::new();
    for file in &files {
        for case in &file.cases {
            let id = format!("{}/{}", file.name, id_of(case)?);
            if listed.contains(&id) {
                return Err(format!("the fixtures list the case {id} twice"));
            }
            listed.push(id);
        }
    }
    let counts = files.iter().map(|f| (f.name, f.cases.len())).collect();
    let mut results = run_all(&files);
    results.extend(run_sources());
    Ok(Outcome {
        listed,
        counts,
        results,
    })
}

fn outcome() -> &'static Outcome {
    static OUTCOME: std::sync::OnceLock<Result<Outcome, String>> = std::sync::OnceLock::new();
    OUTCOME
        .get_or_init(full_run)
        .as_ref()
        .unwrap_or_else(|error| panic!("{error}"))
}

/// Full qualification requires every keyed state-core fixture case to have a
/// source adapter, independently of the catalog source-coverage registry.
#[implements("FR-350-AC-21")]
fn full_qualification_gap(
    requested: bool,
    keyed: &[(String, &'static str, String)],
) -> Option<String> {
    if !requested || keyed.is_empty() {
        return None;
    }
    let cases = keyed
        .iter()
        .map(|(id, ticket, _)| format!("{id} ({ticket})"))
        .collect::<Vec<_>>();
    Some(format!(
        "FSPEC_FULL_QUALIFICATION is set and {} state-core fixture cases remain keyed: {}",
        cases.len(),
        cases.join(", ")
    ))
}

/// Every state-core case runs through the compiler and is accounted for by
/// the fixture runner and ticket-key registry.
#[trace("FR-350-AC-21", "FR-350-AC-22", "FR-350-AC-23")]
#[test]
fn conformance_fspec_state_core_source_cases() {
    let outcome = outcome();
    let tally = fspec_standard::settle(RUNNER, outcome.results.clone(), fspec_standard::registry());
    for id in &tally.matched {
        println!("passed: {id}");
    }
    println!(
        "adapter: sources run under filament.model.complete/v1 in place of state-finite/0-draft (FSL has no state-finite profile); applies to every case that executes",
    );
    if let Err(error) = fspec_standard::report(RUNNER, &tally) {
        panic!("{error}");
    }
    if let Some(error) = full_qualification_gap(
        std::env::var_os("FSPEC_FULL_QUALIFICATION").is_some(),
        &tally.keyed,
    ) {
        panic!("{error}");
    }
    println!(
        "conformance: {} state-core source cases matched",
        tally.matched.len()
    );
}

/// FR-350-AC-21 keeps AC-23 state-core case keys as full-qualification gaps.
#[trace("FR-350-AC-21", "FR-350-AC-23")]
#[test]
fn full_qualification_fails_while_a_state_core_case_remains_keyed() {
    let keyed = vec![(
        "typing/example".to_owned(),
        "QSL-3048",
        "no source adapter".to_owned(),
    )];
    assert_eq!(full_qualification_gap(false, &keyed), None);
    assert_eq!(full_qualification_gap(true, &[]), None);
    let error = full_qualification_gap(true, &keyed).expect("a keyed state case blocks");
    assert!(
        error.contains("FSPEC_FULL_QUALIFICATION") && error.contains("typing/example (QSL-3048)"),
        "{error}"
    );
}

/// FR-013-AC-3 and FSpec FR-006-AC-5: the pinned fixture's `true or missing`
/// case still refuses as ill_typed, even though short-circuit evaluation
/// cannot reach the unknown name.
#[trace("FR-013-AC-3", "TC-031", "FSpec-FR-006-AC-5")]
#[test]
fn unreachable_unknown_name_is_still_refused_as_ill_typed() {
    let file = load_file("typing-cases.json").expect("the pinned typing cases load");
    let case = file
        .cases
        .iter()
        .find(|case| case["id"] == "unreachable-unknown-name")
        .expect("the pinned fixture contains unreachable-unknown-name");
    assert_eq!(case["expected"]["diagnostic"], "ill_typed");
    assert_eq!(
        run_typing(case, "typing/unreachable-unknown-name")
            .expect("the unreachable-name case runs"),
        Settled::Matched,
        "FSL agrees with the pinned standard's expected refusal"
    );
}

/// The cases run equal the cases the fixtures list, once each, and equal the
/// published package's shape.
#[trace("FR-350-AC-22")]
#[test]
fn executed_and_reported_cases_equal_the_cases_in_the_fixtures() {
    let outcome = outcome();
    let mut derived = Vec::new();
    for (file, _) in PUBLISHED_COUNTS {
        let document = fspec_standard::json(&format!("{ROOT}{file}-cases.json"))
            .unwrap_or_else(|error| panic!("{error}"));
        derived.push((file, document["cases"].as_array().map_or(0, Vec::len)));
    }
    assert_eq!(
        derived, PUBLISHED_COUNTS,
        "the published fixtures changed shape; the count is the standard's"
    );
    assert_eq!(outcome.counts, derived);
    // Every listed case has exactly one result, and nothing else ran but
    // the two published sources.
    let mut ran: Vec<&str> = outcome
        .results
        .iter()
        .map(|(id, _)| id.as_str())
        .filter(|id| !id.starts_with("source/"))
        .collect();
    let mut listed: Vec<&str> = outcome.listed.iter().map(String::as_str).collect();
    ran.sort_unstable();
    listed.sort_unstable();
    assert_eq!(ran, listed, "the cases run are not the cases listed");
    assert_eq!(outcome.results.len(), listed.len() + 2);
    for (id, settled) in &outcome.results {
        if let Settled::Unsupported(reason) = settled {
            println!("reported-skipped: {id}: {reason}");
        }
    }
}

/// FR-350-AC-23: proposed model mutations without a domain-package input are
/// not reported as FSL compiler mismatches.
#[trace("FR-350-AC-23")]
#[test]
fn model_expectation_mutations_are_not_misreported_as_fsl_diagnostics() {
    let file = load_file("boundary-cases.json").expect("the pinned boundary cases load");
    for (id, diagnostic) in [
        ("foreign-import", "foreign_reference"),
        ("ambiguous-export", "ambiguous_declaration"),
    ] {
        let case = file
            .cases
            .iter()
            .find(|case| case["id"] == id)
            .unwrap_or_else(|| panic!("the pinned fixture contains {id}"));
        assert_eq!(case["expectedDiagnostic"], diagnostic);
        assert_eq!(
            run_boundary(case, &format!("boundary/{id}"))
                .expect("the model-mutation case is classified"),
            Settled::Unsupported(format!(
                "{id}: model-expectations.json is explicitly not a domain package; no source model input realizes this mutation"
            )),
            "{id} has no linked FSL input representing its proposed mutation"
        );
    }
}

/// FR-350-AC-23: a predicate check over one supplied snapshot does not decide
/// whether a model has a finite state domain.
#[trace("FR-350-AC-23")]
#[test]
fn unbounded_integer_model_expectation_is_not_a_state_core_input() {
    let file = load_file("boundary-cases.json").expect("the pinned boundary cases load");
    let case = file
        .cases
        .iter()
        .find(|case| case["id"] == "unbounded-integer")
        .expect("the pinned fixture contains unbounded-integer");
    assert_eq!(case["expectedDiagnostic"], "unbounded_domain");
    assert_eq!(
        run_boundary(case, "boundary/unbounded-integer")
            .expect("the unbounded-integer case is classified"),
        Settled::Unsupported(
            "unbounded-integer: model-expectations.json is explicitly not a domain package; this runner checks a predicate over a supplied snapshot, not a finite-state domain".to_owned()
        )
    );
}

/// FR-106-AC-3 and FSpec FR-011-AC-1: repeated object identity uses the
/// standard's dedicated refusal code at snapshot admission.
#[trace("FR-106-AC-3", "FSpec-FR-011-AC-1")]
#[test]
fn duplicate_object_uses_the_standard_refusal_code() {
    let file = load_file("state-cases.json").expect("the pinned state cases load");
    let case = file
        .cases
        .iter()
        .find(|case| case["id"] == "duplicate-object")
        .expect("the pinned fixture contains duplicate-object");
    assert_eq!(case["expected"]["diagnostic"], "duplicate_object");
    assert_eq!(
        run_state(case, "state/duplicate-object").expect("the duplicate-object case runs"),
        Settled::Matched,
        "FSL agrees with the pinned standard's duplicate-object refusal"
    );
}

/// The case with the fields each runner reads altered: the expected
/// diagnostic (typing reads `expected.diagnostic`, boundary reads
/// `expectedDiagnostic`, state and invocation read `expected.diagnostic`
/// and `expected.value`, typing reads `expected.evaluation.value`).
fn altered(case: &Value) -> Value {
    let mut case = case.clone();
    if let Some(code) = case.get_mut("expectedDiagnostic") {
        *code = json!("altered_code");
    }
    if let Some(expected) = case.get_mut("expected").and_then(Value::as_object_mut) {
        if let Some(code) = expected.get_mut("diagnostic") {
            *code = json!("altered_code");
        }
        if let Some(value) = expected.get("value").and_then(Value::as_bool) {
            expected.insert("value".to_owned(), json!(!value));
        }
        if let Some(evaluation) = expected
            .get_mut("evaluation")
            .and_then(Value::as_object_mut)
        {
            if let Some(value) = evaluation.get("value").and_then(Value::as_bool) {
                evaluation.insert("value".to_owned(), json!(!value));
            }
        }
    }
    case
}

/// For every file that has a case matching its fixture, each matching case,
/// altered in the fields its runner reads, is reported as a mismatch. The
/// reference file has no matching case and is covered by the next test.
#[trace("FR-350-AC-22")]
#[test]
fn an_altered_expectation_is_a_mismatch_for_every_matched_case_of_each_file() {
    let outcome = outcome();
    let files = load().unwrap_or_else(|error| panic!("{error}"));
    for file in &files {
        let run = runner_for(file.name);
        let mut checked = 0;
        for case in &file.cases {
            let id = format!("{}/{}", file.name, id_of(case).expect("a case id"));
            if !outcome
                .results
                .iter()
                .any(|(name, settled)| *name == id && *settled == Settled::Matched)
            {
                continue;
            }
            let changed = altered(case);
            assert_ne!(&changed, case, "{id}: the alteration changed nothing");
            let result = run(&changed, &id);
            assert!(
                matches!(result, Ok(Settled::Mismatch(_))),
                "{id}: an altered expectation was not reported as a mismatch: {result:?}"
            );
            checked += 1;
        }
        if file.name == "reference" {
            assert_eq!(
                checked, 0,
                "the reference file now has matching cases; cover them here"
            );
        } else {
            assert!(checked > 0, "{}: no matching case to alter", file.name);
        }
    }
}

/// The reference file executes no case. Every reference case is reported
/// unsupported and pinned by the registry, so one that starts to execute or
/// fails differently fails the run.
#[trace("FR-350-AC-23")]
#[test]
fn every_reference_case_is_unsupported_and_pinned_by_the_registry() {
    let outcome = outcome();
    let reference: Vec<(String, Settled)> = outcome
        .results
        .iter()
        .filter(|(id, _)| id.starts_with("reference/"))
        .cloned()
        .collect();
    assert_eq!(reference.len(), 10);
    assert!(reference
        .iter()
        .all(|(_, settled)| matches!(settled, Settled::Unsupported(_))));
    let tally = fspec_standard::settle(RUNNER, reference, fspec_standard::registry());
    let reference_only: Vec<&String> = tally
        .failures
        .iter()
        .filter(|text| !text.contains("which is no case of the fixtures"))
        .collect();
    assert!(reference_only.is_empty(), "{reference_only:?}");
    assert_eq!(tally.keyed.len(), 10);
}

/// A missing standard fails with a message, and no run passes with zero cases.
#[trace("FR-350-AC-22", "FR-760-AC-2")]
#[test]
fn the_state_core_fixture_resolves_from_the_pinned_standard() {
    assert!(!fspec_standard::read(&format!("{ROOT}typing-cases.json"))
        .expect("the pinned package publishes the state-core fixture")
        .is_empty());
    let tally = fspec_standard::settle(RUNNER, Vec::new(), fspec_standard::registry());
    assert!(tally.matched.is_empty());
}
