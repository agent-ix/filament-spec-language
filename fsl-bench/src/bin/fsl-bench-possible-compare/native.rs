// SPDX-License-Identifier: AGPL-3.0-or-later

use std::path::{Path, PathBuf};

use fsl_analyze::model_check::manifest::AUTOMATIC_SYMBOLIC_POSSIBLE_MIN_DEPTH;
use fsl_bench::world::Model;
use fsl_replay_base::shared_wire::model_step::{ModelStepRead, ModelTransitionRead, StepTag};
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

use super::workload::{Case, Workload};

#[derive(Serialize)]
pub(super) struct Inputs {
    source: String,
    model: String,
    snapshot: String,
    request: Value,
    #[serde(skip)]
    witness: Option<WitnessExpectation>,
}

struct WitnessExpectation {
    receiver_type: String,
    actions: Vec<String>,
}

impl Inputs {
    pub(super) fn new(case: Case<'_>, required_symbolic: bool) -> Result<Self, String> {
        let model = case.workload.model();
        let witness = if case.is_pre_hit() {
            None
        } else {
            let actions = match case.workload {
                Workload::Commit(participants) => canonical_commit_actions(&model, participants)?,
                Workload::Counterpart(_) => case
                    .canonical_actions
                    .ok_or("counterpart has no independent canonical witness")?
                    .to_vec(),
            };
            Some(WitnessExpectation {
                receiver_type: model.ident(&model.object),
                actions,
            })
        };
        let identity = case.workload.input_identity();
        let (
            source_path,
            model_path,
            snapshot_path,
            source_document,
            model_document,
            model_identity,
        ) = match case.workload {
            Workload::Commit(size) => (
                "commit.fsl",
                "commit-model.json",
                "commit-start.json",
                "CommitComparison",
                "CommitDomain",
                format!("qsl-5084-commit-model-{size}"),
            ),
            Workload::Counterpart(_) => (
                "model.fsl",
                "model.json",
                "start.json",
                "PossibleComparison",
                "PossibleDomain",
                format!("{identity}-model"),
            ),
        };
        let mut item = json!({"claim": case.workload.claim(), "temporal": {
            "max_depth": case.horizon, "witness_samples": 0
        }});
        if required_symbolic {
            item["options"] = json!({"method": "symbolic-possible"});
            item["backend"] = json!("en-1");
        }
        let request = json!({
            "format": "native-analyze/1",
            "request": {
                "program": {"source": {"file": source_path, "authority": "bench",
                    "identity": format!("{identity}-{}", case.horizon),
                    "document": source_document, "formal_revision": 1}},
                "models": [{"format": "semantic-ir/2.0.0", "source": {
                    "file": model_path, "authority": "bench",
                    "identity": model_identity,
                    "document": model_document, "formal_revision": 1}}],
                "documents": [{"file": snapshot_path}],
                "items": [item]
            }
        });
        Ok(Self {
            source: model.unit(),
            model: String::from_utf8(model.document()).map_err(|error| error.to_string())?,
            snapshot: String::from_utf8(model.snapshot()).map_err(|error| error.to_string())?,
            request,
            witness,
        })
    }

    pub(super) fn write_to(&self, directory: &Path) -> Result<PathBuf, String> {
        for (pointer, content) in [
            ("/request/program/source/file", &self.source),
            ("/request/models/0/source/file", &self.model),
            ("/request/documents/0/file", &self.snapshot),
        ] {
            let name = self
                .request
                .pointer(pointer)
                .and_then(Value::as_str)
                .ok_or_else(|| format!("missing input path at {pointer}"))?;
            write(directory, name, content.as_bytes())?;
        }
        let bytes = serde_json::to_vec(&self.request)
            .map_err(|error| format!("serialize request: {error}"))?;
        write(directory, "analyze.json", &bytes)?;
        Ok(directory.join("analyze.json"))
    }
}

fn canonical_commit_actions(model: &Model, participants: usize) -> Result<Vec<String>, String> {
    let [prepare, commit, _abort, participant_actions @ .., _stutter] = model.operations.as_slice()
    else {
        return Err("split Commit fixture has no coordinator actions".into());
    };
    let (triples, remainder) = participant_actions.as_chunks::<3>();
    if !remainder.is_empty() || triples.len() != participants {
        return Err("split Commit fixture has the wrong participant actions".into());
    }
    // The shortest path prepares, readies every participant and commits.
    // Each participant triple in the fixture registers Ready, Commit, Abort.
    // Ready actions commute, and their qualified identities share one prefix.
    let mut ready: Vec<_> = triples.iter().map(|[ready, _, _]| &ready.name).collect();
    ready.sort_unstable();
    Ok(std::iter::once(&prepare.name)
        .chain(ready)
        .chain(std::iter::once(&commit.name))
        .cloned()
        .collect())
}

fn write(directory: &Path, name: &str, bytes: &[u8]) -> Result<(), String> {
    std::fs::write(directory.join(name), bytes).map_err(|error| format!("write {name}: {error}"))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub(super) enum Route {
    Exploration,
    SymbolicPossible,
}

impl Route {
    pub(super) fn is_symbolic_fallback(self, horizon: usize) -> bool {
        horizon >= AUTOMATIC_SYMBOLIC_POSSIBLE_MIN_DEPTH && self == Self::Exploration
    }
}

pub(super) fn route(outcome: &Value) -> Result<Route, String> {
    let item = &outcome["items"][0];
    let method = item["accounting"]["tool"]["options"]["method"]
        .as_str()
        .or_else(|| item["accounting"]["method"].as_str());
    match method {
        Some("exploration") => Ok(Route::Exploration),
        Some("symbolic-possible") => Ok(Route::SymbolicPossible),
        _ => Err(format!(
            "Possible result reports an unrecognized method {method:?}"
        )),
    }
}

#[implements("FR-628-AC-6")]
pub(super) fn validate(
    inputs: &Inputs,
    exit: Option<i32>,
    outcome: &Value,
    case: Case<'_>,
    required_symbolic: bool,
) -> Result<(), String> {
    let [item] = outcome["items"]
        .as_array()
        .map(Vec::as_slice)
        .ok_or("Driver result has no item array")?
    else {
        return Err("Driver did not return exactly one Possible item".into());
    };
    if item["claim_name"] != case.workload.claim()
        || item["request_index"].as_u64() != Some(0)
        || item["request"]["temporal"]["max_depth"].as_u64() != u64::try_from(case.horizon).ok()
    {
        return Err(
            "Driver result does not identify the requested Possible item and horizon".into(),
        );
    }
    let selected = route(outcome)?;
    let expected = match (case.workload, required_symbolic) {
        (_, true) => Some(Route::SymbolicPossible),
        (_, false) if case.horizon < AUTOMATIC_SYMBOLIC_POSSIBLE_MIN_DEPTH => {
            Some(Route::Exploration)
        }
        (Workload::Commit(_), false) => Some(Route::SymbolicPossible),
        (Workload::Counterpart(_), false) => None,
    };
    if expected.is_some_and(|expected| selected != expected) {
        return Err(format!(
            "Possible selected {selected:?}, expected {expected:?}"
        ));
    }
    if required_symbolic {
        if item["request"]["backend"] != "en-1" {
            return Err("required symbolic control lost its requested EN-1 backend".into());
        }
    } else if !item["request"]["options"]["method"].is_null()
        || !item["request"]["backend"].is_null()
    {
        return Err("automatic Possible request unexpectedly names a method or backend".into());
    }
    validate_record(exit, &item["record"], case, inputs.witness.as_ref())
}

fn validate_record(
    exit: Option<i32>,
    record: &Value,
    case: Case<'_>,
    witness: Option<&WitnessExpectation>,
) -> Result<(), String> {
    const DRIVER_INCONCLUSIVE_EXIT: i32 = 22;
    if exit != Some(DRIVER_INCONCLUSIVE_EXIT) || record["result"] != "inconclusive" {
        return Err(format!(
            "expected an inconclusive Driver result, received exit {exit:?} and record {}",
            record["result"]
        ));
    }
    if case.is_pre_hit() {
        if record["cause"]["kind"] != "bound-reached"
            || record["cause"]["depth"].as_u64() != u64::try_from(case.horizon).ok()
        {
            return Err("shorter Possible did not return the completed bounded-open result".into());
        }
        return Ok(());
    }
    if record["cause"]["kind"] != "well-definedness-unchecked" || !record["certification"].is_null()
    {
        return Err(
            "first-hit Possible lacks the required bounded unchecked-well-definedness result"
                .into(),
        );
    }
    if record["evidence"]["arm"] != "witness" {
        return Err("first-hit Possible did not return production witness evidence".into());
    }
    let paths = record["evidence"]["paths"]
        .as_array()
        .ok_or("production Possible result has no witness paths")?;
    if paths.len() != 1 || record["cause"]["sources"].as_array().map(Vec::len) != Some(paths.len())
    {
        return Err(
            "production Possible result did not retain one replayed witness per initial state"
                .into(),
        );
    }
    let witness = witness.ok_or("first-hit case has no independent canonical witness")?;
    for (index, path) in paths.iter().enumerate() {
        let path = path.get("path").unwrap_or(path);
        let steps = path["steps"]
            .as_array()
            .ok_or("production witness path has no step array")?;
        let initial = path["initial"]
            .as_str()
            .and_then(|value| value.parse::<usize>().ok());
        if initial != Some(index) || steps.len() != case.first_hit {
            return Err("production witness does not cover each initial at first-hit depth".into());
        }
        validate_actions(&witness.receiver_type, steps, &witness.actions)?;
    }
    Ok(())
}

fn validate_actions(
    receiver_type: &str,
    steps: &[Value],
    actions: &[String],
) -> Result<(), String> {
    // The fixture's only receiver is "system", written as a hexadecimal key.
    const RECEIVER_IDENTITY: &str = "73797374656d";
    if steps.len() != actions.len() {
        return Err("Driver and oracle witnesses have different lengths".into());
    }
    for (position, (step, action)) in steps.iter().zip(actions).enumerate() {
        let decoded = ModelStepRead::deserialize(step)
            .map_err(|error| format!("malformed Driver witness step {}: {error}", position + 1))?;
        let transition = &step["transition"];
        let receiver = &transition["receiver"];
        let expected = format!("{receiver_type}/{action}");
        if decoded.kind != Some(StepTag::Step)
            || decoded.delay.is_some()
            || !matches!(decoded.transition, ModelTransitionRead::Transition(_))
            || transition["operation"] != expected
            || receiver["identity"] != RECEIVER_IDENTITY
            || receiver["object_type"]["original"]["node"] != receiver_type
            || !transition["arguments"]
                .as_array()
                .is_some_and(Vec::is_empty)
        {
            return Err(format!(
                "Driver witness step {} does not match canonical action {expected}: {step}",
                position + 1,
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::process::Command;

    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    use crate::counterpart::Counterpart;
    use crate::workload::{Case, Workload};

    use super::{
        route, validate, validate_actions, Inputs, Route, AUTOMATIC_SYMBOLIC_POSSIBLE_MIN_DEPTH,
    };

    #[test]
    #[ignore = "requires the linked Driver executable in QSL_POSSIBLE_DRIVER"]
    #[trace("FR-628-AC-6")]
    fn linked_driver_admits_counterparts_and_returns_the_oracles_first_witness() {
        let driver = std::env::var_os("QSL_POSSIBLE_DRIVER").expect("linked Driver executable");
        for model in Counterpart::ALL {
            let expectation = model.expectation().expect("independent benchmark oracle");
            let first_hit = expectation.actions.len();
            let case = Case {
                workload: Workload::Counterpart(model),
                horizon: first_hit,
                first_hit,
                canonical_actions: Some(&expectation.actions),
            };
            let directory = tempfile::tempdir().expect("native request directory");
            let inputs = Inputs::new(case, false).expect("authored native request");
            let request = inputs
                .write_to(directory.path())
                .expect("write authored source, model and snapshot");
            let output = Command::new(&driver)
                .arg("analyze")
                .arg(request)
                .args(["--format", "json"])
                .current_dir(directory.path())
                .output()
                .expect("run the linked Driver");
            let outcome = serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
                panic!(
                    "{model:?} returned invalid JSON: {error}\n{}",
                    String::from_utf8_lossy(&output.stderr)
                )
            });
            if let Err(error) = validate(&inputs, output.status.code(), &outcome, case, false) {
                panic!("{model:?} did not establish its first witness: {error}\n{outcome}");
            }
        }
    }

    #[test]
    #[trace("FR-628-AC-6")]
    fn automatic_counterparts_accept_an_observed_fallback_without_requesting_a_method() {
        let case = Case {
            workload: Workload::Counterpart(Counterpart::LargerJugs),
            horizon: 11,
            first_hit: 12,
            canonical_actions: None,
        };
        let inputs = Inputs::new(case, false).expect("native counterpart input");
        let item_request = &inputs.request["request"]["items"][0];
        assert_eq!(
            item_request,
            &json!({"claim": "MeasureTarget", "temporal": {"max_depth": 11, "witness_samples": 0}})
        );
        let mut outcome = json!({"items": [{
            "claim_name": "MeasureTarget", "request_index": 0, "request": item_request,
            "accounting": {"method": "exploration"},
            "record": {"result": "inconclusive", "cause": {"kind": "bound-reached", "depth": 11}}
        }]});
        assert_eq!(validate(&inputs, Some(22), &outcome, case, false), Ok(()));
        let method = route(&outcome).expect("reported exploration");
        assert_eq!(method, Route::Exploration);
        assert!(method.is_symbolic_fallback(AUTOMATIC_SYMBOLIC_POSSIBLE_MIN_DEPTH));
        assert!(!method.is_symbolic_fallback(AUTOMATIC_SYMBOLIC_POSSIBLE_MIN_DEPTH - 1));
        outcome["items"][0]["record"]["cause"]["kind"] = json!("undefined");
        assert!(validate(&inputs, Some(22), &outcome, case, false).is_err());
    }

    #[test]
    #[trace("FR-628-AC-6")]
    fn required_symbolic_uses_the_authored_method_and_the_observed_route() {
        let case = Case::commit(7, 8);
        let inputs = Inputs::new(case, true).expect("required symbolic input");
        assert_eq!(
            inputs.request["request"]["items"][0],
            json!({"claim": "CommitReachable", "temporal": {"max_depth": 8, "witness_samples": 0},
                "backend": "en-1", "options": {"method": "symbolic-possible"}})
        );
        let mut outcome = json!({"items": [{
            "claim_name": "CommitReachable", "request_index": 0,
            "request": {"backend": "en-1", "temporal": {"max_depth": 8}},
            "accounting": {"tool": {"options": {"method": "symbolic-possible"}}},
            "record": {"result": "inconclusive", "cause": {"kind": "bound-reached", "depth": 8}}
        }]});
        assert_eq!(validate(&inputs, Some(22), &outcome, case, true), Ok(()));
        outcome["items"][0]["accounting"]["tool"]["options"]["method"] = json!("exploration");
        assert!(validate(&inputs, Some(22), &outcome, case, true).is_err());
    }

    #[test]
    #[trace("FR-628-AC-6")]
    fn commit_first_hits_require_canonical_replayed_actions() {
        for (actions, required_symbolic) in [
            (
                [
                    "step0", "step12", "step15", "step3", "step6", "step9", "step1",
                ]
                .as_slice(),
                false,
            ),
            (
                [
                    "step0", "step12", "step15", "step18", "step21", "step3", "step6", "step9",
                    "step1",
                ]
                .as_slice(),
                true,
            ),
        ] {
            let case = Case::commit(actions.len() - 2, actions.len());
            let inputs = Inputs::new(case, required_symbolic).expect("Commit input");
            let steps: Vec<_> = actions
                .iter()
                .map(|name| step("bench/qsl1907-two-phase-commit", name))
                .collect();
            let (accounting, source) = if required_symbolic {
                (
                    json!({"tool": {"options": {"method": "symbolic-possible"}}}),
                    json!({"type": "unrolled", "depth": case.first_hit.to_string()}),
                )
            } else {
                (
                    json!({"method": "exploration"}),
                    json!({"type": "explored"}),
                )
            };
            let mut outcome = json!({"items": [{
                "claim_name": "CommitReachable", "request_index": 0,
                "request": inputs.request["request"]["items"][0], "accounting": accounting,
                "record": {"result": "inconclusive",
                    "cause": {"kind": "well-definedness-unchecked", "sources": [source]},
                    "evidence": {"arm": "witness", "paths": [{
                        "source": source, "path": {"initial": "0", "steps": steps}}]}}
            }]});
            assert_eq!(
                validate(&inputs, Some(22), &outcome, case, required_symbolic),
                Ok(())
            );

            let path = "/items/0/record/evidence/paths/0/path/steps";
            let steps = outcome.pointer_mut(path).unwrap().as_array_mut().unwrap();
            steps.swap(1, 2);
            assert!(validate(&inputs, Some(22), &outcome, case, required_symbolic).is_err());

            let steps = outcome.pointer_mut(path).unwrap().as_array_mut().unwrap();
            steps.swap(1, 2);
            steps[1]["post_state"] = json!({"key": []});
            assert!(validate(&inputs, Some(22), &outcome, case, required_symbolic).is_err());
        }
    }

    #[test]
    #[trace("FR-628-AC-6")]
    fn native_witness_validation_uses_the_public_action_and_receiver_identities() {
        let mut steps = [step("bench/die-hard", "fillLarge")];
        let actions = ["fillLarge".to_owned()];
        assert_eq!(
            validate_actions("ix://bench/die-hard/System", &steps, &actions),
            Ok(())
        );
        steps[0]["transition"]["operation"] = json!("ix://bench/die-hard/System/fillSmall");
        assert!(validate_actions("ix://bench/die-hard/System", &steps, &actions).is_err());
    }

    fn step(package: &str, name: &str) -> Value {
        let receiver_type = format!("ix://{package}/System");
        json!({
            "type": "step",
            "transition": {"type": "transition", "operation": format!("{receiver_type}/{name}"),
                "receiver": {"type": "reference", "identity": "73797374656d",
                    "object_type": {"original": {"node": receiver_type,
                        "package": package}, "owner_effective_type": null},
                    "universe": {"ordinal": 0, "package": package,
                        "path": ["model", "object_type", receiver_type]}},
                "arguments": []},
            "post_state": {"key": "WzAsW11d"}
        })
    }
}
