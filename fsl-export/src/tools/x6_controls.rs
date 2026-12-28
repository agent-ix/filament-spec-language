// SPDX-License-Identifier: AGPL-3.0-or-later
//! Standalone qualification controls for the exact Lean X6 cohort.

use super::{
    run_sandboxed, EvidenceBudget, HostTools, Probed, RunEnd, SandboxInvocation, SandboxRun,
};
use crate::evidence::{artifact, check_lean_artifact, StructuralFault};
use ix_trace_rs::trace;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    env,
    ffi::OsString,
    fs::{self, File, OpenOptions},
    io::{Read, Seek, SeekFrom, Write},
    path::{Path, PathBuf},
    time::Instant,
};

const TOOLCHAIN: &str = "Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)";
const LEAN_SHA256: &str = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00";
const CHECKER_SHA256: &str = "2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798";
const MEMORY_BYTES: u64 = 16_000_000_000;
const ARTIFACT_BYTES: u64 = 16 * 1024 * 1024;
const TRIAL_SECONDS: u64 = 290;
const OUTPUT_BYTES: u64 = 4 * 1024 * 1024;
const FIXTURE_TARGET: &str = include_str!("../../tests/fixtures/lean-x6/M_X6.lean");
const POSITIVE: &str = include_str!("../../tests/fixtures/lean-x6/Positive.lean");
const NEGATIVE: &str = include_str!("../../tests/fixtures/lean-x6/Negative.lean");
const LASSO: &str = include_str!("../../tests/fixtures/lean-x6/Lasso.lean");
const OUTSIDE: &str = include_str!("../../tests/fixtures/lean-x6/Outside.lean");
const DEADLINE: &str = include_str!("../../tests/fixtures/lean-x6/Deadline.lean");
const MEMORY: &str = include_str!("../../tests/fixtures/lean-x6/Memory.lean");
const MEMORY_TRIAL_BYTES: u64 = 512 * 1024 * 1024;

fn sha256(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn artifact_digest(directory: &Path, file: &str) -> String {
    sha256(&artifact::read(directory, file, ARTIFACT_BYTES).unwrap())
}

fn setting(scope: &Path, name: &str) -> Option<u64> {
    fs::read_to_string(scope.join(name))
        .ok()?
        .trim()
        .parse()
        .ok()
}

/// Require a finite enclosing cgroup-v2 scope before invoking any tool.
fn hard_scope(maximum: u64) -> (PathBuf, u64) {
    let cgroups = fs::read_to_string("/proc/self/cgroup").unwrap();
    let path = cgroups
        .lines()
        .find_map(|line| line.strip_prefix("0::/"))
        .expect("X6 requires cgroup v2");
    let scope = Path::new("/sys/fs/cgroup").join(path);
    scope
        .ancestors()
        .take_while(|ancestor| ancestor.starts_with("/sys/fs/cgroup"))
        .find_map(|ancestor| {
            let bytes = setting(ancestor, "memory.max")?;
            (bytes <= maximum && setting(ancestor, "memory.swap.max") == Some(0))
                .then(|| (ancestor.to_path_buf(), bytes))
        })
        .expect("run X6 in an ix-build memory scope with swap disabled")
}

fn local_memory_events(scope: &Path) -> BTreeMap<String, u64> {
    fs::read_to_string(scope.join("memory.events.local"))
        .unwrap()
        .lines()
        .filter_map(|line| {
            let (name, count) = line.split_once(' ')?;
            matches!(name, "max" | "oom" | "oom_kill")
                .then(|| (name.to_owned(), count.parse().unwrap()))
        })
        .collect()
}

fn proof(body: &str) -> String {
    format!("prelude\nimport Init\nimport M_X6\n\nnamespace FslArtifact\n{body}\nend FslArtifact\n")
}

fn generated_segment() -> String {
    let mut body = String::from(
        "theorem Pf_segment : M_X6.Covers_segment := by\n  unfold M_X6.Covers_segment\n  constructor\n  · decide\n  · intro n member\n    have positions : n = 0 ∨ n = 1 ∨ n = 2 := by\n      simpa only [M_X6.segmentValues, List.mem_cons, List.not_mem_nil, or_false] using member\n    rcases positions with hit | hit | hit\n",
    );
    for value in 0..3 {
        body.push_str(&format!(
            "    · subst n\n      exact (of_decide_eq_true rfl : ({value} : Nat) < 3)\n"
        ));
    }
    proof(&body)
}

struct Tools {
    host: HostTools,
    sandbox: Probed,
    lean: Probed,
    checker: Probed,
    stdlib: PathBuf,
    scope: PathBuf,
}

impl Tools {
    fn pinned(root: PathBuf, scope: PathBuf) -> Self {
        let loader = Path::new("/lib64/ld-linux-x86-64.so.2")
            .canonicalize()
            .unwrap();
        let pinned = |name: &str, expected_hash: &str| {
            let binary = root.join("bin").join(name);
            assert_eq!(binary.canonicalize().unwrap(), binary);
            assert_eq!(sha256(&fs::read(&binary).unwrap()), expected_hash);
            // The production sandbox mounts canonical system paths. Name the
            // same interpreter explicitly so no /lib64 alias is needed.
            Probed {
                executable: loader.clone(),
                prefix: vec![binary.into_os_string()],
                version: TOOLCHAIN.to_owned(),
            }
        };
        let lean = pinned("lean", LEAN_SHA256);
        let checker = pinned("leanchecker", CHECKER_SHA256);
        Self {
            host: HostTools {
                lean_sysroot: Some(root.clone()),
                ..HostTools::default()
            },
            sandbox: Probed {
                executable: Path::new("/usr/bin/bwrap").canonicalize().unwrap(),
                prefix: Vec::new(),
                version: String::new(),
            },
            lean,
            checker,
            stdlib: root.join("lib/lean"),
            scope,
        }
    }
}

struct Trial<'a> {
    directory: &'a Path,
    tools: &'a Tools,
    budget: EvidenceBudget,
    started: Instant,
    phases: Vec<Value>,
    inputs: BTreeMap<String, String>,
    peak: File,
}

impl<'a> Trial<'a> {
    fn new(directory: &'a Path, tools: &'a Tools, seconds: u64, rss_bytes: u64) -> Self {
        fs::create_dir(directory).unwrap();
        let mut peak = OpenOptions::new()
            .read(true)
            .write(true)
            .open(tools.scope.join("memory.peak"))
            .unwrap();
        // A write resets the reading on this file description only.
        peak.write_all(b"0\n").unwrap();
        Self {
            directory,
            tools,
            budget: EvidenceBudget::new(seconds, rss_bytes, OUTPUT_BYTES),
            started: Instant::now(),
            phases: Vec::new(),
            inputs: BTreeMap::new(),
            peak,
        }
    }

    fn subdirectory(&self, name: &str) -> PathBuf {
        let path = self.directory.join(name);
        fs::create_dir(&path).unwrap();
        path
    }

    fn run(
        &mut self,
        name: &str,
        tool: &Probed,
        args: &[OsString],
        writable: &Path,
        private_search: &[PathBuf],
    ) -> RunEnd {
        match self.run_attempt(name, tool, args, writable, private_search) {
            SandboxRun::Run(outcome) => outcome,
            SandboxRun::Unavailable(reason) => {
                panic!("X6 {name}: namespace sandbox unavailable: {reason}")
            }
        }
    }

    fn run_attempt(
        &mut self,
        name: &str,
        tool: &Probed,
        args: &[OsString],
        writable: &Path,
        private_search: &[PathBuf],
    ) -> SandboxRun {
        let mut search = private_search.to_vec();
        search.push(self.tools.stdlib.clone());
        let environment = self.tools.host.lean_environment(&search);
        let started = Instant::now();
        let invocation = SandboxInvocation::new(
            &self.tools.sandbox,
            tool,
            args,
            writable.parent().expect("phase directory has a workspace"),
            writable,
            &self.tools.host,
            &environment,
        );
        let attempt = run_sandboxed(invocation, &mut self.budget);
        let mut record = json!({"phase": name, "elapsed_ms": started.elapsed().as_millis()});
        record["outcome"] = match &attempt {
            SandboxRun::Unavailable(reason) => {
                record["diagnostic"] = json!(reason);
                json!("sandbox-unavailable")
            }
            SandboxRun::Run(RunEnd::Exited {
                code,
                stdout,
                stderr,
            }) => {
                fs::write(self.directory.join(format!("{name}.stdout")), stdout).unwrap();
                fs::write(self.directory.join(format!("{name}.stderr")), stderr).unwrap();
                record["code"] = json!(code);
                json!("exited")
            }
            SandboxRun::Run(RunEnd::WallExceeded) => json!("wall-exceeded"),
            SandboxRun::Run(RunEnd::MemoryExceeded) => json!("rss-exceeded"),
            SandboxRun::Run(RunEnd::OutputExceeded) => json!("output-exceeded"),
            SandboxRun::Run(RunEnd::Cancelled(_)) => json!("cancelled"),
        };
        self.phases.push(record);
        // Keep the data already observed if a later expectation fails.
        self.record(json!("in-progress"));
        attempt
    }

    fn compile(
        &mut self,
        name: &str,
        directory: &Path,
        module: &str,
        source: &str,
        search: &[PathBuf],
    ) -> RunEnd {
        let lean_file = directory.join(format!("{module}.lean"));
        self.bind(&format!("{name}-source"), source.as_bytes());
        fs::write(&lean_file, source).unwrap();
        let args = [
            OsString::from("-R"),
            directory.as_os_str().to_owned(),
            OsString::from("-o"),
            directory.join(format!("{module}.olean")).into_os_string(),
            lean_file.into_os_string(),
        ];
        self.run(name, &self.tools.lean, &args, directory, search)
    }

    fn bind(&mut self, input: &str, bytes: &[u8]) {
        self.inputs.insert(input.to_owned(), sha256(bytes));
    }

    fn record(&mut self, result: Value) {
        let mut peak = String::new();
        self.peak.seek(SeekFrom::Start(0)).unwrap();
        self.peak.read_to_string(&mut peak).unwrap();
        let peak = peak.trim().parse::<u64>().unwrap();
        let record = json!({"elapsed_ms": self.started.elapsed().as_millis(), "aggregate_peak_bytes": peak, "input_sha256": self.inputs, "phases": self.phases, "result": result});
        fs::write(
            self.directory.join("result.json"),
            serde_json::to_vec_pretty(&record).unwrap(),
        )
        .unwrap();
    }
}

fn describe(outcome: &RunEnd) -> String {
    match outcome {
        RunEnd::Exited {
            code,
            stdout,
            stderr,
        } => format!(
            "exit {code:?}\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(stdout),
            String::from_utf8_lossy(stderr)
        ),
        outcome => format!("{outcome:?}"),
    }
}

fn success(outcome: RunEnd) -> Vec<u8> {
    match outcome {
        RunEnd::Exited {
            code: Some(0),
            stdout,
            ..
        } => stdout,
        outcome => panic!("expected exit 0, got {}", describe(&outcome)),
    }
}

fn refused(outcome: RunEnd) -> String {
    assert!(
        matches!(&outcome, RunEnd::Exited { code: Some(code), .. } if *code != 0),
        "expected an explicit tool refusal, got {}",
        describe(&outcome)
    );
    describe(&outcome)
}

enum Check {
    Kernel,
    Structural(&'static str),
    TargetChanged,
    BlockedImport,
}

fn artifact_trial(tools: &Tools, out: &Path, name: &str, claim: &str, source: &str, check: Check) {
    let outside = matches!(check, Check::BlockedImport).then(|| {
        let sibling_path = out.join("unmounted-sibling");
        let mut sibling = Trial::new(&sibling_path, tools, TRIAL_SECONDS, MEMORY_BYTES);
        let outside = sibling.subdirectory("module");
        success(sibling.compile("outside", &outside, "Outside", OUTSIDE, &[]));
        sibling.record(json!({"outside_olean_sha256": artifact_digest(&outside, "Outside.olean")}));
        outside
    });
    let directory = out.join(name);
    let mut trial = Trial::new(&directory, tools, TRIAL_SECONDS, MEMORY_BYTES);
    let target = trial.subdirectory("target");
    let caller = trial.subdirectory("caller");
    success(trial.compile("target", &target, "M_X6", FIXTURE_TARGET, &[]));
    let target_bytes = artifact::read(&target, "M_X6.olean", ARTIFACT_BYTES).unwrap();
    trial.bind("original-target-olean", &target_bytes);
    let target_seal = sha256(&target_bytes);
    if let Some(outside) = outside {
        let outside_bytes = artifact::read(&outside, "Outside.olean", ARTIFACT_BYTES).unwrap();
        trial.bind("outside-source", OUTSIDE.as_bytes());
        trial.bind("outside-olean", &outside_bytes);
        let admitted = trial.subdirectory("admitted-sibling");
        fs::write(admitted.join("Outside.olean"), &outside_bytes).unwrap();
        let calibration = trial.subdirectory("calibration");
        success(trial.compile(
            "calibration",
            &calibration,
            "FslArtifact",
            source,
            &[target.clone(), admitted.clone()],
        ));
        fs::remove_file(admitted.join("Outside.olean")).unwrap();
        let diagnostic =
            refused(trial.compile("caller", &caller, "FslArtifact", source, &[target, outside]));
        assert!(!caller.join("FslArtifact.olean").exists());
        assert!(
            diagnostic.contains("unknown module prefix") && diagnostic.contains("Outside"),
            "{diagnostic}"
        );
        trial.record(json!({"disposition": "outside-import-unavailable", "diagnostic": diagnostic, "target_sha256": target_seal, "kernel_started": false}));
        return;
    }
    success(trial.compile(
        "caller",
        &caller,
        "FslArtifact",
        source,
        std::slice::from_ref(&target),
    ));
    let admitted = artifact::read(&caller, "FslArtifact.olean", ARTIFACT_BYTES).unwrap();
    trial.bind("proof-olean", &admitted);
    let replay = trial.subdirectory("replay");
    let retained = replay.join("retained");
    let scratch = replay.join("checker-scratch");
    fs::create_dir(&retained).unwrap();
    fs::create_dir(&scratch).unwrap();
    let artifact = retained.join("FslArtifact.olean");
    fs::write(&artifact, &admitted).unwrap();
    let proof_seal = sha256(&admitted);
    let selected = if matches!(check, Check::TargetChanged) {
        let changed = trial.subdirectory("alternate-target");
        let alternate = FIXTURE_TARGET.replace("def witness : Nat := 5", "def witness : Nat := 3");
        success(trial.compile("alternate-target", &changed, "M_X6", &alternate, &[]));
        artifact::read(&changed, "M_X6.olean", ARTIFACT_BYTES).unwrap()
    } else {
        target_bytes
    };
    trial.bind("selected-target-olean", &selected);
    let selected_seal = sha256(&selected);
    assert_eq!(
        selected_seal != target_seal,
        matches!(check, Check::TargetChanged)
    );
    fs::write(retained.join("M_X6.olean"), selected).unwrap();
    let search = [retained.clone()];
    let mut structural_search = search.to_vec();
    structural_search.push(tools.stdlib.clone());
    let started = Instant::now();
    let checked = check_lean_artifact(
        &structural_search,
        &artifact,
        "M_X6",
        claim,
        proof_name(claim),
    );
    trial.phases.push(json!({"phase": "structural", "elapsed_ms": started.elapsed().as_millis(), "accepted": checked.is_ok()}));
    if let Check::Structural(expected) = check {
        let Err(StructuralFault::Artifact(detail)) = checked else {
            panic!("expected structural refusal containing {expected:?}, got {checked:?}");
        };
        assert!(detail.contains(expected), "{detail}");
        trial.record(json!({
            "disposition": "structural-refusal", "diagnostic": detail, "target_sha256": target_seal,
            "proof_sha256": proof_seal, "kernel_started": false
        }));
        return;
    }
    checked.unwrap();
    // Replay mounts only the retained inputs just inspected and its scratch.
    let replayed = trial.run(
        "kernel",
        &tools.checker,
        &["--verbose".into(), "FslArtifact".into()],
        &scratch,
        &search,
    );
    assert_eq!(artifact_digest(&retained, "M_X6.olean"), selected_seal);
    assert_eq!(artifact_digest(&retained, "FslArtifact.olean"), proof_seal);
    assert!(trial.started.elapsed().as_secs() < 300);
    if matches!(check, Check::TargetChanged) {
        let diagnostic = refused(replayed);
        assert!(
            diagnostic.contains("leanchecker found a problem in FslArtifact"),
            "{diagnostic}"
        );
        trial.record(json!({
            "disposition": "kernel-refused-altered-target", "diagnostic": diagnostic,
            "target_sha256": target_seal, "selected_target_sha256": selected_seal,
            "proof_sha256": proof_seal, "kernel_started": true
        }));
        return;
    }
    success(replayed);
    trial.record(json!({
        "disposition": "kernel-accepted", "target_sha256": target_seal,
        "proof_sha256": proof_seal, "kernel_started": true
    }));
}

fn proof_name(claim: &str) -> &'static str {
    match claim {
        "Ob_positive" => "Pf_positive",
        "Bad_counterexample" => "Pf_counterexample",
        "Covers_segment" => "Pf_segment",
        "Bad_lasso" => "Pf_lasso",
        _ => panic!("unknown X6 claim {claim}"),
    }
}

fn resource_trial(
    tools: &Tools,
    out: &Path,
    name: &str,
    source: &str,
    seconds: u64,
    rss_bytes: u64,
    expected: RunEnd,
) {
    let directory = out.join(name);
    let mut trial = Trial::new(&directory, tools, seconds, rss_bytes);
    let writable = trial.subdirectory("run");
    let program = writable.join("Control.lean");
    trial.bind("resource-control-source", source.as_bytes());
    fs::write(&program, source).unwrap();
    let result = trial.run(
        "resource-control",
        &tools.lean,
        &["--run".into(), program.into_os_string()],
        &writable,
        &[],
    );
    assert!(
        result == expected,
        "expected {expected:?}, got {}",
        describe(&result)
    );
    trial.record(json!({
        "disposition": "resource-stop", "wall_seconds": seconds,
        "sampled_rss_limit_bytes": rss_bytes, "kernel_started": false
    }));
}

#[test]
#[ignore = "requires pinned Lean v4.36.0, Bubblewrap, and a bounded ix-build lease"]
#[trace("FR-1022-AC-10", "FR-1022-AC-11", "FR-1022-AC-12")]
fn ir1782_x6_pinned_standalone_lean_controls() {
    let (scope, cap) = hard_scope(MEMORY_BYTES);
    let out = PathBuf::from(env::var_os("IR1782_EVIDENCE_DIR").expect("set IR1782_EVIDENCE_DIR"));
    let toolchain = PathBuf::from(env::var_os("IR1782_LEAN_ROOT").expect("set IR1782_LEAN_ROOT"));
    let round = env::var("IR1782_ROUND").expect("set IR1782_ROUND (first or repeat)");
    assert!(out.is_absolute() && matches!(round.as_str(), "first" | "repeat"));
    fs::create_dir(&out).expect("evidence directory must be new");
    let tools = Tools::pinned(toolchain.canonicalize().unwrap(), scope.clone());
    let started = Instant::now();
    let version_dir = out.join("version");
    let mut version = Trial::new(&version_dir, &tools, TRIAL_SECONDS, MEMORY_BYTES);
    let scratch = version.subdirectory("scratch");
    let output = success(version.run("lean", &tools.lean, &["--version".into()], &scratch, &[]));
    assert_eq!(std::str::from_utf8(&output).unwrap().trim(), TOOLCHAIN);
    version.record(json!({"lean": TOOLCHAIN, "lean_sha256": LEAN_SHA256, "bundled_leanchecker_sha256": CHECKER_SHA256}));

    artifact_trial(
        &tools,
        &out,
        "positive",
        "Ob_positive",
        POSITIVE,
        Check::Kernel,
    );
    artifact_trial(
        &tools,
        &out,
        "negative",
        "Bad_counterexample",
        NEGATIVE,
        Check::Kernel,
    );
    let segment = generated_segment();
    artifact_trial(
        &tools,
        &out,
        "segment",
        "Covers_segment",
        &segment,
        Check::Kernel,
    );
    artifact_trial(&tools, &out, "lasso", "Bad_lasso", LASSO, Check::Kernel);
    artifact_trial(
        &tools,
        &out,
        "wrong-proof-name",
        "Ob_positive",
        &POSITIVE.replace("Pf_positive", "Pf_other"),
        Check::Structural("is absent"),
    );
    artifact_trial(
        &tools,
        &out,
        "wrong-target-name",
        "Ob_positive",
        &proof("theorem Pf_positive : M_X6.Ob_other := True.intro"),
        Check::Structural("not structurally equal"),
    );
    artifact_trial(
        &tools,
        &out,
        "changed-target-bytes",
        "Bad_counterexample",
        NEGATIVE,
        Check::TargetChanged,
    );
    artifact_trial(
        &tools,
        &out,
        "changed-witness",
        "Bad_counterexample",
        &proof("theorem Pf_counterexample : M_X6.Bad_other := by unfold M_X6.Bad_other M_X6.allowed M_X6.property; decide"),
        Check::Structural("not structurally equal"),
    );
    artifact_trial(
        &tools,
        &out,
        "changed-segment",
        "Covers_segment",
        &proof("theorem Pf_segment : M_X6.Covers_wide := by unfold M_X6.Covers_wide; decide"),
        Check::Structural("not structurally equal"),
    );
    let extra_axiom = NEGATIVE.replace(
        "namespace FslArtifact",
        "namespace FslArtifact\n\naxiom unapproved : False",
    );
    artifact_trial(
        &tools,
        &out,
        "extra-axiom",
        "Bad_counterexample",
        &extra_axiom,
        Check::Structural("unapproved"),
    );
    let extra_import = NEGATIVE.replace("import M_X6", "import M_X6\nimport Std");
    artifact_trial(
        &tools,
        &out,
        "extra-import",
        "Bad_counterexample",
        &extra_import,
        Check::Structural("artifact imports"),
    );
    let hidden_import = NEGATIVE
        .replace("import M_X6", "import M_X6\nimport Outside")
        .replace(
            "end FslArtifact",
            "example : outsideMarker = 7 := rfl\n\nend FslArtifact",
        );
    artifact_trial(
        &tools,
        &out,
        "outside-import",
        "Bad_counterexample",
        &hidden_import,
        Check::BlockedImport,
    );
    resource_trial(
        &tools,
        &out,
        "deadline",
        DEADLINE,
        1,
        MEMORY_BYTES,
        RunEnd::WallExceeded,
    );
    let report = json!({
        "round": round, "disposition": "controls-passed", "elapsed_ms": started.elapsed().as_millis(),
        "memory_control": "separate hard-cgroup trial",
        "requested_memory_bytes": MEMORY_BYTES, "effective_hard_memory_bytes": cap,
        "aggregate_peak_at_record_bytes": setting(&scope, "memory.peak"),
    });
    fs::write(
        out.join("summary.json"),
        serde_json::to_vec_pretty(&report).unwrap(),
    )
    .unwrap();
    println!("{report}");
}

#[test]
#[ignore = "requires pinned Lean v4.36.0, Bubblewrap, and its own 512 MiB ix-build lease"]
fn ir1782_x6_pinned_lean_hard_memory() {
    use std::os::unix::fs::MetadataExt as _;

    let mode =
        env::var("IR1782_MEMORY_MODE").expect("set IR1782_MEMORY_MODE (calibration or pressure)");
    assert!(matches!(mode.as_str(), "calibration" | "pressure"));
    let (scope, cap) = hard_scope(MEMORY_TRIAL_BYTES);
    assert_eq!(
        cap, MEMORY_TRIAL_BYTES,
        "run both trials under the same 512 MiB cap"
    );
    let out = PathBuf::from(env::var_os("IR1782_EVIDENCE_DIR").expect("set IR1782_EVIDENCE_DIR"));
    let toolchain = PathBuf::from(env::var_os("IR1782_LEAN_ROOT").expect("set IR1782_LEAN_ROOT"));
    assert!(out.is_absolute());
    let tools = Tools::pinned(toolchain.canonicalize().unwrap(), scope.clone());
    // Keep the legacy sampled RSS ceiling above the hard cgroup cap so only
    // the existing enclosing scope is the memory limiter for this control.
    let mut trial = Trial::new(&out, &tools, 20, MEMORY_BYTES);
    let writable = trial.subdirectory("run");
    let program = writable.join("Memory.lean");
    fs::write(&program, MEMORY).unwrap();
    trial.bind("memory-source", MEMORY.as_bytes());
    trial.bind("mode", mode.as_bytes());
    let before = local_memory_events(&scope);
    assert!(["max", "oom", "oom_kill"]
        .iter()
        .all(|name| before.contains_key(*name)));
    let identity = fs::metadata(&scope).unwrap();
    let mut record = json!({
        "disposition": "launching", "mode": mode, "cgroup": scope,
        "cgroup_device": identity.dev(), "cgroup_inode": identity.ino(),
        "effective_hard_memory_bytes": cap, "swap_max_bytes": setting(&scope, "memory.swap.max").unwrap(), "wall_seconds": 20,
        "memory_events_local_before": before, "lean": TOOLCHAIN, "lean_sha256": LEAN_SHA256,
    });
    // The scope may kill the test along with Lean, so retain phase-start
    // evidence before running the child for comparison with the job receipt.
    let mut start = File::create(out.join("start.json")).unwrap();
    serde_json::to_writer_pretty(
        &mut start,
        &json!({"inputs": trial.inputs, "phase": "memory-control", "record": record}),
    )
    .unwrap();
    start.sync_all().unwrap();
    let attempt = trial.run_attempt(
        "memory-control",
        &tools.lean,
        &[
            "--run".into(),
            program.into_os_string(),
            mode.as_str().into(),
        ],
        &writable,
        &[],
    );
    let after = local_memory_events(&scope);
    record["memory_events_local_after"] = json!(after);
    let terminal = match &attempt {
        SandboxRun::Run(result) => describe(result),
        SandboxRun::Unavailable(reason) => format!("sandbox unavailable: {reason}"),
    };
    record["terminal"] = json!(terminal);
    trial.record(record.clone());
    if mode == "calibration" {
        let SandboxRun::Run(result) = attempt else {
            panic!("{terminal}")
        };
        let stdout = success(result);
        assert!(String::from_utf8_lossy(&stdout).contains("materialized 1024 values, sample 1"));
        assert_eq!(after["oom"], before["oom"]);
        assert_eq!(after["oom_kill"], before["oom_kill"]);
        record["disposition"] = json!("calibration-completed");
    } else {
        assert!(
            !matches!(
                attempt,
                SandboxRun::Run(RunEnd::Exited { code: Some(0), .. })
            ),
            "pressure completed under the hard cap"
        );
        assert!(
            after["oom"] > before["oom"] && after["oom_kill"] > before["oom_kill"],
            "no OOM originating in the trial cgroup: {terminal}; before {before:?}; after {after:?}"
        );
        record["disposition"] = json!("hard-memory-resource-stop");
    }
    trial.record(record);
}
