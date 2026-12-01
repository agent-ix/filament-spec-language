// SPDX-License-Identifier: AGPL-3.0-or-later
//! How an external test oracle is run: as a child process only, against the
//! pins in `pins.toml`, under a time limit. Every failure names the tool.
//! Reading a tool's output is not here: its form is fixed by the provisioned
//! tool.

use std::fmt;
use std::io::Read;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::mpsc;
use std::time::Duration;

use ix_trace_rs::{implements, trace};
use serde::Deserialize;
use sha2::{Digest, Sha256};

/// The memory a Storm container may use.
const STORM_MEMORY: &str = "4g";

#[derive(Deserialize)]
pub(crate) struct Pins {
    pub(crate) storm: StormPin,
    pub(crate) tchecker: TcheckerPin,
}

#[derive(Deserialize)]
pub(crate) struct StormPin {
    pub(crate) version: String,
    pub(crate) image: String,
}

#[derive(Deserialize)]
#[serde(rename_all = "kebab-case")]
pub(crate) struct TcheckerPin {
    pub(crate) commit: String,
    pub(crate) tck_reach_sha256: String,
}

pub(crate) fn pins() -> Pins {
    toml::from_str(include_str!("pins.toml")).expect("pins.toml states every pin")
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Tool {
    Storm,
    TckReach,
}

/// The exact Storm result and the model counts reported by its text output.
#[derive(Debug, Eq, PartialEq)]
pub(crate) struct StormOutput {
    pub(crate) value: String,
    pub(crate) states: usize,
    pub(crate) transitions: usize,
}

/// Check the version printed by Storm against the pinned semantic version.
#[implements("FR-1051-AC-31")]
pub(crate) fn check_storm_version(output: &[u8], pinned: &str) -> Result<(), Failure> {
    let text = std::str::from_utf8(output)
        .map_err(|_| Failure::Exit(Tool::Storm, "version output is not UTF-8".to_owned()))?;
    let expected = semver::Version::parse(pinned)
        .map_err(|_| Failure::Exit(Tool::Storm, format!("invalid pinned version: {pinned}")))?;
    let mut versions = text
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty())
        .map(|line| {
            let mut fields = line.split_whitespace();
            let first = fields.next().unwrap_or_default();
            let version = if first == "Storm" {
                match fields.next() {
                    Some("version") => fields.next(),
                    other => other,
                }
            } else if fields.clone().next().is_none() {
                Some(first)
            } else {
                None
            };
            version
                .map(|version| version.strip_prefix('v').unwrap_or(version))
                .and_then(|version| semver::Version::parse(version).ok())
        })
        .flatten();
    let Some(actual) = versions.next() else {
        return Err(Failure::Exit(
            Tool::Storm,
            format!("version output does not contain a version matching {expected}"),
        ));
    };
    if versions.next().is_some() {
        return Err(Failure::Exit(
            Tool::Storm,
            "version output contains multiple versions".to_owned(),
        ));
    }
    if actual != expected {
        return Err(Failure::Exit(
            Tool::Storm,
            format!("expected version {expected}, got {actual}"),
        ));
    }
    Ok(())
}

/// Parse the stable exact-mode summary emitted by the pinned Storm release.
/// Duplicate or missing summary fields are refused rather than guessed.
#[implements("FR-1051-AC-31")]
pub(crate) fn parse_storm_output(output: &[u8]) -> Result<StormOutput, Failure> {
    let text = std::str::from_utf8(output)
        .map_err(|_| Failure::Exit(Tool::Storm, "output is not UTF-8".to_owned()))?;
    let mut states = None;
    let mut transitions = None;
    let mut value = None;
    for line in text.lines().map(str::trim) {
        if let Some(field) = line.strip_prefix("States:") {
            if states.replace(parse_count(field, Tool::Storm)?).is_some() {
                return Err(Failure::Exit(
                    Tool::Storm,
                    "duplicate States field".to_owned(),
                ));
            }
        } else if let Some(field) = line.strip_prefix("Transitions:") {
            if transitions
                .replace(parse_count(field, Tool::Storm)?)
                .is_some()
            {
                return Err(Failure::Exit(
                    Tool::Storm,
                    "duplicate Transitions field".to_owned(),
                ));
            }
        } else if let Some(result) = line.strip_prefix("Result (for initial states):") {
            let result = result.trim();
            let Some(exact) = exact_storm_value(result) else {
                return Err(Failure::Exit(
                    Tool::Storm,
                    format!("result is not an exact rational: {result}"),
                ));
            };
            if value.replace(exact.to_owned()).is_some() {
                return Err(Failure::Exit(
                    Tool::Storm,
                    "duplicate result field".to_owned(),
                ));
            }
        }
    }
    Ok(StormOutput {
        value: value
            .ok_or_else(|| Failure::Exit(Tool::Storm, "missing exact result".to_owned()))?,
        states: states
            .ok_or_else(|| Failure::Exit(Tool::Storm, "missing States field".to_owned()))?,
        transitions: transitions
            .ok_or_else(|| Failure::Exit(Tool::Storm, "missing Transitions field".to_owned()))?,
    })
}

/// Parse TChecker's one-line target reachability verdict.
#[implements("FR-1051-AC-31")]
pub(crate) fn parse_tck_reach_output(output: &[u8]) -> Result<bool, Failure> {
    let text = std::str::from_utf8(output)
        .map_err(|_| Failure::Exit(Tool::TckReach, "output is not UTF-8".to_owned()))?;
    let mut reachable = None;
    let mut fields = std::collections::BTreeSet::new();
    for line in text.lines().map(str::trim).filter(|line| !line.is_empty()) {
        let Some((key, value)) = line.split_once(' ') else {
            return Err(Failure::Exit(
                Tool::TckReach,
                format!("unexpected output line: {line}"),
            ));
        };
        if !fields.insert(key) {
            return Err(Failure::Exit(
                Tool::TckReach,
                format!("duplicate output field: {key}"),
            ));
        }
        match key {
            "REACHABLE" if value == "true" => reachable = Some(true),
            "REACHABLE" if value == "false" => reachable = Some(false),
            "REACHABLE" => {
                return Err(Failure::Exit(
                    Tool::TckReach,
                    format!("invalid REACHABLE field: {value}"),
                ));
            }
            "VISITED_STATES" | "VISITED_TRANSITIONS" | "COVERED_STATES" | "STORED_STATES" => {
                value.parse::<u64>().map_err(|_| {
                    Failure::Exit(Tool::TckReach, format!("invalid {key} field: {value}"))
                })?;
            }
            "RUNNING_TIME_SECONDS" | "MEMORY_MAX_RSS" => {
                value.parse::<f64>().map_err(|_| {
                    Failure::Exit(Tool::TckReach, format!("invalid {key} field: {value}"))
                })?;
            }
            _ => {
                return Err(Failure::Exit(
                    Tool::TckReach,
                    format!("unexpected output field: {key}"),
                ));
            }
        }
    }
    let expected: std::collections::BTreeSet<_> = [
        "MEMORY_MAX_RSS",
        "REACHABLE",
        "RUNNING_TIME_SECONDS",
        "VISITED_STATES",
        "VISITED_TRANSITIONS",
    ]
    .into_iter()
    .collect();
    if fields != expected {
        return Err(Failure::Exit(
            Tool::TckReach,
            format!(
                "unexpected output fields: {}",
                fields.into_iter().collect::<Vec<_>>().join(", ")
            ),
        ));
    }
    reachable.ok_or_else(|| Failure::Exit(Tool::TckReach, "missing REACHABLE field".to_owned()))
}

#[implements("FR-1051-AC-31")]
fn parse_count(field: &str, tool: Tool) -> Result<usize, Failure> {
    field
        .trim()
        .parse()
        .map_err(|_| Failure::Exit(tool, format!("invalid count field: {}", field.trim())))
}

#[implements("FR-1051-AC-31")]
fn is_exact_value(value: &str) -> bool {
    if value == "Infinity" {
        return true;
    }
    let mut parts = value.split('/');
    let numerator = parts.next().unwrap_or_default();
    let denominator = parts.next();
    let integer = |text: &str| {
        let digits = text.strip_prefix('-').unwrap_or(text);
        !digits.is_empty() && digits.bytes().all(|byte| byte.is_ascii_digit())
    };
    integer(numerator)
        && denominator.is_none_or(|denominator| {
            integer(denominator) && denominator.parse::<u128>().is_ok_and(|value| value > 0)
        })
        && parts.next().is_none()
}

/// Return the exact value from Storm's exact-mode value and optional decimal
/// annotation. Approximation-only results and malformed annotations are not
/// accepted as exact evidence.
#[implements("FR-1051-AC-31")]
fn exact_storm_value(value: &str) -> Option<&str> {
    if is_exact_value(value) {
        return Some(value);
    }
    if value == "inf. Exact solution." {
        return Some("Infinity");
    }
    let (exact, annotation) = value.split_once(" (approx. ")?;
    let approximate = annotation
        .strip_suffix("). Exact solution.")
        .or_else(|| annotation.strip_suffix(')'))?;
    if !is_exact_value(exact) || !approximate.parse::<f64>().is_ok_and(f64::is_finite) {
        return None;
    }
    Some(exact)
}

#[trace("FR-1051-AC-31")]
#[test]
fn storm_summary_requires_one_exact_value_and_both_counts() {
    let output = parse_storm_output(
        b"States: 5\nTransitions: 7\nResult (for initial states): 391/400 (approx. 0.9775). Exact solution.\n",
    )
    .expect("the exact summary with its decimal annotation is recognized");
    assert_eq!(output.value, "391/400");
    assert_eq!((output.states, output.transitions), (5, 7));
    assert_eq!(
        parse_storm_output(
            b"States: 6\nTransitions: 8\nResult (for initial states): 11/24 (approx. 0.4583333333)\n"
        )
        .expect("Storm's exact rational with its unmarked approximation is recognized")
        .value,
        "11/24"
    );
    for invalid in [
        b"States: 5\nTransitions: 7\nResult (for initial states): 0.5\n".as_slice(),
        b"States: 5\nTransitions: 7\nResult (for initial states): 391/400 (approx. no-number). Exact solution.\n",
        b"States: 5\nTransitions: 7\nResult (for initial states): 391/400 (approx. 0.9775). Approximate solution.\n",
        b"States: 5\nTransitions: 7\nResult (for initial states): 391/400 (approx. 0.9775) trailing\n",
        b"States: 6\nTransitions: 8\nResult (for initial states): 11/24 (approx. 0.4583333333\n",
        b"States: 6\nTransitions: 8\nResult (for initial states): 11/24 (approx. 0.4583333333) trailing\n",
        b"States: 5\nTransitions: 7\n",
        b"States: 5\nStates: 5\nTransitions: 7\nResult (for initial states): 1/2\n",
    ] {
        assert!(parse_storm_output(invalid).is_err());
    }
    assert_eq!(
        parse_storm_output(b"States: 3\nTransitions: 3\nResult (for initial states): Infinity\n")
            .expect("an exact infinite reward is recognized")
            .value,
        "Infinity"
    );
    assert_eq!(
        parse_storm_output(
            b"States: 3\nTransitions: 3\nResult (for initial states): inf. Exact solution.\n"
        )
        .expect("Storm's exact infinity marker is recognized")
        .value,
        "Infinity"
    );
    for invalid in [
        b"States: 3\nTransitions: 3\nResult (for initial states): inf\n".as_slice(),
        b"States: 3\nTransitions: 3\nResult (for initial states): inf. Approximate solution.\n",
        b"States: 3\nTransitions: 3\nResult (for initial states): inf (approx. Infinity). Exact solution.\n",
    ] {
        assert!(parse_storm_output(invalid).is_err());
    }
}

#[trace("FR-1051-AC-31")]
#[test]
fn storm_version_requires_an_exact_semantic_version_match() {
    assert!(check_storm_version(b"Storm 2.0.0\n", "2.0.0").is_ok());
    assert!(check_storm_version(b"Storm 12.0.0\n", "2.0.0").is_err());
    assert!(check_storm_version(b"Storm v2.0.0\n", "2.0.0").is_ok());
}

#[trace("FR-1051-AC-31")]
#[test]
fn tchecker_summary_requires_one_well_formed_reachability_value() {
    assert!(parse_tck_reach_output(
        b"MEMORY_MAX_RSS 1024\nREACHABLE true\nRUNNING_TIME_SECONDS 0.01\nVISITED_STATES 3\nVISITED_TRANSITIONS 4\n"
    )
    .expect("TChecker stats are recognized"));
    assert!(!parse_tck_reach_output(
        b"MEMORY_MAX_RSS 1024\nREACHABLE false\nRUNNING_TIME_SECONDS 0.01\nVISITED_STATES 3\nVISITED_TRANSITIONS 4\n"
    )
    .expect("false reachability is recognized"));
    assert!(parse_tck_reach_output(b"REACHABLE maybe\n").is_err());
    assert!(parse_tck_reach_output(b"REACHABLE true\nREACHABLE false\n").is_err());
}

impl fmt::Display for Tool {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::Storm => "storm",
            Self::TckReach => "tck-reach",
        })
    }
}

/// Why a tool gave no answer. None of these is a skip.
#[derive(Debug)]
pub(crate) enum Failure {
    /// No program at the path, or none that can be started.
    Absent(Tool, PathBuf),
    /// `pins.toml` holds no digest to compare with.
    Unpinned(Tool),
    /// The program is not the pinned binary.
    Digest(Tool, String),
    /// The run ended with other than success: its status and error text.
    Exit(Tool, String),
    /// The run passed its time limit and was stopped.
    TimedOut(Tool, Duration),
}

impl fmt::Display for Failure {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Absent(tool, path) => {
                write!(formatter, "{tool}: no program at {}", path.display())
            }
            Self::Unpinned(tool) => write!(formatter, "{tool}: pins.toml holds no digest"),
            Self::Digest(tool, found) => {
                write!(formatter, "{tool}: SHA-256 {found} is not the pinned one")
            }
            Self::Exit(tool, detail) => write!(formatter, "{tool}: {detail}"),
            Self::TimedOut(tool, limit) => {
                write!(formatter, "{tool}: still running after {limit:?}")
            }
        }
    }
}

/// One run of a tool: the command, and for a container the command that stops
/// it, which killing the client alone does not.
pub(crate) struct Invocation {
    pub(crate) tool: Tool,
    pub(crate) command: Command,
    pub(crate) stop: Option<Command>,
}

/// The run of `program` as `tck-reach`, once its bytes have the pinned digest.
#[implements("FR-1051-AC-30")]
pub(crate) fn tck_reach(pin: &TcheckerPin, program: &Path) -> Result<Invocation, Failure> {
    let tool = Tool::TckReach;
    let bytes = std::fs::read(program).map_err(|_| Failure::Absent(tool, program.to_owned()))?;
    if pin.tck_reach_sha256.is_empty() {
        return Err(Failure::Unpinned(tool));
    }
    let found: String = Sha256::digest(&bytes)
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();
    if found != pin.tck_reach_sha256 {
        return Err(Failure::Digest(tool, found));
    }
    Ok(Invocation {
        tool,
        command: Command::new(program),
        stop: None,
    })
}

/// A Storm container run through `docker` with the `storm` executable and
/// `arguments` after the pinned image: no pull, no network, the owner of
/// `models` as its user, `models` mounted read-only at `/model` as `container`.
#[implements("FR-1051-AC-30")]
pub(crate) fn storm(
    pin: &StormPin,
    docker: &Path,
    models: &Path,
    container: &str,
    arguments: &[&str],
) -> Result<Invocation, Failure> {
    let tool = Tool::Storm;
    let owner = std::fs::metadata(models).map_err(|_| Failure::Absent(tool, models.to_owned()))?;
    let mut command = Command::new(docker);
    command
        .args(["run", "--rm", "--pull=never", "--network=none"])
        .arg(format!("--name={container}"))
        .arg(format!("--user={}:{}", owner.uid(), owner.gid()))
        .arg(format!("--memory={STORM_MEMORY}"))
        .arg(format!("--volume={}:/model:ro", models.display()))
        .arg(&pin.image)
        .arg("storm")
        .args(arguments);
    let mut stop = Command::new(docker);
    stop.args(["kill", container]);
    Ok(Invocation {
        tool,
        command,
        stop: Some(stop),
    })
}

/// Reads a child's pipe to its end on its own thread.
fn drain(
    mut pipe: impl Read + Send + 'static,
    done: mpsc::Sender<()>,
) -> std::thread::JoinHandle<std::io::Result<Vec<u8>>> {
    std::thread::spawn(move || {
        let mut bytes = Vec::new();
        let read = pipe.read_to_end(&mut bytes);
        // The receiver is gone only once the run is already over.
        let _ = done.send(());
        read.map(|_| bytes)
    })
}

fn stop(child: &mut Child, stop: Option<Command>) {
    if let Some(mut stop) = stop {
        // A container that has already ended cannot be killed; the client is
        // killed below either way.
        let _ = stop.stdout(Stdio::null()).stderr(Stdio::null()).status();
    }
    // The child may have ended between the limit and this call.
    let _ = child.kill();
}

/// Runs `invocation` and returns its standard output, or why there is none.
#[implements("FR-1051-AC-30")]
pub(crate) fn run(mut invocation: Invocation, limit: Duration) -> Result<Vec<u8>, Failure> {
    let tool = invocation.tool;
    let program = PathBuf::from(invocation.command.get_program());
    let mut child = invocation
        .command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|_| Failure::Absent(tool, program))?;
    let lost = |what: &str| Failure::Exit(tool, format!("its {what} was not read"));
    let (done, ended) = mpsc::channel();
    let output = drain(
        child.stdout.take().ok_or_else(|| lost("output"))?,
        done.clone(),
    );
    let errors = drain(child.stderr.take().ok_or_else(|| lost("error text"))?, done);
    // Both pipes close when the child ends.
    let deadline = std::time::Instant::now() + limit;
    for _ in 0..2 {
        let left = deadline.saturating_duration_since(std::time::Instant::now());
        if ended.recv_timeout(left).is_err() {
            stop(&mut child, invocation.stop.take());
            // Reaps the killed child; the failure reported is the limit.
            let _ = child.wait();
            return Err(Failure::TimedOut(tool, limit));
        }
    }
    let status = child
        .wait()
        .map_err(|error| Failure::Exit(tool, error.to_string()))?;
    let output = output
        .join()
        .ok()
        .and_then(Result::ok)
        .ok_or_else(|| lost("output"))?;
    let errors = errors
        .join()
        .ok()
        .and_then(Result::ok)
        .ok_or_else(|| lost("error text"))?;
    if !status.success() {
        return Err(Failure::Exit(
            tool,
            format!("{status}: {}", String::from_utf8_lossy(&errors)),
        ));
    }
    Ok(output)
}

fn shell(script: &str) -> Invocation {
    let mut command = Command::new("/bin/sh");
    command.args(["-c", script]);
    Invocation {
        tool: Tool::TckReach,
        command,
        stop: None,
    }
}

#[trace("FR-1051-AC-30")]
#[test]
fn a_program_that_does_not_exist_fails_naming_the_tool() {
    let missing = Path::new("/nonexistent/fsl-oracle");
    let pin = pins().tchecker;
    let refused = tck_reach(&pin, missing).err().expect("nothing to run");
    assert!(matches!(refused, Failure::Absent(Tool::TckReach, _)));

    let docker = storm(
        &pins().storm,
        missing,
        Path::new(env!("CARGO_TARGET_TMPDIR")),
        "fsl-oracle-absent",
        &[],
    )
    .expect("the invocation is built before the program starts");
    let failure = run(docker, Duration::from_secs(30)).expect_err("no docker there");
    assert!(matches!(failure, Failure::Absent(Tool::Storm, _)));
    assert!(failure.to_string().starts_with("storm: "));
}

#[trace("FR-1051-AC-30")]
#[test]
fn only_the_binary_with_the_pinned_digest_is_run() {
    let program = Path::new(env!("CARGO_TARGET_TMPDIR")).join("fsl-oracle-digest");
    std::fs::write(&program, b"abc").expect("the scratch file is written");
    // SHA-256 of the three bytes `abc`, FIPS 180-2 appendix B.1.
    let digest = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
    let pin = |tck_reach_sha256: &str| TcheckerPin {
        commit: String::new(),
        tck_reach_sha256: tck_reach_sha256.to_owned(),
    };
    assert!(tck_reach(&pin(digest), &program).is_ok());
    assert!(matches!(
        tck_reach(&pin(""), &program),
        Err(Failure::Unpinned(Tool::TckReach))
    ));
    let other = digest.replace("ba78", "ba79");
    assert!(matches!(
        tck_reach(&pin(&other), &program),
        Err(Failure::Digest(Tool::TckReach, found)) if found == digest
    ));
}

#[trace("FR-1051-AC-30")]
#[test]
fn a_failing_status_and_a_run_past_its_limit_fail_the_run() {
    let failure = run(shell("echo broken >&2; exit 3"), Duration::from_secs(30))
        .expect_err("status 3 is no answer");
    assert!(
        matches!(&failure, Failure::Exit(_, detail) if detail.contains("broken")),
        "{failure}"
    );
    let failure = run(shell("exec sleep 30"), Duration::from_millis(200))
        .expect_err("the run passes its limit");
    assert!(matches!(failure, Failure::TimedOut(..)), "{failure}");
    assert_eq!(
        run(shell("echo answer"), Duration::from_secs(30)).expect("a successful run"),
        b"answer\n"
    );
}

#[trace("FR-1051-AC-30")]
#[test]
fn storm_runs_the_pinned_image_closed_off_from_the_host() {
    let pins = pins();
    let models = Path::new(env!("CARGO_TARGET_TMPDIR"));
    let invocation = storm(
        &pins.storm,
        Path::new("docker"),
        models,
        "fsl-oracle-1",
        &["--exact"],
    )
    .expect("the model directory exists");
    let arguments: Vec<_> = invocation
        .command
        .get_args()
        .map(|argument| argument.to_string_lossy().into_owned())
        .collect();
    for required in ["--pull=never", "--network=none", "--rm"] {
        assert!(arguments.iter().any(|argument| argument == required));
    }
    assert!(arguments.contains(&format!("--volume={}:/model:ro", models.display())));
    assert!(arguments
        .iter()
        .any(|argument| argument.starts_with("--user=")));
    assert_eq!(
        &arguments[arguments.len() - 3..],
        [
            pins.storm.image.clone(),
            "storm".to_owned(),
            "--exact".to_owned()
        ]
    );
    assert!(pins.storm.image.contains("@sha256:"));
    assert_eq!(pins.storm.version, "2.0.0");
    assert_eq!(pins.tchecker.commit.len(), 40);
}
