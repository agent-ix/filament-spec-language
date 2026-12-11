// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL#157: `cargo xtask test-suites <lane> [<cargo test args>]` -- runs
//! `cargo test <args>` and fails when a suite ran no tests without the lane
//! declaring it empty, or when a declared-empty suite is not empty.
//!
//! A suite that compiles and runs nothing prints the same `test result: ok.`
//! line as one that ran and passed, so "0 failed" cannot tell a proc-macro
//! crate that never had tests from a test target whose tests were all
//! `#[cfg]`-ed out. This gate keeps that distinction: each lane below names
//! its legitimately empty suites with the reason, and everything else must
//! run at least one test.
//!
//! **Suite identity.** A suite is named by its target's source file relative
//! to the workspace root (plus `doctests` for a library's doc-tests), taken
//! from `cargo test --no-run --message-format=json`, not from the text of the
//! run. The run's `Running ... (<executable>)` and `Doc-tests <crate>`
//! headers are mapped to that identity by executable path and library name;
//! a header naming neither is a finding, never a guess.
//!
//! **What the run text decides.** Only the counts: the first `running N
//! tests` line and the last `test result:` line between two headers. Test
//! output that happens to look like a summary precedes the real one, so it
//! does not count. This defends against mis-parsing, not against a test
//! author forging a whole suite.
//!
//! **Empty means registers nothing.** A suite a lane declares empty must show
//! `running 0 tests` and `0 filtered out`; a declared suite that gains a test
//! of any kind -- passing, `#[ignore]`d, measured, or hidden by a filter --
//! fails, so a stale declaration cannot hide new tests. Every other suite must
//! pass at least one test.
//!
//! **Which suites are expected.** Every built test executable, and unless the
//! arguments name a target kind (`--lib`, `--tests`, `--bin x`, ...), the
//! doc-tests of every selected package's library; an expected suite that does
//! not run fails whether or not a lane declares it. The selected packages
//! come from `cargo metadata --no-deps` (the workspace members, or its
//! default members) and the `--workspace`, `--exclude` and `-p` arguments, not
//! from which packages built a test executable, so a selected library with
//! `test = false` is still expected while a workspace library built only as
//! a dependency is not. `--doc`, `--manifest-path`, a `-p` glob and
//! `--workspace` with `-p` are refused as unsupported selections.
//!
//! **Exit status.** `cargo` runs as a child, so its status is read directly:
//! a failing build or test run exits with cargo's own code and the suite
//! check is skipped. A read or echo failure after the spawn kills the cargo
//! child and waits for it, and is the error returned.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fmt;
use std::io::{self, BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use ix_trace_rs::string_edge;

use crate::error::{Error, Result};
use crate::feature_scope::{
    decide, settle, skipped, Decision, KeepReason, Resolution, TreeFeatures, Verdict,
};

/// What a suite is.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum SuiteKind {
    /// A unit-test or integration-test executable.
    Tests,
    /// A library's doc-tests.
    Doctests,
}

/// A Cargo suite: the source file of the target it comes from, relative to
/// the workspace root, and which of its suites it is.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct SuiteId {
    /// The target's source file, relative to the workspace root.
    pub source: String,
    /// Tests or doc-tests.
    pub kind: SuiteKind,
}

impl fmt::Display for SuiteId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.kind {
            SuiteKind::Tests => f.write_str(&self.source),
            SuiteKind::Doctests => write!(f, "{} (doctests)", self.source),
        }
    }
}

/// A suite a lane declares empty, with the reason.
#[derive(Clone, Copy, Debug)]
pub struct EmptySuite {
    /// The target's source file, relative to the workspace root.
    pub source: &'static str,
    /// Tests or doc-tests.
    pub kind: SuiteKind,
    /// Why the suite has no tests.
    pub reason: &'static str,
}

impl EmptySuite {
    fn id(&self) -> SuiteId {
        SuiteId {
            source: self.source.to_owned(),
            kind: self.kind,
        }
    }
}

/// One `cargo test` invocation `make ci` runs, and the suites it declares
/// empty.
#[derive(Clone, Copy, Debug)]
pub struct Lane {
    /// The name `make ci` passes.
    pub name: &'static str,
    /// The suites that legitimately run no tests in this invocation.
    pub empty: &'static [EmptySuite],
    /// Further empty suites of this lane alone, declared after `empty`.
    pub extra: &'static [EmptySuite],
}

impl Lane {
    /// Every suite the lane declares empty: `empty`, then `extra`.
    pub fn declared(&self) -> Vec<EmptySuite> {
        self.empty.iter().chain(self.extra).copied().collect()
    }
}

#[derive(Clone, Copy)]
enum LaneKind {
    DefaultWorkspace,
    AllFeaturesWorkspace,
    DefaultFslSemantics,
    DefaultFslCst,
}

impl LaneKind {
    #[string_edge]
    fn from_name(name: &str) -> Self {
        match name {
            "default-workspace" => Self::DefaultWorkspace,
            "all-features-workspace" => Self::AllFeaturesWorkspace,
            "default-fsl-semantics" => Self::DefaultFslSemantics,
            "default-fsl-cst" => Self::DefaultFslCst,
            _ => unreachable!("only named make ci lanes reach this check"),
        }
    }
}

enum RunLineKind {
    Summary,
    Other,
}

#[string_edge]
fn run_line_kind(line: &str) -> RunLineKind {
    if line.starts_with("test result:") {
        RunLineKind::Summary
    } else {
        RunLineKind::Other
    }
}

enum FeatureArgument {
    End,
    AllFeatures,
    OtherFeatures,
    Other,
}

#[string_edge]
fn feature_argument(argument: &str) -> FeatureArgument {
    if argument == "--" {
        FeatureArgument::End
    } else if argument == "--all-features" {
        FeatureArgument::AllFeatures
    } else if argument == "--no-default-features"
        || argument == "--features"
        || argument.starts_with("--features=")
        || argument == "-F"
        || argument.starts_with("-F")
    {
        FeatureArgument::OtherFeatures
    } else {
        FeatureArgument::Other
    }
}

const NO_DOC_EXAMPLE: &str = "no executable doc example in the library";
const SOURCE_CORPUS_AREAS: &str = include_str!("../../tests/corpus/areas.txt");

fn source_corpus_areas() -> impl Iterator<Item = &'static str> {
    SOURCE_CORPUS_AREAS
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty())
}

/// The zero-pass suites every lane's workspace run shares. The default-feature
/// lane adds [`ROOT_DOCTESTS_EMPTY`] through its `extra` slice; the guard's own
/// run at a head is what checks this list against the tree.
const WORKSPACE_EMPTY: &[EmptySuite] = &[
    EmptySuite {
        source: "fsl-bench/src/bin/fsl-bench-probe.rs",
        kind: SuiteKind::Tests,
        reason: "benchmark probe binary; no #[test] item in it",
    },
    EmptySuite {
        source: "fsl-source/src/lib.rs",
        kind: SuiteKind::Tests,
        reason: "no unit tests in src/; the crate's tests are its tests/it target",
    },
    EmptySuite {
        source: "fsl-string-edge/src/main.rs",
        kind: SuiteKind::Tests,
        reason: "the command entry point; its tests are the tests/it target that runs the binary",
    },
    EmptySuite {
        source: "xtask/src/main.rs",
        kind: SuiteKind::Tests,
        reason: "the xtask binary entry point; no #[test] item in it",
    },
    EmptySuite {
        source: "tools/fsl-probability-check/src/main.rs",
        kind: SuiteKind::Tests,
        reason: "the command entry point; its tests are the tests/it target that runs the binary",
    },
    EmptySuite {
        source: "tools/arch-lint/lib.rs",
        kind: SuiteKind::Doctests,
        reason: NO_DOC_EXAMPLE,
    },
    EmptySuite {
        source: "fsl-conformance/src/lib.rs",
        kind: SuiteKind::Tests,
        reason: "no unit tests in src/; the crate's tests are its tests/ directory",
    },
    EmptySuite {
        source: "fsl-conformance/src/lib.rs",
        kind: SuiteKind::Doctests,
        reason: NO_DOC_EXAMPLE,
    },
    EmptySuite {
        source: "fsl-certificate-mutation/src/lib.rs",
        kind: SuiteKind::Doctests,
        reason: NO_DOC_EXAMPLE,
    },
    EmptySuite {
        source: "fsl-bench/src/lib.rs",
        kind: SuiteKind::Doctests,
        reason: NO_DOC_EXAMPLE,
    },
    EmptySuite {
        source: "fsl-command/src/lib.rs",
        kind: SuiteKind::Doctests,
        reason: NO_DOC_EXAMPLE,
    },
    EmptySuite {
        source: "fsl-foundation/src/lib.rs",
        kind: SuiteKind::Doctests,
        reason: NO_DOC_EXAMPLE,
    },
    EmptySuite {
        source: "fsl-proptest-policy/src/lib.rs",
        kind: SuiteKind::Tests,
        reason: "no unit tests in src/; the crate's tests are its tests/it target",
    },
    EmptySuite {
        source: "fsl-proptest-policy/src/lib.rs",
        kind: SuiteKind::Doctests,
        reason: NO_DOC_EXAMPLE,
    },
    EmptySuite {
        source: "fsl-route/src/lib.rs",
        kind: SuiteKind::Doctests,
        reason: NO_DOC_EXAMPLE,
    },
    EmptySuite {
        source: "fsl-source/src/lib.rs",
        kind: SuiteKind::Doctests,
        reason: NO_DOC_EXAMPLE,
    },
    EmptySuite {
        source: "fsl-string-edge/src/lib.rs",
        kind: SuiteKind::Doctests,
        reason: NO_DOC_EXAMPLE,
    },
    EmptySuite {
        source: "tests/fixtures/checked-closure-consumer/src/lib.rs",
        kind: SuiteKind::Doctests,
        reason: NO_DOC_EXAMPLE,
    },
    EmptySuite {
        source: "tests/fixtures/hyper-query-consumer/src/lib.rs",
        kind: SuiteKind::Doctests,
        reason: NO_DOC_EXAMPLE,
    },
    EmptySuite {
        source: "xtask/src/lib.rs",
        kind: SuiteKind::Doctests,
        reason: NO_DOC_EXAMPLE,
    },
    EmptySuite {
        source: "fsl-semantics/src/lib.rs",
        kind: SuiteKind::Tests,
        reason: "the facade holds named re-exports only; its tests are the tests/ targets",
    },
    EmptySuite {
        source: "fsl-semantics/src/lib.rs",
        kind: SuiteKind::Doctests,
        reason: NO_DOC_EXAMPLE,
    },
];

/// The root library's doctests sit in the `checked-handoff` feature, so the
/// default-feature workspace lane runs none and the all-features lane does.
const ROOT_DOCTESTS_EMPTY: &[EmptySuite] = &[EmptySuite {
    source: "src/lib.rs",
    kind: SuiteKind::Doctests,
    reason: "no doc example without the `checked-handoff` feature",
}];

/// The `fsl-semantics` facade holds named re-exports only (ADR-041), so its
/// own library has no unit tests and no doc example.
const FSL_SEMANTICS_FACADE_EMPTY: &[EmptySuite] = &[
    EmptySuite {
        source: "fsl-semantics/src/lib.rs",
        kind: SuiteKind::Tests,
        reason: "the facade holds named re-exports only; its tests are the tests/ targets",
    },
    EmptySuite {
        source: "fsl-semantics/src/lib.rs",
        kind: SuiteKind::Doctests,
        reason: NO_DOC_EXAMPLE,
    },
];

/// `default-fsl-cst` selects only this package; its library has no doctests.
const FSL_CST_DOCTESTS_EMPTY: &[EmptySuite] = &[EmptySuite {
    source: "fsl-cst/src/lib.rs",
    kind: SuiteKind::Doctests,
    reason: NO_DOC_EXAMPLE,
}];

/// The `cargo test` invocations of `make ci`, one lane each. The two `-p`
/// lanes declare only the suites that have no test by construction.
pub const LANES: &[Lane] = &[
    Lane {
        name: "default-workspace",
        empty: WORKSPACE_EMPTY,
        extra: ROOT_DOCTESTS_EMPTY,
    },
    Lane {
        name: "default-fsl-semantics",
        empty: &[],
        extra: FSL_SEMANTICS_FACADE_EMPTY,
    },
    Lane {
        name: "default-fsl-cst",
        empty: &[],
        extra: FSL_CST_DOCTESTS_EMPTY,
    },
    Lane {
        name: "all-features-workspace",
        empty: WORKSPACE_EMPTY,
        extra: &[],
    },
];

/// Something the gate refuses.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum Finding {
    /// A `Running`/`Doc-tests` header that names no suite of this build.
    #[error("unrecognised suite header (no matching target of this build): {header}")]
    UnknownSuite {
        /// The header line.
        header: String,
    },
    /// A suite printed no `running N tests` line.
    #[error("{suite}: no `running N tests` line")]
    NoRunningLine {
        /// The suite.
        suite: SuiteId,
    },
    /// A suite printed no readable `test result:` line.
    #[error("{suite}: no readable `test result:` line")]
    NoSummary {
        /// The suite.
        suite: SuiteId,
    },
    /// A line that looks like a terminal summary but is malformed.
    #[error("{suite}: malformed `test result:` line: {line}")]
    MalformedSummary {
        /// The suite.
        suite: SuiteId,
        /// The malformed line.
        line: String,
    },
    /// The summary counts cannot be added without overflowing `u64`.
    #[error("{suite}: summary counts overflow while checking `running N tests`")]
    CountOverflow {
        /// The suite.
        suite: SuiteId,
    },
    /// A suite's `running N tests` and its summary disagree.
    #[error("{suite}: `running {running}` but the summary accounts for {summed} tests")]
    CountMismatch {
        /// The suite.
        suite: SuiteId,
        /// The `running N tests` count.
        running: u64,
        /// The summary's passed + failed + ignored + measured.
        summed: u64,
    },
    /// The same suite ran twice in one invocation.
    #[error("{suite}: ran more than once")]
    Duplicate {
        /// The suite.
        suite: SuiteId,
    },
    /// A suite passed no tests and the lane does not declare it empty.
    #[error("{suite}: 0 tests passed and the lane does not declare it empty")]
    Undeclared {
        /// The suite.
        suite: SuiteId,
    },
    /// A suite the lane declares empty registers tests: it ran some, ignored
    /// some, measured some, or filtered some out.
    #[error(
        "{suite}: declared empty, but it registers tests (running {running}: {} passed, {} \
         failed, {} ignored, {} measured, {} filtered out); remove the declaration",
        .counts.passed, .counts.failed, .counts.ignored, .counts.measured, .counts.filtered
    )]
    DeclaredButNotEmpty {
        /// The suite.
        suite: SuiteId,
        /// The `running N tests` count.
        running: u64,
        /// The summary's counts.
        counts: Counts,
    },
    /// A suite the lane declares empty did not run.
    #[error("{suite}: declared empty, but it did not run")]
    DeclaredButAbsent {
        /// The suite.
        suite: SuiteId,
    },
    /// A selected root integration suite omitted one of the required corpus-area tests.
    #[error("{suite}: required CI selection test did not run: {test}")]
    RequiredTestNotSelected {
        /// The suite expected to contain the test.
        suite: SuiteId,
        /// Fully-qualified test name emitted by libtest.
        test: String,
    },
    /// A suite the cargo arguments select (a built test executable, or the
    /// doc-tests of a selected package's library) never ran.
    #[error("{suite}: selected by the cargo arguments but never ran")]
    NeverRan {
        /// The suite.
        suite: SuiteId,
    },
    /// The invocation ran no suite at all.
    #[error("the invocation ran no test suite")]
    NoSuites,
}

/// Why cargo's JSON (`cargo test --no-run --message-format=json` or `cargo
/// metadata`) could not be read.
#[derive(Debug, thiserror::Error)]
pub enum ArtifactError {
    /// A line that starts like a message is not JSON.
    #[error("not JSON: {0}")]
    Json(#[from] serde_json::Error),
    /// A `compiler-artifact` message or a `cargo metadata` document lacks a
    /// field of the expected type.
    #[error("cargo's JSON has no {field} of the expected type")]
    MalformedField {
        /// The field, as a path.
        field: &'static str,
    },
    /// Two test executables share one path but come from different targets.
    #[error("test executable {path} is claimed by both {first} and {second}")]
    DuplicateExecutable {
        /// The executable.
        path: PathBuf,
        /// The first target's suite.
        first: SuiteId,
        /// The second target's suite.
        second: SuiteId,
    },
    /// Two workspace libraries share one crate name, which is all a
    /// `Doc-tests <crate>` header says.
    #[error("library crate {name} is claimed by both {first} and {second}")]
    DuplicateLibrary {
        /// The crate name.
        name: String,
        /// The first library's suite.
        first: SuiteId,
        /// The second library's suite.
        second: SuiteId,
    },
}

/// A workspace library whose doc-tests `cargo test` may run.
#[derive(Debug)]
struct DocLibrary {
    id: SuiteId,
    manifest: PathBuf,
}

/// How the cargo arguments choose packages.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Packages {
    /// No package flag: cargo's default members.
    Default,
    /// `--workspace` (or `--all`) less any `--exclude`d packages.
    Workspace {
        /// The `--exclude`d package names.
        excluded: Vec<String>,
    },
    /// One or more `-p`/`--package` names.
    Named(Vec<String>),
}

/// What the cargo arguments select, as far as the guard supports it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TestSuiteSelection {
    /// Whether `cargo test` runs the selected libraries' doc-tests: true
    /// unless the arguments name a target kind.
    pub doctests: bool,
    /// The selected packages.
    pub packages: Packages,
}

fn unsupported(argument: &str, reason: &'static str) -> Error {
    Error::TestSuitesUnsupportedSelection {
        argument: argument.to_owned(),
        reason,
    }
}

/// The package name a `-p`/`--package`/`--exclude` argument carries, from its
/// `=value`, its attached value, or the next argument. Only exact workspace
/// package names are modelled: a glob or a URL spec is refused, and a
/// `name@version` spec is read as the name.
#[string_edge]
fn package_name<'a>(
    flag: &str,
    inline: Option<&str>,
    rest: &mut impl Iterator<Item = &'a OsString>,
) -> Result<String> {
    let value = match inline {
        Some(value) => value,
        None => rest
            .next()
            .and_then(|value| value.to_str())
            .ok_or_else(|| unsupported(flag, "it has no readable package name"))?,
    };
    if value.contains(['*', '?', '[', ':', '/']) {
        return Err(unsupported(
            flag,
            "only exact workspace package names are modelled",
        ));
    }
    Ok(value.split('@').next().unwrap_or(value).to_owned())
}

impl TestSuiteSelection {
    /// Read the package and target selection out of the arguments before any
    /// `--`. `--lib`, `--bins`, `--tests`, `--benches`, `--examples`,
    /// `--all-targets` and the named forms (`--bin x`, `--test=x`, ...) select
    /// targets and so leave out doc-tests, as cargo does. Refused, because the
    /// guard cannot list their suites: `--doc` (cargo cannot enumerate a
    /// doc-only run with `--no-run`), `--manifest-path` (it changes the
    /// workspace listed) and `--workspace` combined with `--package`.
    #[string_edge]
    pub fn from_cargo_args(cargo_args: &[OsString]) -> Result<Self> {
        let mut doctests = true;
        let mut workspace = false;
        let mut named = Vec::new();
        let mut excluded = Vec::new();
        let mut arguments = cargo_args.iter();
        while let Some(argument) = arguments.next() {
            let Some(argument) = argument.to_str() else {
                continue;
            };
            if argument == "--" {
                break;
            }
            let (flag, inline) = match argument.split_once('=') {
                Some((flag, value)) => (flag, Some(value)),
                None => (argument, None),
            };
            match flag {
                "--doc" => {
                    return Err(unsupported(
                        "--doc",
                        "cargo cannot list a doc-only run with --no-run, so its suites cannot be checked",
                    ))
                }
                "--manifest-path" => {
                    return Err(unsupported(
                        "--manifest-path",
                        "it changes the workspace the suites are listed from",
                    ))
                }
                "--workspace" | "--all" => workspace = true,
                "-p" | "--package" => named.push(package_name(flag, inline, &mut arguments)?),
                "--exclude" => excluded.push(package_name(flag, inline, &mut arguments)?),
                "--lib" | "--bins" | "--bin" | "--tests" | "--test" | "--benches" | "--bench"
                | "--examples" | "--example" | "--all-targets" => doctests = false,
                _ => {
                    if let Some(attached) = flag.strip_prefix("-p").filter(|name| !name.is_empty())
                    {
                        named.push(package_name(flag, Some(attached), &mut arguments)?);
                    }
                }
            }
        }
        let packages = match (workspace, named.is_empty()) {
            (true, true) => Packages::Workspace { excluded },
            (true, false) => {
                return Err(unsupported(
                    "--workspace",
                    "combining it with --package is not modelled",
                ))
            }
            (false, false) => Packages::Named(named),
            (false, true) => Packages::Default,
        };
        Ok(Self { doctests, packages })
    }
}

/// The packages of a workspace, as `cargo metadata --no-deps` lists them:
/// the members by name and the default members. This is where "selected"
/// comes from, rather than from which units happened to build a test
/// executable.
#[derive(Debug)]
pub struct Workspace {
    members: BTreeMap<String, PathBuf>,
    member_ids: BTreeMap<String, String>,
    defaults: BTreeSet<String>,
}

pub(crate) fn string_field<'a>(
    value: &'a serde_json::Value,
    name: &'static str,
    path: &'static str,
) -> std::result::Result<&'a str, ArtifactError> {
    field(value, name, path)?
        .as_str()
        .ok_or(ArtifactError::MalformedField { field: path })
}

pub(crate) fn array_field<'a>(
    value: &'a serde_json::Value,
    name: &'static str,
) -> std::result::Result<&'a Vec<serde_json::Value>, ArtifactError> {
    field(value, name, name)?
        .as_array()
        .ok_or(ArtifactError::MalformedField { field: name })
}

impl Workspace {
    /// Read `cargo metadata --no-deps --format-version 1`'s stdout. Every
    /// package needs a string `id`, `name` and `manifest_path`, and the
    /// `workspace_members` and `workspace_default_members` id lists must
    /// name listed packages.
    pub fn from_cargo_metadata(stdout: &str) -> std::result::Result<Self, ArtifactError> {
        let metadata: serde_json::Value = serde_json::from_str(stdout)?;
        let mut packages = BTreeMap::new();
        for package in array_field(&metadata, "packages")? {
            let id = string_field(package, "id", "packages.id")?;
            let name = string_field(package, "name", "packages.name")?;
            let manifest = string_field(package, "manifest_path", "packages.manifest_path")?;
            packages.insert(id, (name, manifest));
        }
        let named = |key: &'static str|
         -> std::result::Result<Vec<(String, String, PathBuf)>, ArtifactError> {
                array_field(&metadata, key)?
                    .iter()
                    .map(
                        |value| -> std::result::Result<(String, String, PathBuf), ArtifactError> {
                            let id = value.as_str().ok_or(ArtifactError::MalformedField {
                                field: key,
                            })?;
                            let (name, manifest) = packages
                                .get(id)
                                .ok_or(ArtifactError::MalformedField { field: key })?;
                            Ok((
                                (*name).to_owned(),
                                id.to_owned(),
                                PathBuf::from(*manifest),
                            ))
                        },
                    )
                    .collect()
            };
        let member_rows = named("workspace_members")?;
        let default_rows = named("workspace_default_members")?;
        Ok(Self {
            members: member_rows
                .iter()
                .map(|(name, _, manifest)| (name.clone(), manifest.clone()))
                .collect(),
            member_ids: member_rows
                .into_iter()
                .map(|(name, id, _)| (name, id))
                .collect(),
            defaults: default_rows.into_iter().map(|(name, _, _)| name).collect(),
        })
    }

    /// The member that owns `source`, a path relative to `workspace_root`:
    /// the one whose directory is the longest prefix of it. `None` when no
    /// member directory contains it.
    fn owner(&self, workspace_root: &Path, source: &str) -> Option<&str> {
        let source = Path::new(source);
        self.members
            .iter()
            .filter_map(|(name, manifest)| {
                let directory = manifest.parent()?.strip_prefix(workspace_root).ok()?;
                source
                    .starts_with(directory)
                    .then(|| (directory.components().count(), name.as_str()))
            })
            .max_by_key(|(depth, _)| *depth)
            .map(|(_, name)| name)
    }

    /// The manifests of the packages `packages` selects. A named package
    /// that is not a member is an error; an `--exclude`d name that is not a
    /// member excludes nothing.
    pub fn select(&self, packages: &Packages) -> Result<BTreeSet<PathBuf>> {
        match packages {
            Packages::Default => Ok(self
                .defaults
                .iter()
                .filter_map(|name| self.members.get(name))
                .cloned()
                .collect()),
            Packages::Workspace { excluded } => Ok(self
                .members
                .iter()
                .filter(|(name, _)| !excluded.contains(name))
                .map(|(_, manifest)| manifest.clone())
                .collect()),
            Packages::Named(names) => names
                .iter()
                .map(|name| {
                    self.members
                        .get(name)
                        .cloned()
                        .ok_or_else(|| Error::TestSuitesUnknownPackage { name: name.clone() })
                })
                .collect(),
        }
    }

    /// The exact Cargo package identities selected by the test arguments.
    /// Artifacts for dependencies are not suites of this invocation, even
    /// when their target names match selected libraries.
    fn select_ids(&self, packages: &Packages) -> BTreeSet<String> {
        let selected_names: BTreeSet<String> = match packages {
            Packages::Default => self.defaults.clone(),
            Packages::Workspace { excluded } => self
                .members
                .keys()
                .filter(|name| !excluded.contains(*name))
                .cloned()
                .collect(),
            Packages::Named(names) => names
                .iter()
                .filter(|name| self.members.contains_key(*name))
                .cloned()
                .collect(),
        };
        self.member_ids
            .iter()
            .filter(|(name, _)| selected_names.contains(*name))
            .map(|(_, id)| id.clone())
            .collect()
    }
}

/// The suites of one build: test executables by path and selected libraries by
/// normalized crate name.
#[derive(Debug, Default)]
pub struct Artifacts {
    executables: BTreeMap<PathBuf, SuiteId>,
    doc_libraries: BTreeMap<String, DocLibrary>,
}

pub(crate) fn field<'a>(
    value: &'a serde_json::Value,
    name: &'static str,
    path: &'static str,
) -> std::result::Result<&'a serde_json::Value, ArtifactError> {
    value
        .get(name)
        .ok_or(ArtifactError::MalformedField { field: path })
}

impl Artifacts {
    /// Read `cargo test --no-run --message-format=json`'s stdout. A target
    /// outside `workspace_root` is a dependency, not a suite. Every
    /// `compiler-artifact` message must carry its Cargo package id. Only
    /// selected workspace package ids contribute suites; external or
    /// unselected dependency artifacts are ignored. One executable path or
    /// normalized doctest crate name must not name two selected targets.
    #[string_edge]
    pub fn from_cargo_json(
        stdout: &str,
        workspace_root: &Path,
        selected_package_ids: &BTreeSet<String>,
    ) -> std::result::Result<Self, ArtifactError> {
        let mut artifacts = Self::default();
        for line in stdout.lines().filter(|line| line.starts_with('{')) {
            let message: serde_json::Value = serde_json::from_str(line)?;
            if message.get("reason").and_then(|reason| reason.as_str()) != Some("compiler-artifact")
            {
                continue;
            }
            let package_id = string_field(&message, "package_id", "package_id")?;
            let target = field(&message, "target", "target")?;
            let source_path = field(target, "src_path", "target.src_path")?
                .as_str()
                .ok_or(ArtifactError::MalformedField {
                    field: "target.src_path",
                })?;
            let name = field(target, "name", "target.name")?.as_str().ok_or(
                ArtifactError::MalformedField {
                    field: "target.name",
                },
            )?;
            let doctest = field(target, "doctest", "target.doctest")?
                .as_bool()
                .ok_or(ArtifactError::MalformedField {
                    field: "target.doctest",
                })?;
            let test_profile = field(
                field(&message, "profile", "profile")?,
                "test",
                "profile.test",
            )?
            .as_bool()
            .ok_or(ArtifactError::MalformedField {
                field: "profile.test",
            })?;
            let manifest = field(&message, "manifest_path", "manifest_path")?
                .as_str()
                .ok_or(ArtifactError::MalformedField {
                    field: "manifest_path",
                })?;
            let executable = match field(&message, "executable", "executable")? {
                serde_json::Value::Null => None,
                serde_json::Value::String(path) => Some(path.as_str()),
                _ => {
                    return Err(ArtifactError::MalformedField {
                        field: "executable",
                    })
                }
            };
            if !selected_package_ids.contains(package_id) {
                continue;
            }
            let Ok(source) = Path::new(source_path).strip_prefix(workspace_root) else {
                continue;
            };
            let source = source.to_string_lossy().into_owned();
            if let (Some(executable), true) = (executable, test_profile) {
                let id = SuiteId {
                    source: source.clone(),
                    kind: SuiteKind::Tests,
                };
                let path = PathBuf::from(executable);
                if let Some(first) = artifacts.executables.get(&path) {
                    if *first != id {
                        return Err(ArtifactError::DuplicateExecutable {
                            path,
                            first: first.clone(),
                            second: id,
                        });
                    }
                }
                artifacts.executables.insert(path, id);
            }
            if doctest {
                let name = name.replace('-', "_");
                let id = SuiteId {
                    source,
                    kind: SuiteKind::Doctests,
                };
                if let Some(first) = artifacts.doc_libraries.get(&name) {
                    if first.id != id {
                        return Err(ArtifactError::DuplicateLibrary {
                            name,
                            first: first.id.clone(),
                            second: id,
                        });
                    }
                }
                artifacts.doc_libraries.insert(
                    name,
                    DocLibrary {
                        id,
                        manifest: PathBuf::from(manifest),
                    },
                );
            }
        }
        Ok(artifacts)
    }

    /// The suites a run of these artifacts must show: every built test
    /// executable and, when `doc_packages` is given (the selection includes
    /// doc-tests), the doc-tests of each library of one of those packages,
    /// whether or not the package built a test executable. A workspace
    /// library built only as a dependency is not in `doc_packages`.
    fn expected_suites(&self, doc_packages: Option<&BTreeSet<PathBuf>>) -> BTreeSet<SuiteId> {
        let mut expected: BTreeSet<SuiteId> = self.executables.values().cloned().collect();
        if let Some(packages) = doc_packages {
            expected.extend(
                self.doc_libraries
                    .values()
                    .filter(|library| packages.contains(&library.manifest))
                    .map(|library| library.id.clone()),
            );
        }
        expected
    }
}

/// A suite summary's counts, as `libtest` prints them.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Counts {
    /// Tests that passed.
    pub passed: u64,
    /// Tests that failed.
    pub failed: u64,
    /// Tests marked `#[ignore]` that were not run.
    pub ignored: u64,
    /// Benchmarks measured.
    pub measured: u64,
    /// Tests excluded by a filter.
    pub filtered: u64,
}

impl Counts {
    /// The tests `running N tests` counts: all but the filtered-out ones.
    fn registered(self) -> Option<u64> {
        self.passed
            .checked_add(self.failed)?
            .checked_add(self.ignored)?
            .checked_add(self.measured)
    }
}

/// One suite's counts from its summary line.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SuiteOutcome {
    /// The suite.
    pub id: SuiteId,
    /// The `running N tests` count.
    pub running: u64,
    /// The summary's counts.
    pub counts: Counts,
}

enum Header<'a> {
    Executable(&'a str),
    Doctests(&'a str),
    Unreadable,
}

#[string_edge]
fn parse_header(line: &str) -> Option<Header<'_>> {
    if let Some(rest) = line.strip_prefix("     Running ") {
        let path = rest
            .strip_suffix(')')
            .and_then(|rest| rest.rsplit_once(" ("))
            .map(|(_, path)| path);
        return Some(path.map_or(Header::Unreadable, Header::Executable));
    }
    let name = line.strip_prefix("   Doc-tests ")?;
    Some(Header::Doctests(name.trim()))
}

#[string_edge]
fn parse_running(line: &str) -> Option<u64> {
    let mut words = line.strip_prefix("running ")?.split(' ');
    let count = words.next()?.parse().ok()?;
    let noun = words.next()?;
    if words.next().is_some() || (noun != "test" && noun != "tests") {
        return None;
    }
    Some(count)
}

#[string_edge]
fn parse_test_name(line: &str) -> Option<&str> {
    let test = line.strip_prefix("test ")?;
    let (name, status) = test.rsplit_once(" ... ")?;
    matches!(status, "ok" | "FAILED" | "ignored" | "bench").then_some(name)
}

#[string_edge]
fn parse_summary(line: &str) -> Option<Counts> {
    let rest = line.strip_prefix("test result: ")?;
    let (status, counts) = rest.split_once(". ")?;
    if status != "ok" && status != "FAILED" {
        return None;
    }
    let mut fields = counts.split("; ");
    let mut count =
        |suffix: &str| -> Option<u64> { fields.next()?.strip_suffix(suffix)?.parse().ok() };
    let passed = count(" passed")?;
    let failed = count(" failed")?;
    let ignored = count(" ignored")?;
    let measured = count(" measured")?;
    let filtered = count(" filtered out")?;
    Some(Counts {
        passed,
        failed,
        ignored,
        measured,
        filtered,
    })
}

struct Section {
    id: SuiteId,
    running: Option<u64>,
    tests: BTreeSet<String>,
    // The final summary-shaped line is authoritative. Earlier output may
    // contain either a valid or malformed imitation of a libtest summary.
    summary: Option<std::result::Result<Counts, String>>,
}

/// The suites a `cargo test` run printed, read line by line.
pub struct RunParser<'a> {
    artifacts: &'a Artifacts,
    workspace_root: &'a Path,
    current: Option<Section>,
    suites: Vec<SuiteOutcome>,
    findings: Vec<Finding>,
}

#[ix_trace_rs::string_edge]
fn required_source_corpus_test_findings(
    suite: &SuiteId,
    selected_tests: &BTreeSet<String>,
) -> Vec<Finding> {
    if suite.source != "tests/it/main.rs" || suite.kind != SuiteKind::Tests {
        return Vec::new();
    }
    source_corpus_areas()
        .map(|area| format!("source_corpus::corpus_{area}"))
        .filter(|test| !selected_tests.contains(test))
        .map(|test| Finding::RequiredTestNotSelected {
            suite: suite.clone(),
            test,
        })
        .collect()
}

impl<'a> RunParser<'a> {
    /// A parser resolving headers against `artifacts`; `workspace_root`
    /// anchors the relative executable paths cargo prints.
    pub fn new(artifacts: &'a Artifacts, workspace_root: &'a Path) -> Self {
        Self {
            artifacts,
            workspace_root,
            current: None,
            suites: Vec::new(),
            findings: Vec::new(),
        }
    }

    /// Feed one output line (no line terminator).
    pub fn feed(&mut self, line: &str) {
        if let Some(header) = parse_header(line) {
            self.close();
            let id = match header {
                Header::Executable(path) => self
                    .artifacts
                    .executables
                    .get(&self.workspace_root.join(path)),
                Header::Doctests(name) => self
                    .artifacts
                    .doc_libraries
                    .get(name)
                    .map(|library| &library.id),
                Header::Unreadable => None,
            };
            match id {
                Some(id) => {
                    self.current = Some(Section {
                        id: id.clone(),
                        running: None,
                        tests: BTreeSet::new(),
                        summary: None,
                    });
                }
                None => self.findings.push(Finding::UnknownSuite {
                    header: line.to_owned(),
                }),
            }
            return;
        }
        let Some(section) = self.current.as_mut() else {
            return;
        };
        if section.running.is_none() {
            section.running = parse_running(line);
        }
        if let Some(test_name) = parse_test_name(line) {
            section.tests.insert(test_name.to_owned());
        }
        if matches!(run_line_kind(line), RunLineKind::Summary) {
            section.summary = Some(parse_summary(line).ok_or_else(|| line.to_owned()));
        }
    }

    fn close(&mut self) {
        let Some(section) = self.current.take() else {
            return;
        };
        let Section {
            id,
            running,
            tests,
            summary,
        } = section;
        self.findings
            .extend(required_source_corpus_test_findings(&id, &tests));
        let Some(summary) = summary else {
            self.findings.push(Finding::NoSummary { suite: id });
            return;
        };
        let summary = match summary {
            Ok(summary) => summary,
            Err(line) => {
                self.findings
                    .push(Finding::MalformedSummary { suite: id, line });
                return;
            }
        };
        let Some(running) = running else {
            self.findings.push(Finding::NoRunningLine { suite: id });
            return;
        };
        match summary.registered() {
            None => self.findings.push(Finding::CountOverflow { suite: id }),
            Some(registered) if registered != running => {
                self.findings.push(Finding::CountMismatch {
                    suite: id,
                    running,
                    summed: registered,
                });
            }
            Some(_) if self.suites.iter().any(|seen| seen.id == id) => {
                self.findings.push(Finding::Duplicate { suite: id });
            }
            Some(_) => self.suites.push(SuiteOutcome {
                id,
                running,
                counts: summary,
            }),
        }
    }

    /// End of output: the suites that ran and what was wrong with the rest.
    pub fn finish(mut self) -> (Vec<SuiteOutcome>, Vec<Finding>) {
        self.close();
        (self.suites, self.findings)
    }
}

/// Everything wrong with a run against its lane, in a stable order. A
/// declared-empty suite must register nothing: no test run, ignored or
/// measured, and none filtered out. Any other suite must pass a test.
/// `expected` is every suite the cargo arguments select.
pub fn evaluate(
    lane: &Lane,
    expected: &BTreeSet<SuiteId>,
    suites: &[SuiteOutcome],
    findings: Vec<Finding>,
) -> Vec<Finding> {
    evaluate_declared(&lane.declared(), expected, suites, findings)
}

/// [`evaluate`] with the empty suites given directly, for a run that leaves
/// some of the lane's packages out.
fn evaluate_declared(
    empty: &[EmptySuite],
    expected: &BTreeSet<SuiteId>,
    suites: &[SuiteOutcome],
    mut findings: Vec<Finding>,
) -> Vec<Finding> {
    let declared: BTreeSet<SuiteId> = empty.iter().map(EmptySuite::id).collect();
    let mut ran = BTreeSet::new();
    for suite in suites {
        ran.insert(&suite.id);
        if declared.contains(&suite.id) {
            if suite.running != 0 || suite.counts.filtered != 0 {
                findings.push(Finding::DeclaredButNotEmpty {
                    suite: suite.id.clone(),
                    running: suite.running,
                    counts: suite.counts,
                });
            }
        } else if suite.counts.passed == 0 {
            findings.push(Finding::Undeclared {
                suite: suite.id.clone(),
            });
        }
    }
    for suite in &declared {
        if !ran.contains(suite) {
            findings.push(Finding::DeclaredButAbsent {
                suite: suite.clone(),
            });
        }
    }
    for suite in expected {
        if !ran.contains(suite) {
            findings.push(Finding::NeverRan {
                suite: suite.clone(),
            });
        }
    }
    if suites.is_empty() && findings.is_empty() {
        findings.push(Finding::NoSuites);
    }
    findings
}

#[string_edge]
fn lane_named(name: &str) -> Option<&'static Lane> {
    LANES.iter().find(|lane| lane.name == name)
}

/// A lane's empty-suite declarations are valid only for the package and
/// feature scope that `make ci` assigned to that lane.
fn validate_lane_selection(lane: &Lane, cargo_args: &[OsString]) -> Result<()> {
    let selection = TestSuiteSelection::from_cargo_args(cargo_args)?;
    let mut all_features = false;
    let mut other_features = false;
    for argument in cargo_args {
        let Some(argument) = argument.to_str() else {
            continue;
        };
        match feature_argument(argument) {
            FeatureArgument::End => break,
            FeatureArgument::AllFeatures => all_features = true,
            FeatureArgument::OtherFeatures => other_features = true,
            FeatureArgument::Other => {}
        }
    }
    let lane_kind = LaneKind::from_name(lane.name);
    let packages_match = match lane_kind {
        LaneKind::DefaultWorkspace | LaneKind::AllFeaturesWorkspace => {
            matches!(selection.packages, Packages::Workspace { ref excluded } if excluded.is_empty())
        }
        LaneKind::DefaultFslSemantics => {
            selection.packages
                == Packages::Named(vec![
                    "fsl-semantics".to_owned(),
                    "fsl-semantics-check".to_owned(),
                ])
        }
        LaneKind::DefaultFslCst => {
            selection.packages == Packages::Named(vec!["fsl-cst".to_owned()])
        }
    };
    let expects_all_features = matches!(lane_kind, LaneKind::AllFeaturesWorkspace);
    if packages_match && all_features == expects_all_features && !other_features {
        Ok(())
    } else {
        Err(Error::TestSuitesLaneMismatch { lane: lane.name })
    }
}

fn cargo() -> OsString {
    std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into())
}

fn io_error(what: &'static str) -> impl FnOnce(io::Error) -> Error {
    move |source| Error::TestSuitesIo { what, source }
}

fn cargo_failed(step: &'static str, status: std::process::ExitStatus) -> Error {
    Error::TestSuitesCargoFailed {
        step,
        status: status.code(),
    }
}

/// The `cargo test --no-run` that enumerates the suites of `cargo test
/// <cargo_args>`: the same arguments, directory and build directory as the
/// run itself.
fn enumerate_command(
    workspace_root: &Path,
    cargo_args: &[OsString],
    target_dir: Option<&Path>,
) -> Command {
    let mut command = Command::new(cargo());
    command
        .args([
            "test",
            "--no-run",
            "--message-format=json-render-diagnostics",
        ])
        .args(cargo_args)
        .current_dir(workspace_root)
        .stdin(Stdio::null())
        .stderr(Stdio::inherit());
    if let Some(target_dir) = target_dir {
        command.env("CARGO_TARGET_DIR", target_dir);
    }
    command
}

/// The `cargo test <cargo_args>` run whose output is checked. Its standard
/// streams are left for the caller to connect.
fn test_command(
    workspace_root: &Path,
    cargo_args: &[OsString],
    target_dir: Option<&Path>,
) -> Command {
    let mut command = Command::new(cargo());
    command
        .arg("test")
        .args(cargo_args)
        .current_dir(workspace_root)
        .env("CARGO_TERM_COLOR", "never")
        .stdin(Stdio::null());
    if let Some(target_dir) = target_dir {
        command.env("CARGO_TARGET_DIR", target_dir);
    }
    command
}

/// Build every test target `cargo test <args>` will run and read its suite
/// identities. Compiler diagnostics go to stderr as cargo renders them.
fn read_artifacts(
    workspace_root: &Path,
    cargo_args: &[OsString],
    target_dir: Option<&Path>,
    selected_package_ids: &BTreeSet<String>,
) -> Result<Artifacts> {
    let output = enumerate_command(workspace_root, cargo_args, target_dir)
        .output()
        .map_err(io_error("cannot spawn cargo test --no-run"))?;
    if !output.status.success() {
        return Err(cargo_failed("cargo test --no-run", output.status));
    }
    Artifacts::from_cargo_json(
        &String::from_utf8_lossy(&output.stdout),
        workspace_root,
        selected_package_ids,
    )
    .map_err(|source| Error::TestSuitesArtifacts { source })
}

/// The `cargo metadata --no-deps` that lists the workspace's packages. The
/// flags that decide whether cargo may touch the lock file or the network
/// (`--locked`, `--offline`, `--frozen`) are passed on from the test
/// arguments; nothing else is.
fn metadata_command(workspace_root: &Path, cargo_args: &[OsString]) -> Command {
    read_only_command(
        workspace_root,
        cargo_args,
        &["metadata", "--no-deps", "--format-version", "1"],
    )
}

/// A non-compiling `cargo` query (`metadata`, `tree`) with `leading` as its
/// arguments, in the form [`metadata_command`] describes.
#[string_edge]
fn read_only_command(workspace_root: &Path, cargo_args: &[OsString], leading: &[&str]) -> Command {
    let mut command = Command::new(cargo());
    command
        .args(leading)
        .current_dir(workspace_root)
        .stdin(Stdio::null())
        .stderr(Stdio::inherit());
    for argument in cargo_args {
        match argument.to_str() {
            Some("--") => break,
            Some("--locked" | "--offline" | "--frozen") => {
                command.arg(argument);
            }
            _ => {}
        }
    }
    command
}

/// The packages of the workspace, from `cargo metadata`.
fn read_workspace(workspace_root: &Path, cargo_args: &[OsString]) -> Result<Workspace> {
    let output = metadata_command(workspace_root, cargo_args)
        .output()
        .map_err(io_error("cannot spawn cargo metadata"))?;
    if !output.status.success() {
        return Err(cargo_failed("cargo metadata", output.status));
    }
    Workspace::from_cargo_metadata(&String::from_utf8_lossy(&output.stdout))
        .map_err(|source| Error::TestSuitesArtifacts { source })
}

/// The resolve of the whole workspace, with dependencies, under the default
/// features or under `--all-features`.
fn read_resolution(
    workspace_root: &Path,
    cargo_args: &[OsString],
    all_features: bool,
) -> Result<Resolution> {
    let leading: &[&str] = if all_features {
        &["metadata", "--format-version", "1", "--all-features"]
    } else {
        &["metadata", "--format-version", "1"]
    };
    let output = read_only_command(workspace_root, cargo_args, leading)
        .output()
        .map_err(io_error("cannot spawn cargo metadata"))?;
    if !output.status.success() {
        return Err(cargo_failed("cargo metadata", output.status));
    }
    Resolution::from_cargo_metadata(&String::from_utf8_lossy(&output.stdout))
        .map_err(|source| Error::TestSuitesArtifacts { source })
}

/// The per-unit resolve `cargo tree` gives the workspace on the host platform
/// the lane compiles for, under the default features or `--all-features`, with
/// `skip` left out. Host and target units of a package stay apart.
pub(crate) fn read_tree_features(
    workspace_root: &Path,
    cargo_args: &[OsString],
    all_features: bool,
    skip: &[String],
) -> Result<TreeFeatures> {
    let mut leading = vec!["tree", "--workspace"];
    if all_features {
        leading.push("--all-features");
    }
    leading.extend([
        "-e",
        "normal,build,dev",
        "--prefix",
        "depth",
        "--format",
        "@{p}|{f}",
    ]);
    let mut command = read_only_command(workspace_root, cargo_args, &leading);
    for name in skip {
        command.args(["--exclude", name.as_str()]);
    }
    let output = command
        .output()
        .map_err(io_error("cannot spawn cargo tree"))?;
    if !output.status.success() {
        return Err(cargo_failed("cargo tree", output.status));
    }
    Ok(TreeFeatures::from_cargo_tree(&String::from_utf8_lossy(
        &output.stdout,
    )))
}

/// The members of `candidates` that can be left out. A candidate stays out
/// only if its compile units in the default workspace resolve are the ones it
/// has under `--all-features` (so the default lane already ran it on that
/// compile), and leaving the remaining ones out changes the resolved features
/// of no package that stays. Both are read from cargo's own resolver.
fn verified_skips(
    workspace_root: &Path,
    cargo_args: &[OsString],
    candidates: &[String],
) -> Result<Vec<String>> {
    let default = read_tree_features(workspace_root, cargo_args, false, &[])?;
    let full = read_tree_features(workspace_root, cargo_args, true, &[])?;
    let same_compile: Vec<String> = candidates
        .iter()
        .filter(|candidate| default.compiles_same_as(&full, candidate))
        .cloned()
        .collect();
    settle(&same_compile, &full, &mut |skip| {
        read_tree_features(workspace_root, cargo_args, true, skip)
    })
}

/// What the all-features lane does with each package (QSL-825). The resolve
/// of the workspace in both lanes nominates the packages whose compile
/// `--all-features` cannot change; cargo's per-unit resolve then confirms
/// that leaving them out changes nothing for the packages that stay, and a
/// nominee it cannot confirm runs.
pub(crate) fn all_features_decisions(
    workspace_root: &Path,
    cargo_args: &[OsString],
) -> Result<Vec<Decision>> {
    let default = read_resolution(workspace_root, cargo_args, false)?;
    let all = read_resolution(workspace_root, cargo_args, true)?;
    let mut decisions =
        decide(&default, &all).map_err(|source| Error::TestSuitesArtifacts { source })?;
    let verified = verified_skips(workspace_root, cargo_args, &skipped(&decisions))?;
    for decision in &mut decisions {
        if decision.verdict == Verdict::Skip && !verified.contains(&decision.package) {
            decision.verdict = Verdict::Run(KeepReason::ExclusionChangesResolve);
        }
    }
    Ok(decisions)
}

/// `cargo_args` plus one `--exclude` per skipped package, placed before any
/// `--` because cargo reads package selection only there.
#[string_edge]
fn exclude_arguments(cargo_args: &[OsString], skipped: &[String]) -> Vec<OsString> {
    let at = cargo_args
        .iter()
        .position(|argument| argument.to_str() == Some("--"))
        .unwrap_or(cargo_args.len());
    let (selection, rest) = cargo_args.split_at(at);
    let excludes = skipped
        .iter()
        .flat_map(|name| [OsString::from("--exclude"), OsString::from(name)]);
    selection
        .iter()
        .cloned()
        .chain(excludes)
        .chain(rest.iter().cloned())
        .collect()
}

/// Run `cargo test <args>`, echoing its output as it arrives and feeding it to
/// the parser. Stdout and stderr share one pipe so headers and summaries keep
/// their order.
fn run_tests(
    workspace_root: &Path,
    cargo_args: &[OsString],
    target_dir: Option<&Path>,
    parser: &mut RunParser<'_>,
    echo: &mut impl Write,
) -> Result<()> {
    let (reader, writer) = io::pipe().map_err(io_error("cannot create the output pipe"))?;
    let mut command = test_command(workspace_root, cargo_args, target_dir);
    command
        .stdout(
            writer
                .try_clone()
                .map_err(io_error("cannot share the output pipe"))?,
        )
        .stderr(writer);
    let mut child = command
        .spawn()
        .map_err(io_error("cannot spawn cargo test"))?;
    // The command owns the pipe's write ends; reading reaches EOF only once
    // the child's copies are the last ones.
    drop(command);
    let status = reap(&mut child, stream_output(reader, parser, echo))?;
    if status.success() {
        Ok(())
    } else {
        Err(cargo_failed("cargo test", status))
    }
}

/// Read the run's output to its end, echoing every line and feeding it to the
/// parser. The first read or echo failure ends the loop and is returned.
fn stream_output(
    reader: io::PipeReader,
    parser: &mut RunParser<'_>,
    echo: &mut impl Write,
) -> Result<()> {
    let mut reader = BufReader::new(reader);
    let mut buffer = Vec::new();
    loop {
        buffer.clear();
        let read = reader
            .read_until(b'\n', &mut buffer)
            .map_err(io_error("cannot read cargo test output"))?;
        if read == 0 {
            break;
        }
        echo.write_all(&buffer)
            .map_err(io_error("cannot echo cargo test output"))?;
        let line = String::from_utf8_lossy(&buffer);
        parser.feed(line.trim_end_matches(['\n', '\r']));
    }
    Ok(())
}

/// Wait for `child` so it is not left unreaped. After a failed `streamed`
/// (a read or echo failure) the child is killed first, then waited for; the
/// stream failure is what is returned, even if the kill or the wait also
/// fails. Only the cargo process is killed: test processes it started are not
/// tracked here and end when they next write to the closed pipe.
fn reap(child: &mut std::process::Child, streamed: Result<()>) -> Result<std::process::ExitStatus> {
    if streamed.is_err() {
        // The child may already have exited; either way it is waited for below.
        let _ = child.kill();
    }
    let waited = child.wait().map_err(io_error("cannot wait for cargo test"));
    streamed.and(waited)
}

/// The lane's empty-suite declarations that belong to a package the run
/// selects: a suite of an `--exclude`d package does not run, so declaring it
/// empty would be a stale declaration.
fn in_scope(
    declared: &[EmptySuite],
    workspace: Option<&Workspace>,
    workspace_root: &Path,
    selection: &TestSuiteSelection,
) -> Vec<EmptySuite> {
    let (Some(workspace), Packages::Workspace { excluded }) = (workspace, &selection.packages)
    else {
        return declared.to_vec();
    };
    declared
        .iter()
        .filter(|suite| {
            workspace
                .owner(workspace_root, suite.source)
                .is_none_or(|owner| !excluded.iter().any(|name| name == owner))
        })
        .copied()
        .collect()
}

/// Run the lane's `cargo test` and check its suites. `target_dir` overrides
/// cargo's own build directory for both cargo invocations; `echo` receives
/// the test run's output as it arrives.
pub fn run_lane(
    workspace_root: &Path,
    lane: &Lane,
    cargo_args: &[OsString],
    target_dir: Option<&Path>,
    echo: &mut impl Write,
) -> Result<String> {
    let selection = TestSuiteSelection::from_cargo_args(cargo_args)?;
    let workspace = read_workspace(workspace_root, cargo_args)?;
    let selected_package_ids = workspace.select_ids(&selection.packages);
    let artifacts = read_artifacts(
        workspace_root,
        cargo_args,
        target_dir,
        &selected_package_ids,
    )?;
    let doc_packages = selection
        .doctests
        .then(|| workspace.select(&selection.packages))
        .transpose()?;
    let empty = in_scope(
        &lane.declared(),
        Some(&workspace),
        workspace_root,
        &selection,
    );
    let mut parser = RunParser::new(&artifacts, workspace_root);
    run_tests(workspace_root, cargo_args, target_dir, &mut parser, echo)?;
    let (suites, findings) = parser.finish();
    let findings = evaluate_declared(
        &empty,
        &artifacts.expected_suites(doc_packages.as_ref()),
        &suites,
        findings,
    );
    if !findings.is_empty() {
        let mut summary = format!(
            "test-suites: lane {}: {} finding(s)\n",
            lane.name,
            findings.len()
        );
        for finding in &findings {
            summary.push_str(&format!("  {finding}\n"));
        }
        return Err(Error::TestSuitesFound { summary });
    }
    let mut summary = format!(
        "test-suites: lane {}: {} suites ran tests, {} declared empty:\n",
        lane.name,
        suites.len().saturating_sub(empty.len()),
        empty.len()
    );
    for empty in &empty {
        summary.push_str(&format!("  {}: {}\n", empty.id(), empty.reason));
    }
    Ok(summary)
}

/// `cargo xtask test-suites <lane> [<cargo test args>]`.
pub fn run(workspace_root: &Path, operands: &[OsString]) -> Result<String> {
    let empty_corpus_areas = empty_source_corpus_areas(workspace_root)?;
    if !empty_corpus_areas.is_empty() {
        return Err(Error::TestSuitesFound {
            summary: format!(
                "test-suites: source corpus area(s) have no .native programs: {}",
                empty_corpus_areas.join(", ")
            ),
        });
    }
    let known = || {
        LANES
            .iter()
            .map(|lane| lane.name)
            .collect::<Vec<_>>()
            .join(", ")
    };
    let (name, cargo_args) =
        operands
            .split_first()
            .ok_or_else(|| Error::TestSuitesUnknownLane {
                lane: String::new(),
                known: known(),
            })?;
    let name = name.to_string_lossy();
    let lane = lane_named(&name).ok_or_else(|| Error::TestSuitesUnknownLane {
        lane: name.to_string(),
        known: known(),
    })?;
    validate_lane_selection(lane, cargo_args)?;
    let mut stdout = io::stdout().lock();
    if !matches!(
        LaneKind::from_name(lane.name),
        LaneKind::AllFeaturesWorkspace
    ) {
        return run_lane(workspace_root, lane, cargo_args, None, &mut stdout);
    }
    // QSL-825: the default lane ran every package; this one runs those whose
    // compile `--all-features` can change.
    let decisions = all_features_decisions(workspace_root, cargo_args)?;
    for decision in &decisions {
        writeln!(stdout, "test-suites: {decision}")
            .map_err(io_error("cannot echo the package decisions"))?;
    }
    let cargo_args = exclude_arguments(cargo_args, &skipped(&decisions));
    run_lane(workspace_root, lane, &cargo_args, None, &mut stdout)
}

/// Existing source-corpus areas must have a program. Missing directories are
/// allowed while QSL-2039..2045 introduce the areas in stages.
#[ix_trace_rs::string_edge]
fn empty_source_corpus_areas(workspace_root: &Path) -> Result<Vec<String>> {
    let corpus = workspace_root.join("tests/corpus");
    let mut empty = Vec::new();
    for area in source_corpus_areas() {
        let directory = corpus.join(area);
        let entries = match std::fs::read_dir(&directory) {
            Ok(entries) => entries,
            Err(error) if error.kind() == io::ErrorKind::NotFound => continue,
            Err(source) => {
                return Err(Error::TestSuitesIo {
                    what: "cannot inspect source corpus area",
                    source,
                });
            }
        };
        let mut has_program = false;
        for entry in entries {
            let entry = entry.map_err(|source| Error::TestSuitesIo {
                what: "cannot read source corpus area entry",
                source,
            })?;
            if entry
                .file_type()
                .map_err(|source| Error::TestSuitesIo {
                    what: "cannot inspect source corpus entry",
                    source,
                })?
                .is_file()
                && entry
                    .file_name()
                    .to_str()
                    .is_some_and(|name| name.ends_with(".native"))
            {
                has_program = true;
                break;
            }
        }
        if !has_program {
            empty.push(format!("tests/corpus/{area}"));
        }
    }
    Ok(empty)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn source_corpus_suite() -> SuiteId {
        SuiteId {
            source: "tests/it/main.rs".to_owned(),
            kind: SuiteKind::Tests,
        }
    }

    #[test]
    fn removing_source_corpus_from_the_selected_root_suite_is_a_finding() {
        let findings =
            required_source_corpus_test_findings(&source_corpus_suite(), &BTreeSet::new());

        assert_eq!(findings.len(), 7);
        for area in source_corpus_areas() {
            assert!(findings.contains(&Finding::RequiredTestNotSelected {
                suite: source_corpus_suite(),
                test: format!("source_corpus::corpus_{area}"),
            }));
        }
    }

    #[test]
    fn selecting_every_source_corpus_area_test_satisfies_the_ci_guard() {
        let selected = source_corpus_areas()
            .map(|area| format!("source_corpus::corpus_{area}"))
            .collect();

        assert!(required_source_corpus_test_findings(&source_corpus_suite(), &selected).is_empty());
    }

    #[test]
    fn suite_output_missing_corpus_selection_tests_is_a_finding() {
        let artifacts = artifacts_from(&[workspace_artifact(
            Some("target/debug/deps/it-test"),
            "tests/it/main.rs",
            "it",
            false,
            ".",
        )]);
        let mut parser = RunParser::new(&artifacts, Path::new(ROOT));
        parser.feed("     Running tests/it/main.rs (target/debug/deps/it-test)");
        parser.feed("running 1 test");
        parser.feed("test unrelated_test ... ok");
        parser.feed("test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out");

        let (_, findings) = parser.finish();
        assert!(findings.contains(&Finding::RequiredTestNotSelected {
            suite: source_corpus_suite(),
            test: "source_corpus::corpus_values".to_owned(),
        }));
    }

    #[test]
    fn an_existing_source_corpus_area_without_a_program_is_not_empty_suite_safe() {
        let workspace = tempfile::tempdir().unwrap();
        let empty_area = workspace.path().join("tests/corpus/values");
        std::fs::create_dir_all(&empty_area).unwrap();

        assert_eq!(
            empty_source_corpus_areas(workspace.path()).unwrap(),
            ["tests/corpus/values"]
        );
    }

    #[test]
    fn absent_source_corpus_areas_are_allowed_during_staged_rollout() {
        let workspace = tempfile::tempdir().unwrap();

        assert!(empty_source_corpus_areas(workspace.path())
            .unwrap()
            .is_empty());
    }

    #[test]
    fn a_source_corpus_area_with_a_program_passes_the_empty_suite_guard() {
        let workspace = tempfile::tempdir().unwrap();
        let area = workspace.path().join("tests/corpus/values");
        std::fs::create_dir_all(&area).unwrap();
        std::fs::write(area.join("one.native"), "program").unwrap();

        assert!(empty_source_corpus_areas(workspace.path())
            .unwrap()
            .is_empty());
    }
    use ix_trace_rs::trace;

    const ROOT: &str = "/ws";
    type MalformedFieldCase = (&'static str, fn(&mut serde_json::Value));

    /// Sections copied from a retained QSL#670 gate log, with an empty-suite
    /// fixture standing in for the removed workspace crate: a nonzero unit
    /// suite, a zero-test unit suite, a zero-test binary suite, and zero-test
    /// doc-test suites. The unit sections come from Cargo's unit-test phase
    /// and the doc-test sections from its doc-test phase, so their order here
    /// follows Cargo's order for this subset, not one contiguous log slice.
    const PRODUCER_LOG: &str = r"     Running unittests src/lib.rs (target/debug/deps/fsl_analyze-ef5a3cd7850e747b)

running 5 tests
test zone_check::dbm::tests::tc_693_includes_orders_a_strict_bound_inside_its_non_strict_twin ... ok
test zone_check::dbm::tests::tc_693_operations_agree_with_the_grid_reference ... ok
test zone_check::dbm::tests::tc_693_zero_up_constrain_reset_give_the_stated_zones ... ok
test zone_check::scale::tests::tc_693_a_huge_constant_scales_and_computes_without_overflow ... ok
test zone_check::scale::tests::tc_693_constants_scale_by_the_lcm_of_their_denominators ... ok

test result: ok. 5 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 1.55s

     Running unittests src/lib.rs (target/debug/deps/empty_suite-5c690327f0f96fda)

running 0 tests

test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

     Running unittests src/bin/fsl-bench-probe.rs (target/debug/deps/fsl_bench_probe-6b51de41aa582e2f)

running 0 tests

test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

   Doc-tests fsl_analyze

running 0 tests

test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

   Doc-tests empty_suite

running 0 tests

test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

";

    const EMPTY_UNIT: &str = "tests/fixtures/empty-suite/src/lib.rs";
    const EMPTY_DOC: &str = "tests/fixtures/empty-suite/src/lib.rs (doctests)";
    const EMPTY_UNIT_SECTION: &str = "     Running unittests src/lib.rs (target/debug/deps/empty_suite-5c690327f0f96fda)\n\nrunning 0 tests\n\ntest result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s\n\n";
    const ANALYZE_DOC_SECTION: &str = "   Doc-tests fsl_analyze\n\nrunning 0 tests\n\ntest result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s\n\n";
    const ANALYZE_UNIT: &str = "fsl-analyze/src/lib.rs";
    const ANALYZE_DOC: &str = "fsl-analyze/src/lib.rs (doctests)";
    const PROBE: &str = "fsl-bench/src/bin/fsl-bench-probe.rs";
    const EMPTY_PACKAGE: &str = "tests/fixtures/empty-suite";

    fn package_id_for_manifest(manifest_path: &str) -> String {
        let package_dir = Path::new(manifest_path)
            .parent()
            .expect("fixture manifest has a package directory")
            .to_path_buf();
        let package = package_dir
            .file_name()
            .expect("fixture package directory has a name")
            .to_string_lossy();
        format!("path+file://{}#{}@0.1.0", package_dir.display(), package)
    }

    /// One `compiler-artifact` message as cargo prints it, with every field
    /// the guard reads.
    fn artifact_json_with_package_id(
        package_id: &str,
        executable: Option<&str>,
        source_path: &str,
        name: &str,
        doctest: bool,
        manifest_path: &str,
    ) -> serde_json::Value {
        serde_json::json!({
            "reason": "compiler-artifact",
            "package_id": package_id,
            "manifest_path": manifest_path,
            "target": {
                "src_path": source_path,
                "name": name,
                "doctest": doctest,
            },
            "profile": { "test": executable.is_some() },
            "executable": executable,
        })
    }

    fn artifact_json(
        executable: Option<&str>,
        source_path: &str,
        name: &str,
        doctest: bool,
        manifest_path: &str,
    ) -> serde_json::Value {
        artifact_json_with_package_id(
            &package_id_for_manifest(manifest_path),
            executable,
            source_path,
            name,
            doctest,
            manifest_path,
        )
    }

    fn workspace_artifact(
        executable: Option<&str>,
        source: &str,
        name: &str,
        doctest: bool,
        package: &str,
    ) -> String {
        artifact_json(
            executable.map(|path| format!("{ROOT}/{path}")).as_deref(),
            &format!("{ROOT}/{source}"),
            name,
            doctest,
            &format!("{ROOT}/{package}/Cargo.toml"),
        )
        .to_string()
    }

    fn artifacts_from(lines: &[String]) -> Artifacts {
        let selected_package_ids = selected_fixture_package_ids(lines);
        Artifacts::from_cargo_json(&lines.join("\n"), Path::new(ROOT), &selected_package_ids)
            .expect("artifact lines")
    }

    /// The build behind [`PRODUCER_LOG`], plus the targets a build also
    /// reports and `cargo test` does not run as suites: a workspace library
    /// built only as a dependency (`fsl-cst`) and a registry dependency.
    fn artifacts() -> Artifacts {
        artifacts_from(&[
            workspace_artifact(
                Some("target/debug/deps/fsl_analyze-ef5a3cd7850e747b"),
                ANALYZE_UNIT,
                "fsl_analyze",
                true,
                "fsl-analyze",
            ),
            workspace_artifact(
                Some("target/debug/deps/empty_suite-5c690327f0f96fda"),
                EMPTY_UNIT,
                "empty_suite",
                true,
                EMPTY_PACKAGE,
            ),
            workspace_artifact(
                Some("target/debug/deps/fsl_bench_probe-6b51de41aa582e2f"),
                PROBE,
                "fsl-bench-probe",
                false,
                "fsl-bench",
            ),
            workspace_artifact(None, EMPTY_UNIT, "empty_suite", true, EMPTY_PACKAGE),
            workspace_artifact(None, "fsl-cst/src/lib.rs", "fsl_cst", true, "fsl-cst"),
            artifact_json(
                None,
                "/registry/serde-1.0.0/src/lib.rs",
                "serde",
                true,
                "/registry/serde-1.0.0/Cargo.toml",
            )
            .to_string(),
            "a line that is not a JSON message is skipped".to_owned(),
        ])
    }

    fn lane(empty: &'static [EmptySuite]) -> Lane {
        Lane {
            name: "test",
            extra: &[],
            empty,
        }
    }

    const DECLARES_EMPTY: &[EmptySuite] = &[
        EmptySuite {
            source: EMPTY_UNIT,
            kind: SuiteKind::Tests,
            reason: "fixture has no unit tests",
        },
        EmptySuite {
            source: "fsl-bench/src/bin/fsl-bench-probe.rs",
            kind: SuiteKind::Tests,
            reason: "probe binary",
        },
        EmptySuite {
            source: "fsl-analyze/src/lib.rs",
            kind: SuiteKind::Doctests,
            reason: "no doc example",
        },
        EmptySuite {
            source: EMPTY_UNIT,
            kind: SuiteKind::Doctests,
            reason: "fixture has no doc example",
        },
    ];

    fn manifest_of(package: &str) -> PathBuf {
        PathBuf::from(format!("{ROOT}/{package}/Cargo.toml"))
    }

    /// The packages the fixture build selects for doc-tests, including the
    /// synthetic empty-suite package represented in [`PRODUCER_LOG`].
    fn doc_packages() -> Option<BTreeSet<PathBuf>> {
        Some(
            [
                manifest_of("fsl-analyze"),
                manifest_of("fsl-bench"),
                manifest_of(EMPTY_PACKAGE),
            ]
            .into_iter()
            .collect(),
        )
    }

    fn check_selecting(
        lane: &Lane,
        doc_packages: Option<BTreeSet<PathBuf>>,
        log: &str,
    ) -> Vec<String> {
        let artifacts = artifacts();
        let mut parser = RunParser::new(&artifacts, Path::new(ROOT));
        for line in log.lines() {
            parser.feed(line);
        }
        let (suites, findings) = parser.finish();
        evaluate(
            lane,
            &artifacts.expected_suites(doc_packages.as_ref()),
            &suites,
            findings,
        )
        .iter()
        .map(ToString::to_string)
        .collect()
    }

    fn check(lane: &Lane, log: &str) -> Vec<String> {
        check_selecting(lane, doc_packages(), log)
    }

    fn not_empty(suite: &str, running: u64, counts: [u64; 5]) -> String {
        let [passed, failed, ignored, measured, filtered] = counts;
        format!(
            "{suite}: declared empty, but it registers tests (running {running}: {passed} passed, \
             {failed} failed, {ignored} ignored, {measured} measured, {filtered} filtered out); \
             remove the declaration"
        )
    }

    fn never_ran(suite: &str) -> String {
        format!("{suite}: selected by the cargo arguments but never ran")
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-5", "NFR-014-AC-6")]
    fn undeclared_zero_test_suites_fail() {
        let undeclared =
            |suite: &str| format!("{suite}: 0 tests passed and the lane does not declare it empty");
        assert_eq!(
            check(&lane(&[]), PRODUCER_LOG),
            vec![
                undeclared(EMPTY_UNIT),
                undeclared(PROBE),
                undeclared(ANALYZE_DOC),
                undeclared(EMPTY_DOC),
            ]
        );
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-5", "NFR-014-AC-6")]
    fn declared_zero_test_suites_pass_beside_a_nonzero_one() {
        assert_eq!(
            check(&lane(DECLARES_EMPTY), PRODUCER_LOG),
            Vec::<String>::new()
        );
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-8")]
    fn a_built_test_target_that_never_ran_fails() {
        let log = PRODUCER_LOG.replace(EMPTY_UNIT_SECTION, "");
        assert_eq!(
            check(&lane(DECLARES_EMPTY), &log),
            vec![
                format!("{EMPTY_UNIT}: declared empty, but it did not run"),
                never_ran(EMPTY_UNIT),
            ]
        );
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-5", "NFR-014-AC-7")]
    fn a_declared_suite_that_gains_a_passing_test_fails() {
        let log = PRODUCER_LOG.replacen(
            "running 0 tests\n\ntest result: ok. 0 passed",
            "running 1 test\n\ntest result: ok. 1 passed",
            1,
        );
        assert_eq!(
            check(&lane(DECLARES_EMPTY), &log),
            vec![not_empty(EMPTY_UNIT, 1, [1, 0, 0, 0, 0])]
        );
    }

    /// The ignored-drift control: `libtest` prints `running 1 test` and
    /// `0 passed; 1 ignored` for a suite whose only test is `#[ignore]`.
    #[test]
    #[trace("TC-950", "NFR-014-AC-5", "NFR-014-AC-7")]
    fn a_declared_suite_that_gains_an_ignored_test_fails() {
        let log = PRODUCER_LOG.replacen(
            "running 0 tests\n\ntest result: ok. 0 passed; 0 failed; 0 ignored",
            "running 1 test\n\ntest result: ok. 0 passed; 0 failed; 1 ignored",
            1,
        );
        assert_eq!(
            check(&lane(DECLARES_EMPTY), &log),
            vec![not_empty(EMPTY_UNIT, 1, [0, 0, 1, 0, 0])]
        );
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-5", "NFR-014-AC-7")]
    fn a_declared_suite_that_gains_a_measured_test_fails() {
        let log = PRODUCER_LOG.replacen(
            "running 0 tests\n\ntest result: ok. 0 passed; 0 failed; 0 ignored; 0 measured",
            "running 1 test\n\ntest result: ok. 0 passed; 0 failed; 0 ignored; 1 measured",
            1,
        );
        assert_eq!(
            check(&lane(DECLARES_EMPTY), &log),
            vec![not_empty(EMPTY_UNIT, 1, [0, 0, 0, 1, 0])]
        );
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-5", "NFR-014-AC-7")]
    fn a_declared_suite_whose_tests_are_all_filtered_out_is_not_empty() {
        let log = PRODUCER_LOG.replacen(
            "running 0 tests\n\ntest result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out",
            "running 0 tests\n\ntest result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 4 filtered out",
            1,
        );
        assert_eq!(
            check(&lane(DECLARES_EMPTY), &log),
            vec![not_empty(EMPTY_UNIT, 0, [0, 0, 0, 0, 4])]
        );
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-5", "NFR-014-AC-6")]
    fn an_undeclared_suite_whose_tests_are_all_ignored_fails() {
        let log = PRODUCER_LOG.replace(
            "test result: ok. 5 passed; 0 failed; 0 ignored",
            "test result: ok. 0 passed; 0 failed; 5 ignored",
        );
        assert_eq!(
            check(&lane(DECLARES_EMPTY), &log),
            vec![format!(
                "{ANALYZE_UNIT}: 0 tests passed and the lane does not declare it empty"
            )]
        );
    }

    /// A declared doctest suite that does not run is refused as declared and
    /// as selected.
    #[test]
    #[trace("TC-950", "NFR-014-AC-8", "NFR-014-AC-5")]
    fn a_missing_declared_doctest_suite_fails() {
        let log = PRODUCER_LOG.replace(ANALYZE_DOC_SECTION, "");
        assert_eq!(
            check(&lane(DECLARES_EMPTY), &log),
            vec![
                format!("{ANALYZE_DOC}: declared empty, but it did not run"),
                never_ran(ANALYZE_DOC),
            ]
        );
    }

    const DECLARES_NO_ANALYZE_DOC: &[EmptySuite] = &[
        EmptySuite {
            source: EMPTY_UNIT,
            kind: SuiteKind::Tests,
            reason: "fixture has no unit tests",
        },
        EmptySuite {
            source: "fsl-bench/src/bin/fsl-bench-probe.rs",
            kind: SuiteKind::Tests,
            reason: "probe binary",
        },
        EmptySuite {
            source: EMPTY_UNIT,
            kind: SuiteKind::Doctests,
            reason: "fixture has no doc example",
        },
    ];

    /// The doc-tests of a selected package's library are expected whether or
    /// not the lane declares them, so one cannot vanish unseen.
    #[test]
    #[trace("TC-950", "NFR-014-AC-8")]
    fn a_missing_nonallowlisted_doctest_suite_fails() {
        let log = PRODUCER_LOG.replace(ANALYZE_DOC_SECTION, "");
        assert_eq!(
            check(&lane(DECLARES_NO_ANALYZE_DOC), &log),
            vec![never_ran(ANALYZE_DOC)]
        );
        assert_eq!(
            check(&lane(DECLARES_NO_ANALYZE_DOC), PRODUCER_LOG),
            vec![format!(
                "{ANALYZE_DOC}: 0 tests passed and the lane does not declare it empty"
            )],
            "present but undeclared is the other refusal"
        );
    }

    /// `--lib` (and the other target selections) run no doc-tests, so none
    /// is expected, while the unit suites still are.
    #[test]
    #[trace("TC-950", "NFR-014-AC-1")]
    fn a_target_selection_expects_no_doctest_suite() {
        let (units, _) = PRODUCER_LOG
            .split_once("   Doc-tests")
            .expect("doc-test sections");
        let declares_units = lane(&DECLARES_EMPTY[..2]);
        assert_eq!(
            check_selecting(&declares_units, None, units),
            Vec::<String>::new()
        );
        assert_eq!(
            check_selecting(&declares_units, doc_packages(), units),
            vec![never_ran(ANALYZE_DOC), never_ran(EMPTY_DOC)]
        );
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-1")]
    fn a_doctest_library_built_only_as_a_dependency_is_not_expected() {
        let artifacts = artifacts();
        let expected = artifacts.expected_suites(doc_packages().as_ref());
        let ids: Vec<String> = expected.iter().map(ToString::to_string).collect();
        assert_eq!(
            ids,
            [ANALYZE_UNIT, ANALYZE_DOC, PROBE, EMPTY_UNIT, EMPTY_DOC],
            "neither fsl-cst nor the registry crate is a suite of this run"
        );
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-3")]
    fn a_header_naming_no_target_of_the_build_fails() {
        let log = PRODUCER_LOG.replace(
            "fsl_analyze-ef5a3cd7850e747b",
            "fsl_analyze-ffffffffffffffff",
        );
        let findings = check(&lane(DECLARES_EMPTY), &log);
        assert!(
            findings
                .iter()
                .any(|finding| finding.starts_with("unrecognised suite header")),
            "{findings:?}"
        );
        assert!(findings.contains(&never_ran(ANALYZE_UNIT)), "{findings:?}");
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-3")]
    fn a_doc_test_header_naming_no_library_fails() {
        let log = PRODUCER_LOG.replace("Doc-tests empty_suite", "Doc-tests fsl_unknown");
        assert!(check(&lane(DECLARES_EMPTY), &log)
            .iter()
            .any(|finding| finding.starts_with("unrecognised suite header")));
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-4")]
    fn a_suite_without_a_summary_fails() {
        let log = PRODUCER_LOG.replace(
            "test result: ok. 5 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 1.55s",
            "",
        );
        assert!(check(&lane(DECLARES_EMPTY), &log)
            .contains(&format!("{ANALYZE_UNIT}: no readable `test result:` line")));
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-4")]
    fn a_malformed_summary_fails() {
        for broken in [
            "test result: ok. five passed; 0 failed; 0 ignored; 0 measured; 0 filtered out",
            "test result: ok. 5 passed; 0 failed; 0 ignored; 0 measured",
            "test result: maybe. 5 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out",
        ] {
            let log = PRODUCER_LOG.replace(
                "test result: ok. 5 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out",
                broken,
            );
            assert!(
                check(&lane(DECLARES_EMPTY), &log)
                    .iter()
                    .any(|finding| finding
                        .starts_with(&format!("{ANALYZE_UNIT}: malformed `test result:` line"))),
                "{broken}"
            );
        }
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-4")]
    fn overflowing_summary_counts_fail_instead_of_becoming_a_sentinel() {
        let log = PRODUCER_LOG.replace(
            "test result: ok. 5 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out",
            "test result: ok. 18446744073709551615 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out",
        );
        let findings = check(&lane(DECLARES_EMPTY), &log);
        assert!(
            findings.iter().any(|finding| {
                finding.contains("summary counts overflow") && finding.starts_with(ANALYZE_UNIT)
            }),
            "{findings:?}"
        );
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-4")]
    fn a_suite_without_a_running_line_fails() {
        let log = PRODUCER_LOG.replace("running 5 tests\n", "");
        assert!(check(&lane(DECLARES_EMPTY), &log)
            .contains(&format!("{ANALYZE_UNIT}: no `running N tests` line")));
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-4")]
    fn a_summary_that_disagrees_with_the_running_line_fails() {
        let log = PRODUCER_LOG.replace("running 5 tests", "running 6 tests");
        assert!(check(&lane(DECLARES_EMPTY), &log).contains(&format!(
            "{ANALYZE_UNIT}: `running 6` but the summary accounts for 5 tests"
        )));
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-4")]
    fn test_output_that_looks_like_a_zero_summary_does_not_mask_the_real_one() {
        let log = PRODUCER_LOG.replace(
            "test zone_check::scale::tests::tc_693_a_huge_constant_scales_and_computes_without_overflow ... ok\n",
            "test zone_check::scale::tests::tc_693_a_huge_constant_scales_and_computes_without_overflow ... ok\ntest result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s\n",
        );
        assert_eq!(check(&lane(DECLARES_EMPTY), &log), Vec::<String>::new());
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-4")]
    fn malformed_earlier_summary_noise_does_not_mask_the_real_terminal_summary() {
        let malformed =
            "test result: ok. not-a-count passed; 0 failed; 0 ignored; 0 measured; 0 filtered out";
        let log = PRODUCER_LOG.replace(
            "test zone_check::scale::tests::tc_693_a_huge_constant_scales_and_computes_without_overflow ... ok\n",
            &format!(
                "test zone_check::scale::tests::tc_693_a_huge_constant_scales_and_computes_without_overflow ... ok\n{malformed}\n"
            ),
        );
        assert_eq!(check(&lane(DECLARES_EMPTY), &log), Vec::<String>::new());

        let terminal_is_malformed = log.replace(
            "test result: ok. 5 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out",
            malformed,
        );
        let findings = check(&lane(DECLARES_EMPTY), &terminal_is_malformed);
        assert!(
            findings.iter().any(|finding| finding.starts_with(&format!(
                "{ANALYZE_UNIT}: malformed `test result:` line: {malformed}"
            ))),
            "{findings:?}"
        );
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-4")]
    fn an_invocation_that_ran_no_suite_fails() {
        let artifacts = Artifacts::default();
        let parser = RunParser::new(&artifacts, Path::new(ROOT));
        let (suites, findings) = parser.finish();
        assert_eq!(
            evaluate(
                &lane(&[]),
                &artifacts.expected_suites(doc_packages().as_ref()),
                &suites,
                findings
            ),
            vec![Finding::NoSuites]
        );
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-3")]
    fn the_same_suite_twice_fails() {
        let twice = format!("{PRODUCER_LOG}{PRODUCER_LOG}");
        assert!(check(&lane(DECLARES_EMPTY), &twice)
            .contains(&format!("{EMPTY_UNIT}: ran more than once")));
    }

    /// One section with a relative executable path and one with an absolute
    /// path, in the shape cargo prints them. A raw literal keeps the header's
    /// leading spaces: a `\` line continuation would strip them.
    const PATH_LOG: &str = r"     Running unittests src/lib.rs (target/debug/deps/relative-1111)

running 1 test

test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

     Running tests/abs.rs (/elsewhere/target/debug/deps/absolute-2222)

running 1 test

test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s
";

    /// Every header in a log fixture keeps cargo's exact indentation, so no
    /// fixture depends on a header the parser would skip: five spaces before
    /// `Running`, three before `Doc-tests`, and the first line is not an
    /// exception.
    #[test]
    #[trace("TC-950", "NFR-014-AC-3")]
    fn log_fixtures_keep_the_exact_header_indentation() {
        for (name, log) in [("PRODUCER_LOG", PRODUCER_LOG), ("PATH_LOG", PATH_LOG)] {
            assert!(
                log.starts_with("     Running "),
                "{name} must begin with an indented Running header"
            );
            let headers: Vec<&str> = log
                .lines()
                .filter(|line| {
                    line.trim_start().starts_with("Running ")
                        || line.trim_start().starts_with("Doc-tests ")
                })
                .collect();
            assert!(!headers.is_empty(), "{name} has no header");
            for header in headers {
                let indent = header.len() - header.trim_start().len();
                let expected = if header.trim_start().starts_with("Running ") {
                    5
                } else {
                    3
                };
                assert_eq!(indent, expected, "{name}: {header:?}");
            }
        }
        for (name, section) in [
            ("EMPTY_UNIT_SECTION", EMPTY_UNIT_SECTION),
            ("ANALYZE_DOC_SECTION", ANALYZE_DOC_SECTION),
        ] {
            assert!(
                section.starts_with("     Running ") || section.starts_with("   Doc-tests "),
                "{name} lost its header indentation"
            );
        }
    }

    /// The headers of both fixtures all resolve: the parser reads every
    /// section, so no expected suite is missing for want of a header.
    #[test]
    #[trace("TC-950", "NFR-014-AC-3")]
    fn every_header_of_the_producer_fixture_resolves_to_a_suite() {
        let artifacts = artifacts();
        let mut parser = RunParser::new(&artifacts, Path::new(ROOT));
        for line in PRODUCER_LOG.lines() {
            parser.feed(line);
        }
        let (suites, findings) = parser.finish();
        assert_eq!(findings, Vec::new());
        let ran: Vec<String> = suites.iter().map(|suite| suite.id.to_string()).collect();
        assert_eq!(
            ran,
            [ANALYZE_UNIT, EMPTY_UNIT, PROBE, ANALYZE_DOC, EMPTY_DOC]
        );
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-2")]
    fn a_relative_and_an_absolute_executable_path_both_resolve() {
        let lines = [
            workspace_artifact(
                Some("target/debug/deps/relative-1111"),
                "pkg/src/lib.rs",
                "relative",
                false,
                "pkg",
            ),
            artifact_json(
                Some("/elsewhere/target/debug/deps/absolute-2222"),
                &format!("{ROOT}/pkg/tests/abs.rs"),
                "abs",
                false,
                &format!("{ROOT}/pkg/Cargo.toml"),
            )
            .to_string(),
        ];
        let artifacts = artifacts_from(&lines);
        let mut parser = RunParser::new(&artifacts, Path::new(ROOT));
        for line in PATH_LOG.lines() {
            parser.feed(line);
        }
        let (suites, findings) = parser.finish();
        assert_eq!(findings, Vec::new());
        let ran: Vec<String> = suites.iter().map(|suite| suite.id.to_string()).collect();
        assert_eq!(ran, vec!["pkg/src/lib.rs", "pkg/tests/abs.rs"]);
        assert_eq!(
            evaluate(
                &lane(&[]),
                &artifacts.expected_suites(None),
                &suites,
                findings
            ),
            Vec::new()
        );
    }

    fn decode(lines: &[String]) -> std::result::Result<Artifacts, ArtifactError> {
        let selected_package_ids = selected_fixture_package_ids(lines);
        Artifacts::from_cargo_json(&lines.join("\n"), Path::new(ROOT), &selected_package_ids)
    }

    fn selected_fixture_package_ids(lines: &[String]) -> BTreeSet<String> {
        lines
            .iter()
            .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
            .filter_map(|message| {
                let manifest = message.get("manifest_path")?.as_str()?;
                if !Path::new(manifest).starts_with(ROOT) {
                    return None;
                }
                message.get("package_id")?.as_str().map(ToOwned::to_owned)
            })
            .collect()
    }

    fn valid_artifact() -> serde_json::Value {
        artifact_json(
            Some("/ws/target/debug/deps/p-1111"),
            "/ws/pkg/src/lib.rs",
            "p",
            true,
            "/ws/pkg/Cargo.toml",
        )
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-2")]
    fn a_line_that_starts_like_a_message_but_is_not_json_is_refused() {
        let error =
            decode(&["{\"reason\": \"compiler-artifact\"".to_owned()]).expect_err("invalid JSON");
        assert!(matches!(error, ArtifactError::Json(_)), "{error}");
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-2")]
    fn a_compiler_artifact_with_a_missing_or_mistyped_field_is_refused() {
        let cases: [MalformedFieldCase; 11] = [
            ("package_id", |m| {
                m.as_object_mut().expect("object").remove("package_id");
            }),
            ("package_id", |m| m["package_id"] = 7.into()),
            ("target", |m| {
                m.as_object_mut().expect("object").remove("target");
            }),
            ("target.src_path", |m| m["target"]["src_path"] = 7.into()),
            ("target.name", |m| m["target"]["name"] = 7.into()),
            ("target.doctest", |m| m["target"]["doctest"] = "yes".into()),
            ("profile", |m| {
                m.as_object_mut().expect("object").remove("profile");
            }),
            ("profile.test", |m| m["profile"]["test"] = "yes".into()),
            ("manifest_path", |m| {
                m.as_object_mut().expect("object").remove("manifest_path");
            }),
            ("executable", |m| m["executable"] = 7.into()),
            ("executable", |m| {
                m.as_object_mut().expect("object").remove("executable");
            }),
        ];
        for (field, break_it) in cases {
            let mut message = valid_artifact();
            break_it(&mut message);
            let error = decode(&[message.to_string()]).expect_err(field);
            assert!(
                matches!(&error, ArtifactError::MalformedField { field: named } if *named == field),
                "{field}: {error}"
            );
        }
        decode(&[valid_artifact().to_string()]).expect("the unbroken message decodes");
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-2")]
    fn messages_that_are_not_compiler_artifacts_are_ignored_whatever_their_shape() {
        let artifacts = decode(&[
            r#"{"reason":"build-finished","success":true}"#.to_owned(),
            r#"{"reason":"compiler-message","message":7}"#.to_owned(),
            r#"{"no_reason":true}"#.to_owned(),
        ])
        .expect("decodes");
        assert!(artifacts.executables.is_empty() && artifacts.doc_libraries.is_empty());
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-2")]
    fn two_targets_sharing_an_executable_path_are_refused() {
        let mut other = valid_artifact();
        other["target"]["src_path"] = "/ws/pkg/tests/other.rs".into();
        let error = decode(&[valid_artifact().to_string(), other.to_string()])
            .expect_err("duplicate executable");
        assert!(
            matches!(&error, ArtifactError::DuplicateExecutable { first, second, .. }
                if first.source == "pkg/src/lib.rs" && second.source == "pkg/tests/other.rs"),
            "{error}"
        );
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-2")]
    fn the_same_artifact_reported_twice_is_one_suite() {
        let artifacts = decode(&[valid_artifact().to_string(), valid_artifact().to_string()])
            .expect("a repeated artifact decodes");
        assert_eq!(artifacts.executables.len(), 1);
        assert_eq!(artifacts.doc_libraries.len(), 1);
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-2")]
    fn two_libraries_sharing_a_crate_name_are_refused() {
        let mut hyphenated = valid_artifact();
        hyphenated["target"]["name"] = "my-lib".into();
        hyphenated["target"]["src_path"] = "/ws/one/src/lib.rs".into();
        hyphenated["manifest_path"] = "/ws/one/Cargo.toml".into();
        hyphenated["package_id"] = package_id_for_manifest("/ws/one/Cargo.toml").into();
        hyphenated["executable"] = serde_json::Value::Null;
        hyphenated["profile"]["test"] = false.into();
        let mut underscored = hyphenated.clone();
        underscored["target"]["name"] = "my_lib".into();
        underscored["target"]["src_path"] = "/ws/two/src/lib.rs".into();
        underscored["manifest_path"] = "/ws/two/Cargo.toml".into();
        underscored["package_id"] = package_id_for_manifest("/ws/two/Cargo.toml").into();
        let error = decode(&[hyphenated.to_string(), underscored.to_string()])
            .expect_err("duplicate library");
        assert!(
            matches!(&error, ArtifactError::DuplicateLibrary { name, .. } if name == "my_lib"),
            "{error}"
        );
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-2")]
    fn dependencies_outside_the_workspace_are_not_suites() {
        let mut outside_test = valid_artifact();
        outside_test["target"]["src_path"] = "/elsewhere/dep/src/lib.rs".into();
        outside_test["executable"] = "/ws/target/debug/deps/dep-9999".into();
        let outside_only = decode(&[outside_test.to_string()]).expect("decodes");
        assert!(outside_only.executables.is_empty() && outside_only.doc_libraries.is_empty());
        let artifacts = artifacts();
        let libraries: Vec<&str> = artifacts.doc_libraries.keys().map(String::as_str).collect();
        assert_eq!(libraries, ["empty_suite", "fsl_analyze", "fsl_cst"]);
        assert_eq!(artifacts.executables.len(), 3);
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-2")]
    fn same_named_external_library_versions_do_not_claim_selected_workspace_doctests() {
        let selected = workspace_artifact(None, "pkg/src/lib.rs", "pkg_lib", true, "pkg");
        let syn_two = artifact_json_with_package_id(
            "registry+https://github.com/rust-lang/crates.io-index#syn@2.0.119",
            None,
            "/registry/src/syn-2.0.119/src/lib.rs",
            "syn",
            true,
            "/registry/src/syn-2.0.119/Cargo.toml",
        )
        .to_string();
        let syn_three = artifact_json_with_package_id(
            "registry+https://github.com/rust-lang/crates.io-index#syn@3.0.5",
            None,
            "/registry/src/syn-3.0.5/src/lib.rs",
            "syn",
            true,
            "/registry/src/syn-3.0.5/Cargo.toml",
        )
        .to_string();
        let selected_package_ids = BTreeSet::from([package_id_for_manifest("/ws/pkg/Cargo.toml")]);
        let artifacts = Artifacts::from_cargo_json(
            &[selected, syn_two, syn_three].join("\n"),
            Path::new(ROOT),
            &selected_package_ids,
        )
        .expect("external dependency libraries are excluded by Cargo package identity");

        let libraries: Vec<&str> = artifacts.doc_libraries.keys().map(String::as_str).collect();
        assert_eq!(libraries, ["pkg_lib"]);
        let selected_manifests = BTreeSet::from([PathBuf::from("/ws/pkg/Cargo.toml")]);
        let expected: Vec<String> = artifacts
            .expected_suites(Some(&selected_manifests))
            .iter()
            .map(ToString::to_string)
            .collect();
        assert_eq!(expected, ["pkg/src/lib.rs (doctests)"]);
    }

    fn cargo_args(arguments: &[&str]) -> Vec<OsString> {
        arguments.iter().map(OsString::from).collect()
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-1")]
    fn the_lane_arguments_select_doctests_unless_they_name_a_target_kind() {
        for (arguments, doctests) in [
            (&[][..], true),
            (&["--locked", "--workspace"][..], true),
            (&["--locked", "-p", "fsl-semantics"][..], true),
            (&["--locked", "--workspace", "--all-features"][..], true),
            (&["--workspace", "--", "--lib"][..], true),
            (&["--lib"][..], false),
            (&["--tests"][..], false),
            (&["--bins"][..], false),
            (&["--benches"][..], false),
            (&["--examples"][..], false),
            (&["--all-targets"][..], false),
            (&["--bin", "x"][..], false),
            (&["--test=it"][..], false),
            (&["-p", "a", "--lib", "--tests"][..], false),
        ] {
            let selection = TestSuiteSelection::from_cargo_args(&cargo_args(arguments))
                .unwrap_or_else(|error| panic!("{arguments:?}: {error}"));
            assert_eq!(selection.doctests, doctests, "{arguments:?}");
        }
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-1")]
    fn a_doc_only_selection_is_refused_before_cargo_runs() {
        for arguments in [&["--doc"][..], &["-p", "a", "--doc"][..], &["--doc=1"][..]] {
            let error =
                TestSuiteSelection::from_cargo_args(&cargo_args(arguments)).expect_err("--doc");
            assert!(
                matches!(&error, Error::TestSuitesUnsupportedSelection { argument, .. }
                    if argument == "--doc"),
                "{error}"
            );
            assert_eq!(error.exit_code(), 2);
        }
        // No cargo process is involved: the root does not exist, so a spawn
        // would fail with an I/O error instead.
        let error = run_lane(
            Path::new("/nonexistent/qsl-157"),
            &lane(&[]),
            &cargo_args(&["--doc"]),
            None,
            &mut io::sink(),
        )
        .expect_err("--doc");
        assert!(
            matches!(error, Error::TestSuitesUnsupportedSelection { .. }),
            "{error}"
        );
    }

    fn select(arguments: &[&str]) -> TestSuiteSelection {
        TestSuiteSelection::from_cargo_args(&cargo_args(arguments))
            .unwrap_or_else(|error| panic!("{arguments:?}: {error}"))
    }

    fn names(names: &[&str]) -> Vec<String> {
        names.iter().map(|name| (*name).to_owned()).collect()
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-1")]
    fn the_package_arguments_choose_default_workspace_or_named_packages() {
        assert_eq!(select(&[]).packages, Packages::Default);
        assert_eq!(
            select(&["--locked", "--all-features"]).packages,
            Packages::Default
        );
        assert_eq!(
            select(&["--locked", "--workspace"]).packages,
            Packages::Workspace {
                excluded: Vec::new()
            }
        );
        assert_eq!(
            select(&["--all", "--exclude", "b", "--exclude=c"]).packages,
            Packages::Workspace {
                excluded: names(&["b", "c"])
            }
        );
        assert_eq!(
            select(&["-p", "a", "--package=c", "-pb", "-p", "d@1.2.3"]).packages,
            Packages::Named(names(&["a", "c", "b", "d"]))
        );
        assert_eq!(
            select(&["--workspace", "--", "-p", "ignored"]).packages,
            Packages::Workspace {
                excluded: Vec::new()
            },
            "arguments after -- belong to the test binaries"
        );
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-1")]
    fn selections_the_guard_cannot_list_are_refused_with_the_argument_named() {
        for (arguments, refused) in [
            (
                &["--manifest-path", "other/Cargo.toml"][..],
                "--manifest-path",
            ),
            (&["--manifest-path=other/Cargo.toml"][..], "--manifest-path"),
            (&["--workspace", "-p", "a"][..], "--workspace"),
            (&["-p", "fsl-*"][..], "-p"),
            (&["--package", "https://example.invalid/a"][..], "--package"),
            (&["-p"][..], "-p"),
            (&["--exclude", "a/b", "--workspace"][..], "--exclude"),
        ] {
            let error = TestSuiteSelection::from_cargo_args(&cargo_args(arguments))
                .expect_err("an unsupported selection");
            assert!(
                matches!(&error, Error::TestSuitesUnsupportedSelection { argument, .. }
                    if argument == refused),
                "{arguments:?}: {error}"
            );
            assert_eq!(error.exit_code(), 2, "{arguments:?}");
        }
    }

    fn package_json(name: &str) -> serde_json::Value {
        serde_json::json!({
            "name": name,
            "id": format!("path+file:///ws/{name}#{name}@0.1.0"),
            "manifest_path": format!("{ROOT}/{name}/Cargo.toml"),
        })
    }

    /// `cargo metadata --no-deps` for an authored workspace: members `a`,
    /// `b`, `c` and `d`, of which only `a` is a default member.
    fn metadata_json() -> serde_json::Value {
        let packages: Vec<serde_json::Value> = ["a", "b", "c", "d"]
            .iter()
            .map(|name| package_json(name))
            .collect();
        let ids: Vec<String> = ["a", "b", "c", "d"]
            .iter()
            .map(|name| format!("path+file:///ws/{name}#{name}@0.1.0"))
            .collect();
        let default_member = ids[0].clone();
        serde_json::json!({
            "packages": packages,
            "workspace_members": ids,
            "workspace_default_members": [default_member],
        })
    }

    fn workspace() -> Workspace {
        Workspace::from_cargo_metadata(&metadata_json().to_string()).expect("authored metadata")
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-2")]
    fn selected_workspace_packages_keep_their_exact_cargo_ids() {
        let workspace = workspace();
        assert_eq!(
            workspace.select_ids(&Packages::Default),
            BTreeSet::from(["path+file:///ws/a#a@0.1.0".to_owned()])
        );
        assert_eq!(
            workspace.select_ids(&Packages::Workspace {
                excluded: names(&["b"]),
            }),
            BTreeSet::from([
                "path+file:///ws/a#a@0.1.0".to_owned(),
                "path+file:///ws/c#c@0.1.0".to_owned(),
                "path+file:///ws/d#d@0.1.0".to_owned(),
            ])
        );
        assert_eq!(
            workspace.select_ids(&Packages::Named(names(&["b"]))),
            BTreeSet::from(["path+file:///ws/b#b@0.1.0".to_owned()])
        );
    }

    fn manifests(packages: &[&str]) -> BTreeSet<PathBuf> {
        packages
            .iter()
            .map(|package| manifest_of(package))
            .collect()
    }

    fn empty_at(source: &'static str, kind: SuiteKind) -> EmptySuite {
        EmptySuite {
            source,
            kind,
            reason: "authored",
        }
    }

    #[test]
    fn skipped_packages_are_excluded_before_any_test_binary_argument() {
        let skipped = names(&["b", "c"]);
        let out = |arguments: &[&str]| -> Vec<String> {
            exclude_arguments(&cargo_args(arguments), &skipped)
                .iter()
                .map(|argument| argument.to_string_lossy().into_owned())
                .collect()
        };
        assert_eq!(
            out(&["--locked", "--workspace", "--all-features"]),
            names(&[
                "--locked",
                "--workspace",
                "--all-features",
                "--exclude",
                "b",
                "--exclude",
                "c"
            ])
        );
        assert_eq!(
            out(&["--workspace", "--", "--nocapture"]),
            names(&[
                "--workspace",
                "--exclude",
                "b",
                "--exclude",
                "c",
                "--",
                "--nocapture"
            ])
        );
        let parsed = select(&["--workspace", "--exclude", "b", "--exclude", "c"]);
        assert_eq!(
            TestSuiteSelection::from_cargo_args(&exclude_arguments(
                &cargo_args(&["--workspace"]),
                &skipped
            ))
            .expect("the exclusions parse as a selection"),
            parsed
        );
    }

    #[test]
    fn the_longest_member_directory_owns_a_source() {
        let metadata = serde_json::json!({
            "packages": [
                {"name": "root", "id": "root", "manifest_path": format!("{ROOT}/Cargo.toml")},
                {"name": "a", "id": "a", "manifest_path": format!("{ROOT}/a/Cargo.toml")},
                {"name": "tool", "id": "tool", "manifest_path": format!("{ROOT}/tools/x/Cargo.toml")},
            ],
            "workspace_members": ["root", "a", "tool"],
            "workspace_default_members": ["root"],
        });
        let workspace = Workspace::from_cargo_metadata(&metadata.to_string()).expect("authored");
        let owner = |source| workspace.owner(Path::new(ROOT), source);
        assert_eq!(owner("src/main.rs"), Some("root"));
        assert_eq!(owner("a/src/lib.rs"), Some("a"));
        assert_eq!(owner("tools/x/lib.rs"), Some("tool"));
        // `ab` is not inside `a`: ownership is by path component.
        assert_eq!(owner("ab/src/lib.rs"), Some("root"));
        assert_eq!(
            workspace.owner(Path::new("/elsewhere"), "a/src/lib.rs"),
            None
        );
    }

    #[test]
    fn empty_declarations_of_excluded_packages_leave_the_lane() {
        let workspace = workspace();
        let declared = [
            empty_at("a/src/lib.rs", SuiteKind::Tests),
            empty_at("b/src/lib.rs", SuiteKind::Tests),
            empty_at("b/src/lib.rs", SuiteKind::Doctests),
            empty_at("c/src/main.rs", SuiteKind::Tests),
        ];
        let sources = |arguments: &[&str]| -> Vec<(&'static str, SuiteKind)> {
            in_scope(
                &declared,
                Some(&workspace),
                Path::new(ROOT),
                &select(arguments),
            )
            .iter()
            .map(|suite| (suite.source, suite.kind))
            .collect()
        };
        assert_eq!(
            sources(&["--workspace", "--exclude", "b"]),
            vec![
                ("a/src/lib.rs", SuiteKind::Tests),
                ("c/src/main.rs", SuiteKind::Tests)
            ]
        );
        assert_eq!(sources(&["--workspace"]).len(), 4);
        assert_eq!(sources(&["-p", "b"]).len(), 4);
        assert_eq!(
            in_scope(&declared, None, Path::new(ROOT), &select(&["--workspace"])).len(),
            4
        );
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-1")]
    fn the_selected_packages_follow_the_arguments_and_the_workspace() {
        let workspace = workspace();
        let selected = |arguments: &[&str]| {
            workspace
                .select(&select(arguments).packages)
                .unwrap_or_else(|error| panic!("{arguments:?}: {error}"))
        };
        assert_eq!(selected(&[]), manifests(&["a"]));
        assert_eq!(selected(&["--workspace"]), manifests(&["a", "b", "c", "d"]));
        assert_eq!(
            selected(&["--workspace", "--exclude", "b", "--exclude", "no-such"]),
            manifests(&["a", "c", "d"])
        );
        assert_eq!(selected(&["-p", "a", "-p", "c"]), manifests(&["a", "c"]));
        let error = workspace
            .select(&select(&["-p", "e"]).packages)
            .expect_err("e is no member");
        assert!(
            matches!(&error, Error::TestSuitesUnknownPackage { name } if name == "e"),
            "{error}"
        );
        assert_eq!(error.exit_code(), 2);
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-1")]
    fn malformed_cargo_metadata_is_refused() {
        let cases: [MalformedFieldCase; 7] = [
            ("packages", |m| {
                m.as_object_mut().expect("object").remove("packages");
            }),
            ("packages.id", |m| m["packages"][0]["id"] = 7.into()),
            ("packages.name", |m| m["packages"][1]["name"] = 7.into()),
            ("packages.manifest_path", |m| {
                m["packages"][2]
                    .as_object_mut()
                    .expect("object")
                    .remove("manifest_path");
            }),
            ("workspace_members", |m| {
                m["workspace_members"][0] = "path+file:///ws/x#0".into()
            }),
            ("workspace_default_members", |m| {
                m.as_object_mut()
                    .expect("object")
                    .remove("workspace_default_members");
            }),
            ("workspace_default_members", |m| {
                m["workspace_default_members"] = "a".into()
            }),
        ];
        for (field, break_it) in cases {
            let mut metadata = metadata_json();
            break_it(&mut metadata);
            let error = Workspace::from_cargo_metadata(&metadata.to_string()).expect_err(field);
            assert!(
                matches!(&error, ArtifactError::MalformedField { field: named } if *named == field),
                "{field}: {error}"
            );
        }
        let error = Workspace::from_cargo_metadata("{ not json").expect_err("invalid JSON");
        assert!(matches!(error, ArtifactError::Json(_)), "{error}");
    }

    /// `a` is selected and builds a test executable; `c` is selected, has
    /// `[lib] test = false` (so its library artifact has no test profile and
    /// no executable) and a doc example; `d` is a workspace library built only
    /// as a dependency of `a`. Identities come from the authored metadata and
    /// the authored run text, not from the artifact decoder under test.
    fn selected_doc_only_artifacts() -> Artifacts {
        artifacts_from(&[
            workspace_artifact(
                Some("target/debug/deps/a-1111"),
                "a/src/lib.rs",
                "a",
                true,
                "a",
            ),
            workspace_artifact(None, "c/src/lib.rs", "c", true, "c"),
            workspace_artifact(None, "d/src/lib.rs", "d", true, "d"),
        ])
    }

    const A_SECTIONS: &str = r"     Running unittests src/lib.rs (target/debug/deps/a-1111)

running 1 test
test t ... ok

test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

   Doc-tests a

running 1 test
test a/src/lib.rs - a (line 1) ... ok

test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.10s
";

    const C_DOC_SECTION: &str = r"
   Doc-tests c

running 1 test
test c/src/lib.rs - c (line 1) ... ok

test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.10s
";

    fn check_selected(arguments: &[&str], log: &str) -> Vec<String> {
        let selected = workspace()
            .select(&select(arguments).packages)
            .expect("selected packages");
        let artifacts = selected_doc_only_artifacts();
        let mut parser = RunParser::new(&artifacts, Path::new(ROOT));
        for line in log.lines() {
            parser.feed(line);
        }
        let (suites, findings) = parser.finish();
        evaluate(
            &lane(&[]),
            &artifacts.expected_suites(Some(&selected)),
            &suites,
            findings,
        )
        .iter()
        .map(ToString::to_string)
        .collect()
    }

    /// A selected library with no test executable is still expected to show
    /// its doc-tests; a dependency-only workspace library is not; restoring
    /// the missing section restores the pass.
    #[test]
    #[trace("TC-950", "NFR-014-AC-1", "NFR-014-AC-8")]
    fn a_selected_library_without_a_test_executable_is_expected_and_a_dependency_only_one_is_not() {
        let selected = ["-p", "a", "-p", "c"];
        let with_c = format!("{A_SECTIONS}{C_DOC_SECTION}");
        assert_eq!(check_selected(&selected, &with_c), Vec::<String>::new());

        assert_eq!(
            check_selected(&selected, A_SECTIONS),
            vec![never_ran("c/src/lib.rs (doctests)")],
            "c's doc-tests are missing and c built no test executable"
        );

        assert_eq!(
            check_selected(&["-p", "a"], A_SECTIONS),
            Vec::<String>::new(),
            "c is not selected, and d (built only as a dependency) is never expected"
        );

        assert_eq!(
            check_selected(&["-p", "a"], &with_c),
            Vec::<String>::new(),
            "a suite that ran with passing tests is not a finding even if the arguments did not require it"
        );
    }
    fn arguments_of(command: &Command) -> Vec<OsString> {
        command
            .get_args()
            .map(std::ffi::OsStr::to_os_string)
            .collect()
    }

    fn environment_of(command: &Command, name: &str) -> Option<Option<OsString>> {
        command
            .get_envs()
            .find(|(key, _)| *key == std::ffi::OsStr::new(name))
            .map(|(_, value)| value.map(std::ffi::OsStr::to_os_string))
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-1")]
    fn enumeration_and_run_get_the_same_arguments_directory_and_build_dir() {
        use std::os::unix::ffi::OsStringExt;
        let mut arguments = cargo_args(&["--locked", "--workspace", "--all-features"]);
        arguments.push(OsString::from_vec(vec![b'-', b'p', 0xff]));
        arguments.extend(cargo_args(&["--", "filter"]));
        let root = Path::new("/some/root");
        let target = Path::new("/some/target");

        let enumerate = enumerate_command(root, &arguments, Some(target));
        let run = test_command(root, &arguments, Some(target));

        assert_eq!(enumerate.get_program(), cargo());
        assert_eq!(run.get_program(), cargo());
        let enumerated = arguments_of(&enumerate);
        assert_eq!(
            enumerated[..3],
            cargo_args(&[
                "test",
                "--no-run",
                "--message-format=json-render-diagnostics"
            ])[..]
        );
        assert_eq!(enumerated[3..], arguments[..]);
        let ran = arguments_of(&run);
        assert_eq!(ran[..1], cargo_args(&["test"])[..]);
        assert_eq!(ran[1..], arguments[..]);
        assert_eq!(enumerate.get_current_dir(), Some(root));
        assert_eq!(run.get_current_dir(), Some(root));
        for command in [&enumerate, &run] {
            assert_eq!(
                environment_of(command, "CARGO_TARGET_DIR"),
                Some(Some(target.as_os_str().to_os_string()))
            );
        }
        assert_eq!(
            environment_of(&run, "CARGO_TERM_COLOR"),
            Some(Some(OsString::from("never")))
        );
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-1")]
    fn without_a_build_dir_both_commands_inherit_the_callers() {
        let root = Path::new("/some/root");
        for command in [
            enumerate_command(root, &[], None),
            test_command(root, &[], None),
        ] {
            assert_eq!(environment_of(&command, "CARGO_TARGET_DIR"), None);
        }
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-1")]
    fn the_metadata_command_lists_the_workspace_and_passes_on_only_the_lock_and_network_flags() {
        let root = Path::new("/some/root");
        let command = metadata_command(
            root,
            &cargo_args(&[
                "--locked",
                "--workspace",
                "--all-features",
                "--offline",
                "-p",
                "a",
                "--frozen",
                "--",
                "--locked",
            ]),
        );
        assert_eq!(command.get_program(), cargo());
        assert_eq!(
            arguments_of(&command),
            cargo_args(&[
                "metadata",
                "--no-deps",
                "--format-version",
                "1",
                "--locked",
                "--offline",
                "--frozen"
            ])
        );
        assert_eq!(command.get_current_dir(), Some(root));
        assert_eq!(
            arguments_of(&metadata_command(root, &[])),
            cargo_args(&["metadata", "--no-deps", "--format-version", "1"])
        );
    }

    /// A real process that is provably running and stays so until its stdin
    /// is closed or it is killed: `cat` echoes a line the test sends before
    /// this returns, so the handshake shows the child is alive and blocked
    /// reading. The returned stdin handle keeps it alive.
    fn live_child() -> (std::process::Child, std::process::ChildStdin) {
        let mut child = Command::new("cat")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .expect("spawn cat");
        let mut stdin = child.stdin.take().expect("piped stdin");
        let stdout = child.stdout.take().expect("piped stdout");
        stdin.write_all(b"ready\n").expect("send the handshake");
        stdin.flush().expect("flush the handshake");
        let mut echoed = String::new();
        BufReader::new(stdout)
            .read_line(&mut echoed)
            .expect("read the handshake back");
        assert_eq!(echoed, "ready\n", "the child is running and answering");
        (child, stdin)
    }

    /// How long a test waits for `reap` to return before it reports the
    /// child was never killed. Only a failing run ever waits this long; a
    /// passing run does not depend on it.
    const REAP_HANG_LIMIT: std::time::Duration = std::time::Duration::from_secs(120);

    /// Run `reap` on a worker thread over a live child with the given stream
    /// outcome, so a missing kill shows up as a hang this test converts into a
    /// failure (closing the child's stdin so nothing is left running), not as
    /// a stuck test run.
    fn reap_live_child(
        streamed: Result<()>,
        close_stdin_first: bool,
    ) -> (Result<std::process::ExitStatus>, u32) {
        let (mut child, stdin) = live_child();
        let pid = child.id();
        let (finished, waiting) = std::sync::mpsc::channel();
        let worker = std::thread::spawn(move || {
            let result = reap(&mut child, streamed);
            finished.send(()).ok();
            result
        });
        if close_stdin_first {
            drop(stdin);
        } else if waiting.recv_timeout(REAP_HANG_LIMIT).is_err() {
            drop(stdin);
            let _ = worker.join();
            panic!("reap did not return: the live child was never killed");
        }
        (worker.join().expect("reap worker"), pid)
    }

    /// `ps` lists a child that has exited but has not been waited for; a reaped
    /// child is absent. Looking never reaps.
    fn is_unreaped(pid: u32) -> bool {
        process_state(pid).is_some()
    }

    // The ix-build macOS sandbox denies `ps` (EPERM), so it cannot expose a
    // child in the exited-but-unwaited state. Keep this process-state assertion
    // on Linux, where the probe is available.
    #[cfg(target_os = "linux")]
    #[test]
    fn the_liveness_probe_sees_an_exited_child_until_it_is_waited_for() {
        let mut child = Command::new("true").spawn().expect("spawn true");
        let pid = child.id();
        // Poll until the child has exited without reaping it.
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(30);
        while !is_zombie(pid) {
            assert!(
                std::time::Instant::now() < deadline,
                "the child never exited"
            );
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        assert!(is_unreaped(pid), "an unwaited child is still listed");
        child.wait().expect("reap the child");
        assert!(!is_unreaped(pid), "a waited child is gone");
    }

    /// Read the portable `ps` state for a process without waiting for it.
    fn process_state(pid: u32) -> Option<String> {
        let pid = pid.to_string();
        let output = Command::new("ps")
            .args(["-o", "stat=", "-p", &pid])
            .output()
            .ok()?;
        if !output.status.success() {
            return None;
        }
        let state = String::from_utf8(output.stdout).ok()?;
        let state = state.trim();
        (!state.is_empty()).then(|| state.to_owned())
    }

    /// Whether `ps` shows the process as exited-but-unwaited (state `Z`).
    #[cfg(target_os = "linux")]
    fn is_zombie(pid: u32) -> bool {
        process_state(pid).is_some_and(|state| state.starts_with('Z'))
    }

    fn stream_failure(what: &'static str, message: &str) -> Result<()> {
        Err(Error::TestSuitesIo {
            what,
            source: io::Error::other(message.to_owned()),
        })
    }

    /// After a read or an echo failure, a still-running child is killed (a
    /// missing kill leaves `reap` waiting on `cat` forever) and reaped (a
    /// missing wait leaves a zombie), and the stream failure is what comes
    /// back.
    fn assert_a_stream_failure_terminates_and_reaps(what: &'static str, message: &str) {
        let (result, pid) = reap_live_child(stream_failure(what, message), false);
        let error = result.expect_err("the stream failure is returned");
        assert!(
            matches!(&error, Error::TestSuitesIo { what: named, source }
                if *named == what && source.to_string() == message),
            "{error}"
        );
        assert!(!is_unreaped(pid), "the killed child was never waited for");
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-10")]
    fn a_read_failure_terminates_and_reaps_a_live_child_and_keeps_its_cause() {
        assert_a_stream_failure_terminates_and_reaps("cannot read cargo test output", "pipe broke");
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-10")]
    fn an_echo_failure_terminates_and_reaps_a_live_child_and_keeps_its_cause() {
        assert_a_stream_failure_terminates_and_reaps(
            "cannot echo cargo test output",
            "sink closed",
        );
    }

    /// A clean stream waits for the child's own exit and does not kill it:
    /// the child ends successfully only because its stdin was closed.
    #[test]
    #[trace("TC-950", "NFR-014-AC-10")]
    fn a_clean_stream_waits_for_the_child_without_killing_it() {
        let (result, pid) = reap_live_child(Ok(()), true);
        let status = result.expect("the child exits by itself");
        assert!(
            status.success(),
            "{status:?}: it was killed instead of waited for"
        );
        assert!(!is_unreaped(pid));
    }

    /// When there is nothing left to kill or wait for, the stream failure
    /// still comes back unchanged.
    #[test]
    #[trace("TC-950", "NFR-014-AC-10")]
    fn a_cleanup_with_nothing_left_to_do_still_returns_the_stream_failure() {
        let (mut child, stdin) = live_child();
        drop(stdin);
        child.wait().expect("the child exits once its stdin closes");
        let error = reap(
            &mut child,
            stream_failure("cannot read cargo test output", "pipe broke"),
        )
        .expect_err("the stream failure");
        assert!(
            matches!(&error, Error::TestSuitesIo { source, .. } if source.to_string() == "pipe broke"),
            "{error}"
        );
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-5")]
    fn every_lane_names_each_empty_suite_once_with_a_reason() {
        for lane in LANES {
            let declared = lane.declared();
            let ids: BTreeSet<SuiteId> = declared.iter().map(EmptySuite::id).collect();
            assert_eq!(ids.len(), declared.len(), "{}", lane.name);
            assert!(declared.iter().all(|empty| !empty.reason.trim().is_empty()));
        }

        let cst_doctests = lane_named("default-fsl-cst")
            .expect("the default fsl-cst lane exists")
            .declared();
        assert!(cst_doctests.iter().any(|empty| {
            empty.source == "fsl-cst/src/lib.rs"
                && empty.kind == SuiteKind::Doctests
                && empty.reason == NO_DOC_EXAMPLE
        }));
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-1")]
    fn an_unknown_lane_is_a_usage_error() {
        let error = run(Path::new(ROOT), &[OsString::from("nonsense")]).expect_err("unknown lane");
        assert!(
            matches!(error, Error::TestSuitesUnknownLane { .. }),
            "{error}"
        );
        assert_eq!(error.exit_code(), 2);
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-1")]
    fn named_lanes_refuse_inconsistent_package_and_feature_selections_before_cargo() {
        for (lane, arguments) in [
            ("default-fsl-cst", &["-p", "fsl-semantics"][..]),
            ("default-fsl-semantics", &["-p", "fsl-cst"][..]),
            ("default-workspace", &["-p", "fsl-cst"][..]),
            ("all-features-workspace", &["--workspace"][..]),
            ("default-workspace", &["--workspace", "--all-features"][..]),
            (
                "default-workspace",
                &["--workspace", "--features", "extra"][..],
            ),
            (
                "default-fsl-cst",
                &["-p", "fsl-cst", "--no-default-features"][..],
            ),
            (
                "all-features-workspace",
                &["--workspace", "--all-features", "--exclude", "fsl-cst"][..],
            ),
        ] {
            let operands = std::iter::once(OsString::from(lane))
                .chain(cargo_args(arguments))
                .collect::<Vec<_>>();
            let error = run(Path::new(ROOT), &operands).expect_err("lane mismatch");
            assert!(
                matches!(error, Error::TestSuitesLaneMismatch { .. }),
                "{lane} {arguments:?}: {error}"
            );
            assert_eq!(error.exit_code(), 2);
        }
        for (lane, arguments) in [
            ("default-workspace", &["--locked", "--workspace"][..]),
            (
                "default-fsl-semantics",
                &[
                    "--locked",
                    "-p",
                    "fsl-semantics",
                    "-p",
                    "fsl-semantics-check",
                ][..],
            ),
            ("default-fsl-cst", &["--locked", "-p", "fsl-cst"][..]),
            (
                "all-features-workspace",
                &["--locked", "--workspace", "--all-features"][..],
            ),
        ] {
            validate_lane_selection(lane_named(lane).unwrap(), &cargo_args(arguments))
                .expect("make ci selection");
        }
    }

    #[test]
    #[trace("TC-950", "NFR-014-AC-1")]
    fn make_ci_calls_the_guard_for_each_lane_with_its_original_cargo_arguments() {
        let makefile =
            std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../Makefile"))
                .expect("Makefile");
        for (lane, arguments) in [
            ("default-workspace", "--locked --workspace"),
            (
                "default-fsl-semantics",
                "--locked -p fsl-semantics -p fsl-semantics-check",
            ),
            ("default-fsl-cst", "--locked -p fsl-cst"),
            (
                "all-features-workspace",
                "--locked --workspace --all-features",
            ),
        ] {
            let target_root = if lane == "all-features-workspace" {
                "CI_ALL_TARGET_DIR"
            } else {
                "CI_DEFAULT_TARGET_DIR"
            };
            let target_suffix = if lane == "all-features-workspace" {
                "ci-all-features"
            } else {
                "ci-default-features"
            };
            let target_env = [
                "CARGO_TARGET_DIR=\"$${",
                target_root,
                ":-$${CARGO_TARGET_DIR:-target}/",
                target_suffix,
                "}\"",
            ]
            .concat();
            let recipe =
                format!("\t{target_env} cargo run --locked --package xtask -- test-suites {lane} {arguments}\n");
            assert!(makefile.contains(&recipe), "missing recipe: {recipe}");
            assert!(
                !makefile.contains(&format!("\tcargo test {arguments}\n")),
                "unguarded recipe remains for {lane}"
            );
            assert!(lane_named(lane).is_some(), "{lane}");
        }
    }

    mod real_cargo {
        use super::*;
        use std::fs;

        /// A one-crate workspace: a library with neither unit tests nor doc
        /// examples, and one integration test whose outcome the caller picks.
        fn project(test_body: &str) -> tempfile::TempDir {
            let dir = crate::test_support::tempdir();
            let write = |path: &str, text: &str| {
                let path = dir.path().join(path);
                fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
                fs::write(path, text).expect("write");
            };
            write(
                "Cargo.toml",
                "[package]\nname = \"fixture\"\nversion = \"0.0.0\"\nedition = \"2021\"\n\n[workspace]\n",
            );
            write("src/lib.rs", "pub fn f() {}\n");
            write(
                "tests/it.rs",
                &format!("#[test]\nfn t() {{ {test_body} }}\n"),
            );
            dir
        }

        const LIB_EMPTY: &[EmptySuite] = &[
            EmptySuite {
                source: "src/lib.rs",
                kind: SuiteKind::Tests,
                reason: "fixture library has no unit tests",
            },
            EmptySuite {
                source: "src/lib.rs",
                kind: SuiteKind::Doctests,
                reason: "fixture library has no doc examples",
            },
        ];

        fn run_fixture(dir: &tempfile::TempDir, empty: &'static [EmptySuite]) -> Result<String> {
            let target = dir.path().join("target");
            run_lane(
                dir.path(),
                &lane(empty),
                &[],
                Some(&target),
                &mut io::sink(),
            )
        }

        #[test]
        #[trace("TC-950", "NFR-014-AC-5", "NFR-014-AC-6")]
        fn undeclared_empty_suites_fail_a_real_cargo_run() {
            let dir = project("");
            let error = run_fixture(&dir, &[]).expect_err("undeclared empty suites");
            let Error::TestSuitesFound { summary } = &error else {
                panic!("expected a suite finding, got {error}");
            };
            assert!(summary.contains("src/lib.rs: 0 tests passed"), "{summary}");
            assert!(
                summary.contains("src/lib.rs (doctests): 0 tests passed"),
                "{summary}"
            );
            assert!(!summary.contains("tests/it.rs"), "{summary}");
            assert_eq!(error.exit_code(), 1);
        }

        #[test]
        #[trace("TC-950", "NFR-014-AC-5")]
        fn declared_empty_suites_pass_a_real_cargo_run() {
            let dir = project("");
            let summary = run_fixture(&dir, LIB_EMPTY).expect("declared lane passes");
            assert!(
                summary.contains("1 suites ran tests, 2 declared empty"),
                "{summary}"
            );
        }

        #[test]
        #[trace("TC-950", "NFR-014-AC-9")]
        fn a_failing_test_returns_cargos_own_exit_code() {
            let dir = project("panic!(\"boom\")");
            let error = run_fixture(&dir, LIB_EMPTY).expect_err("failing test");
            assert!(
                matches!(
                    error,
                    Error::TestSuitesCargoFailed {
                        step: "cargo test",
                        ..
                    }
                ),
                "{error}"
            );
            let direct = direct_cargo_code(&dir, &["test"]);
            assert_ne!(direct, 0, "cargo itself fails on this fixture");
            assert_eq!(i32::from(error.exit_code()), direct);
        }

        #[test]
        #[trace("TC-950", "NFR-014-AC-9")]
        fn a_build_failure_returns_cargos_own_exit_code() {
            let dir = project("this does not compile");
            let error = run_fixture(&dir, LIB_EMPTY).expect_err("build failure");
            assert!(
                matches!(
                    error,
                    Error::TestSuitesCargoFailed {
                        step: "cargo test --no-run",
                        ..
                    }
                ),
                "{error}"
            );
            let direct = direct_cargo_code(&dir, &["test", "--no-run"]);
            assert_ne!(direct, 0, "cargo itself fails on this fixture");
            assert_eq!(i32::from(error.exit_code()), direct);
        }

        /// Rewrite a fixture file. Cargo rebuilds only when a source's mtime is
        /// strictly newer than the last build's. Advancing only from the old
        /// source mtime can still leave a restored source older than the
        /// executable when the intervening rebuild takes longer than that
        /// offset. Stamp the edit beyond both the current clock and the prior
        /// source time, with room for a coarse filesystem clock.
        fn write(root: &Path, path: &str, text: &str) {
            let path = root.join(path);
            fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
            let previous = fs::metadata(&path).and_then(|meta| meta.modified()).ok();
            fs::write(&path, text).expect("write");
            let now = std::time::SystemTime::now() + std::time::Duration::from_secs(2);
            let modified = previous.map_or(now, |previous| {
                now.max(previous + std::time::Duration::from_secs(1))
            });
            fs::File::options()
                .write(true)
                .open(&path)
                .expect("reopen")
                .set_modified(modified)
                .expect("bump mtime");
        }

        fn findings_of(error: &Error) -> &str {
            let Error::TestSuitesFound { summary } = error else {
                panic!("expected a suite finding, got {error}");
            };
            summary
        }

        /// A declared-empty library that gains an `#[ignore]` test is no
        /// longer empty: genuine cargo prints `running 1 test` and `0 passed;
        /// 1 ignored`. Restoring the file restores the pass.
        #[test]
        #[trace("TC-950", "NFR-014-AC-5", "NFR-014-AC-7")]
        fn a_declared_empty_library_gaining_an_ignored_test_fails_until_restored() {
            let dir = project("");
            run_fixture(&dir, LIB_EMPTY).expect("the baseline passes");

            write(
                dir.path(),
                "src/lib.rs",
                "pub fn f() {}\n#[test]\n#[ignore]\nfn parked() {}\n",
            );
            let error = run_fixture(&dir, LIB_EMPTY).expect_err("an ignored test");
            assert!(
                findings_of(&error).contains(
                    "src/lib.rs: declared empty, but it registers tests (running 1: 0 passed, \
                     0 failed, 1 ignored, 0 measured, 0 filtered out)"
                ),
                "{error}"
            );

            write(dir.path(), "src/lib.rs", "pub fn f() {}\n");
            run_fixture(&dir, LIB_EMPTY).expect("the restored library passes again");
        }

        /// A test filter that matches nothing leaves every suite with zero
        /// passes: the nonempty one is refused as undeclared, the declared
        /// ones stay empty.
        #[test]
        #[trace("TC-950", "NFR-014-AC-5")]
        fn a_filter_that_matches_nothing_fails_the_nonempty_suite() {
            let dir = project("");
            let target = dir.path().join("target");
            let error = run_lane(
                dir.path(),
                &lane(LIB_EMPTY),
                &cargo_args(&["--", "no_such_test"]),
                Some(&target),
                &mut io::sink(),
            )
            .expect_err("a filter that matches nothing");
            let findings = findings_of(&error);
            assert!(
                findings
                    .contains("tests/it.rs: 0 tests passed and the lane does not declare it empty"),
                "{findings}"
            );
            assert!(!findings.contains("declared empty"), "{findings}");
        }

        const WORKSPACE_FIXTURE_EMPTY: &[EmptySuite] = &[
            EmptySuite {
                source: "a/src/lib.rs",
                kind: SuiteKind::Tests,
                reason: "fixture library a has no unit tests",
            },
            EmptySuite {
                source: "a/src/lib.rs",
                kind: SuiteKind::Doctests,
                reason: "fixture library a has no doc examples",
            },
            EmptySuite {
                source: "b/src/lib.rs",
                kind: SuiteKind::Tests,
                reason: "fixture library b has no unit tests",
            },
            EmptySuite {
                source: "b/src/lib.rs",
                kind: SuiteKind::Doctests,
                reason: "fixture library b has no doc examples",
            },
        ];

        /// Two packages: `a` with a feature-gated integration test, and `b`.
        fn workspace() -> tempfile::TempDir {
            let dir = crate::test_support::tempdir();
            let root = dir.path();
            write(
                root,
                "Cargo.toml",
                "[workspace]\nmembers = [\"a\", \"b\"]\nresolver = \"2\"\n",
            );
            write(
                root,
                "a/Cargo.toml",
                "[package]\nname = \"a\"\nversion = \"0.0.0\"\nedition = \"2021\"\n\n\
                 [features]\nextra = []\n\n\
                 [[test]]\nname = \"extra\"\npath = \"tests/extra.rs\"\nrequired-features = [\"extra\"]\n",
            );
            write(root, "a/src/lib.rs", "pub fn a() {}\n");
            write(root, "a/tests/base.rs", "#[test]\nfn t() {}\n");
            write(root, "a/tests/extra.rs", "#[test]\nfn t() {}\n");
            write(
                root,
                "b/Cargo.toml",
                "[package]\nname = \"b\"\nversion = \"0.0.0\"\nedition = \"2021\"\n",
            );
            write(root, "b/src/lib.rs", "pub fn b() {}\n");
            write(root, "b/tests/base.rs", "#[test]\nfn t() {}\n");
            dir
        }

        /// `leaf` has no features and no dependencies; `featured` has one
        /// feature; `user` has no features but depends on `featured`. Each
        /// library has one unit test and one doc-test.
        fn feature_workspace() -> tempfile::TempDir {
            let dir = crate::test_support::tempdir();
            let root = dir.path();
            write(
                root,
                "Cargo.toml",
                "[workspace]\nmembers = [\"leaf\", \"featured\", \"user\"]\nresolver = \"2\"\n",
            );
            for (name, manifest_tail) in [
                ("leaf", ""),
                ("featured", "\n[features]\nextra = []\n"),
                (
                    "user",
                    "\n[dependencies]\nfeatured = { path = \"../featured\" }\n",
                ),
            ] {
                write(
                    root,
                    &format!("{name}/Cargo.toml"),
                    &format!(
                        "[package]\nname = \"{name}\"\nversion = \"0.0.0\"\nedition = \"2021\"\n{manifest_tail}"
                    ),
                );
                write(
                    root,
                    &format!("{name}/src/lib.rs"),
                    &format!(
                        "/// ```\n/// assert_eq!({name}::one(), 1);\n/// ```\npub fn one() -> u32 {{ 1 }}\n\n#[cfg(test)]\nmod tests {{\n    #[test]\n    fn {name}_unit() {{ assert_eq!(super::one(), 1); }}\n}}\n"
                    ),
                );
            }
            dir
        }

        /// The decisions come from the fixture's real `cargo metadata`; the
        /// package whose compile `--all-features` cannot change is left out
        /// of the real run, and the two that can change stay in it.
        #[test]
        fn only_packages_whose_compile_changes_run_under_all_features() {
            let dir = feature_workspace();
            let arguments = cargo_args(&["--workspace", "--all-features"]);
            let decisions = all_features_decisions(dir.path(), &arguments).expect("decisions");
            assert_eq!(skipped(&decisions), names(&["leaf"]), "{decisions:?}");
            let target = dir.path().join("target");
            let mut echo = Vec::new();
            let summary = run_lane(
                dir.path(),
                &lane(&[]),
                &exclude_arguments(&arguments, &skipped(&decisions)),
                Some(&target),
                &mut echo,
            )
            .expect("the kept packages' suites all run tests");
            // featured and user: a unit-test suite and a doc-test suite each.
            assert!(summary.contains("4 suites ran tests"), "{summary}");
            let echo = String::from_utf8_lossy(&echo);
            for ran in ["featured_unit", "user_unit"] {
                assert!(echo.contains(ran), "{ran} did not run: {echo}");
            }
            assert!(!echo.contains("leaf_unit"), "{echo}");
        }

        fn manifest(name: &str, tail: &str) -> String {
            format!("[package]\nname = \"{name}\"\nversion = \"0.0.0\"\nedition = \"2021\"\n{tail}")
        }

        /// A workspace `ws` of `kept` and `helper` over two path crates
        /// outside it: `shared` (features `std` and `alloc`, with
        /// `shared_default` on by default) and `mid`, which depends on
        /// `shared` with `alloc`. `helper` is the candidate to leave out;
        /// what `helper_tail` asks of `shared` is the only difference between
        /// the full resolve and the one without `helper`.
        fn exclusion_fixture(
            helper_tail: &str,
            kept_tail: &str,
            shared_default: &str,
        ) -> tempfile::TempDir {
            let dir = crate::test_support::tempdir();
            let root = dir.path();
            write(
                root,
                "ws/Cargo.toml",
                "[workspace]\nmembers = [\"kept\", \"helper\"]\nresolver = \"2\"\n",
            );
            write(
                root,
                "shared/Cargo.toml",
                &manifest(
                    "shared",
                    &format!("\n[features]\ndefault = {shared_default}\nstd = []\nalloc = []\n"),
                ),
            );
            write(
                root,
                "mid/Cargo.toml",
                &manifest(
                    "mid",
                    "\n[dependencies]\nshared = { path = \"../shared\", features = [\"alloc\"] }\n",
                ),
            );
            for (name, tail) in [("kept", kept_tail), ("helper", helper_tail)] {
                write(
                    root,
                    &format!("ws/{name}/Cargo.toml"),
                    &manifest(name, tail),
                );
                write(root, &format!("ws/{name}/src/lib.rs"), "");
                if tail.contains("build-dependencies") {
                    write(root, &format!("ws/{name}/build.rs"), "fn main() {}\n");
                }
            }
            for name in ["shared", "mid"] {
                write(root, &format!("{name}/src/lib.rs"), "");
            }
            dir
        }

        const SHARED: &str = "\n[dependencies]\nshared = { path = \"../../shared\" }\n";

        /// The skips `verified_skips` keeps of `helper` for one fixture.
        fn verified_helper(dir: &tempfile::TempDir) -> Vec<String> {
            verified_skips(
                &dir.path().join("ws"),
                &cargo_args(&["--workspace", "--all-features"]),
                &names(&["helper"]),
            )
            .expect("cargo tree resolves the fixture")
        }

        #[test]
        fn a_candidate_that_requests_nothing_the_others_need_stays_skipped() {
            let dir = exclusion_fixture(SHARED, SHARED, "[]");
            assert_eq!(verified_helper(&dir), names(&["helper"]));
        }

        /// Each case: leaving `helper` out changes a feature set of `shared`
        /// for `kept`, which no direct `features = [...]` of a member shows.
        #[test]
        #[trace("TC-915", "NFR-013-AC-4")]
        fn a_candidate_whose_absence_changes_a_remaining_resolve_is_put_back() {
            let dev_chain = "\n[dev-dependencies]\nmid = { path = \"../../mid\" }\n";
            let through_dependency = "\n[dependencies]\nmid = { path = \"../../mid\" }\n";
            let build_dependency = "\n[build-dependencies]\nshared = { path = \"../../shared\", features = [\"alloc\"] }\n";
            let kept_with_build = "\n[dependencies]\nshared = { path = \"../../shared\" }\n\n[build-dependencies]\nshared = { path = \"../../shared\" }\n";
            let no_default_features =
                "\n[dependencies]\nshared = { path = \"../../shared\", default-features = false }\n";
            for (case, helper, kept, shared_default) in [
                ("dev-dependency chain", dev_chain, SHARED, "[]"),
                (
                    "request through a dependency",
                    through_dependency,
                    SHARED,
                    "[]",
                ),
                ("build dependency", build_dependency, kept_with_build, "[]"),
                (
                    "default-features = false",
                    SHARED,
                    no_default_features,
                    "[\"std\"]",
                ),
            ] {
                let dir = exclusion_fixture(helper, kept, shared_default);
                assert!(verified_helper(&dir).is_empty(), "{case}");
            }
        }

        /// A platform the host never is: `cargo tree` on the host drops its
        /// requests, as the lane's compile does.
        const OTHER_PLATFORM: &str = "target.'cfg(target_os = \"none\")'.dependencies";

        /// A request `helper` makes only for another platform is not part of
        /// the host compile, so leaving `helper` out changes nothing there.
        #[test]
        fn a_candidates_request_for_another_platform_does_not_keep_it() {
            let helper = format!(
                "\n[{OTHER_PLATFORM}]\nshared = {{ path = \"../../shared\", features = [\"alloc\"] }}\n"
            );
            let dir = exclusion_fixture(&helper, SHARED, "[]");
            assert_eq!(verified_helper(&dir), names(&["helper"]));
        }

        /// `kept` asks for `alloc` of `shared` only on another platform, so on
        /// the host `kept` gets it from nobody but `helper`: a union over every
        /// platform would let that request cover the loss.
        #[test]
        #[trace("TC-915", "NFR-013-AC-4")]
        fn another_platforms_request_of_a_kept_package_does_not_cover_a_host_loss() {
            let kept = format!(
                "{SHARED}\n[{OTHER_PLATFORM}]\nshared = {{ path = \"../../shared\", features = [\"alloc\"] }}\n"
            );
            let helper =
                "\n[dependencies]\nshared = { path = \"../../shared\", features = [\"alloc\"] }\n";
            let dir = exclusion_fixture(helper, &kept, "[]");
            assert!(verified_helper(&dir).is_empty());
        }

        /// `p` depends on `d`; `m` turns `d/f` on through its own feature and
        /// `q` builds against `d` with `f`. `cargo metadata` gives `d` the
        /// feature `f` in both lanes, but the default lane compiles `p` against
        /// `d` without `f` and `--all-features` against `d` with it.
        #[test]
        #[trace("TC-915", "NFR-013-AC-5")]
        fn a_candidate_compiled_differently_by_the_default_lane_is_not_skipped() {
            let dir = crate::test_support::tempdir();
            let root = dir.path();
            write(
                root,
                "ws/Cargo.toml",
                "[workspace]\nmembers = [\"p\", \"m\", \"q\"]\nresolver = \"2\"\n",
            );
            write(
                root,
                "d/Cargo.toml",
                &manifest("d", "\n[features]\nf = []\n"),
            );
            let plain = "\n[dependencies]\nd = { path = \"../../d\" }\n";
            let build = "\n[build-dependencies]\nd = { path = \"../../d\", features = [\"f\"] }\n";
            let featured = format!("{plain}\n[features]\nextra = [\"d/f\"]\n");
            for (name, tail) in [("p", plain), ("m", featured.as_str()), ("q", build)] {
                write(
                    root,
                    &format!("ws/{name}/Cargo.toml"),
                    &manifest(name, tail),
                );
                write(root, &format!("ws/{name}/src/lib.rs"), "");
            }
            write(root, "ws/q/build.rs", "fn main() {}\n");
            write(root, "d/src/lib.rs", "");
            let skips = verified_skips(
                &root.join("ws"),
                &cargo_args(&["--workspace", "--all-features"]),
                &names(&["p"]),
            )
            .expect("cargo tree resolves the fixture");
            assert!(skips.is_empty(), "{skips:?}");
        }

        fn run_workspace(
            dir: &tempfile::TempDir,
            empty: &'static [EmptySuite],
            arguments: &[&str],
        ) -> Result<String> {
            let target = dir.path().join("target");
            run_lane(
                dir.path(),
                &lane(empty),
                &cargo_args(arguments),
                Some(&target),
                &mut io::sink(),
            )
        }

        /// `-p`, `--features`, `--workspace` and `--all-features` change the
        /// suites cargo runs; the guard enumerates and checks the same set.
        #[test]
        #[trace("TC-950", "NFR-014-AC-1")]
        fn package_and_feature_flags_select_the_suites_the_guard_checks() {
            let dir = workspace();

            let only_a = run_workspace(&dir, &WORKSPACE_FIXTURE_EMPTY[..2], &["-p", "a"])
                .expect("-p a runs only a's suites");
            assert!(
                only_a.contains("1 suites ran tests, 2 declared empty"),
                "{only_a}"
            );

            let with_feature = run_workspace(
                &dir,
                &WORKSPACE_FIXTURE_EMPTY[..2],
                &["-p", "a", "--features", "extra"],
            )
            .expect("the feature-gated test target runs");
            assert!(
                with_feature.contains("2 suites ran tests, 2 declared empty"),
                "{with_feature}"
            );

            let whole = run_workspace(&dir, WORKSPACE_FIXTURE_EMPTY, &["--workspace"])
                .expect("--workspace runs both packages");
            assert!(
                whole.contains("2 suites ran tests, 4 declared empty"),
                "{whole}"
            );

            let all_features = run_workspace(
                &dir,
                WORKSPACE_FIXTURE_EMPTY,
                &["--workspace", "--all-features"],
            )
            .expect("--all-features enables a's extra test target");
            assert!(
                all_features.contains("3 suites ran tests, 4 declared empty"),
                "{all_features}"
            );

            let error = run_workspace(&dir, &WORKSPACE_FIXTURE_EMPTY[..2], &["--workspace"])
                .expect_err("b's empty suites are not declared");
            let findings = findings_of(&error);
            assert!(
                findings.contains("b/src/lib.rs: 0 tests passed"),
                "{findings}"
            );
            assert!(
                findings.contains("b/src/lib.rs (doctests): 0 tests passed"),
                "{findings}"
            );
        }

        /// `--lib` and `--tests` run no doc-tests, and the guard does not
        /// expect any; a lane that still declares the doc-tests is told they
        /// did not run.
        #[test]
        #[trace("TC-950", "NFR-014-AC-1", "NFR-014-AC-8")]
        fn target_selection_flags_leave_out_the_doctest_suite() {
            let dir = workspace();
            let lib_only =
                run_workspace(&dir, &WORKSPACE_FIXTURE_EMPTY[..1], &["-p", "a", "--lib"])
                    .expect("--lib runs a's unit suite only");
            assert!(
                lib_only.contains("0 suites ran tests, 1 declared empty"),
                "{lib_only}"
            );

            let tests = run_workspace(&dir, &WORKSPACE_FIXTURE_EMPTY[..1], &["-p", "a", "--tests"])
                .expect("--tests runs unit and integration suites, not doc-tests");
            assert!(
                tests.contains("1 suites ran tests, 1 declared empty"),
                "{tests}"
            );

            let error = run_workspace(&dir, &WORKSPACE_FIXTURE_EMPTY[..2], &["-p", "a", "--lib"])
                .expect_err("the declared doc-tests did not run");
            assert!(
                findings_of(&error)
                    .contains("a/src/lib.rs (doctests): declared empty, but it did not run"),
                "{error}"
            );
        }

        /// A build directory outside the project makes cargo print absolute
        /// executable paths in its `Running` headers, and the guard still
        /// resolves them; the environment variable reaches both cargo runs.
        #[test]
        #[trace("TC-950", "NFR-014-AC-1")]
        fn a_build_dir_outside_the_project_is_used_and_its_absolute_headers_resolve() {
            let dir = project("");
            let elsewhere = crate::test_support::tempdir();
            run_lane(
                dir.path(),
                &lane(LIB_EMPTY),
                &[],
                Some(elsewhere.path()),
                &mut io::sink(),
            )
            .expect("absolute headers resolve");
            assert!(elsewhere.path().join("debug").is_dir());
            assert!(!dir.path().join("target").exists());
        }

        /// A sink whose every write fails.
        struct FailingSink;

        impl Write for FailingSink {
            fn write(&mut self, _buffer: &[u8]) -> io::Result<usize> {
                Err(io::Error::other("sink closed"))
            }

            fn flush(&mut self) -> io::Result<()> {
                Ok(())
            }
        }

        /// A failing echo sink fails the whole run with the sink's error
        /// through the real `run_lane` path. Whether the cargo child is killed
        /// and reaped is established on a live child by the `reap` tests, not
        /// here: this run cannot observe its own child.
        #[test]
        #[trace("TC-950", "NFR-014-AC-10")]
        fn a_failing_echo_sink_fails_the_run_with_the_sinks_error() {
            let dir = project("");
            let target = dir.path().join("target");
            let error = run_lane(
                dir.path(),
                &lane(LIB_EMPTY),
                &[],
                Some(&target),
                &mut FailingSink,
            )
            .expect_err("the sink fails");
            assert!(
                matches!(&error, Error::TestSuitesIo { what, source }
                    if what.contains("echo") && source.to_string() == "sink closed"),
                "{error}"
            );
            assert_eq!(error.exit_code(), 2);
        }

        /// Cargo's own exit status for the same command in the same
        /// directory and build directory, run directly and not through the
        /// guard.
        fn direct_cargo_code(dir: &tempfile::TempDir, arguments: &[&str]) -> i32 {
            Command::new(cargo())
                .args(arguments)
                .current_dir(dir.path())
                .env("CARGO_TARGET_DIR", dir.path().join("target"))
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status()
                .expect("run cargo directly")
                .code()
                .expect("cargo exited with a code")
        }

        fn doc_workspace(c_lib_options: &str) -> tempfile::TempDir {
            let dir = crate::test_support::tempdir();
            let root = dir.path();
            write(
                root,
                "Cargo.toml",
                "[workspace]\nmembers = [\"c\", \"d\", \"e\"]\nresolver = \"2\"\n",
            );
            for (name, extra) in [("c", c_lib_options), ("d", "test = false\n")] {
                write(
                    root,
                    &format!("{name}/Cargo.toml"),
                    &format!(
                        "[package]\nname = \"{name}\"\nversion = \"0.0.0\"\nedition = \"2021\"\n\n[lib]\n{extra}"
                    ),
                );
                write(
                    root,
                    &format!("{name}/src/lib.rs"),
                    &format!("/// ```\n/// assert_eq!({name}::one(), 1);\n/// ```\npub fn one() -> u32 {{ 1 }}\n"),
                );
            }
            write(
                root,
                "e/Cargo.toml",
                "[package]\nname = \"e\"\nversion = \"0.0.0\"\nedition = \"2021\"\n\n[dependencies]\nd = { path = \"../d\" }\n",
            );
            write(root, "e/src/lib.rs", "pub fn e() -> u32 { d::one() }\n");
            write(
                root,
                "e/tests/base.rs",
                "#[test]\nfn t() { assert_eq!(e::e(), 1); }\n",
            );
            dir
        }

        const DOC_FIXTURE_E_EMPTY: &[EmptySuite] = &[
            EmptySuite {
                source: "e/src/lib.rs",
                kind: SuiteKind::Tests,
                reason: "fixture library e has no unit tests",
            },
            EmptySuite {
                source: "e/src/lib.rs",
                kind: SuiteKind::Doctests,
                reason: "fixture library e has no doc examples",
            },
        ];

        const DOC_FIXTURE_E_AND_C_EMPTY: &[EmptySuite] = &[
            DOC_FIXTURE_E_EMPTY[0],
            DOC_FIXTURE_E_EMPTY[1],
            EmptySuite {
                source: "c/src/lib.rs",
                kind: SuiteKind::Doctests,
                reason: "declared wrongly: c has a doc example",
            },
        ];

        fn run_doc_workspace(
            dir: &tempfile::TempDir,
            empty: &'static [EmptySuite],
            arguments: &[&str],
        ) -> Result<String> {
            run_workspace(dir, empty, arguments)
        }

        /// `c` (`[lib] test = false`, one doc example) has no test executable;
        /// `d` (one doc example) is a workspace library built only as a
        /// dependency of `e`. Selecting `c` makes its doc-tests a suite;
        /// building `d` for `e` does not. The expected suites and counts here
        /// come from the authored manifests and sources, not from the guard's
        /// decoder. Disabling c's doctests drops c's suite and the guard
        /// stops expecting it; restoring them restores both.
        #[test]
        #[trace("TC-950", "NFR-014-AC-1", "NFR-014-AC-8")]
        fn a_selected_doc_only_library_is_checked_and_a_dependency_only_one_is_not() {
            let dir = doc_workspace("test = false\n");

            let both = run_doc_workspace(&dir, DOC_FIXTURE_E_EMPTY, &["-p", "e", "-p", "c"])
                .expect("e's suites plus c's doc-tests");
            assert!(
                both.contains("2 suites ran tests, 2 declared empty"),
                "{both}"
            );

            let only_e = run_doc_workspace(&dir, DOC_FIXTURE_E_EMPTY, &["-p", "e"])
                .expect("d's doc-tests are not run for e and not expected");
            assert!(
                only_e.contains("1 suites ran tests, 2 declared empty"),
                "{only_e}"
            );

            let workspace = run_doc_workspace(&dir, DOC_FIXTURE_E_EMPTY, &["--workspace"])
                .expect("the whole workspace, d included");
            assert!(
                workspace.contains("3 suites ran tests, 2 declared empty"),
                "{workspace}"
            );

            let wrongly_declared =
                run_doc_workspace(&dir, DOC_FIXTURE_E_AND_C_EMPTY, &["-p", "e", "-p", "c"])
                    .expect_err("c's doc example registers a test");
            assert!(
                findings_of(&wrongly_declared).contains(
                    "c/src/lib.rs (doctests): declared empty, but it registers tests (running 1: 1 passed, \
                     0 failed, 0 ignored, 0 measured, 0 filtered out)"
                ),
                "{wrongly_declared}"
            );

            write(
                dir.path(),
                "c/Cargo.toml",
                "[package]\nname = \"c\"\nversion = \"0.0.0\"\nedition = \"2021\"\n\n[lib]\ntest = false\ndoctest = false\n",
            );
            let without_c_doctests =
                run_doc_workspace(&dir, DOC_FIXTURE_E_EMPTY, &["-p", "e", "-p", "c"])
                    .expect("c has no doc-tests to expect");
            assert!(
                without_c_doctests.contains("1 suites ran tests, 2 declared empty"),
                "{without_c_doctests}"
            );

            write(
                dir.path(),
                "c/Cargo.toml",
                "[package]\nname = \"c\"\nversion = \"0.0.0\"\nedition = \"2021\"\n\n[lib]\ntest = false\n",
            );
            let restored = run_doc_workspace(&dir, DOC_FIXTURE_E_EMPTY, &["-p", "e", "-p", "c"])
                .expect("c's doc-tests are back");
            assert!(
                restored.contains("2 suites ran tests, 2 declared empty"),
                "{restored}"
            );
        }

        include!("test_suites_unknown_package_test.rs");
    }
}
