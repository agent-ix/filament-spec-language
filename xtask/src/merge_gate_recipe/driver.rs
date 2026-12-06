// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded lease submission, conservative affected selection and durable resume.

use super::CommandRunner;
use super::{os_args, parse_nul_paths, SystemCommandRunner, TestTarget};
use crate::error::{Error, Result};
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::{OsStr, OsString};
use std::fs::{self, File, OpenOptions};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc;
use std::time::Instant;

#[derive(Default)]
pub(super) struct Options {
    pub(super) affected: bool,
    pub(super) requirement_tests: bool,
    pub(super) add_requirement_tests: bool,
    execute: bool,
    jobs: Option<usize>,
    owner: Option<String>,
    ticket: Option<String>,
    class: Option<String>,
}

impl Options {
    #[implements("NFR-142-AC-11", "NFR-142-AC-14")]
    #[ix_trace_rs::string_edge]
    pub(super) fn parse(operands: &[OsString]) -> Result<(Self, Vec<OsString>)> {
        let mut options = Self::default();
        let mut paths = Vec::new();
        let mut iter = operands.iter();
        while let Some(operand) = iter.next() {
            match operand.to_str() {
                Some("--run") => options.execute = true,
                Some("--affected") => options.affected = true,
                Some("--requirement-tests") => options.requirement_tests = true,
                Some("--add-requirement-tests") => options.add_requirement_tests = true,
                Some("--jobs") => {
                    let jobs = iter
                        .next()
                        .and_then(|v| v.to_str())
                        .and_then(|v| v.parse().ok());
                    options.jobs = Some(
                        jobs.filter(|n| *n > 0 && *n <= 148)
                            .ok_or_else(|| refusal("--jobs requires an integer in 1..=148"))?,
                    );
                }
                Some("--owner" | "--ticket" | "--class") => {
                    let value = iter
                        .next()
                        .and_then(|v| v.to_str())
                        .filter(|v| !v.is_empty())
                        .ok_or_else(|| refusal("--owner, --ticket and --class require values"))?;
                    match operand.to_str() {
                        Some("--owner") => options.owner = Some(value.to_owned()),
                        Some("--ticket") => options.ticket = Some(value.to_owned()),
                        Some("--class") => options.class = Some(value.to_owned()),
                        _ => unreachable!(),
                    }
                }
                Some(value) if value.starts_with("--") && value != "--preflight" => {
                    return Err(refusal(format!("unknown driver option {value}")));
                }
                _ => paths.push(operand.clone()),
            }
        }
        if options.execute {
            if options.owner.is_none() || options.ticket.is_none() || options.class.is_none() {
                return Err(refusal(
                    "--run requires --owner, --ticket and --class for ix-build",
                ));
            }
            if paths.iter().any(|v| v == "--preflight") {
                return Err(refusal(
                    "run --preflight separately; --run executes the recipe",
                ));
            }
        }
        if options.requirement_tests && !options.affected {
            return Err(refusal("--requirement-tests requires --affected"));
        }
        if options.add_requirement_tests && !options.affected {
            return Err(refusal("--add-requirement-tests requires --affected"));
        }
        if options.requirement_tests && options.add_requirement_tests {
            return Err(refusal(
                "--requirement-tests and --add-requirement-tests are mutually exclusive",
            ));
        }
        Ok((options, paths))
    }
}

fn refusal(message: impl Into<String>) -> Error {
    Error::MergeGateRecipe(message.into())
}

fn git(root: &Path, args: &[&str]) -> Result<Vec<u8>> {
    let output = SystemCommandRunner
        .run(root, OsStr::new("git"), &os_args(args))
        .map_err(|e| Error::io(root, e))?;
    if !output.success {
        return Err(refusal(format!(
            "git {args:?}: {}",
            String::from_utf8_lossy(&output.stderr)
        )));
    }
    Ok(output.stdout)
}

#[implements("NFR-142-AC-12")]
pub(super) fn diff_paths(root: &Path) -> Result<Vec<OsString>> {
    git(
        root,
        &[
            "fetch",
            "origin",
            "+refs/heads/main:refs/remotes/origin/main",
        ],
    )?;
    let paths = git(
        root,
        &[
            "diff",
            "--no-renames",
            "--name-only",
            "-z",
            "origin/main...HEAD",
        ],
    )?;
    Ok(parse_nul_paths(&paths)?
        .into_iter()
        .map(OsString::from)
        .collect())
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct GateCommand {
    program: String,
    arguments: Vec<String>,
}

impl GateCommand {
    #[ix_trace_rs::string_edge]
    fn from_line(line: &str) -> Option<Self> {
        let words: Vec<_> = line.split_whitespace().map(str::to_owned).collect();
        let program = words.first()?;
        if program != "cargo" && program != "/usr/bin/time" {
            return None;
        }
        Some(Self {
            program: program.clone(),
            arguments: words[1..].to_vec(),
        })
    }

    #[ix_trace_rs::string_edge]
    fn package(&self) -> Option<&str> {
        self.arguments
            .windows(2)
            .find(|pair| pair[0] == "-p")
            .map(|pair| pair[1].as_str())
    }

    #[implements("NFR-142-AC-11")]
    #[ix_trace_rs::string_edge]
    fn limited(&self) -> Self {
        let mut result = self.clone();
        #[cfg(target_os = "macos")]
        if result.program == "/usr/bin/time" && result.arguments.first().is_some_and(|v| v == "-v")
        {
            result.arguments[0] = "-l".to_owned();
        }
        for argument in &mut result.arguments {
            if let Some(threads) = argument
                .strip_prefix("--test-threads=")
                .and_then(|v| v.parse::<usize>().ok())
            {
                *argument = format!("--test-threads={}", threads.min(4));
            }
        }
        // These commands originate in the recipe's fixed templates, never a shell.
        let cargo_offset = usize::from(self.program != "cargo") * 2;
        if result
            .arguments
            .get(cargo_offset)
            .is_some_and(|v| matches!(v.as_str(), "test" | "check" | "run"))
        {
            result.arguments.splice(
                cargo_offset + 1..cargo_offset + 1,
                ["-j".to_owned(), "4".to_owned()],
            );
        }
        if result
            .arguments
            .get(cargo_offset)
            .is_some_and(|v| v == "test")
            && !result.arguments.iter().any(|v| v == "--no-run")
            && !result
                .arguments
                .iter()
                .any(|v| v.starts_with("--test-threads="))
        {
            if !result.arguments.iter().any(|v| v == "--") {
                result.arguments.push("--".to_owned());
            }
            result.arguments.push("--test-threads=4".to_owned());
        }
        result
    }
}

// Cargo owns this extensible metadata format; only the fields used here are read.
#[derive(Deserialize)]
pub(super) struct Metadata {
    pub(super) packages: Vec<Package>,
    /// Absent only in hand-written metadata that no path is resolved against.
    #[serde(default)]
    pub(super) workspace_root: Option<PathBuf>,
}
#[derive(Deserialize)]
pub(super) struct Package {
    pub(super) name: String,
    pub(super) manifest_path: PathBuf,
    dependencies: Vec<Dependency>,
    pub(super) targets: Vec<Target>,
}
#[derive(Deserialize)]
struct Dependency {
    name: String,
}
#[derive(Deserialize)]
pub(super) struct Target {
    pub(super) name: String,
    pub(super) kind: Vec<TargetKind>,
    pub(super) src_path: PathBuf,
    /// Cargo omits the key when the target requires no feature.
    #[serde(rename = "required-features", default)]
    pub(super) required_features: Vec<String>,
}
/// The kind of a Cargo target; only `test` is told apart here.
#[derive(Debug, Deserialize, Eq, PartialEq)]
#[serde(rename_all = "kebab-case")]
pub(super) enum TargetKind {
    Test,
    #[serde(other)]
    Other,
}

#[derive(Deserialize)]
struct TraceReport {
    claims: TraceClaims,
}

#[derive(Default, Deserialize)]
struct TraceClaims {
    #[serde(default)]
    implements: Vec<TraceClaim>,
    #[serde(default)]
    verifies: Vec<TraceClaim>,
}

#[derive(Clone, Debug, Deserialize)]
struct TraceClaim {
    trace_id: String,
    symbol: String,
    path: String,
}

#[implements("NFR-142-AC-14")]
fn parse_trace_report(json: &[u8]) -> Result<TraceReport> {
    serde_json::from_slice(json)
        .map_err(|error| refusal(format!("invalid quire trace JSON: {error}")))
}

#[implements("NFR-142-AC-14")]
#[ix_trace_rs::string_edge]
fn quire_trace(root: &Path, query: &[OsString], runner: &dyn CommandRunner) -> Result<TraceReport> {
    let output = runner
        .run(root, OsStr::new("quire"), query)
        .map_err(|error| Error::io(root, error))?;
    if !output.success {
        return Err(refusal(format!(
            "quire trace failed: {}",
            String::from_utf8_lossy(&output.stderr)
        )));
    }
    parse_trace_report(&output.stdout)
}

#[implements("NFR-142-AC-14")]
#[ix_trace_rs::string_edge]
fn trace_args(root: &Path, query: &[&str]) -> Vec<OsString> {
    let mut args = os_args(&["trace", "--scope"]);
    args.push(root.as_os_str().to_owned());
    args.extend(os_args(query));
    args
}

#[implements("NFR-142-AC-14")]
#[ix_trace_rs::string_edge]
fn verifier_target(
    root: &Path,
    path: &str,
    packages: &[Package],
) -> Option<(String, TestTarget, Vec<String>)> {
    let path = Path::new(path);
    let path = if path.is_absolute() {
        path.to_owned()
    } else {
        root.join(path)
    };
    let mut candidates = packages
        .iter()
        .flat_map(|package| {
            package.targets.iter().filter_map(|target| {
                let parent = target.src_path.parent()?;
                if !path.starts_with(parent) {
                    return None;
                }
                let kind = if target.kind.contains(&TargetKind::Test) {
                    TestTarget::Integration(target.name.clone())
                } else if target
                    .src_path
                    .file_name()
                    .is_some_and(|name| name == "lib.rs")
                {
                    TestTarget::Library
                } else {
                    return None;
                };
                Some((
                    parent.components().count(),
                    package.name.clone(),
                    kind,
                    target.required_features.clone(),
                ))
            })
        })
        .collect::<Vec<_>>();
    candidates.sort_by(|left, right| right.0.cmp(&left.0).then_with(|| left.1.cmp(&right.1)));
    let best = candidates.first()?;
    if candidates
        .get(1)
        .is_some_and(|next| next.0 == best.0 && (next.1 != best.1 || next.2 != best.2))
    {
        return None;
    }
    Some((best.1.clone(), best.2.clone(), best.3.clone()))
}

#[implements("NFR-142-AC-14")]
#[ix_trace_rs::string_edge]
fn is_rust_source(path: &str) -> bool {
    path.ends_with(".rs")
}

#[implements("NFR-142-AC-14")]
fn requirement_tests(
    root: &Path,
    paths: &[String],
    base: &str,
    runner: &dyn CommandRunner,
) -> Result<Vec<VerifiedTest>> {
    let mut ids = BTreeSet::new();
    for path in paths.iter().filter(|path| is_rust_source(path)) {
        if root.join(path).exists() {
            let report = quire_trace(
                root,
                &trace_args(root, &["--file", path, "--format", "json"]),
                runner,
            )?;
            ids.extend(
                report
                    .claims
                    .implements
                    .iter()
                    .chain(&report.claims.verifies)
                    .map(|claim| claim.trace_id.clone()),
            );
        }
        let old = runner
            .run(
                root,
                OsStr::new("git"),
                &os_args(&["show", &format!("{base}:{path}")]),
            )
            .map_err(|error| Error::io(root, error))?;
        if old.success {
            ids.extend(criteria(&String::from_utf8_lossy(&old.stdout))?);
        }
    }
    if ids.is_empty() {
        return Err(refusal("changed Rust paths provide no trace criteria"));
    }

    let metadata_output = runner
        .run(
            root,
            OsStr::new("cargo"),
            &os_args(&["metadata", "--locked", "--no-deps", "--format-version", "1"]),
        )
        .map_err(|error| Error::io(root, error))?;
    if !metadata_output.success {
        return Err(refusal(format!(
            "cargo metadata failed: {}",
            String::from_utf8_lossy(&metadata_output.stderr)
        )));
    }
    let metadata: Metadata = serde_json::from_slice(&metadata_output.stdout)
        .map_err(|error| refusal(format!("invalid cargo metadata: {error}")))?;

    let mut tests = BTreeSet::new();
    for id in ids {
        let report = quire_trace(
            root,
            &trace_args(root, &["--id", &id, "--format", "json"]),
            runner,
        )?;
        let before = tests.len();
        for claim in report
            .claims
            .verifies
            .iter()
            .filter(|claim| claim.trace_id == id)
        {
            let (package, target, features) =
                verifier_target(root, &claim.path, &metadata.packages).ok_or_else(|| {
                    refusal(format!(
                        "cannot map verifier {} to a Cargo test target",
                        claim.path
                    ))
                })?;
            tests.insert(VerifiedTest {
                trace_id: id.clone(),
                package,
                target,
                features,
                symbol: claim.symbol.clone(),
            });
        }
        if tests.len() == before {
            return Err(refusal(format!("quire found no verifier tests for {id}")));
        }
    }
    Ok(tests.into_iter().collect())
}

// ix-build owns this extensible status response.
#[derive(Deserialize)]
struct AdmissionStatus {
    max_queued_per_owner: usize,
}

#[implements("NFR-142-AC-11")]
fn submission_jobs(requested: usize, queue_cap: usize) -> Result<usize> {
    if queue_cap == 0 {
        return Err(refusal("ix-build reports a zero per-owner queue limit"));
    }
    Ok(requested.min(queue_cap))
}

#[implements("NFR-142-AC-11")]
fn admitted_jobs(root: &Path, requested: usize) -> Result<usize> {
    let status = SystemCommandRunner
        .run(root, OsStr::new("ix-build"), &os_args(&["status"]))
        .map_err(|e| Error::io(root, e))?;
    if !status.success {
        return Err(refusal(format!(
            "cannot inspect ix-build admission policy: {}",
            String::from_utf8_lossy(&status.stderr)
        )));
    }
    let status: AdmissionStatus = serde_json::from_slice(&status.stdout)
        .map_err(|e| refusal(format!("invalid ix-build admission status: {e}")))?;
    submission_jobs(requested, status.max_queued_per_owner)
}

struct Impact {
    packages: BTreeSet<String>,
    all: bool,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct VerifiedTest {
    trace_id: String,
    package: String,
    target: TestTarget,
    features: Vec<String>,
    symbol: String,
}

#[implements("NFR-142-AC-14")]
#[ix_trace_rs::string_edge]
fn cargo_offset(command: &GateCommand) -> usize {
    usize::from(command.program != "cargo") * 2
}

#[implements("NFR-142-AC-14")]
#[ix_trace_rs::string_edge]
fn test_target(command: &GateCommand) -> Option<(String, TestTarget)> {
    let offset = cargo_offset(command);
    if command
        .arguments
        .get(offset)
        .is_none_or(|value| value != "test")
    {
        return None;
    }
    let package = command.package()?.to_owned();
    let target = command.arguments[offset + 1..]
        .windows(2)
        .find(|pair| pair[0] == "--test")
        .map(|pair| TestTarget::Integration(pair[1].clone()))
        .or_else(|| {
            command.arguments[offset + 1..]
                .iter()
                .any(|argument| argument == "--lib")
                .then_some(TestTarget::Library)
        })?;
    Some((package, target))
}

#[implements("NFR-142-AC-14")]
#[ix_trace_rs::string_edge]
fn is_compile_test(command: &GateCommand) -> bool {
    let offset = cargo_offset(command);
    command
        .arguments
        .get(offset)
        .is_some_and(|value| value == "test")
        && command
            .arguments
            .iter()
            .any(|argument| argument == "--no-run")
}

#[implements("NFR-142-AC-14")]
#[ix_trace_rs::string_edge]
fn set_test_filter(command: &mut GateCommand, filter: &str) {
    if let Some(separator) = command
        .arguments
        .iter()
        .position(|argument| argument == "--")
    {
        if let Some(existing) = command.arguments.get_mut(separator + 1) {
            *existing = filter.to_owned();
        } else {
            command.arguments.push(filter.to_owned());
        }
    } else {
        command.arguments.push("--".to_owned());
        command.arguments.push(filter.to_owned());
    }
}

#[implements("NFR-142-AC-14")]
#[ix_trace_rs::string_edge]
fn command_line(command: &GateCommand) -> String {
    std::iter::once(command.program.as_str())
        .chain(command.arguments.iter().map(String::as_str))
        .collect::<Vec<_>>()
        .join(" ")
}

/// The `--skip` filter of `command` that would also skip `symbol`.
#[implements("NFR-142-AC-14")]
#[ix_trace_rs::string_edge]
fn inherited_skip<'a>(command: &'a GateCommand, symbol: &str) -> Option<&'a str> {
    command
        .arguments
        .windows(2)
        .find(|pair| pair[0] == "--skip" && symbol.contains(&pair[1]))
        .map(|pair| pair[1].as_str())
}

#[implements("NFR-142-AC-14")]
fn select_requirement_recipe(recipe: &str, tests: &[VerifiedTest]) -> Result<String> {
    if tests.is_empty() {
        return Err(refusal("quire returned no verifier tests"));
    }
    let mut selected = BTreeMap::<(String, TestTarget), BTreeMap<String, VerifiedTest>>::new();
    for test in tests {
        selected
            .entry((test.package.clone(), test.target.clone()))
            .or_default()
            .entry(test.symbol.clone())
            .or_insert_with(|| test.clone());
    }
    let mut output = String::new();
    for line in recipe.lines() {
        let Some(command) = GateCommand::from_line(line) else {
            output.push_str(line);
            output.push('\n');
            continue;
        };
        if is_compile_test(&command) {
            output.push_str(line);
            output.push('\n');
            continue;
        }
        if let Some(key) = test_target(&command) {
            if let Some(tests) = selected.remove(&key) {
                for test in tests.into_values() {
                    if let Some(skip) = inherited_skip(&command, &test.symbol) {
                        return Err(refusal(format!(
                            "verifier {} matches inherited --skip {}; retaining full recipe",
                            test.symbol, skip
                        )));
                    }
                    let mut exact = command.clone();
                    set_test_filter(&mut exact, &test.symbol);
                    output.push_str(&command_line(&exact));
                    output.push('\n');
                }
            }
            continue;
        }
        output.push_str(line);
        output.push('\n');
    }
    if !selected.is_empty() {
        return Err(refusal(format!(
            "recipe has no test selector for verified targets: {}",
            selected
                .keys()
                .map(|(package, _)| package.as_str())
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect::<Vec<_>>()
                .join(", ")
        )));
    }
    Ok(output)
}

#[implements("NFR-142-AC-14")]
fn add_requirement_tests(recipe: &str, tests: &[VerifiedTest]) -> Result<String> {
    if tests.is_empty() {
        return Err(refusal("quire returned no verifier tests"));
    }
    let mut additions = BTreeSet::new();
    for test in tests {
        let mut command = GateCommand {
            program: "cargo".to_owned(),
            arguments: vec!["test".to_owned(), "--locked".to_owned()],
        };
        command
            .arguments
            .extend(["-p".to_owned(), test.package.clone()]);
        if !test.features.is_empty() {
            command
                .arguments
                .extend(["--features".to_owned(), test.features.join(",")]);
        }
        match &test.target {
            TestTarget::Library => command.arguments.push("--lib".to_owned()),
            TestTarget::Integration(target) => {
                command
                    .arguments
                    .extend(["--test".to_owned(), target.clone()]);
            }
        }
        command.arguments.extend([
            "--".to_owned(),
            test.symbol.clone(),
            "--exact".to_owned(),
            "--test-threads=4".to_owned(),
        ]);
        additions.insert(command_line(&command));
    }
    let existing = recipe
        .lines()
        .filter_map(GateCommand::from_line)
        .collect::<Vec<_>>();
    let additions = additions
        .into_iter()
        .filter(|line| {
            GateCommand::from_line(line).is_some_and(|command| !existing.contains(&command))
        })
        .collect::<Vec<_>>();
    if additions.is_empty() {
        return Ok(recipe.to_owned());
    }
    let mut output = recipe.to_owned();
    if !output.ends_with('\n') {
        output.push('\n');
    }
    output.push_str("# Added exact verifier tests for changed requirement ids:\n");
    for line in additions {
        output.push_str(&line);
        output.push('\n');
    }
    Ok(output)
}

fn package_for_path<'a>(root: &Path, path: &str, packages: &'a [Package]) -> Option<&'a str> {
    let absolute = root.join(path);
    packages
        .iter()
        .filter_map(|p| {
            let parent = p.manifest_path.parent()?;
            absolute
                .starts_with(parent)
                .then_some((parent.components().count(), p.name.as_str()))
        })
        .max_by_key(|(depth, _)| *depth)
        .map(|(_, name)| name)
}

#[implements("NFR-142-AC-12")]
fn closure(mut selected: BTreeSet<String>, packages: &[Package]) -> BTreeSet<String> {
    loop {
        let before = selected.len();
        for package in packages {
            if package
                .dependencies
                .iter()
                .any(|d| selected.contains(&d.name))
            {
                selected.insert(package.name.clone());
            }
        }
        if selected.len() == before {
            return selected;
        }
    }
}

// Use parsed attributes, so unrelated strings and prose cannot create trace edges.
#[implements("NFR-142-AC-12")]
fn criteria(source: &str) -> Result<BTreeSet<String>> {
    struct Tags {
        ids: BTreeSet<String>,
        error: Option<syn::Error>,
    }
    impl<'ast> syn::visit::Visit<'ast> for Tags {
        #[ix_trace_rs::string_edge]
        fn visit_attribute(&mut self, attribute: &'ast syn::Attribute) {
            if attribute
                .path()
                .segments
                .last()
                .is_some_and(|s| s.ident == "trace" || s.ident == "implements")
            {
                use syn::parse::Parser;
                let parser =
                    syn::punctuated::Punctuated::<syn::LitStr, syn::Token![,]>::parse_terminated;
                match &attribute.meta {
                    syn::Meta::List(list) => match parser.parse2(list.tokens.clone()) {
                        Ok(values) => self.ids.extend(values.iter().map(syn::LitStr::value)),
                        Err(error) => {
                            self.error.get_or_insert(error);
                        }
                    },
                    _ => {
                        self.error.get_or_insert_with(|| {
                            syn::Error::new_spanned(
                                attribute,
                                "trace attributes require a string list",
                            )
                        });
                    }
                }
            }
            syn::visit::visit_attribute(self, attribute);
        }
    }
    let file =
        syn::parse_file(source).map_err(|e| refusal(format!("cannot parse trace source: {e}")))?;
    let mut tags = Tags {
        ids: BTreeSet::new(),
        error: None,
    };
    syn::visit::Visit::visit_file(&mut tags, &file);
    if let Some(error) = tags.error {
        return Err(refusal(format!("cannot parse trace attribute: {error}")));
    }
    Ok(tags.ids)
}

#[implements("NFR-142-AC-12")]
fn impact(root: &Path, paths: &[String], base: &str) -> Result<Impact> {
    let output = SystemCommandRunner
        .run(
            root,
            OsStr::new("cargo"),
            &os_args(&["metadata", "--locked", "--no-deps", "--format-version", "1"]),
        )
        .map_err(|e| Error::io(root, e))?;
    if !output.success {
        return Err(refusal(String::from_utf8_lossy(&output.stderr)));
    }
    let metadata: Metadata =
        serde_json::from_slice(&output.stdout).map_err(|e| refusal(e.to_string()))?;
    impact_with_packages(root, paths, base, &metadata.packages)
}

#[implements("NFR-142-AC-12")]
#[ix_trace_rs::string_edge]
fn impact_with_packages(
    root: &Path,
    paths: &[String],
    base: &str,
    packages: &[Package],
) -> Result<Impact> {
    let mut selected = BTreeSet::new();
    let mut tags = BTreeSet::new();
    let mut all = false;
    for path in paths {
        if path.starts_with("spec/") {
            // Spec changes can change an obligation without changing an attribute.
            if let Some(name) = Path::new(path).file_stem().and_then(|v| v.to_str()) {
                let parts: Vec<_> = name.split('-').collect();
                if parts.len() >= 4 && parts[2] == "AC" {
                    tags.insert(parts[..4].join("-"));
                } else {
                    all = true;
                }
            }
            continue;
        }
        if super::is_non_crate_path(path) {
            continue;
        }
        // Shared test modules can be imported by #[path] across crate boundaries;
        // Cargo dependencies and requirement tags cannot describe those edges.
        if super::is_root_shared_test_path(path) {
            all = true;
        }
        if super::unconditional_overlap(path) {
            all = true;
        }
        if let Some(package) = package_for_path(root, path, packages) {
            selected.insert(package.to_owned());
        } else {
            all = true;
        }
        if path.ends_with(".rs") {
            if root.join(path).exists() {
                tags.extend(criteria(
                    &fs::read_to_string(root.join(path))
                        .map_err(|e| Error::io(root.join(path), e))?,
                )?);
            }
            // Include removed and replaced criteria from the base side too.
            let old = SystemCommandRunner
                .run(
                    root,
                    OsStr::new("git"),
                    &os_args(&["show", &format!("{base}:{path}")]),
                )
                .map_err(|e| Error::io(root, e))?;
            if old.success {
                tags.extend(criteria(&String::from_utf8_lossy(&old.stdout))?);
            }
        }
    }
    if !tags.is_empty() {
        let files = git(root, &["ls-files", "-z", "--", "*.rs"])?;
        for file in parse_nul_paths(&files)? {
            let source =
                fs::read_to_string(root.join(&file)).map_err(|e| Error::io(root.join(&file), e))?;
            // Avoid parsing the entire repository when no criterion can occur.
            if tags.iter().any(|tag| source.contains(tag)) && !criteria(&source)?.is_disjoint(&tags)
            {
                if let Some(package) = package_for_path(root, &file, packages) {
                    selected.insert(package.to_owned());
                } else {
                    all = true;
                }
            }
        }
    }
    Ok(Impact {
        packages: closure(selected, packages),
        all,
    })
}

#[implements("NFR-142-AC-12")]
fn skip_reason(command: &GateCommand, impact: &Impact) -> Option<String> {
    if impact.all {
        return None;
    }
    command
        .package()
        .filter(|p| !impact.packages.contains(*p))
        .map(|p| format!("{p} is outside the PR crate dependency and trace-criterion closure"))
}

#[implements("NFR-142-AC-12")]
fn affected_or_full(result: Result<Impact>) -> (Impact, Option<String>) {
    match result {
        Ok(impact) if impact.all => (
            impact,
            Some(
                "NOTE: retaining full recipe: global, shared, or unclassified PR input\n"
                    .to_owned(),
            ),
        ),
        Ok(impact) if !impact.packages.is_empty() => (impact, None),
        result => {
            let reason = match result {
                Ok(_) => "empty affected package set".to_owned(),
                Err(error) => error.to_string(),
            };
            (
                Impact {
                    packages: BTreeSet::new(),
                    all: true,
                },
                Some(format!("NOTE: retaining full recipe: {reason}\n")),
            )
        }
    }
}

#[implements("NFR-142-AC-12")]
fn select_recipe(recipe: &str, impact: Option<&Impact>) -> (String, Vec<GateCommand>) {
    let mut output = String::new();
    let mut commands = Vec::new();
    for line in recipe.lines() {
        if let Some(command) = GateCommand::from_line(line) {
            if let Some(reason) = impact.and_then(|i| skip_reason(&command, i)) {
                output.push_str(&format!("SKIPPED: {line} — {reason}\n"));
                continue;
            }
            commands.push(command.limited());
        }
        output.push_str(line);
        output.push('\n');
    }
    (output, commands)
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Completion {
    command: GateCommand,
    success: bool,
    exit_code: Option<i32>,
    elapsed_ms: u128,
    log: PathBuf,
}

#[derive(Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct State {
    head: String,
    completed: BTreeMap<usize, Completion>,
}

impl State {
    #[implements("NFR-142-AC-13")]
    fn load(path: &Path, head: &str) -> Result<Self> {
        match fs::read(path) {
            Ok(bytes) => {
                let state: Self = serde_json::from_slice(&bytes)
                    .map_err(|e| refusal(format!("invalid resume state: {e}")))?;
                if state.head == head {
                    Ok(state)
                } else {
                    Ok(Self {
                        head: head.to_owned(),
                        ..Self::default()
                    })
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(Self {
                head: head.to_owned(),
                ..Self::default()
            }),
            Err(e) => Err(Error::io(path, e)),
        }
    }

    #[implements("NFR-142-AC-13")]
    fn save(&self, path: &Path) -> Result<()> {
        let temporary = path.with_extension("tmp");
        let data = serde_json::to_vec(self).map_err(|e| refusal(e.to_string()))?;
        fs::write(&temporary, data).map_err(|e| Error::io(&temporary, e))?;
        File::open(&temporary)
            .and_then(|f| f.sync_all())
            .map_err(|e| Error::io(&temporary, e))?;
        fs::rename(&temporary, path).map_err(|e| Error::io(path, e))
    }

    #[implements("NFR-142-AC-13")]
    fn pending(&self, commands: &[GateCommand]) -> Vec<usize> {
        commands
            .iter()
            .enumerate()
            .filter_map(|(i, command)| {
                (!self
                    .completed
                    .get(&i)
                    .is_some_and(|r| r.success && r.command == *command && r.log.is_file()))
                .then_some(i)
            })
            .collect()
    }
}

#[implements("NFR-142-AC-11", "NFR-142-AC-13")]
fn submit(
    commands: &[GateCommand],
    pending: &[usize],
    jobs: usize,
    state: &mut State,
    state_path: &Path,
    execute: &(impl Fn(usize, &GateCommand) -> Result<Completion> + Sync),
) -> Result<()> {
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        let (sender, receiver) = mpsc::channel();
        for _ in 0..jobs.min(pending.len()) {
            let sender = sender.clone();
            let next = &next;
            scope.spawn(move || {
                while let Some(&index) = pending.get(next.fetch_add(1, Ordering::Relaxed)) {
                    if sender
                        .send((index, execute(index, &commands[index])))
                        .is_err()
                    {
                        break;
                    }
                }
            });
        }
        drop(sender);
        let mut first_error = None;
        for (index, result) in receiver {
            match result {
                Ok(completion) => {
                    state.completed.insert(index, completion);
                    if let Err(error) = state.save(state_path) {
                        first_error.get_or_insert(error);
                    }
                }
                Err(error) => {
                    first_error.get_or_insert(error);
                }
            }
        }
        first_error.map_or(Ok(()), Err)
    })
}

#[implements("NFR-142-AC-11")]
fn execute(
    root: &Path,
    options: &Options,
    directory: &Path,
    index: usize,
    command: &GateCommand,
) -> Result<Completion> {
    let log = directory.join(format!("{index}.log"));
    let stdout = File::create(&log).map_err(|e| Error::io(&log, e))?;
    let stderr = stdout.try_clone().map_err(|e| Error::io(&log, e))?;
    let started = Instant::now();
    let status = Command::new("ix-build")
        .current_dir(root)
        .args([
            "run",
            "--owner",
            options.owner.as_deref().unwrap_or_default(),
            "--ticket",
            options.ticket.as_deref().unwrap_or_default(),
            "--class",
            options.class.as_deref().unwrap_or_default(),
            "--",
            &command.program,
        ])
        .args(&command.arguments)
        .stdout(Stdio::from(stdout))
        .stderr(Stdio::from(stderr))
        .status()
        .map_err(|e| Error::io(&log, e))?;
    Ok(Completion {
        command: command.clone(),
        success: status.success(),
        exit_code: status.code(),
        elapsed_ms: started.elapsed().as_millis(),
        log,
    })
}

#[implements("NFR-142-AC-11")]
fn report(commands: &[GateCommand], state: &State, pending: &[usize]) -> String {
    let mut output = String::new();
    for (index, command) in commands.iter().enumerate() {
        if let Some(result) = state
            .completed
            .get(&index)
            .filter(|r| r.command == *command)
        {
            output.push_str(&format!(
                "RESULT {}: {}{} exit={:?} elapsed={}ms log={}\n",
                index + 1,
                if result.success { "PASS" } else { "FAIL" },
                if pending.contains(&index) {
                    ""
                } else {
                    " (resumed)"
                },
                result.exit_code,
                result.elapsed_ms,
                result.log.display()
            ));
        } else {
            output.push_str(&format!("RESULT {}: INCOMPLETE\n", index + 1));
        }
    }
    output
}

#[implements("NFR-142-AC-11", "NFR-142-AC-12", "NFR-142-AC-13", "NFR-142-AC-14")]
pub(super) fn finish(
    root: &Path,
    paths: &[String],
    head: &str,
    base: &str,
    options: &Options,
    recipe: String,
) -> Result<String> {
    if !options.execute && !options.affected {
        return Ok(recipe);
    }
    if !recipe
        .lines()
        .any(|line| GateCommand::from_line(line).is_some())
    {
        return Ok(recipe);
    }
    let (impact, mut note) = if options.affected {
        let (impact, note) = affected_or_full(impact(root, paths, base));
        (Some(impact), note)
    } else {
        (None, None)
    };
    let (mut output, mut commands) = select_recipe(&recipe, impact.as_ref());
    if options.requirement_tests && impact.as_ref().is_some_and(|impact| !impact.all) {
        match requirement_tests(root, paths, base, &SystemCommandRunner)
            .and_then(|tests| select_requirement_recipe(&output, &tests))
        {
            Ok(selected) => {
                (output, commands) = select_recipe(&selected, None);
            }
            Err(error) => {
                (output, commands) = select_recipe(&recipe, None);
                output.push_str(&format!(
                    "NOTE: retaining full recipe: requirement selection unavailable: {error}\n"
                ));
                note = None;
            }
        }
    }
    if options.add_requirement_tests {
        match requirement_tests(root, paths, base, &SystemCommandRunner)
            .and_then(|tests| add_requirement_tests(&output, &tests))
        {
            Ok(selected) => {
                (output, commands) = select_recipe(&selected, None);
            }
            Err(error) => {
                (output, commands) = select_recipe(&recipe, None);
                output.push_str(&format!(
                    "NOTE: retaining full recipe: additive requirement selection unavailable: {error}\n"
                ));
                note = None;
            }
        }
    }
    if let Some(note) = note {
        output.push_str(&note);
    }
    if !options.execute || commands.is_empty() {
        return Ok(output);
    }
    // State and logs are private to this worktree, outside the source tree.
    if head.is_empty() || !head.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(refusal("invalid Git head identity"));
    }
    let git_path = git(root, &["rev-parse", "--absolute-git-dir"])?;
    let directory = PathBuf::from(
        String::from_utf8(git_path)
            .map_err(|e| refusal(e.to_string()))?
            .trim(),
    )
    .join("merge-gate-state")
    .join(head);
    fs::create_dir_all(&directory).map_err(|e| Error::io(&directory, e))?;
    let lock_path = directory.join("lock");
    let lock = OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(&lock_path)
        .map_err(|e| Error::io(&lock_path, e))?;
    lock.try_lock()
        .map_err(|e| refusal(format!("another gate holds {}: {e}", lock_path.display())))?;
    let state_path = directory.join("state.json");
    let mut state = State::load(&state_path, head)?;
    let pending = state.pending(&commands);
    // Invalidate old entries before a retry can overwrite its output log.
    for index in &pending {
        state.completed.remove(index);
    }
    state.save(&state_path)?;
    let started = Instant::now();
    let requested_jobs = options.jobs.unwrap_or(8);
    let jobs = if pending.is_empty() {
        requested_jobs
    } else {
        admitted_jobs(root, requested_jobs)?
    };
    eprintln!(
        "merge-gate-recipe: submitting {} incomplete commands with {} jobs (requested {}, bounded by ix-build owner queue policy); state {}",
        pending.len(),
        jobs,
        requested_jobs,
        state_path.display()
    );
    let result = submit(
        &commands,
        &pending,
        jobs,
        &mut state,
        &state_path,
        &|i, command| execute(root, options, &directory, i, command),
    );
    let final_head = git(root, &["rev-parse", "HEAD"])?;
    if String::from_utf8_lossy(&final_head).trim() != head {
        state.completed.clear();
        state.save(&state_path)?;
        return Err(refusal(
            "PR head changed during gate execution; discarded results, rerun on the new head",
        ));
    }
    output.push_str(&report(&commands, &state, &pending));
    output.push_str(&format!(
        "GATE elapsed={:.2}s\n",
        started.elapsed().as_secs_f64()
    ));
    if let Err(error) = result {
        return Err(refusal(format!("{output}{error}")));
    }
    if !state.pending(&commands).is_empty() {
        return Err(refusal(output));
    }
    Ok(output)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::sync::{Barrier, Mutex};

    fn command(name: &str) -> GateCommand {
        GateCommand::from_line(&format!("cargo test --locked -p {name} --lib -- case"))
            .expect("command")
    }

    fn completion(command: &GateCommand, log: &Path) -> Completion {
        Completion {
            command: command.clone(),
            success: true,
            exit_code: Some(0),
            elapsed_ms: 7,
            log: log.to_owned(),
        }
    }

    #[test]
    #[trace("NFR-142-AC-11")]
    fn jobs_default_and_invalid_values() {
        let (options, _) = Options::parse(&os_args(&[])).expect("defaults");
        assert_eq!(options.jobs.unwrap_or(8), 8);
        for value in ["0", "149", "bad"] {
            assert!(Options::parse(&os_args(&["--jobs", value])).is_err());
        }
        let (options, paths) =
            Options::parse(&os_args(&["--jobs", "3", "--affected", "a.rs"])).expect("options");
        assert_eq!(options.jobs, Some(3));
        assert!(options.affected);
        assert_eq!(paths, os_args(&["a.rs"]));
        assert!(Options::parse(&os_args(&["--run"])).is_err());
        assert_eq!(submission_jobs(8, 5).expect("policy cap"), 5);
        assert_eq!(submission_jobs(3, 5).expect("requested cap"), 3);
        assert_eq!(submission_jobs(8, 20).expect("eight jobs"), 8);
        assert!(submission_jobs(8, 0).is_err());
    }

    #[test]
    #[trace("NFR-142-AC-14")]
    fn requirement_test_selection_requires_affected_mode() {
        let (options, _) = Options::parse(&os_args(&[
            "--affected",
            "--requirement-tests",
            "src/lib.rs",
        ]))
        .expect("narrow requirement test selection options");
        assert!(options.requirement_tests);
        let (options, paths) = Options::parse(&os_args(&[
            "--affected",
            "--add-requirement-tests",
            "src/lib.rs",
        ]))
        .expect("requirement test selection options");
        assert!(options.affected);
        assert!(options.add_requirement_tests);
        assert_eq!(paths, os_args(&["src/lib.rs"]));
        assert!(Options::parse(&os_args(&["--requirement-tests"])).is_err());
        assert!(Options::parse(&os_args(&["--add-requirement-tests"])).is_err());
        assert!(Options::parse(&os_args(&[
            "--affected",
            "--requirement-tests",
            "--add-requirement-tests"
        ]))
        .is_err());
    }

    #[test]
    #[trace("NFR-142-AC-14")]
    fn requirement_selection_narrows_to_verifying_tests_and_preserves_checks() {
        let recipe = "cargo test --locked -p alpha --lib -- broad_filter\ncargo test --locked -p alpha --test it -- other_filter\ncargo fmt --all -- --check\n";
        let tests = vec![VerifiedTest {
            trace_id: "FR-001-AC-1".into(),
            package: "alpha".into(),
            target: TestTarget::Library,
            features: vec![],
            symbol: "tests::required_behavior".into(),
        }];
        let selected = select_requirement_recipe(recipe, &tests).expect("selected tests");
        assert!(selected.contains("-p alpha --lib -- tests::required_behavior"));
        assert!(!selected.contains("other_filter"));
        assert!(selected.contains("cargo fmt --all -- --check"));
        assert!(select_requirement_recipe(recipe, &[]).is_err());
        let duplicate = vec![
            tests[0].clone(),
            VerifiedTest {
                trace_id: "FR-002-AC-2".into(),
                ..tests[0].clone()
            },
        ];
        assert_eq!(
            select_requirement_recipe(recipe, &duplicate)
                .expect("deduplicated test")
                .matches("tests::required_behavior")
                .count(),
            1
        );
        let skip_recipe =
            "cargo test --locked -p alpha --lib -- broad_filter --skip 100000\ncargo fmt --all -- --check\n";
        let skipped_verifier = [VerifiedTest {
            trace_id: "FR-001-AC-1".into(),
            package: "alpha".into(),
            target: TestTarget::Library,
            features: vec![],
            symbol: "tests::a_100000_deep_body_checks_lowers_and_emits".into(),
        }];
        assert!(select_requirement_recipe(skip_recipe, &skipped_verifier).is_err());
    }

    #[test]
    #[trace("NFR-142-AC-14")]
    fn additive_requirement_selection_preserves_recipe_and_appends_exact_verifiers() {
        let recipe =
            "cargo test --locked -p alpha --lib -- broad_filter\ncargo fmt --all -- --check\n";
        let tests = [
            VerifiedTest {
                trace_id: "FR-001-AC-1".into(),
                package: "alpha".into(),
                target: TestTarget::Integration("it".into()),
                features: vec!["probabilistic".into()],
                symbol: "tests::required_behavior".into(),
            },
            VerifiedTest {
                trace_id: "FR-002-AC-2".into(),
                package: "alpha".into(),
                target: TestTarget::Integration("it".into()),
                features: vec!["probabilistic".into()],
                symbol: "tests::required_behavior".into(),
            },
        ];

        let selected = add_requirement_tests(recipe, &tests).expect("additive selection");
        assert!(selected.starts_with(recipe));
        assert!(selected.contains("cargo test --locked -p alpha --features probabilistic --test it -- tests::required_behavior --exact --test-threads=4"));
        assert_eq!(selected.matches("tests::required_behavior").count(), 1);
        assert_eq!(
            select_recipe(&selected, None)
                .1
                .iter()
                .filter(|command| {
                    command
                        .arguments
                        .windows(2)
                        .any(|pair| pair[0] == "--test" && pair[1] == "it")
                        && command.arguments.iter().any(|arg| arg == "--exact")
                })
                .count(),
            1
        );
        assert!(add_requirement_tests(recipe, &[]).is_err());
    }

    #[test]
    #[trace("NFR-142-AC-14")]
    fn requirement_selection_reads_verifier_claims_from_quire_json() {
        let report = parse_trace_report(
            br#"{"claims":{"implements":[],"verifies":[{"trace_id":"FR-001-AC-1","symbol":"tests::required_behavior","path":"alpha/src/lib.rs"}]}}"#,
        )
        .expect("trace report");
        assert_eq!(report.claims.verifies.len(), 1);
        assert_eq!(report.claims.verifies[0].trace_id, "FR-001-AC-1");
        assert_eq!(report.claims.verifies[0].symbol, "tests::required_behavior");
    }

    #[test]
    #[trace("NFR-142-AC-14")]
    fn verifier_paths_resolve_to_lib_and_integration_targets() {
        let root = Path::new("/workspace");
        let packages = [Package {
            name: "alpha".into(),
            manifest_path: root.join("alpha/Cargo.toml"),
            dependencies: vec![],
            targets: vec![
                Target {
                    name: "alpha".into(),
                    kind: vec![TargetKind::Other],
                    src_path: root.join("alpha/src/lib.rs"),
                    required_features: vec![],
                },
                Target {
                    name: "it".into(),
                    kind: vec![TargetKind::Test],
                    src_path: root.join("alpha/tests/it/main.rs"),
                    required_features: vec!["it-feature".into()],
                },
            ],
        }];
        assert_eq!(
            verifier_target(root, "alpha/src/module.rs", &packages),
            Some(("alpha".into(), TestTarget::Library, vec![]))
        );
        assert_eq!(
            verifier_target(root, "alpha/tests/it/case.rs", &packages),
            Some((
                "alpha".into(),
                TestTarget::Integration("it".into()),
                vec!["it-feature".into()]
            ))
        );
    }

    #[test]
    #[trace("NFR-142-AC-14")]
    fn requirement_test_queries_file_and_exact_id_trace_claims() {
        #[derive(Default)]
        struct TraceRunner {
            calls: Mutex<Vec<(String, Vec<String>)>>,
        }
        impl CommandRunner for TraceRunner {
            fn run(
                &self,
                cwd: &Path,
                program: &OsStr,
                arguments: &[OsString],
            ) -> std::io::Result<super::super::ProcessOutput> {
                let program = program.to_string_lossy().into_owned();
                let arguments = arguments
                    .iter()
                    .map(|argument| argument.to_string_lossy().into_owned())
                    .collect::<Vec<_>>();
                self.calls
                    .lock()
                    .expect("calls")
                    .push((program.clone(), arguments.clone()));
                let output = if program == "quire" && arguments.iter().any(|arg| arg == "--file") {
                    br#"{"claims":{"implements":[{"trace_id":"FR-001-AC-1","symbol":"build","path":"alpha/src/lib.rs"}],"verifies":[]}}"#.to_vec()
                } else if program == "quire" && arguments.iter().any(|arg| arg == "--id") {
                    br#"{"claims":{"implements":[],"verifies":[{"trace_id":"FR-001-AC-1","symbol":"tests::required_behavior","path":"alpha/src/lib.rs"}]}}"#.to_vec()
                } else if program == "cargo" {
                    serde_json::json!({"packages": [{
                        "name": "alpha",
                        "manifest_path": cwd.join("alpha/Cargo.toml"),
                        "dependencies": [],
                        "targets": [{
                            "name": "alpha",
                            "kind": ["lib"],
                            "src_path": cwd.join("alpha/src/lib.rs")
                        }]
                    }]})
                    .to_string()
                    .into_bytes()
                } else if program == "git" {
                    br#"#[implements("FR-001-AC-1")] fn old() {}"#.to_vec()
                } else {
                    panic!("unexpected command: {program} {arguments:?}");
                };
                Ok(super::super::ProcessOutput {
                    success: true,
                    stdout: output,
                    stderr: Vec::new(),
                })
            }
        }

        let temp = tempfile::tempdir().expect("temp");
        fs::create_dir_all(temp.path().join("alpha/src")).expect("source directory");
        fs::write(temp.path().join("alpha/src/lib.rs"), "").expect("source file");
        let runner = TraceRunner::default();
        let tests = requirement_tests(temp.path(), &["alpha/src/lib.rs".into()], "HEAD", &runner)
            .expect("trace-selected tests");
        assert_eq!(tests.len(), 1);
        assert_eq!(tests[0].trace_id, "FR-001-AC-1");
        assert_eq!(tests[0].package, "alpha");
        assert_eq!(tests[0].symbol, "tests::required_behavior");
        let calls = runner.calls.lock().expect("calls");
        assert!(calls
            .iter()
            .any(|(_, args)| args.iter().any(|arg| arg == "--file")));
        assert!(calls
            .iter()
            .any(|(_, args)| args.iter().any(|arg| arg == "--id")));
    }

    #[test]
    #[trace("NFR-142-AC-12")]
    fn affected_selection_uses_transitive_consumers_and_trace_seed() {
        let packages = vec![
            Package {
                name: "source".into(),
                manifest_path: "/repo/source/Cargo.toml".into(),
                dependencies: vec![],
                targets: Vec::new(),
            },
            Package {
                name: "consumer".into(),
                manifest_path: "/repo/consumer/Cargo.toml".into(),
                dependencies: vec![Dependency {
                    name: "source".into(),
                }],
                targets: Vec::new(),
            },
            Package {
                name: "last".into(),
                manifest_path: "/repo/last/Cargo.toml".into(),
                dependencies: vec![Dependency {
                    name: "consumer".into(),
                }],
                targets: Vec::new(),
            },
            Package {
                name: "unrelated".into(),
                manifest_path: "/repo/unrelated/Cargo.toml".into(),
                dependencies: vec![],
                targets: Vec::new(),
            },
        ];
        let selected = closure(BTreeSet::from(["source".to_owned()]), &packages);
        assert_eq!(
            selected,
            BTreeSet::from(["source".into(), "consumer".into(), "last".into()])
        );
        let impact = Impact {
            packages: selected,
            all: false,
        };
        assert_eq!(skip_reason(&command("consumer"), &impact), None);
        assert_eq!(
            skip_reason(&command("unrelated"), &impact),
            Some("unrelated is outside the PR crate dependency and trace-criterion closure".into())
        );
        let tags = criteria(
            "#[implements(\"FR-001-AC-1\")] fn source() {} #[trace(\"FR-002-AC-2\")] fn test() {}",
        )
        .expect("tags");
        assert_eq!(
            tags,
            BTreeSet::from(["FR-001-AC-1".into(), "FR-002-AC-2".into()])
        );
        assert_eq!(
            package_for_path(Path::new("/repo"), "consumer/src/lib.rs", &packages),
            Some("consumer")
        );
        let all = Impact {
            packages: BTreeSet::new(),
            all: true,
        };
        assert_eq!(skip_reason(&command("unrelated"), &all), None);
        assert!(criteria("#[trace(NFR_142_AC_1)] fn invalid() {}").is_err());
        assert!(criteria("#[implements] fn invalid() {}").is_err());
        assert_eq!(
            skip_reason(
                &GateCommand::from_line("cargo fmt --all -- --check").expect("fmt"),
                &impact
            ),
            None
        );
    }

    #[test]
    #[trace("NFR-142-AC-13")]
    fn resume_keeps_out_of_order_successes_and_refuses_other_heads_or_commands() {
        let temp = tempfile::tempdir().expect("temp");
        let log = temp.path().join("result.log");
        fs::write(&log, "ok").expect("log");
        let commands = vec![command("a"), command("b"), command("c")];
        let path = temp.path().join("state.json");
        let state = State {
            head: "abc".into(),
            completed: BTreeMap::from([
                (0, completion(&commands[0], &log)),
                (2, completion(&commands[2], &log)),
            ]),
        };
        state.save(&path).expect("save");
        let state = State::load(&path, "abc").expect("load");
        assert_eq!(state.pending(&commands), vec![1]);
        assert_eq!(
            State::load(&path, "def")
                .expect("other SHA")
                .pending(&commands),
            vec![0, 1, 2]
        );
        let changed = vec![command("a"), command("b"), command("different")];
        assert_eq!(state.pending(&changed), vec![1, 2]);
        fs::remove_file(&log).expect("delete log");
        assert_eq!(state.pending(&commands), vec![0, 1, 2]);
        fs::write(&path, "{bad").expect("corrupt");
        assert!(State::load(&path, "abc").is_err());
    }

    #[test]
    #[trace("NFR-142-AC-11", "NFR-142-AC-13")]
    fn concurrent_completion_is_persisted_and_reported_in_recipe_order() {
        let temp = tempfile::tempdir().expect("temp");
        let log = temp.path().join("log");
        fs::write(&log, "ok").expect("log");
        let commands = vec![command("a"), command("b"), command("c")];
        let mut state = State {
            head: "abc".into(),
            ..State::default()
        };
        let path = temp.path().join("state.json");
        let barrier = Barrier::new(3);
        let finished = Mutex::new(Vec::new());
        submit(
            &commands,
            &[0, 1, 2],
            3,
            &mut state,
            &path,
            &|index, command| {
                // A serial implementation deadlocks here. Every worker must enter.
                barrier.wait();
                finished.lock().expect("lock").push(index);
                let mut result = completion(command, &log);
                if index == 1 {
                    result.success = false;
                    result.exit_code = Some(124);
                }
                Ok(result)
            },
        )
        .expect("submit");
        assert_eq!(finished.lock().expect("lock").len(), 3);
        assert_eq!(
            State::load(&path, "abc").expect("load").pending(&commands),
            vec![1]
        );
        assert_eq!(report(&commands, &state, &[0, 1, 2]), format!(
            "RESULT 1: PASS exit=Some(0) elapsed=7ms log={}\nRESULT 2: FAIL exit=Some(124) elapsed=7ms log={}\nRESULT 3: PASS exit=Some(0) elapsed=7ms log={}\n", log.display(), log.display(), log.display()));
        let attempted = Mutex::new(Vec::new());
        let pending = state.pending(&commands);
        submit(
            &commands,
            &pending,
            3,
            &mut state,
            &path,
            &|index, command| {
                attempted.lock().expect("lock").push(index);
                Ok(completion(command, &log))
            },
        )
        .expect("resume");
        assert_eq!(*attempted.lock().expect("lock"), vec![1]);
        assert!(state.pending(&commands).is_empty());
    }

    #[test]
    #[trace("NFR-142-AC-12")]
    fn trace_selection_includes_removed_criteria_and_unrelated_crates_tests() {
        let temp = tempfile::tempdir().expect("temp");
        let root = temp.path();
        let mut packages = Vec::new();
        for name in ["changed", "trace_test", "consumer", "unrelated"] {
            fs::create_dir(root.join(name)).expect("crate");
            packages.push(Package {
                name: name.into(),
                manifest_path: root.join(name).join("Cargo.toml"),
                dependencies: if name == "consumer" {
                    vec![Dependency {
                        name: "trace_test".into(),
                    }]
                } else {
                    vec![]
                },
                targets: Vec::new(),
            });
        }
        fs::write(
            root.join("changed/lib.rs"),
            "#[implements(\"FR-001-AC-1\")] fn old() {}",
        )
        .expect("old source");
        fs::write(
            root.join("trace_test/lib.rs"),
            "#[trace(\"FR-001-AC-1\")] fn verifies() {}",
        )
        .expect("test source");
        fs::write(
            root.join("unrelated/lib.rs"),
            "// FR-001-AC-1 is prose\nfn unrelated() {}",
        )
        .expect("unrelated");
        git(root, &["init", "--quiet"]).expect("init");
        git(root, &["add", "."]).expect("add");
        git(
            root,
            &[
                "-c",
                "user.name=Test",
                "-c",
                "user.email=test@example.invalid",
                "commit",
                "--quiet",
                "-m",
                "base",
            ],
        )
        .expect("commit");
        fs::write(root.join("changed/lib.rs"), "fn replacement() {}").expect("new source");
        let impact = impact_with_packages(root, &["changed/lib.rs".into()], "HEAD", &packages)
            .expect("impact");
        assert!(!impact.all);
        assert_eq!(
            impact.packages,
            BTreeSet::from(["changed".into(), "trace_test".into(), "consumer".into()])
        );
        assert_eq!(skip_reason(&command("trace_test"), &impact), None);
        assert!(skip_reason(&command("unrelated"), &impact).is_some());
        let global =
            impact_with_packages(root, &["Cargo.lock".into()], "HEAD", &packages).expect("global");
        assert!(global.all);
    }

    #[test]
    #[trace("NFR-142-AC-12")]
    fn shared_test_files_and_missing_selection_data_keep_original_controls() {
        let temp = tempfile::tempdir().expect("temp");
        let packages = [
            Package {
                name: "filament-spec-language".into(),
                manifest_path: temp.path().join("Cargo.toml"),
                dependencies: vec![],
                targets: Vec::new(),
            },
            Package {
                name: "fsl-eval".into(),
                manifest_path: temp.path().join("fsl-eval/Cargo.toml"),
                dependencies: vec![],
                targets: Vec::new(),
            },
        ];
        let impact = impact_with_packages(
            temp.path(),
            &["tests/support/ring_queue.rs".into()],
            "HEAD",
            &packages,
        )
        .expect("impact");
        assert!(impact.all);
        let recipe = "cargo test --locked -p fsl-eval --test it -- ring_queue\ncargo test --locked -p filament-spec-language --test it -- fixture\ncargo fmt --all -- --check\n";
        assert_eq!(select_recipe(recipe, Some(&impact)).0, recipe);
        for result in [
            Err(refusal("metadata unavailable")),
            Ok(Impact {
                packages: BTreeSet::new(),
                all: false,
            }),
        ] {
            let (fallback, note) = affected_or_full(result);
            assert!(fallback.all);
            assert!(note
                .expect("fallback reason")
                .starts_with("NOTE: retaining full recipe:"));
            assert_eq!(select_recipe(recipe, Some(&fallback)).0, recipe);
        }
        let selected = Impact {
            packages: BTreeSet::from(["fsl-eval".into()]),
            all: false,
        };
        let (output, commands) = select_recipe(recipe, Some(&selected));
        assert_eq!(commands.len(), 2);
        assert_eq!(output, "cargo test --locked -p fsl-eval --test it -- ring_queue\nSKIPPED: cargo test --locked -p filament-spec-language --test it -- fixture — filament-spec-language is outside the PR crate dependency and trace-criterion closure\ncargo fmt --all -- --check\n");
    }

    #[test]
    #[trace("NFR-142-AC-11")]
    fn resource_limits_preserve_timed_and_serial_controls() {
        assert_eq!(
            command("a").limited().arguments,
            vec![
                "test",
                "-j",
                "4",
                "--locked",
                "-p",
                "a",
                "--lib",
                "--",
                "case",
                "--test-threads=4"
            ]
        );
        let timed = GateCommand::from_line(
            "/usr/bin/time -v cargo test --locked -p a --lib -- case --test-threads=1",
        )
        .expect("timed")
        .limited();
        #[cfg(target_os = "macos")]
        let time_flag = "-l";
        #[cfg(not(target_os = "macos"))]
        let time_flag = "-v";
        assert_eq!(
            timed.arguments,
            vec![
                time_flag,
                "cargo",
                "test",
                "-j",
                "4",
                "--locked",
                "-p",
                "a",
                "--lib",
                "--",
                "case",
                "--test-threads=1"
            ]
        );
        assert_eq!(
            GateCommand::from_line("NOTE: external driver").as_ref(),
            None
        );
    }
}
