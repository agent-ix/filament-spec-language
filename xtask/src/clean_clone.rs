// SPDX-License-Identifier: AGPL-3.0-or-later
//! NFR-017 clean-clone gate.

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

use filament_contract_model::{
    CheckedPackageDispatchResult, CheckedPackageEvidenceInsertionError, CheckedPackageRefusalCode,
};
use filament_exact::{Bounds, Cancel, Stop, StorageBudget, StorageClass};
use ix_trace_rs::implements;

use crate::Outcome;

const STEPS: [&str; 5] = [
    "clone and reject ambient Cargo configuration",
    "create empty Cargo home and target",
    "locked workspace build",
    "verify package sources",
    "run documented examples",
];

/// The failing step recorded as the clean-clone report's first failure.
#[derive(Debug, thiserror::Error)]
#[error("{number} ({name})")]
struct StepFailure {
    number: usize,
    name: &'static str,
}

/// Why one clean-clone step failed.
#[derive(Debug, thiserror::Error)]
enum CloneError {
    #[error("cannot launch {program}: {source}")]
    Launch {
        program: String,
        source: std::io::Error,
    },
    #[error("{label} exited {status}: {stderr}")]
    CommandFailed {
        label: String,
        status: std::process::ExitStatus,
        stderr: String,
    },
    #[error("{0}")]
    Io(std::io::Error),
    #[error("ambient Cargo configuration at {}", .0.display())]
    AmbientCargoConfig(PathBuf),
    #[error("cannot read {}: {source}", .path.display())]
    ReadFile {
        path: PathBuf,
        source: std::io::Error,
    },
    #[error("cannot parse {}: {source}", .path.display())]
    ParseToml {
        path: PathBuf,
        source: toml::de::Error,
    },
    #[error("package {name} uses non-crates.io source {found}")]
    NonCratesIoSource { name: String, found: String },
    #[error("package {name} uses unsupported source {found}")]
    UnsupportedSource { name: String, found: String },
    #[error("package {name} uses non-agent-ix git source {url}")]
    NonAgentIxGit { name: String, url: String },
    #[error("invalid cargo metadata: {0}")]
    InvalidMetadata(serde_json::Error),
    #[error("cargo metadata has no packages array")]
    NoPackagesArray,
    #[error("cannot canonicalize clone: {0}")]
    CanonicalizeClone(std::io::Error),
    #[error("metadata package has no name")]
    PackageWithoutName,
    #[error("metadata package {name} has no manifest path")]
    PackageWithoutManifest { name: String },
    #[error("cannot resolve {name} manifest: {source}")]
    ResolveManifest {
        name: String,
        source: std::io::Error,
    },
    #[error("path dependency {name} is outside the clone: {}", .path.display())]
    PathOutsideClone { name: String, path: PathBuf },
    #[error("cannot check anonymous source {url}: {source}")]
    AnonymousCheck { url: String, source: std::io::Error },
    #[error("package {name} revision {revision} is not anonymously readable at {url}")]
    NotAnonymouslyReadable {
        name: String,
        revision: String,
        url: String,
    },
    #[error("cannot resolve patch path {path} in {}: {source}", .manifest.display())]
    ResolvePatchPath {
        path: String,
        manifest: PathBuf,
        source: std::io::Error,
    },
    #[error("patch path is outside the clone: {}", .0.display())]
    PatchOutsideClone(PathBuf),
    #[error("clone has no temporary parent")]
    NoTemporaryParent,
    #[error("documented example script is missing: {}", .0.display())]
    ExampleScriptMissing(PathBuf),
    #[error("non-UTF8 temp path")]
    NonUtf8TempPath,
    #[error("non-UTF8 requests script path")]
    NonUtf8RequestsScript,
    #[error("config_version_fixtures did not write {0}")]
    FixtureNotWritten(&'static str),
    #[error("requests.sh did not write {0}")]
    RequestsOutputMissing(&'static str),
    #[error("cannot read switch model {}: {source}", .path.display())]
    ReadSwitchModel {
        path: PathBuf,
        source: std::io::Error,
    },
    #[error("package_inputs output is not package JSON: {0}")]
    NotPackageJson(serde_json::Error),
    #[error("package required_features contains a non-string")]
    RequiredFeatureNotString,
    #[error("cannot provide switch model evidence: {0:?}")]
    ModelEvidence(CheckedPackageEvidenceInsertionError),
    #[error("FSL I2 reader refused emitted switch package: {0:?}")]
    ReaderRefused(CheckedPackageRefusalCode),
    #[error("FSL I2 reader did not admit emitted switch package: {0:?}")]
    ReaderNotAdmitted(Box<CheckedPackageDispatchResult>),
    #[error("FSL I2 reader stopped while reading the emitted switch package: {0:?}")]
    ReaderStopped(Box<Stop>),
}

/// Why a test temporary directory could not be created.
#[cfg(test)]
#[derive(Debug, thiserror::Error)]
enum TempDirError {
    #[error("TMPDIR is set to an empty path")]
    EmptyOverride,
    #[error("temporary directory {} is unavailable: {source}", .path.display())]
    Unavailable {
        path: PathBuf,
        source: std::io::Error,
    },
    #[error("temporary directory {} is not a directory", .0.display())]
    NotDirectory(PathBuf),
    #[error("temporary directory {} has an ancestor Cargo config", .0.display())]
    AncestorCargoConfig(PathBuf),
    #[error("cannot create a temporary directory in {}: {source}", .path.display())]
    Create {
        path: PathBuf,
        source: std::io::Error,
    },
    #[error(
        "no system temporary directory without an ancestor Cargo config: {}",
        joined_failures(.0)
    )]
    NoSystemDirectory(Vec<TempDirError>),
}

#[cfg(test)]
fn joined_failures(failures: &[TempDirError]) -> String {
    failures
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join("; ")
}

/// Run NFR-017's clean-clone check for `REPO` at `REV`.
#[implements("NFR-017-AC-1", "NFR-017-AC-3", "NFR-017-AC-4")]
pub fn run(workspace_root: &Path) -> Outcome {
    let repo = std::env::var_os("REPO").unwrap_or_else(|| workspace_root.as_os_str().to_owned());
    let rev = std::env::var("REV").unwrap_or_else(|_| "HEAD".to_owned());
    run_at(&repo, &rev, true)
}

/// Run the clean-clone gate for a selected revision of `repo`.
pub fn run_at(repo: &std::ffi::OsStr, rev: &str, include_examples: bool) -> Outcome {
    let tmp_root = std::env::var_os("TMPDIR")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(std::env::temp_dir);
    run_at_in(repo, rev, include_examples, &tmp_root)
}

#[cfg(test)]
pub(crate) fn test_tempdir() -> tempfile::TempDir {
    let override_root = std::env::var_os("TMPDIR").map(PathBuf::from);
    test_tempdir_at(override_root.as_deref()).unwrap_or_else(|error| panic!("{error}"))
}

#[cfg(test)]
fn test_tempdir_at(override_root: Option<&Path>) -> Result<tempfile::TempDir, TempDirError> {
    if let Some(base) = override_root {
        if base.as_os_str().is_empty() {
            return Err(TempDirError::EmptyOverride);
        }
        return tempdir_without_ancestor_cargo_config(base);
    }

    let mut failures = Vec::new();
    for base in [Path::new("/tmp"), Path::new("/var/tmp")] {
        match tempdir_without_ancestor_cargo_config(base) {
            Ok(root) => return Ok(root),
            Err(error) => failures.push(error),
        }
    }

    Err(TempDirError::NoSystemDirectory(failures))
}

#[cfg(test)]
fn tempdir_without_ancestor_cargo_config(base: &Path) -> Result<tempfile::TempDir, TempDirError> {
    let base = base
        .canonicalize()
        .map_err(|source| TempDirError::Unavailable {
            path: base.to_path_buf(),
            source,
        })?;
    if !base.is_dir() {
        return Err(TempDirError::NotDirectory(base));
    }
    if has_ancestor_cargo_config(&base) {
        return Err(TempDirError::AncestorCargoConfig(base));
    }

    tempfile::tempdir_in(&base).map_err(|source| TempDirError::Create { path: base, source })
}

#[cfg(test)]
fn has_ancestor_cargo_config(path: &Path) -> bool {
    let mut dir = Some(path);
    while let Some(path) = dir {
        if ["config.toml", "config"]
            .into_iter()
            .any(|name| path.join(".cargo").join(name).exists())
        {
            return true;
        }
        dir = path.parent();
    }
    false
}

#[cfg(test)]
pub(crate) fn run_at_in_for_test(
    repo: &std::ffi::OsStr,
    rev: &str,
    include_examples: bool,
    tmp_root: &Path,
) -> Outcome {
    run_at_in(repo, rev, include_examples, tmp_root)
}

#[implements("NFR-017-AC-1", "NFR-017-AC-3", "NFR-017-AC-4")]
fn run_at_in(
    repo: &std::ffi::OsStr,
    rev: &str,
    include_examples: bool,
    tmp_root: &Path,
) -> Outcome {
    run_at_in_with_examples(repo, rev, include_examples, tmp_root, run_examples)
}

#[implements("NFR-017-AC-1", "NFR-017-AC-3", "NFR-017-AC-4")]
fn run_at_in_with_examples<F>(
    repo: &std::ffi::OsStr,
    rev: &str,
    include_examples: bool,
    tmp_root: &Path,
    examples_runner: F,
) -> Outcome
where
    F: FnOnce(&Path, &Path, &Path) -> Result<String, CloneError>,
{
    let temp = match tempfile::tempdir_in(tmp_root) {
        Ok(temp) => temp,
        Err(error) => {
            return failed(1, format!("cannot create temporary directory: {error}"));
        }
    };
    let clone = temp.path().join("clone");
    let cargo_home = temp.path().join("cargo-home");
    let target = temp.path().join("target");
    let mut lines = Vec::new();
    let result = (|| {
        step(&mut lines, 1, || {
            let repo_text = repo.to_string_lossy();
            let clone_text = clone.to_string_lossy();
            let output = command(
                "git",
                [
                    "clone",
                    "--no-local",
                    "--",
                    repo_text.as_ref(),
                    clone_text.as_ref(),
                ],
                None,
            )?;
            require_success("git clone", &output)?;
            let revision = format!("{rev}^{{commit}}");
            let output = command(
                "git",
                [
                    "-C",
                    clone_text.as_ref(),
                    "rev-parse",
                    "--verify",
                    "--end-of-options",
                    &revision,
                ],
                None,
            )?;
            let revision = require_success("git rev-parse", &output)?;
            let revision = revision.trim();
            let output = command(
                "git",
                ["-C", clone_text.as_ref(), "checkout", "--detach", revision],
                None,
            )?;
            require_success("git checkout", &output)?;
            reject_ambient_cargo_config(&clone)?;
            Ok("passed".to_owned())
        })?;
        step(&mut lines, 2, || {
            std::fs::create_dir(&cargo_home).map_err(CloneError::Io)?;
            std::fs::create_dir(&target).map_err(CloneError::Io)?;
            Ok("passed (empty Cargo home and target)".to_owned())
        })?;
        step(&mut lines, 3, || {
            let output = cargo(
                &clone,
                &cargo_home,
                &target,
                ["build", "--locked", "--workspace"],
            )?;
            require_success("cargo build --locked --workspace", &output)?;
            Ok("passed".to_owned())
        })?;
        step(&mut lines, 4, || {
            let output = cargo(
                &clone,
                &cargo_home,
                &target,
                ["metadata", "--locked", "--format-version", "1"],
            )?;
            require_success("cargo metadata --locked", &output)?;
            check_sources(&clone, &output.stdout)
        })?;
        if include_examples {
            step(&mut lines, 5, || {
                examples_runner(&clone, &cargo_home, &target)
            })?;
        } else {
            lines.push("step 5 (documented examples): skipped for release check".to_owned());
        }
        Ok::<(), StepFailure>(())
    })();
    let cleaned = temp.close().is_ok();
    let cleanup = if cleaned { "passed" } else { "failed" };
    let mut report = lines.join("\n");
    if !report.is_empty() {
        report.push('\n');
    }
    report.push_str(&format!(
        "step 7 (temporary directory cleanup): {cleanup}\n"
    ));
    match result {
        Ok(()) if cleaned => Outcome {
            stdout: report,
            code: 0,
        },
        Ok(()) => {
            report.push_str("first failing step: 7 (temporary directory cleanup)\n");
            Outcome {
                stdout: report,
                code: 1,
            }
        }
        Err(error) => {
            report.push_str(&format!("first failing step: {error}\n"));
            Outcome {
                stdout: report,
                code: 1,
            }
        }
    }
}

fn step<F>(lines: &mut Vec<String>, number: usize, action: F) -> Result<(), StepFailure>
where
    F: FnOnce() -> Result<String, CloneError>,
{
    match action() {
        Ok(result) => {
            lines.push(format!("step {number} ({}): {result}", STEPS[number - 1]));
            Ok(())
        }
        Err(error) => {
            lines.push(format!(
                "step {number} ({}): failed: {error}",
                STEPS[number - 1]
            ));
            Err(StepFailure {
                number,
                name: STEPS[number - 1],
            })
        }
    }
}

fn command<'a>(
    program: &str,
    args: impl IntoIterator<Item = &'a str>,
    cwd: Option<&Path>,
) -> Result<Output, CloneError> {
    let mut command = Command::new(program);
    command.args(args).stdin(Stdio::null());
    if let Some(cwd) = cwd {
        command.current_dir(cwd);
    }
    command.output().map_err(|source| CloneError::Launch {
        program: program.to_owned(),
        source,
    })
}

fn cargo<'a>(
    cwd: &Path,
    home: &Path,
    target: &Path,
    args: impl IntoIterator<Item = &'a str>,
) -> Result<Output, CloneError> {
    let mut command = Command::new("cargo");
    command.args(args).current_dir(cwd).stdin(Stdio::null());
    command
        .env("CARGO_HOME", home)
        .env("CARGO_TARGET_DIR", target);
    command.output().map_err(|source| CloneError::Launch {
        program: "cargo".to_owned(),
        source,
    })
}

fn require_success(label: &str, output: &Output) -> Result<String, CloneError> {
    if output.status.success() {
        Ok(String::from_utf8_lossy(&output.stdout).into_owned())
    } else {
        Err(CloneError::CommandFailed {
            label: label.to_owned(),
            status: output.status,
            stderr: String::from_utf8_lossy(&output.stderr).trim().to_owned(),
        })
    }
}

#[implements("NFR-017-AC-1", "NFR-017-AC-3")]
fn reject_ambient_cargo_config(clone: &Path) -> Result<(), CloneError> {
    let mut dir = Some(clone);
    while let Some(path) = dir {
        for name in ["config.toml", "config"] {
            let config = path.join(".cargo").join(name);
            if config.exists() {
                if path == clone && repository_alias_only(&config)? {
                    continue;
                }
                return Err(CloneError::AmbientCargoConfig(config));
            }
        }
        dir = path.parent();
    }
    Ok(())
}

#[implements("NFR-017-AC-1", "NFR-017-AC-3")]
fn repository_alias_only(path: &Path) -> Result<bool, CloneError> {
    let text = std::fs::read_to_string(path).map_err(|source| CloneError::ReadFile {
        path: path.to_path_buf(),
        source,
    })?;
    let config: toml::Value = toml::from_str(&text).map_err(|source| CloneError::ParseToml {
        path: path.to_path_buf(),
        source,
    })?;
    let Some(root) = config.as_table() else {
        return Ok(false);
    };
    if root.len() != 1 {
        return Ok(false);
    }
    let Some(aliases) = root.get("alias").and_then(toml::Value::as_table) else {
        return Ok(false);
    };
    Ok(aliases.len() == 1
        && aliases.get("xtask").and_then(toml::Value::as_str) == Some("run --locked -p xtask --"))
}

/// Where Cargo says a package comes from, when step 4 accepts it.
enum PackageSource<'a> {
    /// A path package, which must lie inside the clone.
    Path,
    CratesIo,
    AgentIxGit {
        url: &'a str,
        revision: &'a str,
    },
}

/// Converts the `source` member of one `cargo metadata` package.
#[implements("NFR-017-AC-1", "NFR-017-AC-3")]
#[ix_trace_rs::string_edge]
fn package_source<'a>(
    name: &str,
    source: Option<&'a str>,
) -> Result<PackageSource<'a>, CloneError> {
    let Some(source) = source else {
        return Ok(PackageSource::Path);
    };
    if source.starts_with("registry+") {
        if source == "registry+https://github.com/rust-lang/crates.io-index" {
            return Ok(PackageSource::CratesIo);
        }
        return Err(CloneError::NonCratesIoSource {
            name: name.to_owned(),
            found: source.to_owned(),
        });
    }
    let url = source
        .strip_prefix("git+")
        .and_then(|value| value.split('?').next())
        .ok_or_else(|| CloneError::UnsupportedSource {
            name: name.to_owned(),
            found: source.to_owned(),
        })?;
    if !url.starts_with("https://github.com/agent-ix/") {
        return Err(CloneError::NonAgentIxGit {
            name: name.to_owned(),
            url: url.to_owned(),
        });
    }
    let revision = source
        .rsplit_once('#')
        .map_or("unknown revision", |(_, revision)| revision);
    Ok(PackageSource::AgentIxGit { url, revision })
}

#[implements("NFR-017-AC-1", "NFR-017-AC-3")]
fn check_sources(clone: &Path, metadata: &[u8]) -> Result<String, CloneError> {
    let value: serde_json::Value =
        serde_json::from_slice(metadata).map_err(CloneError::InvalidMetadata)?;
    let packages = value["packages"]
        .as_array()
        .ok_or(CloneError::NoPackagesArray)?;
    let root = clone
        .canonicalize()
        .map_err(CloneError::CanonicalizeClone)?;
    let mut checked = 0usize;
    let mut anonymously_checked = std::collections::BTreeSet::new();
    for package in packages {
        let name = package["name"]
            .as_str()
            .ok_or(CloneError::PackageWithoutName)?;
        let manifest = package["manifest_path"].as_str().ok_or_else(|| {
            CloneError::PackageWithoutManifest {
                name: name.to_owned(),
            }
        })?;
        match package_source(name, package["source"].as_str())? {
            PackageSource::Path => {
                let path = Path::new(manifest).canonicalize().map_err(|source| {
                    CloneError::ResolveManifest {
                        name: name.to_owned(),
                        source,
                    }
                })?;
                if !path.starts_with(&root) {
                    return Err(CloneError::PathOutsideClone {
                        name: name.to_owned(),
                        path,
                    });
                }
            }
            PackageSource::CratesIo => {}
            PackageSource::AgentIxGit { url, revision } => {
                if anonymously_checked.insert(url.to_owned()) {
                    let output = Command::new("git")
                        .args(["-c", "credential.helper=", "ls-remote", url, "HEAD"])
                        .env("GIT_CONFIG_NOSYSTEM", "1")
                        .env("GIT_CONFIG_GLOBAL", "/dev/null")
                        .env("GIT_TERMINAL_PROMPT", "0")
                        .stdin(Stdio::null())
                        .output()
                        .map_err(|source| CloneError::AnonymousCheck {
                            url: url.to_owned(),
                            source,
                        })?;
                    if !output.status.success() || output.stdout.is_empty() {
                        return Err(CloneError::NotAnonymouslyReadable {
                            name: name.to_owned(),
                            revision: revision.to_owned(),
                            url: url.to_owned(),
                        });
                    }
                }
            }
        }
        checked += 1;
    }
    check_patch_paths(clone, packages, &root)?;
    Ok(format!("passed ({checked} package sources)"))
}

#[implements("NFR-017-AC-1", "NFR-017-AC-3")]
fn check_patch_paths(
    clone: &Path,
    packages: &[serde_json::Value],
    root: &Path,
) -> Result<(), CloneError> {
    let mut manifests = std::collections::BTreeSet::new();
    for package in packages {
        if let Some(manifest) = package["manifest_path"].as_str() {
            manifests.insert(Path::new(manifest).to_path_buf());
        }
    }
    manifests.insert(clone.join("Cargo.toml"));
    for manifest in manifests {
        let text = std::fs::read_to_string(&manifest).map_err(|source| CloneError::ReadFile {
            path: manifest.clone(),
            source,
        })?;
        let value: toml::Value = toml::from_str(&text).map_err(|source| CloneError::ParseToml {
            path: manifest.clone(),
            source,
        })?;
        let Some(patches) = value.get("patch").and_then(toml::Value::as_table) else {
            continue;
        };
        for patch in patches
            .values()
            .filter_map(toml::Value::as_table)
            .flat_map(toml::Table::values)
        {
            let Some(path) = patch.get("path").and_then(toml::Value::as_str) else {
                continue;
            };
            let dependency = manifest
                .parent()
                .unwrap_or(clone)
                .join(path)
                .canonicalize()
                .map_err(|source| CloneError::ResolvePatchPath {
                    path: path.to_owned(),
                    manifest: manifest.clone(),
                    source,
                })?;
            if !dependency.starts_with(root) {
                return Err(CloneError::PatchOutsideClone(dependency));
            }
        }
    }
    Ok(())
}

#[implements("NFR-017-AC-2", "NFR-017-AC-3")]
fn run_examples(clone: &Path, home: &Path, target: &Path) -> Result<String, CloneError> {
    let temp = clone.parent().ok_or(CloneError::NoTemporaryParent)?;
    let config = temp.join("config-version");
    let requests_script = clone.join("examples/config-version/requests.sh");
    if !requests_script.is_file() {
        return Err(CloneError::ExampleScriptMissing(requests_script));
    }
    let output = cargo(
        clone,
        home,
        target,
        [
            "run",
            "--locked",
            "--example",
            "config_version_fixtures",
            "--",
            config.to_str().ok_or(CloneError::NonUtf8TempPath)?,
        ],
    )?;
    require_success("config_version_fixtures", &output)?;
    for case in [
        "healthy-parent",
        "violating-parent",
        "dangling-parent",
        "incomplete-population",
        "cycle",
    ] {
        if !config.join(case).is_dir() {
            return Err(CloneError::FixtureNotWritten(case));
        }
    }
    let output = command(
        "sh",
        [
            requests_script
                .to_str()
                .ok_or(CloneError::NonUtf8RequestsScript)?,
            config
                .join("healthy-parent")
                .to_str()
                .ok_or(CloneError::NonUtf8TempPath)?,
            "ParentOrder",
        ],
        Some(clone),
    )?;
    require_success("requests.sh", &output)?;
    for file in ["run.json", "compile.json"] {
        if !config.join("healthy-parent").join(file).is_file() {
            return Err(CloneError::RequestsOutputMissing(file));
        }
    }
    let package = temp.join("package.json");
    let output = cargo(
        clone,
        home,
        target,
        [
            "run",
            "--locked",
            "--example",
            "package_inputs",
            "--",
            "--package-name",
            "switch",
            "--model",
            "examples/switch-transition/switch.semantic-ir.json",
            "examples/switch-transition/switch.native",
        ],
    )?;
    let stdout = require_success("package_inputs", &output)?;
    let package_bytes = stdout.into_bytes();
    read_back_switch_package(
        &package_bytes,
        &clone.join("examples/switch-transition/switch.semantic-ir.json"),
    )?;
    std::fs::write(&package, package_bytes).map_err(CloneError::Io)?;
    let output = cargo(
        clone,
        home,
        target,
        [
            "test",
            "--locked",
            "--test",
            "it",
            "walkthrough_requests_reproduce_the_documented_exit_codes",
        ],
    )?;
    require_success(
        "walkthrough_requests_reproduce_the_documented_exit_codes",
        &output,
    )?;
    Ok(format!(
        "passed (fixtures, requests, emitted package {} admitted by the FSL I2 reader, walkthrough run exit codes 0, 10, 20, 22, 10)",
        package.display()
    ))
}

#[implements("NFR-017-AC-2")]
fn read_back_switch_package(bytes: &[u8], model_path: &Path) -> Result<(), CloneError> {
    use filament_contract_model::{CheckedPackageDispatchResult as Read, CheckedPackageEvidence};

    let model = std::fs::read(model_path).map_err(|source| CloneError::ReadSwitchModel {
        path: model_path.to_path_buf(),
        source,
    })?;
    let package: serde_json::Value =
        serde_json::from_slice(bytes).map_err(CloneError::NotPackageJson)?;
    let mut evidence = CheckedPackageEvidence::new();
    for feature in package["lock"]["required_features"]
        .as_array()
        .into_iter()
        .flatten()
    {
        let feature = feature
            .as_str()
            .ok_or(CloneError::RequiredFeatureNotString)?;
        evidence.support_feature(feature);
    }
    evidence
        .insert_domain_package_document("test/orders", model.into_boxed_slice())
        .map_err(CloneError::ModelEvidence)?;
    let extensions = fsl_semantics::library::bundle::DefinitionCatalog::default();
    let bounds = Bounds::new(fsl_foundation::default_value_limits(), Cancel::new());
    let storage = StorageBudget::new(StorageClass::Builder, 1 << 24);
    match fsl_package::read_checked_package_with_extensions_bounded(
        bytes,
        &evidence,
        &extensions,
        fsl_package::V2ReadLimits::bounded(1 << 24),
        &bounds,
        &storage,
    )
    .map_err(|stop| CloneError::ReaderStopped(Box::new(stop)))?
    {
        Read::AdmittedV2(_) => Ok(()),
        Read::Refused(refusal) => Err(CloneError::ReaderRefused(refusal.code)),
        Read::Stopped(stop) => Err(CloneError::ReaderStopped(Box::new(stop))),
        outcome => Err(CloneError::ReaderNotAdmitted(Box::new(outcome))),
    }
}

fn failed(step: usize, message: String) -> Outcome {
    Outcome {
        stdout: format!("step {step}: failed: {message}\nfirst failing step: {step}\n"),
        code: 1,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::path::PathBuf;

    fn workspace_repository() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("xtask lives under the workspace root")
            .to_path_buf()
    }

    fn workspace_main_revision(repository: &Path) -> String {
        let output = command(
            "git",
            ["rev-parse", "--verify", "refs/remotes/origin/main^{commit}"],
            Some(repository),
        )
        .expect("resolve current origin/main commit");
        assert!(
            output.status.success(),
            "origin/main must be fetched before the clean-clone measurement: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8_lossy(&output.stdout).trim().to_owned()
    }

    fn scratch_repo(root: &Path, manifest: &str, lock: &str) -> PathBuf {
        let repo = root.join("repo");
        std::fs::create_dir_all(repo.join("src")).expect("repo source directory");
        std::fs::write(repo.join("Cargo.toml"), manifest).expect("manifest");
        std::fs::write(repo.join("Cargo.lock"), lock).expect("lockfile");
        std::fs::write(repo.join("src/lib.rs"), "pub fn fixture() {}\n").expect("library");
        assert!(command("git", ["init", "--quiet"], Some(&repo))
            .expect("git init")
            .status
            .success());
        for args in [
            vec!["config", "user.name", "QSL test"],
            vec!["config", "user.email", "qsl-test@example.invalid"],
            vec!["add", "--all"],
            vec!["commit", "--quiet", "-m", "fixture"],
        ] {
            let output = command("git", args, Some(&repo)).expect("git fixture command");
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
        repo
    }

    fn base_manifest() -> &'static str {
        "[package]\nname = \"clean-clone-fixture\"\nversion = \"0.1.0\"\nedition = \"2021\"\n"
    }

    #[test]
    #[ignore = "QSL-2097: scheduled clean-clone measurement; runs a fresh locked workspace build"]
    #[trace("TC-1397", "NFR-017-M-1", "NFR-017-M-2")]
    fn main_head_clean_clone_has_no_failed_steps_or_out_of_boundary_sources() {
        let root = test_tempdir();
        let tmp_root = root.path().join("gate-tmp");
        std::fs::create_dir(&tmp_root).expect("clean gate temp root");
        let repository = workspace_repository();
        let main_revision = workspace_main_revision(&repository);

        let result = run_at_in_for_test(repository.as_os_str(), &main_revision, true, &tmp_root);

        assert_eq!(result.code, 0, "{}", result.stdout);
        for evidence in [
            "step 1 (clone and reject ambient Cargo configuration): passed",
            "step 2 (create empty Cargo home and target): passed",
            "step 3 (locked workspace build): passed",
            "step 4 (verify package sources): passed",
            "step 5 (run documented examples): passed",
            "step 7 (temporary directory cleanup): passed",
        ] {
            assert!(
                result.stdout.contains(evidence),
                "missing {evidence}: {}",
                result.stdout
            );
        }
        assert_tmpdir_empty(&tmp_root);
    }

    fn base_lock() -> &'static str {
        "version = 4\n\n[[package]]\nname = \"clean-clone-fixture\"\nversion = \"0.1.0\"\n"
    }

    fn assert_tmpdir_empty(path: &Path) {
        assert!(
            std::fs::read_dir(path)
                .expect("gate temp root")
                .next()
                .is_none(),
            "gate left entries under {}",
            path.display()
        );
    }

    #[test]
    #[trace("TC-1397", "NFR-017-AC-3")]
    fn test_tempdir_uses_the_explicit_override() {
        let fixture = tempfile::tempdir().expect("scratch directory");
        let base = fixture.path().join("chosen-temp-root");
        std::fs::create_dir(&base).expect("override directory");

        let root = test_tempdir_at(Some(&base)).expect("explicit override is used");

        assert_eq!(
            root.path().parent(),
            Some(base.canonicalize().expect("canonical override").as_path()),
            "test temporary directory must be created under the selected TMPDIR"
        );
    }

    #[test]
    #[trace("TC-1397", "NFR-017-AC-3")]
    fn test_tempdir_refuses_an_explicit_override_with_ancestor_cargo_config() {
        let fixture = tempfile::tempdir().expect("scratch directory");
        let base = fixture.path().join("chosen-temp-root");
        std::fs::create_dir(&base).expect("override directory");
        let cargo_config = fixture.path().join(".cargo");
        std::fs::create_dir(&cargo_config).expect("Cargo config directory");
        std::fs::write(cargo_config.join("config.toml"), "[net]\noffline = true\n")
            .expect("Cargo config");

        let error = test_tempdir_at(Some(&base))
            .expect_err("ancestor config must refuse")
            .to_string();

        assert!(
            error.contains("ancestor Cargo config"),
            "unexpected override refusal: {error}"
        );
    }

    #[test]
    #[trace("TC-1397")]
    fn test_tempdir_does_not_fall_back_when_an_explicit_override_is_unusable() {
        let fixture = tempfile::tempdir().expect("scratch directory");
        let missing = fixture.path().join("missing-temp-root");

        let error = test_tempdir_at(Some(&missing))
            .expect_err("unusable override must refuse")
            .to_string();

        assert!(
            error.contains(&missing.display().to_string()),
            "refusal must name the unusable override: {error}"
        );

        let error = test_tempdir_at(Some(Path::new("")))
            .expect_err("empty override must refuse")
            .to_string();

        assert!(
            error.contains("TMPDIR is set to an empty path"),
            "unexpected empty override refusal: {error}"
        );
    }

    #[test]
    #[trace("TC-1397", "NFR-017-AC-3")]
    fn clone_under_cargo_config_is_refused() {
        let root = test_tempdir();
        let clone = root.path().join("scratch/clone");
        std::fs::create_dir_all(&clone).expect("clone directory");
        let config = root.path().join(".cargo");
        std::fs::create_dir_all(&config).expect("cargo config directory");
        std::fs::write(config.join("config.toml"), "[net]\noffline = true\n").expect("config");
        let refusal = reject_ambient_cargo_config(&clone)
            .expect_err("ancestor config refuses")
            .to_string();
        assert!(refusal.contains("ambient Cargo configuration"), "{refusal}");
    }

    #[test]
    #[trace("TC-1397", "NFR-017-AC-1")]
    fn repository_xtask_alias_does_not_change_the_clean_build() {
        let root = test_tempdir();
        let clone = root.path().join("clone");
        let config = clone.join(".cargo/config.toml");
        std::fs::create_dir_all(config.parent().expect("config parent")).expect("config dir");
        std::fs::write(&config, "[alias]\nxtask = \"run --locked -p xtask --\"\n")
            .expect("alias config");
        reject_ambient_cargo_config(&clone).expect("the harmless repository alias is permitted");
        std::fs::write(&config, "[net]\noffline = true\n").expect("network config");
        let refusal = reject_ambient_cargo_config(&clone)
            .expect_err("offline config is refused")
            .to_string();
        assert!(refusal.contains("ambient Cargo configuration"), "{refusal}");
    }

    #[test]
    #[trace("TC-1397", "NFR-017-AC-3")]
    fn metadata_rejects_path_dependency_outside_clone() {
        let root = test_tempdir();
        let clone = root.path().join("clone");
        let outside = root.path().join("outside/Cargo.toml");
        std::fs::create_dir_all(clone.join("src")).expect("clone");
        std::fs::create_dir_all(outside.parent().expect("parent")).expect("outside");
        std::fs::write(
            &outside,
            "[package]\nname='outside'\nversion='0.1.0'\nedition='2021'\n",
        )
        .expect("manifest");
        let metadata = serde_json::json!({"packages": [{"name":"outside","manifest_path":outside,"source":null}]});
        let refusal = check_sources(&clone, metadata.to_string().as_bytes())
            .expect_err("outside path refuses")
            .to_string();
        assert!(
            refusal.contains("path dependency outside is outside the clone"),
            "{refusal}"
        );
    }

    #[test]
    #[trace("TC-1397", "NFR-017-AC-3")]
    fn metadata_rejects_crates_io_registry_prefix_lookalike() {
        let root = test_tempdir();
        let clone = root.path().join("clone");
        std::fs::create_dir_all(&clone).expect("clone directory");
        let manifest = clone.join("Cargo.toml");
        std::fs::write(
            &manifest,
            "[package]\nname = \"lookalike-registry\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        )
        .expect("manifest");
        let source = "registry+https://github.com/rust-lang/crates.io-index.evil";
        let metadata = serde_json::json!({
            "packages": [{
                "name": "lookalike-registry",
                "manifest_path": manifest,
                "source": source
            }]
        });

        let refusal = check_sources(&clone, metadata.to_string().as_bytes())
            .expect_err("registry URL sharing the crates.io prefix must be refused")
            .to_string();

        assert!(
            refusal.contains(&format!("non-crates.io source {source}")),
            "unexpected registry refusal: {refusal}"
        );
    }

    #[test]
    #[trace("TC-1397", "NFR-017-AC-3", "NFR-017-AC-4")]
    fn missing_locked_dependency_fails_at_step_three_and_cleans_tmpdir() {
        let root = test_tempdir();
        let tmpdir = root.path().join("tmpdir");
        std::fs::create_dir(&tmpdir).expect("gate temp root");
        let dependency = root.path().join("dependency");
        std::fs::create_dir_all(dependency.join("src")).expect("dependency source");
        std::fs::write(
            dependency.join("Cargo.toml"),
            "[package]\nname = \"locked-fixture-dependency\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        )
        .expect("dependency manifest");
        std::fs::write(dependency.join("src/lib.rs"), "pub fn fixture() {}\n")
            .expect("dependency source file");
        let manifest = format!(
            "{}\n[dependencies]\nlocked-fixture-dependency = {{ path = {:?} }}\n",
            base_manifest(),
            dependency.to_string_lossy()
        );
        let repo = scratch_repo(root.path(), &manifest, base_lock());

        let result = run_at_in(repo.as_os_str(), "HEAD", false, &tmpdir);

        assert_eq!(result.code, 1, "{}", result.stdout);
        assert!(
            result
                .stdout
                .contains("first failing step: 3 (locked workspace build)"),
            "{}",
            result.stdout
        );
        assert!(result.stdout.contains("--locked"), "{}", result.stdout);
        assert!(result.stdout.contains("lock"), "{}", result.stdout);
        assert_tmpdir_empty(&tmpdir);
    }

    #[test]
    #[trace("TC-1397", "NFR-017-AC-3", "NFR-017-AC-4")]
    fn outside_path_dependency_fails_at_step_four_and_cleans_tmpdir() {
        let root = test_tempdir();
        let tmpdir = root.path().join("tmpdir");
        std::fs::create_dir(&tmpdir).expect("gate temp root");
        let outside = root.path().join("outside");
        std::fs::create_dir_all(outside.join("src")).expect("outside dependency");
        std::fs::write(
            outside.join("Cargo.toml"),
            "[package]\nname = \"outside-fixture\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        )
        .expect("outside manifest");
        std::fs::write(outside.join("src/lib.rs"), "pub fn fixture() {}\n")
            .expect("outside source file");
        let manifest = format!(
            "{}\n[dependencies]\noutside-fixture = {{ path = {:?} }}\n",
            base_manifest(),
            outside.to_string_lossy()
        );
        let lock = "version = 4\n\n[[package]]\nname = \"clean-clone-fixture\"\nversion = \"0.1.0\"\ndependencies = [\n \"outside-fixture\",\n]\n\n[[package]]\nname = \"outside-fixture\"\nversion = \"0.1.0\"\n";
        let repo = scratch_repo(root.path(), &manifest, lock);

        let result = run_at_in(repo.as_os_str(), "HEAD", false, &tmpdir);

        assert_eq!(result.code, 1, "{}", result.stdout);
        assert!(
            result
                .stdout
                .contains("first failing step: 4 (verify package sources)"),
            "{}",
            result.stdout
        );
        assert!(
            result
                .stdout
                .contains("path dependency outside-fixture is outside the clone"),
            "{}",
            result.stdout
        );
        assert_tmpdir_empty(&tmpdir);
    }

    #[test]
    #[trace("TC-1397", "NFR-017-AC-3", "NFR-017-AC-4")]
    fn missing_requests_script_fails_at_step_five_and_cleans_tmpdir() {
        let root = test_tempdir();
        let tmpdir = root.path().join("tmpdir");
        std::fs::create_dir(&tmpdir).expect("gate temp root");
        let repo = scratch_repo(root.path(), base_manifest(), base_lock());

        let result = run_at_in(repo.as_os_str(), "HEAD", true, &tmpdir);

        assert_eq!(result.code, 1, "{}", result.stdout);
        assert!(
            result
                .stdout
                .contains("first failing step: 5 (run documented examples)"),
            "{}",
            result.stdout
        );
        assert!(
            result
                .stdout
                .contains("documented example script is missing"),
            "{}",
            result.stdout
        );
        assert_tmpdir_empty(&tmpdir);
    }

    #[test]
    #[trace("TC-1397", "NFR-017-AC-3", "NFR-017-AC-4")]
    fn ancestor_cargo_config_fails_at_step_one_and_cleans_tmpdir() {
        let root = test_tempdir();
        let tmpdir = root.path().join("tmpdir");
        std::fs::create_dir(&tmpdir).expect("gate temp root");
        let config = root.path().join(".cargo");
        std::fs::create_dir(&config).expect("ancestor Cargo config directory");
        std::fs::write(config.join("config.toml"), "[net]\noffline = true\n")
            .expect("ancestor Cargo config");
        let repo = scratch_repo(root.path(), base_manifest(), base_lock());

        let result = run_at_in(repo.as_os_str(), "HEAD", false, &tmpdir);

        assert_eq!(result.code, 1, "{}", result.stdout);
        assert!(
            result
                .stdout
                .contains("first failing step: 1 (clone and reject ambient Cargo configuration)"),
            "{}",
            result.stdout
        );
        assert!(
            result.stdout.contains("ambient Cargo configuration"),
            "{}",
            result.stdout
        );
        assert_tmpdir_empty(&tmpdir);
    }

    #[test]
    #[trace("TC-1397", "NFR-017-AC-4", "NFR-017-M-3")]
    fn passing_clean_clone_run_cleans_tmpdir() {
        let root = test_tempdir();
        let tmpdir = root.path().join("tmpdir");
        std::fs::create_dir(&tmpdir).expect("gate temp root");
        let repo = scratch_repo(root.path(), base_manifest(), base_lock());

        let result = run_at_in(repo.as_os_str(), "HEAD", false, &tmpdir);

        assert_eq!(result.code, 0, "{}", result.stdout);
        assert!(
            result
                .stdout
                .contains("step 3 (locked workspace build): passed"),
            "{}",
            result.stdout
        );
        assert!(
            result
                .stdout
                .contains("step 4 (verify package sources): passed"),
            "{}",
            result.stdout
        );
        assert_tmpdir_empty(&tmpdir);
    }

    #[test]
    #[trace("TC-1398", "NFR-017-AC-2", "NFR-017-AC-4")]
    fn gate_invokes_step_five_and_cleans_tmpdir() {
        let root = test_tempdir();
        let tmpdir = root.path().join("tmpdir");
        std::fs::create_dir(&tmpdir).expect("gate temp root");
        let repo = scratch_repo(root.path(), base_manifest(), base_lock());
        let examples_called = std::cell::Cell::new(false);

        let result = run_at_in_with_examples(
            repo.as_os_str(),
            "HEAD",
            true,
            &tmpdir,
            |clone, home, target| {
                let temp = clone.parent().expect("clone has temporary parent");
                assert!(
                    clone.join(".git").is_dir(),
                    "step 5 did not receive the clone"
                );
                assert!(clone.join("Cargo.toml").is_file(), "clone manifest missing");
                assert!(home.is_dir(), "step 5 did not receive Cargo home");
                assert!(target.is_dir(), "step 5 did not receive Cargo target");
                assert_eq!(home, temp.join("cargo-home"));
                assert_eq!(target, temp.join("target"));
                examples_called.set(true);
                Ok("passed (bounded step-five fixture)".to_owned())
            },
        );

        assert!(
            examples_called.get(),
            "include_examples did not invoke step 5"
        );
        assert_eq!(result.code, 0, "{}", result.stdout);
        for step in [
            "step 3 (locked workspace build): passed",
            "step 4 (verify package sources): passed",
            "step 5 (run documented examples): passed (bounded step-five fixture)",
            "step 7 (temporary directory cleanup): passed",
        ] {
            assert!(
                result.stdout.contains(step),
                "missing {step}: {}",
                result.stdout
            );
        }
        assert_tmpdir_empty(&tmpdir);
    }

    #[test]
    #[trace("TC-1398", "NFR-017-AC-2")]
    fn run_examples_checks_documented_commands_and_artifacts() {
        let root = test_tempdir();
        let repository = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("workspace root");
        let clone = root.path().join("clone");
        std::os::unix::fs::symlink(repository, &clone).expect("clean source snapshot");
        let home = root.path().join("cargo-home");
        let target = root.path().join("target");
        std::fs::create_dir(&home).expect("empty Cargo home");
        std::fs::create_dir(&target).expect("empty Cargo target");

        let report = run_examples(&clone, &home, &target).expect("documented examples pass");

        assert!(
            report.contains("passed (fixtures, requests, emitted package"),
            "{report}"
        );
        assert!(report.contains("admitted by the FSL I2 reader"), "{report}");
        assert!(
            report.contains("walkthrough run exit codes 0, 10, 20, 22, 10"),
            "{report}"
        );
        let config = root.path().join("config-version");
        for case in [
            "healthy-parent",
            "violating-parent",
            "dangling-parent",
            "incomplete-population",
            "cycle",
        ] {
            assert!(config.join(case).is_dir(), "missing documented case {case}");
        }
        for output in ["run.json", "compile.json"] {
            assert!(
                config.join("healthy-parent").join(output).is_file(),
                "requests.sh did not write {output}"
            );
        }
        assert!(root.path().join("package.json").is_file());
    }

    #[test]
    fn clone_errors_display_the_text_the_string_errors_carried() {
        assert_eq!(
            StepFailure {
                number: 3,
                name: STEPS[2],
            }
            .to_string(),
            "3 (locked workspace build)"
        );
        assert_eq!(
            CloneError::NonCratesIoSource {
                name: "p".into(),
                found: "registry+x".into(),
            }
            .to_string(),
            "package p uses non-crates.io source registry+x"
        );
        assert_eq!(
            CloneError::PathOutsideClone {
                name: "p".into(),
                path: PathBuf::from("/out"),
            }
            .to_string(),
            "path dependency p is outside the clone: /out"
        );
        assert_eq!(
            CloneError::FixtureNotWritten("cycle").to_string(),
            "config_version_fixtures did not write cycle"
        );
        assert_eq!(
            CloneError::NoPackagesArray.to_string(),
            "cargo metadata has no packages array"
        );
        assert_eq!(
            TempDirError::NoSystemDirectory(vec![
                TempDirError::EmptyOverride,
                TempDirError::NotDirectory(PathBuf::from("/x")),
            ])
            .to_string(),
            "no system temporary directory without an ancestor Cargo config: \
             TMPDIR is set to an empty path; temporary directory /x is not a directory"
        );
    }
}
