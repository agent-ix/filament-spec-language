// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-760-AC-3: every Agent-IX git dependency is pinned to a release tag or a full
//! commit sha `rev` in the Cargo manifest that declares its source.

use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use crate::error::{Error, Result};
use crate::Outcome;

const USAGE: &str = "usage: cargo xtask pin-check [--manifest <Cargo.toml-or-directory>]";

/// Inspect every Cargo manifest the repository tracks, or one manifest
/// supplied by a test.
#[ix_trace_rs::string_edge]
pub fn run(workspace_root: &Path, arguments: &[OsString]) -> Result<Outcome> {
    let manifests = match arguments {
        [] => tracked_manifests(workspace_root)?,
        [flag, path] if flag == "--manifest" => {
            let path = PathBuf::from(path);
            vec![if path.is_dir() {
                path.join("Cargo.toml")
            } else {
                path
            }]
        }
        _ => return Err(Error::Usage(USAGE)),
    };

    let mut findings = Vec::new();
    let mut manifest_count = 0usize;
    let mut dependency_count = 0usize;
    for path in manifests {
        let source = fs::read_to_string(&path).map_err(|error| Error::io(&path, error))?;
        let manifest: toml::Value = source.parse().map_err(|error: toml::de::Error| {
            Error::io(
                &path,
                std::io::Error::new(std::io::ErrorKind::InvalidData, error),
            )
        })?;
        manifest_count += 1;
        inspect_manifest(&manifest, &path, &mut dependency_count, &mut findings);
    }

    if findings.is_empty() {
        Ok(Outcome::success(format!(
            "pin-check ok: {manifest_count} Cargo.toml manifests; {dependency_count} Agent-IX git dependencies are pinned\n"
        )))
    } else {
        let mut summary = format!(
            "pin-check found {} unpinned Agent-IX git dependency(ies):\n",
            findings.len()
        );
        for finding in findings {
            summary.push_str("  ");
            summary.push_str(&finding);
            summary.push('\n');
        }
        Ok(Outcome {
            stdout: summary,
            code: 1,
        })
    }
}

/// The `Cargo.toml` files git tracks under `root`. A file git does not track,
/// such as a cached dependency checkout in a Cargo home or build directory
/// placed inside the checkout, is not one of the repository's manifests.
#[ix_trace_rs::string_edge]
fn tracked_manifests(root: &Path) -> Result<Vec<PathBuf>> {
    let output = Command::new("git")
        .arg("-C")
        .arg(root)
        .args([
            "ls-files",
            "-z",
            "--cached",
            "--",
            "Cargo.toml",
            "**/Cargo.toml",
        ])
        .stdin(Stdio::null())
        .output()
        .map_err(|error| Error::io(root, error))?;
    if !output.status.success() {
        return Err(Error::io(
            root,
            std::io::Error::other(format!(
                "git ls-files failed: {}",
                String::from_utf8_lossy(&output.stderr).trim()
            )),
        ));
    }
    let mut manifests: Vec<PathBuf> = output
        .stdout
        .split(|byte| *byte == 0)
        .filter(|name| !name.is_empty())
        .map(|name| root.join(String::from_utf8_lossy(name).as_ref()))
        .filter(|path| path.is_file())
        .collect();
    manifests.sort();
    Ok(manifests)
}

fn inspect_manifest(
    manifest: &toml::Value,
    path: &Path,
    dependency_count: &mut usize,
    findings: &mut Vec<String>,
) {
    let Some(root) = manifest.as_table() else {
        return;
    };
    for section in ["dependencies", "dev-dependencies", "build-dependencies"] {
        if let Some(table) = root.get(section).and_then(toml::Value::as_table) {
            inspect_dependencies(table, section, path, dependency_count, findings);
        }
    }
    if let Some(sources) = root.get("patch").and_then(toml::Value::as_table) {
        for (source, dependencies) in sources {
            let Some(dependencies) = dependencies.as_table() else {
                continue;
            };
            let name = format!("patch.{source}");
            inspect_dependencies(dependencies, &name, path, dependency_count, findings);
        }
    }
    if let Some(replacements) = root.get("replace").and_then(toml::Value::as_table) {
        inspect_dependencies(replacements, "replace", path, dependency_count, findings);
    }
    if let Some(workspace) = root.get("workspace").and_then(toml::Value::as_table) {
        if let Some(table) = workspace
            .get("dependencies")
            .and_then(toml::Value::as_table)
        {
            inspect_dependencies(
                table,
                "workspace.dependencies",
                path,
                dependency_count,
                findings,
            );
        }
    }
    if let Some(targets) = root.get("target").and_then(toml::Value::as_table) {
        for (target, target_value) in targets {
            let Some(target_table) = target_value.as_table() else {
                continue;
            };
            for section in ["dependencies", "dev-dependencies", "build-dependencies"] {
                if let Some(table) = target_table.get(section).and_then(toml::Value::as_table) {
                    let name = format!("target.{target}.{section}");
                    inspect_dependencies(table, &name, path, dependency_count, findings);
                }
            }
        }
    }
}

#[ix_trace_rs::string_edge]
fn inspect_dependencies(
    dependencies: &toml::map::Map<String, toml::Value>,
    section: &str,
    path: &Path,
    dependency_count: &mut usize,
    findings: &mut Vec<String>,
) {
    for (name, dependency) in dependencies {
        // Cargo's string shorthand is only a version requirement; it has no
        // source selector to validate. Inline tables are represented as TOML
        // tables here, the same as expanded dependency tables.
        let Some(dependency) = dependency.as_table() else {
            continue;
        };
        let Some(git) = dependency.get("git").and_then(toml::Value::as_str) else {
            continue;
        };
        if !git.contains("agent-ix/") && !git.contains("agent-ix:") {
            continue;
        }
        *dependency_count += 1;
        let tag = dependency.get("tag").and_then(toml::Value::as_str);
        let branch = dependency.get("branch").and_then(toml::Value::as_str);
        let rev = dependency.get("rev").and_then(toml::Value::as_str);
        let full_rev = rev.is_some_and(is_full_sha);
        if (tag.is_none() && rev.is_none())
            || branch.is_some()
            || (rev.is_some() && !full_rev)
            || (tag.is_some() && rev.is_some())
        {
            let mut selectors = Vec::new();
            if tag.is_none() && rev.is_none() {
                selectors.push("missing tag or full-sha rev".to_owned());
            }
            if branch.is_some() {
                selectors.push("uses branch".to_owned());
            }
            if tag.is_some() && rev.is_some() {
                selectors.push("uses both tag and rev".to_owned());
            }
            if rev.is_some() && !full_rev {
                selectors.push("uses rev that is not a full 40-hex sha".to_owned());
            }
            findings.push(format!(
                "{} [{section}] dependency {name:?} ({git}) {}",
                path.display(),
                selectors.join(", ")
            ));
        }
    }
}

/// A full 40-character hexadecimal commit id; abbreviations can become
/// ambiguous as the dependency's history grows.
fn is_full_sha(rev: &str) -> bool {
    rev.len() == 40 && rev.bytes().all(|byte| byte.is_ascii_hexdigit())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    const BRANCH_DEPENDENCY: &str = "[package]\nname = \"scratch\"\nversion = \"0.0.0\"\n\n\
        [dependencies]\nfilament-contract-model = { git = \"https://github.com/agent-ix/filament-contract-ir\", branch = \"main\" }\n";
    const PINNED_DEPENDENCY: &str = "[package]\nname = \"scratch\"\nversion = \"0.0.0\"\n\n\
        [dependencies]\nfilament-contract-model = { git = \"https://github.com/agent-ix/filament-contract-ir\", tag = \"v0.1.0\" }\n";

    fn git(root: &Path, args: &[&str]) {
        let status = Command::new("git")
            .arg("-C")
            .arg(root)
            .args(args)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .status()
            .expect("run git");
        assert!(status.success(), "git {args:?}");
    }

    fn write(root: &Path, relative: &str, text: &str) {
        let path = root.join(relative);
        fs::create_dir_all(path.parent().expect("parent")).expect("create directory");
        fs::write(path, text).expect("write manifest");
    }

    /// FR-760-AC-3: the check reads the repository's tracked manifests; a
    /// branch dependency in an untracked cached dependency checkout under the
    /// checkout is not read, and one in a tracked nested manifest fails.
    #[trace("TC-2141", "FR-760-AC-3")]
    #[test]
    fn pin_check_reads_tracked_manifests_only() {
        let scratch = tempfile::tempdir().expect("scratch directory");
        let root = scratch.path();
        git(root, &["init", "--quiet"]);
        write(root, "Cargo.toml", PINNED_DEPENDENCY);
        write(
            root,
            "build-target/cargo-home/git/checkouts/ir-0123/abc/tests/fixture/Cargo.toml",
            BRANCH_DEPENDENCY,
        );
        write(
            root,
            ".cargo-home/git/checkouts/exact-0123/def/Cargo.toml",
            BRANCH_DEPENDENCY,
        );
        git(root, &["add", "Cargo.toml"]);

        let outcome = run(root, &[]).expect("pin-check runs");
        assert_eq!(outcome.code, 0, "{}", outcome.stdout);
        assert!(
            outcome.stdout.contains("1 Cargo.toml manifests"),
            "{}",
            outcome.stdout
        );

        write(
            root,
            "tests/fixtures/consumer/Cargo.toml",
            BRANCH_DEPENDENCY,
        );
        git(root, &["add", "tests/fixtures/consumer/Cargo.toml"]);
        let outcome = run(root, &[]).expect("pin-check runs");
        assert_eq!(outcome.code, 1, "{}", outcome.stdout);
        assert!(
            outcome
                .stdout
                .contains("tests/fixtures/consumer/Cargo.toml"),
            "{}",
            outcome.stdout
        );
        assert!(!outcome.stdout.contains("checkouts"), "{}", outcome.stdout);
    }
}
