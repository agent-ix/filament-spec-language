// SPDX-License-Identifier: AGPL-3.0-or-later
#![forbid(unsafe_code)]

use std::env;
use std::collections::BTreeSet;
use std::fmt;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

const VALIDATOR_PACKAGE: &str = "@agent-ix/quire-cli";
const DOCUMENTS: &str = "spec/**/*.md";

/// Why the spec validator could not be run.
// This helper is built with bare `rustc` by the Makefile, so it implements
// `Display` by hand instead of depending on `thiserror`.
#[derive(Debug)]
enum ValidationError {
    NodeMissing,
    LauncherMissing,
    LauncherRun(std::io::Error),
}

impl fmt::Display for ValidationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NodeMissing => write!(
                f,
                "node is required to run the {VALIDATOR_PACKAGE} Node launcher"
            ),
            Self::LauncherMissing => write!(
                f,
                "npm {VALIDATOR_PACKAGE} Node launcher is missing from PATH; expose its quire bin"
            ),
            Self::LauncherRun(error) => write!(
                f,
                "could not run the {VALIDATOR_PACKAGE} Node launcher: {error}"
            ),
        }
    }
}

impl std::error::Error for ValidationError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::LauncherRun(error) => Some(error),
            _ => None,
        }
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(code) => ExitCode::from(code),
        Err(error) => {
            eprintln!("check-spec-validation: {error}");
            ExitCode::from(127)
        }
    }
}

fn run() -> Result<u8, ValidationError> {
    let node = find_executable("node").ok_or(ValidationError::NodeMissing)?;
    let launcher = find_npm_launcher().ok_or(ValidationError::LauncherMissing)?;
    let documents = env::var_os("SPEC_VALIDATION_DOCUMENTS")
        .unwrap_or_else(|| DOCUMENTS.into());

    let status = Command::new(node)
        .arg(launcher)
        .args(["validate", "--scope", "."])
        .arg(documents)
        .env("PATH", "")
        .status()
        .map_err(ValidationError::LauncherRun)?;

    Ok(status
        .code()
        .and_then(|code| u8::try_from(code).ok())
        .unwrap_or(1))
}

fn find_npm_launcher() -> Option<PathBuf> {
    let path = env::var_os("PATH")?;
    let launchers = env::split_paths(&path)
        .map(|directory| directory.join("quire"))
        .filter(|candidate| is_executable(candidate))
        .filter_map(|candidate| candidate.canonicalize().ok())
        .filter(|candidate| {
            candidate.is_file()
                && candidate.extension().is_some_and(|extension| extension == "js")
                && candidate.ends_with(Path::new("node_modules/@agent-ix/quire-cli/bin/launcher.js"))
        })
        .collect::<BTreeSet<_>>();

    // BTreeSet ordering makes the chosen installation independent of PATH order.
    launchers.into_iter().next()
}

fn find_executable(name: &str) -> Option<PathBuf> {
    let path = env::var_os("PATH")?;
    env::split_paths(&path)
        .map(|directory| directory.join(name))
        .find(|candidate| is_executable(candidate))
}

fn is_executable(path: &Path) -> bool {
    let Ok(metadata) = path.metadata() else {
        return false;
    };
    if !metadata.is_file() {
        return false;
    }

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        metadata.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}
