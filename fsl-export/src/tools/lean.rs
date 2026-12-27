// SPDX-License-Identifier: AGPL-3.0-or-later
//! Host admission of Lean's bundled checker and the first-party olean inspector.

use super::{HostTools, Probed, ToolUnavailable};
use std::{
    ffi::OsStr,
    fs,
    path::{Path, PathBuf},
};

pub(super) fn driver_executable() -> Option<PathBuf> {
    let executable = std::env::current_exe().ok()?;
    (executable.file_stem() == Some(OsStr::new("fsl"))).then_some(executable)
}

fn unavailable(tool: &'static str, reason: impl Into<String>) -> ToolUnavailable {
    ToolUnavailable {
        tool,
        reason: reason.into(),
        missing: false,
        limit: None,
        cancelled: None,
    }
}

fn canonical_absolute(tool: &'static str, path: &Path) -> Result<PathBuf, ToolUnavailable> {
    if !path.is_absolute() {
        return Err(unavailable(tool, "the configured path must be absolute"));
    }
    fs::canonicalize(path)
        .map_err(|error| unavailable(tool, format!("cannot resolve the configured path: {error}")))
}

fn executable(tool: &'static str, path: &Path) -> Result<PathBuf, ToolUnavailable> {
    let path = canonical_absolute(tool, path)?;
    if !path.is_file() || nix::unistd::access(&path, nix::unistd::AccessFlags::X_OK).is_err() {
        return Err(unavailable(
            tool,
            "the host path does not name an executable file",
        ));
    }
    Ok(path)
}

pub(crate) fn bundled_lean(
    compiler: &Probed,
    host: &HostTools,
) -> Result<(HostTools, Probed), ToolUnavailable> {
    const TOOL: &str = "leanchecker";
    let bin = compiler
        .executable
        .parent()
        .filter(|path| path.file_name() == Some(OsStr::new("bin")))
        .ok_or_else(|| {
            unavailable(
                TOOL,
                "the probed compiler is outside a Lean installation bin directory",
            )
        })?;
    let root = bin
        .parent()
        .ok_or_else(|| unavailable(TOOL, "the compiler has no installation root"))?;
    let checker = executable(TOOL, &bin.join(TOOL))?;
    if checker.parent() != Some(bin) {
        return Err(unavailable(
            TOOL,
            "the bundled checker resolves outside the compiler installation",
        ));
    }
    if let Some(path) = host.leanchecker.as_deref() {
        if executable(TOOL, path)? != checker {
            return Err(unavailable(
                TOOL,
                "the configured checker is outside the probed compiler's bundle",
            ));
        }
    }
    if let Some(path) = host.lean_sysroot.as_deref() {
        if canonical_absolute(TOOL, path)? != root {
            return Err(unavailable(
                TOOL,
                "the configured Lean sysroot differs from the probed compiler's installation",
            ));
        }
    }
    let init = canonical_absolute(TOOL, &root.join("lib/lean/Init.olean"))?;
    if !init.starts_with(root) || !init.is_file() {
        return Err(unavailable(
            TOOL,
            "the probed installation does not hold its own Init.olean",
        ));
    }
    let mut resolved_host = host.clone();
    resolved_host.lean_sysroot = Some(root.to_path_buf());
    Ok((
        resolved_host,
        Probed {
            executable: checker,
            prefix: Vec::new(),
            version: String::new(),
        },
    ))
}

pub(crate) fn first_party_inspector(host: &HostTools) -> Result<Probed, ToolUnavailable> {
    const TOOL: &str = "fsl-inspector";
    let path = host.lean_inspector.as_deref().ok_or_else(|| {
        unavailable(
            TOOL,
            "the host has no first-party Lean inspection executable",
        )
    })?;
    Ok(Probed {
        executable: executable(TOOL, path)?,
        prefix: Vec::new(),
        version: String::new(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::{ffi::OsString, os::unix::fs::PermissionsExt};

    fn installation(root: &Path) -> Probed {
        let bin = root.join("bin");
        fs::create_dir_all(&bin).unwrap();
        for name in ["lean", "leanchecker"] {
            let path = bin.join(name);
            fs::write(&path, []).unwrap();
            fs::set_permissions(path, fs::Permissions::from_mode(0o700)).unwrap();
        }
        fs::create_dir_all(root.join("lib/lean")).unwrap();
        fs::write(root.join("lib/lean/Init.olean"), []).unwrap();
        Probed {
            executable: bin.join("lean"),
            prefix: Vec::new(),
            version: "runtime release".to_owned(),
        }
    }

    #[test]
    #[trace("FR-1022-AC-20")]
    fn checker_and_sysroot_belong_to_the_probed_installation() {
        let directory = tempfile::tempdir().unwrap();
        let root = directory.path().canonicalize().unwrap();
        let selected = root.join("selected");
        let other = root.join("other");
        let compiler = installation(&selected);
        installation(&other);

        let (host, checker) = bundled_lean(&compiler, &HostTools::default()).unwrap();
        assert_eq!(host.lean_sysroot.as_deref(), Some(selected.as_path()));
        assert_eq!(checker.executable, selected.join("bin/leanchecker"));
        assert_eq!(
            host.lean_environment(&[]),
            vec![(OsString::from("LEAN_SYSROOT"), selected.into_os_string())]
        );

        let foreign_checker = HostTools {
            leanchecker: Some(other.join("bin/leanchecker")),
            ..HostTools::default()
        };
        assert_eq!(
            bundled_lean(&compiler, &foreign_checker).unwrap_err().tool,
            "leanchecker"
        );
        let foreign_sysroot = HostTools {
            lean_sysroot: Some(other),
            ..HostTools::default()
        };
        assert_eq!(
            bundled_lean(&compiler, &foreign_sysroot).unwrap_err().tool,
            "leanchecker"
        );
    }
}
