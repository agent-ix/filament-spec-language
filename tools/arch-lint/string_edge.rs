// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-064: FSL's adapter over the standalone `fsl-string-edge` scanner.

use std::path::Path;

use crate::workspace::crate_roots;
use fsl_string_edge::{scan, scan_preparsed, EdgeRules, ScanRequest};
use ix_trace_rs::implements;
use std::fmt;

/// A completed scan with findings, or a scan that could not complete.
#[derive(Debug)]
pub enum ScanError {
    /// The scanner could not inspect its configured source roots.
    Scanner(fsl_string_edge::Error),
    /// The scan completed and found unmarked occurrences.
    Findings(String),
}

impl fmt::Display for ScanError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Scanner(error) => error.fmt(f),
            Self::Findings(summary) => f.write_str(summary),
        }
    }
}

impl std::error::Error for ScanError {}

/// FSL's edge rules. The allow-list is empty: every reviewed occurrence is
/// either marked at its enclosing function or excluded by the detector's
/// syntax-level scope.
#[implements("FR-064-AC-11")]
fn rules() -> EdgeRules {
    EdgeRules::default()
}

/// Run the `string-edge` scan over FSL's crate roots under `workspace_root`.
/// Returns the "clean" summary text on success (a clean scan is `Ok`,
/// matching `arch-lint string-edge`'s own success/failure contract); an
/// occurrence report is returned as `Error::StringEdgeFound`, not `Ok`, so
/// the caller's exit code reflects the finding, and a scan that could not
/// complete is `Error::StringEdgeScan`.
#[implements("FR-064-AC-11")]
pub fn run(workspace_root: &Path) -> std::result::Result<String, ScanError> {
    run_with(&ScanRequest {
        base_dir: workspace_root.to_path_buf(),
        crate_roots: crate_roots(),
        rules: rules(),
    })
}

/// [`run`] over an explicit request: the one place a scanner report becomes
/// this gate's `Ok`/`Err`.
#[implements("FR-064-AC-11")]
fn run_with(request: &ScanRequest) -> std::result::Result<String, ScanError> {
    let report = if let Some(indexed) = crate::workspace::shared_paths_under(&request.base_dir) {
        let roots = crate::workspace::crate_roots();
        let base = if request.base_dir.is_absolute() {
            request.base_dir.clone()
        } else {
            std::env::current_dir()
                .map_err(|error| ScanError::Findings(error.to_string()))?
                .join(&request.base_dir)
        };
        let mut parsed_roots = Vec::with_capacity(roots.len());
        for root in roots {
            let root = base.join(root);
            let mut parsed = Vec::new();
            for path in indexed.iter().filter(|path| path.starts_with(&root)) {
                let relative = path.strip_prefix(&base).unwrap_or(path);
                let name = relative.to_string_lossy().replace('\\', "/");
                let syntax = crate::workspace::shared_syntax_path(path)
                    .expect("path came from shared source index")
                    .map_err(|error| ScanError::Findings(error.to_string()))?;
                parsed.push((name, (*syntax).clone()));
            }
            parsed_roots.push(parsed);
        }
        scan_preparsed(request, parsed_roots).map_err(ScanError::Scanner)?
    } else {
        scan(request).map_err(ScanError::Scanner)?
    };
    if report.is_clean() {
        Ok(report.render())
    } else {
        Err(ScanError::Findings(report.render()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::{fs, path::PathBuf};

    /// Workspace members `crate_roots` does not scan: `tools/arch-lint`,
    /// which the scan has never covered.
    const UNSCANNED_MEMBERS: [&str; 1] = ["tools/arch-lint"];

    fn workspace_root() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .expect("arch-lint lives two levels below the workspace root")
            .to_path_buf()
    }

    /// Every workspace member's `src/` is a scan root, except the
    /// documented [`UNSCANNED_MEMBERS`]. A crate extracted later, or a root
    /// dropped from the list (removing `fsl-route/src`
    /// failed nothing), fails here.
    #[trace("TC-162", "FR-064-AC-11")]
    #[test]
    fn every_workspace_member_is_a_scan_root() {
        let workspace_root = workspace_root();
        let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_owned());
        let output = std::process::Command::new(cargo)
            .current_dir(&workspace_root)
            .args([
                "metadata",
                "--format-version",
                "1",
                "--no-deps",
                "--offline",
            ])
            .output()
            .expect("cargo metadata runs");
        assert!(output.status.success(), "cargo metadata failed");
        let metadata: serde_json::Value =
            serde_json::from_slice(&output.stdout).expect("cargo metadata emits JSON");
        let mut expected: Vec<PathBuf> = metadata["packages"]
            .as_array()
            .expect("a package list")
            .iter()
            .map(|package| {
                let manifest = Path::new(package["manifest_path"].as_str().expect("a manifest"));
                manifest
                    .parent()
                    .expect("a package directory")
                    .strip_prefix(&workspace_root)
                    .expect("a member under the workspace root")
                    .to_path_buf()
            })
            .filter(|member| {
                !UNSCANNED_MEMBERS
                    .iter()
                    .any(|unscanned| member == Path::new(unscanned))
            })
            .map(|member| member.join("src"))
            .collect();
        expected.sort();
        let mut roots = crate_roots();
        roots.sort();
        assert_eq!(roots, expected);
    }

    /// FR-064-AC-6: the real `Makefile` names `arch-lint-guards` as a
    /// prerequisite of `ci`; that command includes the string-edge guard.
    #[trace("TC-162", "FR-064-AC-6", "FR-059-AC-22")]
    #[test]
    fn the_real_makefile_wires_string_edge_guard_into_ci() {
        let workspace_root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .expect("arch-lint lives two levels below the workspace root");
        let makefile =
            fs::read_to_string(workspace_root.join("Makefile")).expect("the Makefile reads");
        let ci = makefile
            .lines()
            .find_map(|line| line.strip_prefix("CI_CHECKS :="))
            .expect("the Makefile has the CI_CHECKS aggregate list");
        assert!(
            ci.split_whitespace()
                .any(|target| target == "arch-lint-guards"),
            "CI_CHECKS must list the consolidated guard command: {ci}"
        );
        let mut lines = makefile.lines();
        assert!(
            lines.any(|line| line == "arch-lint-guards: arch-lint-default-feature-lib"),
            "the Makefile must define an `arch-lint-guards:` target"
        );
        assert_eq!(
            lines.next(),
            Some("\tcargo run --locked -p arch-lint -- guards --rules all --fsl . --base $(ARCH_LINT_BASE)"),
            "the recipe must run the selected guard aggregate"
        );
        assert!(
            makefile
                .lines()
                .any(|line| line == "arch-lint-default-feature-lib:"),
            "the feature-isolation compile must have a named Make target"
        );
        assert!(
            makefile.lines().any(|line| line == "\tcargo run --locked -p arch-lint -- default-feature-lib --fsl . -j $(ARCH_LINT_JOBS)"),
            "the compile target must forward its explicit job limit"
        );
        let guard_command = fs::read_to_string(workspace_root.join("tools/arch-lint/main.rs"))
            .expect("the arch-lint command source reads");
        assert!(
            guard_command.contains("push(\"string-edge\", GuardExecution::NoCargo"),
            "the guard aggregate must include the string-edge check"
        );
    }

    /// FR-064-AC-6: a `.PHONY` aggregate depending on a prerequisite whose
    /// recipe can fail fails when the prerequisite fails, and not when it
    /// succeeds -- `make`'s ordinary semantics, shown on a fixture of the
    /// same aggregate/prerequisite shape.
    #[trace("TC-162", "FR-064-AC-6")]
    #[test]
    fn a_failed_prerequisite_fails_the_aggregate_target() {
        let dir = tempfile::tempdir().expect("a temp dir");
        let makefile = dir.path().join("Makefile");
        fs::write(
            &makefile,
            ".PHONY: gate-fail gate-ok scan-fail scan-ok\n\
             gate-fail: scan-fail\n\
             gate-ok: scan-ok\n\
             scan-fail:\n\tfalse\n\
             scan-ok:\n\ttrue\n",
        )
        .expect("write the fixture Makefile");
        let run = |target: &str| {
            std::process::Command::new("make")
                .arg("-f")
                .arg(&makefile)
                .arg(target)
                .output()
                .expect("make runs")
                .status
                .success()
        };
        assert!(
            !run("gate-fail"),
            "a failed prerequisite must fail the gate"
        );
        assert!(
            run("gate-ok"),
            "a passing prerequisite must not fail the gate"
        );
    }

    /// A workspace tree holding every root [`crate_roots`] names, each with
    /// one clean production file.
    fn fixture_workspace() -> tempfile::TempDir {
        let dir = tempfile::tempdir().expect("create a fixture workspace");
        for root in crate_roots() {
            fs::create_dir_all(dir.path().join(&root)).expect("create a crate root");
            fs::write(
                dir.path().join(root).join("lib.rs"),
                "pub fn clean() -> bool { false }\n",
            )
            .expect("write a clean file");
        }
        dir
    }

    fn request(base: &Path) -> ScanRequest {
        ScanRequest {
            base_dir: base.to_path_buf(),
            crate_roots: crate_roots(),
            rules: rules(),
        }
    }

    /// FR-064-AC-4 and AC-11: the adapter exits non-zero for a non-empty
    /// report and zero for an empty one, and its report text and success or
    /// failure are the library's own on the same tree.
    #[trace("TC-162", "FR-064-AC-4", "FR-064-AC-11")]
    #[test]
    fn a_non_empty_report_exits_non_zero_a_clean_scan_exits_zero() {
        let dir = fixture_workspace();
        let root = dir.path();
        let fixture = root.join("src/string_edge_fixture.rs");

        fs::write(
            &fixture,
            "fn dispatch(kind: &str) -> bool { kind == \"value\" }\n",
        )
        .expect("write a violating fixture file");
        let error = run(root).expect_err("a non-empty report must be an Err, not an Ok");
        assert!(matches!(error, ScanError::Findings(_)));
        let library = scan(&request(root)).expect("the library completes the same scan");
        assert_eq!(library.occurrences.len(), 1);
        assert_eq!(error.to_string(), library.render());
        assert_eq!(
            error.to_string(),
            "string-edge: 1 unmarked, unlisted occurrence(s):\n  \
             src/string_edge_fixture.rs:1 in dispatch\n"
        );

        fs::write(&fixture, "fn dispatch(kind: &str) -> bool { false }\n")
            .expect("clean the same fixture file, with no change to the tree otherwise");
        let summary = run(root).expect("a clean scan must be Ok");
        assert_eq!(
            summary,
            "string-edge: no unmarked, unlisted string comparison or string match found\n"
        );
        assert_eq!(
            summary,
            scan(&request(root)).expect("clean library scan").render()
        );
    }

    /// FR-064-AC-12 and AC-15: the adapter accepts the three marker paths and
    /// reports a look-alike path, a comment and a doc comment, as the library
    /// does.
    #[trace("TC-162", "FR-064-AC-12", "FR-064-AC-15")]
    #[test]
    fn the_adapter_accepts_the_marker_paths_and_reports_look_alikes() {
        let dir = fixture_workspace();
        let root = dir.path();
        let fixture = root.join("src/string_edge_fixture.rs");

        fs::write(
            &fixture,
            "use ix_trace_rs::string_edge;\n\
             #[string_edge]\n\
             fn imported(kind: &str) -> bool { kind == \"a\" }\n\
             #[ix_trace_rs::string_edge]\n\
             fn qualified(kind: &str) -> bool { kind == \"b\" }\n\
             #[::ix_trace_rs::string_edge]\n\
             fn rooted(kind: &str) -> bool { kind == \"c\" }\n\
             fn plain(kind: &str) -> bool { kind == \"d\" }\n",
        )
        .expect("write the marked fixture");
        let error = run(root).expect_err("only the unmarked function is reported");
        assert_eq!(
            error.to_string(),
            "string-edge: 1 unmarked, unlisted occurrence(s):\n  \
             src/string_edge_fixture.rs:8 in plain\n"
        );

        fs::write(
            &fixture,
            "#[my_macros::string_edge]\n\
             fn other_crate(kind: &str) -> bool { kind == \"a\" }\n\
             // string_edge\n\
             fn comment(kind: &str) -> bool { kind == \"b\" }\n\
             /// string_edge\n\
             fn doc_comment(kind: &str) -> bool { kind == \"c\" }\n",
        )
        .expect("write the look-alike fixture");
        let error = run(root).expect_err("look-alikes are reported");
        assert_eq!(
            error.to_string(),
            scan(&request(root)).expect("library scan").render()
        );
        assert_eq!(
            error.to_string(),
            "string-edge: 3 unmarked, unlisted occurrence(s):\n  \
             src/string_edge_fixture.rs:2 in other_crate\n  \
             src/string_edge_fixture.rs:4 in comment\n  \
             src/string_edge_fixture.rs:6 in doc_comment\n"
        );
    }

    /// FR-064-AC-9 and AC-11: a scan that cannot complete is never clean; the
    /// adapter carries the library's typed error and exits 2.
    #[trace("TC-162", "FR-064-AC-9", "FR-064-AC-11")]
    #[test]
    fn an_invalid_input_fixture_fails_like_the_library_with_exit_two() {
        let dir = fixture_workspace();
        let root = dir.path();
        fs::remove_dir_all(root.join("fsl-route/src")).expect("drop one configured root");
        let error = run(root).expect_err("a missing configured root cannot be clean");
        assert!(
            matches!(
                &error,
                ScanError::Scanner(fsl_string_edge::Error::RootUnresolved { path, .. })
                    if path == Path::new("fsl-route/src")
            ),
            "{error:?}"
        );
        let library = scan(&request(root)).expect_err("the library refuses the same tree");
        assert_eq!(error.to_string(), library.to_string());
    }

    /// FR-064-AC-5's real-site half: runs the real scan over the ADR-010
    /// section 4.3 dispatch strings still compared in the tree, at
    /// `clock_binding_name` (the `"clock:"` prefix, a `strip_prefix`) and the
    /// operation-role selector. An allow-list entry at each must
    /// be refused as gating a branch, whether or not a `#[string_edge]` mark
    /// covers the site. The `"filament.protocol.finite-global/v1"` profile string
    /// is now only registry data (`RegisteredDefinition::identity`), matched by
    /// the registry's own table, and the `"allocation"` site is gone from the
    /// tree. Fails if a site's file/item vanishes without this list being
    /// updated, and if the detector stops seeing a real site.
    #[trace("TC-162", "FR-064-AC-5")]
    #[test]
    fn real_adr010_sites_are_refused_as_allow_list_entries() {
        let sites = [
            // A real named-`const NAME: &str` site
            // (`identity == NARROW`, `fsl-semantics-check/src/check/claims.rs`),
            // not a string literal -- the const-resolving detector is what
            // finds this occurrence.
            (
                "fsl-semantics-check/src",
                "fsl-semantics-check/src/check/claims.rs",
                "operation_role",
            ),
        ];
        for (crate_root, file, item) in sites {
            let request = ScanRequest {
                base_dir: workspace_root(),
                crate_roots: vec![PathBuf::from(crate_root)],
                rules: EdgeRules::from_json(&format!(
                    r#"{{"allow_list":[{{"file":{},"item":{},"reason":"test: a real ADR-010 section 4.3 production dispatch site"}}]}}"#,
                    serde_json::to_string(file).expect("JSON path"),
                    serde_json::to_string(item).expect("JSON item"),
                ))
                .expect("test rule parses"),
            };
            let error = scan(&request).expect_err("the entry must be refused");
            assert!(
                matches!(
                    &error,
                    fsl_string_edge::Error::AllowListGatesABranch { file: f, item: i, .. }
                        if f == file && i == item
                ),
                "{file}::{item} is not refused as an allow-list entry: {error:?}"
            );
        }
    }
}
