// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-284-AC-1 and AC-4 through the built `arch-lint` binary: a stub FSL
//! workspace with the core's real crate names is clean, and each seeded
//! violation (a forbidden dependency written into a real manifest, an
//! ambient read written into core source) makes `qualified-core` exit 1 with
//! the stable failure message naming the pair or the file and line.

use std::fs;
use std::path::Path;
use std::process::{Command, Output};

use ix_trace_rs::trace;

fn core_crates() -> Vec<String> {
    arch_lint::layering::Policy::parse(include_str!("../../../spec/architecture/layering.toml"))
        .expect("valid repository policy")
        .core_crates()
        .map(str::to_owned)
        .collect()
}

/// `(crate, dependency)` edges of a clean core, none above the core.
const CLEAN_EDGES: [(&str, &str); 3] = [
    ("fsl-cst", "fsl-foundation"),
    ("fsl-eval", "fsl-foundation"),
    ("fsl-replay", "fsl-eval"),
];

fn write(root: &Path, relative: &str, contents: &str) {
    let path = root.join(relative);
    fs::create_dir_all(path.parent().expect("a parent directory")).expect("create directory");
    fs::write(path, contents).expect("write file");
}

/// A workspace of path-only stub crates: the nine core crates and the
/// above-core `fsl-analyze`, plus the given extra edges.
fn stub_workspace(extra_edges: &[(&str, &str)]) -> tempfile::TempDir {
    stub_workspace_with(&[], extra_edges)
}

/// [`stub_workspace`] with additional stub crates, named by `extra_crates`,
/// such as an argument parser.
fn stub_workspace_with(extra_crates: &[&str], extra_edges: &[(&str, &str)]) -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("a temp dir");
    let root = dir.path().join("fsl");
    write(
        &root,
        "spec/architecture/layering.toml",
        include_str!("../../../spec/architecture/layering.toml"),
    );
    let core = core_crates();
    let mut members: Vec<&str> = core.iter().map(String::as_str).collect();
    members.push("fsl-analyze");
    let list: Vec<String> = members.iter().map(|name| format!("\"{name}\"")).collect();
    write(
        &root,
        "Cargo.toml",
        &format!(
            "[workspace]\nresolver = \"2\"\nmembers = [{}]\n",
            list.join(", ")
        ),
    );
    // Extra crates sit beside the workspace, not in it, so they are
    // dependencies and not workspace members.
    let all: Vec<(&str, bool)> = members
        .iter()
        .map(|name| (*name, false))
        .chain(extra_crates.iter().map(|name| (*name, true)))
        .collect();
    for (name, external) in all {
        let dependencies: String = CLEAN_EDGES
            .iter()
            .chain(extra_edges)
            .filter(|(from, _)| *from == name)
            .map(|(_, to)| {
                let prefix = match (external, extra_crates.contains(to)) {
                    (false, true) => "../../ext",
                    _ => "..",
                };
                format!("{to} = {{ path = \"{prefix}/{to}\" }}\n")
            })
            .collect();
        let base = if external {
            dir.path().join("ext")
        } else {
            root.clone()
        };
        write(
            &base,
            &format!("{name}/Cargo.toml"),
            &format!(
                "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n\
                 [dependencies]\n{dependencies}"
            ),
        );
        write(&base, &format!("{name}/src/lib.rs"), "pub fn stub() {}\n");
    }
    write(
        &root,
        "fsl-definitional-reference/src/lib.rs",
        "pub fn reference_fixture() {}\n",
    );
    let lock = Command::new("cargo")
        .args(["generate-lockfile", "--offline", "--manifest-path"])
        .arg(root.join("Cargo.toml"))
        .output()
        .expect("cargo runs");
    assert!(lock.status.success(), "lockfile: {lock:?}");
    dir
}

/// The FSL workspace root inside a stub workspace's temp dir.
fn root(dir: &tempfile::TempDir) -> std::path::PathBuf {
    dir.path().join("fsl")
}

fn qualified_core(root: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_arch-lint"))
        .args(["qualified-core", "--fsl"])
        .arg(root)
        .output()
        .expect("arch-lint runs")
}

fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

#[trace("TC-767", "FR-284-AC-1")]
#[test]
fn the_clean_stub_workspace_passes_the_binary() {
    let dir = stub_workspace(&[]);
    let output = qualified_core(&root(&dir));
    assert_eq!(output.status.code(), Some(0), "{}", stdout(&output));
    let report = stdout(&output);
    assert!(report.contains("Direction: PASS"), "{report}");
    assert!(report.contains("Ambient input: PASS"), "{report}");
}

#[trace("TC-767", "FR-284-AC-1")]
#[test]
fn a_seeded_forbidden_dependency_fails_the_direction_gate() {
    let dir = stub_workspace(&[("fsl-eval", "fsl-analyze")]);
    let output = qualified_core(&root(&dir));
    assert_eq!(output.status.code(), Some(1), "{}", stdout(&output));
    let report = stdout(&output);
    assert!(report.contains("Direction: FAIL"), "{report}");
    assert!(report.contains("(fsl-eval, fsl-analyze)"), "{report}");
    assert!(report.contains("Ambient input: PASS"), "{report}");
}

#[trace("TC-768", "FR-284-AC-4")]
#[test]
fn a_seeded_ambient_read_fails_the_ambient_gate() {
    let dir = stub_workspace(&[]);
    write(
        &root(&dir),
        "fsl-eval/src/lib.rs",
        "pub fn stub() {}\npub fn seeded() -> Option<String> {\n    std::env::var(\"HOME\").ok()\n}\n",
    );
    let output = qualified_core(&root(&dir));
    assert_eq!(output.status.code(), Some(1), "{}", stdout(&output));
    let report = stdout(&output);
    assert!(report.contains("Ambient input: FAIL"), "{report}");
    assert!(report.contains("fsl-eval/src/lib.rs:3"), "{report}");
    assert!(report.contains("Direction: PASS"), "{report}");
}

#[trace("TC-767", "FR-284-AC-1")]
#[test]
fn a_seeded_argument_parser_fails() {
    // An argument-parser crate under `fsl-replay` fails naming the pair.
    let dir = stub_workspace_with(&["clap"], &[("fsl-replay", "clap")]);
    let output = qualified_core(&root(&dir));
    assert_eq!(output.status.code(), Some(1), "{}", stdout(&output));
    let report = stdout(&output);
    assert!(report.contains("Direction: FAIL"), "{report}");
    assert!(report.contains("(fsl-replay, clap)"), "{report}");
    let dir = stub_workspace_with(&["clap"], &[("fsl-semantics", "clap")]);
    let report = stdout(&qualified_core(&root(&dir)));
    assert!(report.contains("(fsl-semantics, clap)"), "{report}");
}

/// Core source that the ambient scan must report, as
/// `(source line 3, reported category)`.
const AMBIENT_SEEDS: [(&str, &str); 6] = [
    ("std::env::var(\"HOME\").ok();", "environment read"),
    ("let _ = std::time::SystemTime::now();", "clock read"),
    (
        "let _ = std::fs::read_to_string(\"input\");",
        "filesystem or search-path access",
    ),
    ("println!(\"seeded\");", "process stream access"),
    ("std::process::exit(1);", "process exit"),
    (
        "static SEEDED: std::sync::Mutex<u8> = std::sync::Mutex::new(0);",
        "mutable global state",
    ),
];

/// Source the scan must pass: ambient spellings inside a comment, a string
/// literal and `#[cfg(test)]` code, and an immutable static. An atomic
/// static is mutable global state and is seeded as a failure in the crate's
/// own scan tests.
const AMBIENT_EXCLUSIONS: &str = "pub fn stub() {}
// std::env::var(\"HOME\") in a comment
pub fn text() -> &'static str {
    \"std::env::var(HOME) std::process::exit(1)\"
}
pub static NAMES: &[&str] = &[\"a\", \"b\"];
#[cfg(test)]
mod tests {
    #[test]
    fn reads() {
        let _ = std::env::var(\"HOME\");
        println!(\"test output\");
    }
}
";

#[trace("TC-768", "FR-284-AC-4")]
#[test]
fn every_seeded_ambient_category_fails_and_exclusions_pass() {
    let dir = stub_workspace(&[]);
    for (seed, category) in AMBIENT_SEEDS {
        let body = if seed.starts_with("static") {
            seed.to_owned()
        } else {
            format!("pub fn seeded() {{\n    {seed}\n}}")
        };
        write(
            &root(&dir),
            "fsl-eval/src/lib.rs",
            &format!("pub fn stub() {{}}\n{body}\n"),
        );
        let output = qualified_core(&root(&dir));
        let report = stdout(&output);
        assert_eq!(output.status.code(), Some(1), "{seed}: {report}");
        assert!(report.contains("Ambient input: FAIL"), "{seed}: {report}");
        let line = if seed.starts_with("static") { 2 } else { 3 };
        assert!(
            report.contains(&format!("fsl-eval/src/lib.rs:{line} {category}")),
            "{seed}: {report}"
        );
    }
    write(&root(&dir), "fsl-eval/src/lib.rs", AMBIENT_EXCLUSIONS);
    let output = qualified_core(&root(&dir));
    assert_eq!(output.status.code(), Some(0), "{}", stdout(&output));
}

#[trace("FR-059-AC-12", "FR-284-AC-1")]
#[test]
fn qualified_core_membership_is_read_from_the_runtime_policy() {
    let dir = stub_workspace(&[("fsl-eval", "fsl-analyze")]);
    let root = root(&dir);
    let denied = qualified_core(&root);
    assert_eq!(denied.status.code(), Some(1), "{}", stdout(&denied));
    assert!(
        stdout(&denied).contains("(fsl-eval, fsl-analyze)"),
        "{}",
        stdout(&denied)
    );
    let path = root.join("spec/architecture/layering.toml");
    let policy = fs::read_to_string(&path).unwrap();
    let changed = policy.replace(
        "name = \"fsl-analyze\"\nlayer = \"A\"\ncore = false",
        "name = \"fsl-analyze\"\nlayer = \"A\"\ncore = true",
    );
    assert_ne!(
        policy, changed,
        "fixture must change qualified-core membership"
    );
    fs::write(path, changed).unwrap();
    let admitted = qualified_core(&root);
    assert_eq!(admitted.status.code(), Some(0), "{}", stdout(&admitted));
    assert!(stdout(&admitted).contains("Direction: PASS"));
}

#[trace("FR-1051-AC-45")]
#[test]
fn the_reference_under_dependencies_fails_and_under_dev_dependencies_passes() {
    let reference = "fsl-definitional-reference";
    let dir = stub_workspace_with(&[reference], &[("fsl-analyze", reference)]);
    let output = qualified_core(&root(&dir));
    let report = stdout(&output);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(
        report.contains(
            "FR-1051-AC-45 [definitional reference reachable from dev-dependencies only]: FAIL"
        ),
        "{report}"
    );
    assert!(
        report.contains(
            "fsl-analyze/Cargo.toml names fsl-definitional-reference under [dependencies]"
        ),
        "{report}"
    );

    let manifest = root(&dir).join("fsl-analyze/Cargo.toml");
    let text = fs::read_to_string(&manifest).expect("read manifest");
    let moved = text.replace("[dependencies]", "[dev-dependencies]");
    assert_ne!(moved, text, "the fixture manifest has a dependencies table");
    fs::write(&manifest, moved).expect("write manifest");
    let report = stdout(&qualified_core(&root(&dir)));
    assert!(
        report.contains(
            "FR-1051-AC-45 [definitional reference reachable from dev-dependencies only]: PASS"
        ),
        "{report}"
    );
}
