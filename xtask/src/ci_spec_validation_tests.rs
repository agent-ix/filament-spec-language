// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native structural-validator controls for the local CI gate (NFR-002/NFR-005).

use ix_trace_rs::trace;
use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const VALID: &str = "---\nid: NFR-999\ntitle: Fixture validation\ntype: NFR\nquality_attribute: maintainability\n---\n# NFR-999: Fixture validation\n\n## Statement\n\nThe gate shall validate each document.\n\n## Measurement and Evaluation\n\n| Metric | Target | Threshold | Method |\n| --- | --- | --- | --- |\n| Invalid documents | 0 | 0 | Test |\n\n## Verification\n\nRun the native validator.\n";

fn workspace() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("xtask is below the workspace")
        .to_path_buf()
}

fn target_directory(root: &Path, target: Option<&OsStr>) -> PathBuf {
    root.join(
        target
            .filter(|value| !value.is_empty())
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from("target")),
    )
}

fn fixture_in(root: &Path, target: Option<&OsStr>) -> tempfile::TempDir {
    let target = target_directory(root, target);
    std::fs::create_dir_all(&target).expect("create workspace-resolved target");
    tempfile::Builder::new()
        .prefix("spec validation controls ")
        .tempdir_in(target)
        .expect("scratch inside the workspace-resolved target")
}

fn owned_fixture() -> tempfile::TempDir {
    fixture_in(
        &workspace(),
        std::env::var_os("CARGO_TARGET_DIR").as_deref(),
    )
}

fn make(root: &Path) -> Command {
    let mut command = make_with_file(root, &workspace().join("Makefile"));
    command.env("CARGO_TARGET_DIR", root.join("target"));
    command
}

fn make_with_file(root: &Path, file: &Path) -> Command {
    let mut command = Command::new("/usr/bin/make");
    command
        .current_dir(root)
        .arg("--no-print-directory")
        .arg("-rR")
        .arg("-f")
        .arg(file)
        .env("SIBLINGS", root.join("fixture-siblings"))
        .env_remove("MAKEFLAGS")
        .env_remove("MFLAGS")
        .env_remove("MAKEFILES")
        .env_remove("GNUMAKEFLAGS")
        .env_remove("MAKEOVERRIDES")
        .env_remove("GIT_DIR")
        .env_remove("GIT_WORK_TREE")
        .env_remove("GIT_COMMON_DIR")
        .env_remove("GIT_INDEX_FILE")
        .env_remove("GIT_CEILING_DIRECTORIES")
        .env_remove("SPEC_VALIDATION_DOCUMENTS");
    command
}

fn run(command: &mut Command) -> Output {
    let output = command.output().expect("execute the real Make target");
    eprintln!(
        "command={command:?}\nexit={}\nstdout={}\nstderr={}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    output
}

fn refused(output: &Output, diagnostic: &str) {
    assert_eq!(output.status.code(), Some(2), "Make must propagate failure");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains(diagnostic),
        "expected {diagnostic}: {stderr}"
    );
}

const NODE_RECORDER: &str = r#"
fn main() {
    let path = std::env::var_os("SPEC_VALIDATION_NODE_CALLS").expect("owned call log");
    let path_variable = std::env::var("PATH").expect("PATH is set for the child");
    let arguments = std::env::args_os()
        .skip(1)
        .map(|argument| argument.to_string_lossy().into_owned())
        .collect::<Vec<_>>();
    let mut lines = vec![path_variable];
    lines.extend(arguments);
    std::fs::write(path, lines.join("\n")).expect("write child invocation");
}
"#;

fn rustc_bin(root: &Path) -> PathBuf {
    let rustc = std::env::split_paths(&std::env::var_os("PATH").expect("test process PATH"))
        .map(|directory| directory.join("rustc"))
        .find(|candidate| candidate.is_file())
        .expect("rustc on the test process PATH")
        .canonicalize()
        .expect("canonicalize rustc");
    let bin = root.join("rustc only bin");
    std::fs::create_dir(&bin).expect("rustc-only PATH directory");
    std::os::unix::fs::symlink(rustc, bin.join("rustc")).expect("link rustc into PATH");
    bin
}

fn compile_recorder(root: &Path, name: &str, source: &str) -> PathBuf {
    let source_path = root.join(format!("{name}.rs"));
    let executable = root.join(name);
    std::fs::write(&source_path, source).unwrap();
    let compiler = run(Command::new("rustc")
        .args(["--edition=2021", "-D", "warnings"])
        .arg(&source_path)
        .arg("-o")
        .arg(&executable));
    assert!(compiler.status.success(), "compile {name} recorder");
    executable
}

fn prepend_path(directories: &[&Path]) -> std::ffi::OsString {
    let paths = directories
        .iter()
        .map(|directory| directory.to_path_buf())
        .collect::<Vec<_>>();
    std::env::join_paths(
        paths
            .into_iter()
            .chain([PathBuf::from("/usr/bin"), PathBuf::from("/bin")]),
    )
    .unwrap()
}

fn write_npm_launcher(root: &Path) -> PathBuf {
    let launcher = root.join("npm installation/node_modules/@agent-ix/quire-cli/bin/launcher.js");
    std::fs::create_dir_all(launcher.parent().unwrap()).unwrap();
    std::fs::write(&launcher, "// npm launcher fixture\n").unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&launcher, std::fs::Permissions::from_mode(0o755)).unwrap();
    }
    launcher
}

#[cfg(unix)]
fn write_native_quire(bin: &Path) -> PathBuf {
    let quire = bin.join("quire");
    std::os::unix::fs::symlink("/usr/bin/true", &quire).unwrap();
    quire
}

#[trace("TC-920", "NFR-002-AC-3")]
#[test]
fn spec_validation_selects_npm_launcher_when_native_quire_is_first() {
    let fixture = owned_fixture();
    let root = fixture.path();
    let tools = root.join("node and npm tools");
    let native_bin = root.join("native quire bin");
    let npm_bin = root.join("npm launcher bin");
    std::fs::create_dir(&tools).unwrap();
    std::fs::create_dir(&native_bin).unwrap();
    std::fs::create_dir(&npm_bin).unwrap();
    std::fs::create_dir(root.join("spec")).unwrap();

    let launcher = write_npm_launcher(root);
    let node = compile_recorder(root, "node", NODE_RECORDER);
    std::fs::copy(node, tools.join("node")).unwrap();
    let native_quire = write_native_quire(&native_bin);
    let path_quire = npm_bin.join("quire");
    std::os::unix::fs::symlink(&launcher, &path_quire).unwrap();
    let path = prepend_path(&[&tools, &native_bin, &npm_bin, &rustc_bin(root)]);
    let calls = root.join("node calls");
    let output = run(make(root)
        .arg("check-spec-validation")
        .env("PATH", path)
        .env("SPEC_VALIDATION_NODE_CALLS", &calls));
    assert!(
        output.status.success(),
        "the npm launcher must be selected despite native quire preceding it"
    );

    let recorded = std::fs::read_to_string(&calls).unwrap();
    let mut lines = recorded.lines();
    assert_eq!(lines.next(), Some(""), "child PATH stays empty");
    assert_eq!(
        lines.collect::<Vec<_>>(),
        [
            launcher.to_str().unwrap(),
            "validate",
            "--scope",
            ".",
            "spec/**/*.md",
        ],
        "Node receives the global npm JavaScript launcher, never native quire"
    );
    assert!(native_quire.exists());
    assert!(path_quire.exists());
}

#[trace("TC-920", "NFR-002-AC-3")]
#[test]
fn spec_validation_uses_lexicographically_first_npm_launcher_independent_of_path_order() {
    let fixture = owned_fixture();
    let root = fixture.path();
    let tools = root.join("tools");
    let native_bin = root.join("native quire bin");
    let first_bin = root.join("first npm bin");
    let second_bin = root.join("second npm bin");
    for directory in [&tools, &native_bin, &first_bin, &second_bin] {
        std::fs::create_dir(directory).unwrap();
    }
    std::fs::create_dir(root.join("spec")).unwrap();

    let first_root = root.join("a installation");
    let second_root = root.join("z installation");
    let first_launcher = write_npm_launcher(&first_root);
    let second_launcher = write_npm_launcher(&second_root);
    let node = compile_recorder(root, "node", NODE_RECORDER);
    std::fs::copy(node, tools.join("node")).unwrap();
    write_native_quire(&native_bin);
    std::os::unix::fs::symlink(&first_launcher, first_bin.join("quire")).unwrap();
    std::os::unix::fs::symlink(&second_launcher, second_bin.join("quire")).unwrap();
    let calls = root.join("node calls");
    let rustc = rustc_bin(root);

    for launcher_order in [[&first_bin, &second_bin], [&second_bin, &first_bin]] {
        let path = prepend_path(&[
            &tools,
            &native_bin,
            launcher_order[0],
            launcher_order[1],
            &rustc,
        ]);
        let output = run(make(root)
            .arg("check-spec-validation")
            .env("PATH", path)
            .env("SPEC_VALIDATION_NODE_CALLS", &calls));
        assert!(output.status.success(), "npm launcher validation succeeds");
        let recorded = std::fs::read_to_string(&calls).unwrap();
        assert_eq!(recorded.lines().nth(1), first_launcher.to_str());
        std::fs::remove_file(&calls).unwrap();
    }
}

#[trace("TC-920", "NFR-002-AC-3")]
#[test]
fn native_quire_without_npm_launcher_fails_with_a_clear_diagnostic() {
    let fixture = owned_fixture();
    let root = fixture.path();
    let tools = root.join("node and npm tools");
    let native_bin = root.join("native quire bin");
    std::fs::create_dir(&tools).unwrap();
    std::fs::create_dir(&native_bin).unwrap();
    std::fs::create_dir(root.join("spec")).unwrap();

    let node = compile_recorder(root, "node", NODE_RECORDER);
    std::fs::copy(node, tools.join("node")).unwrap();
    write_native_quire(&native_bin);
    let rustc_dir = rustc_bin(root);
    let path = std::env::join_paths([
        tools.as_path(),
        native_bin.as_path(),
        rustc_dir.as_path(),
        Path::new("/usr/bin"),
        Path::new("/bin"),
    ])
    .unwrap();
    let calls = root.join("node calls");
    let output = run(make(root)
        .arg("check-spec-validation")
        .env("PATH", path)
        .env("SPEC_VALIDATION_NODE_CALLS", &calls));

    refused(&output, "npm @agent-ix/quire-cli Node launcher is missing");
    assert!(!calls.exists(), "a native quire is never passed to Node");
}

#[trace("TC-920", "NFR-002-AC-3")]
#[test]
fn check_spec_validation_reports_missing_rustc_and_helper() {
    let fixture = owned_fixture();
    let root = fixture.path();
    std::fs::create_dir(root.join("spec")).unwrap();
    let empty_path = root.join("empty PATH");
    std::fs::create_dir(&empty_path).unwrap();
    let no_rustc = run(make(root)
        .arg("check-spec-validation")
        .env("PATH", &empty_path));
    refused(
        &no_rustc,
        "rustc is required to build the Rust validator helper",
    );

    let fixture_makefile = root.join("Makefile");
    std::fs::copy(workspace().join("Makefile"), &fixture_makefile).unwrap();
    let no_helper = run(make_with_file(root, &fixture_makefile)
        .arg("check-spec-validation")
        .env("PATH", prepend_path(&[&rustc_bin(root)])));
    refused(&no_helper, "Rust validator helper is missing");
}

#[trace("TC-920", "NFR-002-AC-3")]
#[test]
fn spec_validation_executes_native_schema_controls_and_fails_closed() {
    let fixture = owned_fixture();
    let root = fixture.path();
    std::fs::create_dir(root.join("spec")).unwrap();
    let document = root.join("spec/fixture with spaces.md");
    std::fs::write(&document, VALID).unwrap();
    let positive = run(make(root).arg("check-spec-validation"));
    assert!(positive.status.success(), "valid native schema fixture");

    for (invalid, diagnostic) in [
        (VALID.replace("id: NFR-999\n", ""), "id"),
        (VALID.replace("## Statement", "## Omitted"), "Statement"),
        (VALID.replace("| Method |", "| Wrong |"), "Method"),
    ] {
        std::fs::write(&document, invalid).unwrap();
        let negative = run(make(root).arg("check-spec-validation"));
        refused(&negative, diagnostic);
        assert!(
            String::from_utf8_lossy(&negative.stderr)
                .contains("1 document(s) failed structural validation"),
            "invalid fixtures must fail native document validation"
        );
        let native = run(Command::new("quire").current_dir(root).args([
            "validate",
            "--scope",
            ".",
            "spec/**/*.md",
        ]));
        assert!(!native.status.success(), "native validator must refuse");
        let native_exit = native.status.code().expect("native validator exit code");
        assert!(
            String::from_utf8_lossy(&negative.stderr).contains(&format!("Error {native_exit}")),
            "Make must retain the actual native validator exit"
        );
        assert!(
            String::from_utf8_lossy(&negative.stderr).contains("fixture with spaces.md"),
            "document failure must name the owned fixture"
        );
    }
    std::fs::write(&document, VALID).unwrap();
    assert!(run(make(root).arg("check-spec-validation"))
        .status
        .success());

    let empty = run(make(root)
        .arg("check-spec-validation")
        .env("SPEC_VALIDATION_DOCUMENTS", "spec/missing/**/*.md"));
    refused(&empty, "document glob matched no files");
    let selected = run(make(root)
        .arg("check-spec-validation")
        .env("SPEC_VALIDATION_DOCUMENTS", "spec/fixture with spaces.md"));
    assert!(
        selected.status.success(),
        "forward document paths as one argument"
    );

    let binary_missing = run(make(root).arg("check-spec-validation").env("PATH", ""));
    refused(
        &binary_missing,
        "rustc is required to build the Rust validator helper",
    );
    assert!(String::from_utf8_lossy(&binary_missing.stderr).contains("Error 127"));

    let isolated_home = root.join("empty home");
    std::fs::create_dir(&isolated_home).unwrap();
    let schema_missing = run(make(root)
        .arg("check-spec-validation")
        .env("HOME", &isolated_home)
        .env_remove("IX_FILAMENT_MODULES_PATH")
        .env_remove("IX_SCHEMA_PATH"));
    refused(&schema_missing, "no modules found for scoped validation");
    assert!(String::from_utf8_lossy(&schema_missing.stderr).contains("quoin not found on PATH"));
    assert!(
        !isolated_home.join(".ix").exists(),
        "gate must not install modules"
    );
}

#[trace("TC-920", "NFR-002-AC-1")]
#[test]
fn full_ci_composes_the_unrestricted_scoped_validator() {
    let output = run(make(&workspace()).args(["-n", "ci"]));
    assert!(output.status.success(), "expand the real aggregate gate");
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(stdout.contains("xtask/ci_spec_validation.rs"));
    assert!(
        stdout.contains("cargo run --locked --package xtask -- ci"),
        "aggregate invokes the canonical FSPEC wrapper"
    );
    let baseline = run(make(&workspace()).arg("check-spec-validation"));
    assert!(
        baseline.status.success(),
        "full repository scoped validation"
    );
}

#[trace("TC-920", "NFR-002-AC-4")]
#[test]
fn native_fixtures_use_workspace_default_relative_and_absolute_targets() {
    let owner = owned_fixture();
    let root = owner.path().join("caller workspace");
    std::fs::create_dir(&root).unwrap();
    let absolute = owner.path().join("absolute target");
    for (target, expected) in [
        (None, root.join("target")),
        (
            Some(OsStr::new("relative target")),
            root.join("relative target"),
        ),
        (Some(absolute.as_os_str()), absolute.clone()),
    ] {
        let fixture = fixture_in(&root, target);
        assert_eq!(fixture.path().parent(), Some(expected.as_path()));
        let path = fixture.path().to_path_buf();
        std::fs::create_dir_all(path.join("spec/nested")).unwrap();
        std::fs::write(path.join("spec/nested/fixture with spaces.md"), VALID).unwrap();
        assert!(run(make(&path).arg("check-spec-validation"))
            .status
            .success());
        drop(fixture);
        assert!(!path.exists(), "Rust owner must remove its fixture");
    }
    assert_eq!(
        target_directory(&workspace(), None),
        workspace().join("target")
    );
    assert_eq!(
        target_directory(&workspace(), Some(OsStr::new("136-target/relative"))),
        workspace().join("136-target/relative")
    );
    assert_eq!(
        target_directory(&workspace(), Some(absolute.as_os_str())),
        absolute
    );
}

// Observes Make-to-Cargo invocation only. Returning success here is not evidence
// of compilation, feature qualification, schema validation or tool correctness.
const CARGO_RECORDER: &str = r#"
use std::io::Write;
fn main() {
    let executable = std::env::args_os().next().unwrap();
    let name = std::path::Path::new(&executable).file_name().unwrap();
    let cargo = name == "cargo";
    let variable = if cargo { "SPEC_GATE_CARGO_CALLS" } else { "SPEC_GATE_PRECHECK_CALLS" };
    let path = std::env::var_os(variable).expect("owned call log");
    let mut log = std::fs::OpenOptions::new().create(true).append(true).open(path).unwrap();
    let call = if cargo {
        std::env::args().skip(1).collect::<Vec<_>>().join("\t")
    } else {
        name.to_str().unwrap().to_owned()
    };
    log.write_all(format!("{call}\n").as_bytes()).unwrap();
}
"#;

// Independent complete argv, not extracted from Make or generated from the
// synthetic summary vocabulary used by the invocation-only recorder.
const AGGREGATE_CALLS: &str = "run\t--locked\t--package\txtask\t--\tparity\nrun\t--locked\t--package\txtask\t--\tpin-check\nrun\t--locked\t--package\txtask\t--\tci\n";

#[trace("TC-920", "NFR-002-AC-2")]
#[test]
fn invalid_native_spec_prevents_actual_cargo_calls_even_in_parallel() {
    let fixture = owned_fixture();
    let root = fixture.path();
    std::fs::create_dir_all(root.join("spec/nested")).unwrap();
    let document = root.join("spec/nested/fixture with spaces.md");
    let bin = root.join("bin");
    std::fs::create_dir(&bin).unwrap();
    let source = root.join("cargo_recorder.rs");
    std::fs::write(&source, CARGO_RECORDER).unwrap();
    let compiler = run(Command::new("rustc")
        .args(["--edition=2021", "-D", "warnings"])
        .arg(&source)
        .arg("-o")
        .arg(bin.join("cargo")));
    assert!(compiler.status.success(), "compile native process recorder");
    // cargo-deny is probed for executable presence only; the real recipe's
    // `cargo deny` invocation goes through the Cargo recorder, with no install.
    std::os::unix::fs::symlink(bin.join("cargo"), bin.join("cargo-deny")).unwrap();
    // The non-Cargo prerequisite uses a native invocation seam. Its
    // underlying binary audit is not qualified by this boundary test.
    let tools = root.join("tools");
    std::fs::create_dir(&tools).unwrap();
    std::os::unix::fs::symlink(
        bin.join("cargo"),
        tools.join("check-no-committed-binaries.sh"),
    )
    .unwrap();
    let path = std::env::join_paths(
        std::iter::once(bin).chain(std::env::split_paths(&std::env::var_os("PATH").unwrap())),
    )
    .unwrap();
    let calls = root.join("cargo calls");
    let prechecks = root.join("precheck calls");
    let target = root.join("target");
    let aggregate = |file: &Path, scheduling: &[&str]| {
        let mut command = make_with_file(root, file);
        command
            .args(scheduling)
            .arg("ci")
            .env("PATH", &path)
            .env("CARGO_TARGET_DIR", &target)
            .env_remove("CI_DEFAULT_TARGET_DIR")
            .env_remove("CI_ALL_TARGET_DIR")
            .env_remove("CI_CLEAN_TARGET_DIR")
            .env("SPEC_GATE_CARGO_CALLS", &calls)
            .env("SPEC_GATE_PRECHECK_CALLS", &prechecks);
        command
    };
    let makefile = workspace().join("Makefile");
    for scheduling in [&["-j1"][..], &["-j4"][..], &["-j4", "-k"][..]] {
        std::fs::write(&document, VALID.replace("id: NFR-999\n", "")).unwrap();
        let negative = run(&mut aggregate(&makefile, scheduling));
        refused(&negative, "1 document(s) failed structural validation");
        assert!(
            !calls.exists(),
            "invalid native spec must prevent ALL Cargo calls"
        );
        assert!(
            !prechecks.exists(),
            "validation precedes non-Cargo checks too"
        );

        std::fs::write(&document, VALID).unwrap();
        assert!(
            run(&mut aggregate(&makefile, scheduling)).status.success(),
            "restored aggregate reaches Cargo"
        );
        let recorded = std::fs::read_to_string(&calls).unwrap();
        assert_eq!(
            recorded, AGGREGATE_CALLS,
            "public aggregate runs the parity prerequisite (FR-563), then the recipe's pin-check and canonical wrapper"
        );
        assert!(
            !prechecks.exists(),
            "the wrapper process was reached only after native validation"
        );
        std::fs::remove_file(&calls).unwrap();
        if prechecks.exists() {
            std::fs::remove_file(&prechecks).unwrap();
        }
    }

    // Mutation sensitivity: remove validation edges in owned copies. The
    // zero-call oracle above must reject each graph.
    let source = std::fs::read_to_string(&makefile).unwrap();
    let remove_edge = |source: &str, edge: &str, removed: &str| {
        assert_eq!(
            source.matches(edge).count(),
            1,
            "one validation prerequisite: {edge:?}"
        );
        source.replace(edge, removed)
    };
    // A copy looks for the validator helper beside itself unless told where
    // the workspace is.
    let mut workspace_root = std::ffi::OsString::from("WORKSPACE_ROOT=");
    workspace_root.push(workspace());
    std::fs::write(&document, VALID.replace("id: NFR-999\n", "")).unwrap();

    // Parity's edge alone: validation still refuses, but parity invokes Cargo.
    let without_parity_edge =
        remove_edge(&source, "\nparity: check-spec-validation\n", "\nparity:\n");
    let mutant = root.join("parity-edge-removed.Makefile");
    std::fs::write(&mutant, &without_parity_edge).unwrap();
    let negative = run(aggregate(&mutant, &["-j4", "-k"]).arg(&workspace_root));
    refused(&negative, "1 document(s) failed structural validation");
    assert_eq!(
        std::fs::read_to_string(&calls).unwrap(),
        "run\t--locked\t--package\txtask\t--\tparity\n",
        "removing the parity validation prerequisite must invoke parity alone"
    );
    assert!(
        !prechecks.exists(),
        "other prerequisite barriers remain intact"
    );
    std::fs::remove_file(&calls).unwrap();

    // The aggregate's edge too: nothing validates and the wrapper runs.
    let mutant = root.join("validation-edges-removed.Makefile");
    std::fs::write(
        &mutant,
        remove_edge(&without_parity_edge, "ci: check-spec-validation", "ci:"),
    )
    .unwrap();
    let negative = run(&mut aggregate(&mutant, &["-j4", "-k"]));
    assert!(
        negative.status.success(),
        "removing both validation prerequisites lets the wrapper run"
    );
    assert_eq!(
        std::fs::read_to_string(&calls).unwrap(),
        AGGREGATE_CALLS,
        "removing both validation prerequisites must invoke the wrapper"
    );
    assert!(
        !prechecks.exists(),
        "other prerequisite barriers remain intact"
    );
}
