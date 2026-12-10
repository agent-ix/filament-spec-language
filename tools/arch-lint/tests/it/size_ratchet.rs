// SPDX-License-Identifier: AGPL-3.0-or-later
//! NFR-146: the size ratchet over another repository's root and baseline.

use std::{fs, path::Path, process::Command};

use arch_lint::size_ratchet::{baseline_snapshot, BaselineSnapshot};
use ix_trace_rs::trace;

fn write(root: &Path, path: &str, contents: &str) {
    let path = root.join(path);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, contents).unwrap();
}

fn function_source(lines: usize) -> String {
    format!(
        "fn measured() {{\n{}}}\n",
        "    let value = 0;\n".repeat(lines - 2)
    )
}

fn run(root: &Path, origin: &str, active: &str) -> (Option<i32>, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_arch-lint"))
        .args(["size-ratchet", "--root"])
        .arg(root)
        .arg("--baseline")
        .arg(root.join("size.baseline"))
        .args(["--origin-fingerprint", origin])
        .args(["--active-fingerprint", active])
        .output()
        .unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    (output.status.code(), text)
}

#[trace("NFR-146-AC-1", "NFR-146-AC-4")]
#[test]
fn another_root_is_held_to_its_own_pinned_baseline() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(root, "Cargo.toml", "[workspace]\nmembers = [\"sample\"]\n");
    write(
        root,
        "sample/Cargo.toml",
        "[package]\nname = \"sample\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write(root, "sample/src/lib.rs", &function_source(301));
    let BaselineSnapshot {
        contents,
        origin_fingerprint,
        active_fingerprint,
    } = baseline_snapshot(root).unwrap();
    write(root, "size.baseline", &contents);
    let origin = origin_fingerprint.to_string();
    let active = format!("{active_fingerprint:#018x}");

    let (code, text) = run(root, &origin, &active);
    assert_eq!(code, Some(0), "{text}");
    assert!(text.contains("1 source files checked"), "{text}");

    write(root, "sample/src/lib.rs", &function_source(302));
    let (code, text) = run(root, &origin, &active);
    assert_eq!(code, Some(1), "{text}");
    assert!(text.contains("grew to 302 lines"), "{text}");

    write(root, "size.baseline", &contents.replace("\t301", "\t302"));
    let (code, text) = run(root, &origin, &active);
    assert_eq!(code, Some(1), "{text}");
    assert!(text.contains("origin inventory changed"), "{text}");

    // Only the active section differs from its pinned fingerprint.
    let row = "sample/src/lib.rs\tmeasured#1\t";
    write(
        root,
        "size.baseline",
        &contents.replace(
            &format!("baseline\tfunction\t{row}301"),
            &format!("baseline\tfunction\t{row}302"),
        ),
    );
    let (code, text) = run(root, &origin, &active);
    assert_eq!(code, Some(1), "{text}");
    assert!(text.contains("active baseline changed"), "{text}");

    // A second over-limit function that no baseline row names.
    write(root, "size.baseline", &contents);
    write(
        root,
        "sample/src/lib.rs",
        &format!(
            "{}{}",
            function_source(301),
            function_source(301).replace("measured", "added")
        ),
    );
    let (code, text) = run(root, &origin, &active);
    assert_eq!(code, Some(1), "{text}");
    assert!(
        text.contains("added#1: 301 lines exceeds 300; new size violation"),
        "{text}"
    );
}
