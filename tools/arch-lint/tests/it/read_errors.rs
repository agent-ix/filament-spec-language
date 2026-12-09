// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1067: `arch-lint read-errors` over fixture sources and this workspace.

use std::{fs, path::Path, process::Command};

use arch_lint::layering::Policy;
use arch_lint::read_errors::{judge, scan, Member, Rules, Scan};
use ix_trace_rs::trace;

const RULES: Rules<'static> = Rules {
    shape_packages: &["subject"],
    shared: ("src/lib.rs", "LocatedReason"),
    read_errors: &[("OutcomeReadError", "src/lib.rs")],
};

/// The listed type, so a fixture defines what the rules name.
const DEFINES: &str = "pub enum OutcomeReadError { A, B(u8) }\n";

fn policy(layer: &str) -> Policy {
    Policy::parse(&format!(
        "version = 1\nexternal = []\ngoverned_prefixes = []\n[[packages]]\nname = \"subject\"\n\
         layer = \"{layer}\"\ncore = false\nnormal = []\ndev = []\nbuild = []\n"
    ))
    .unwrap()
}

fn write(root: &Path, path: &str, contents: &str) {
    let path = root.join(path);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, contents).unwrap();
}

fn scan_in(layer: &str, name: &str, library: &str) -> arch_lint::error::Result<Scan> {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "src/lib.rs", &format!("{DEFINES}{library}"));
    let member = Member {
        name: name.to_owned(),
        roots: vec![dir.path().join("src/lib.rs")],
    };
    scan(dir.path(), &policy(layer), &[member], &RULES)
}

fn scanned(library: &str) -> Scan {
    scan_in("F", "subject", library).unwrap()
}

fn shapes(library: &str) -> Vec<String> {
    scanned(library)
        .shapes
        .iter()
        .map(|shape| shape.item.clone())
        .collect()
}

fn catch_alls(library: &str) -> usize {
    scanned(library).catch_alls.len()
}

#[test]
#[trace("TC-3306", "FR-1067-AC-2")]
fn a_location_and_a_reason_is_a_site_however_it_is_spelled() {
    assert_eq!(
        shapes("pub struct R { pub member: String, pub reason: String }"),
        ["R"]
    );
    assert_eq!(
        shapes("pub struct R { reason: &'static str, pointer: &'static str }"),
        ["R"]
    );
    assert_eq!(
        shapes("pub enum E { Other, Bad { path: String, message: Box<str> } }"),
        ["E::Bad"]
    );
}

#[test]
#[trace("TC-3306", "FR-1067-AC-2")]
fn other_shapes_and_the_shared_type_are_not_sites() {
    for source in [
        "pub enum E { Bad(LocatedReason) }",
        "pub enum E { Bad { at: String, reason: String, extra: u8 } }",
        "pub struct R { member: String, reason: u8 }",
        "pub struct R { reason: String }",
        // Known limits of rule 1 (FR-1067): a tuple of two strings and a
        // `Cow<str>` or `Rc<str>` field are not reported.
        "pub struct R(String, String);",
        "pub struct R { member: Cow<'static, str>, reason: String }",
        "pub struct R { member: Rc<str>, reason: String }",
        "pub struct LocatedReason { at: String, reason: String }",
        "#[cfg(test)] mod tests { pub struct R { member: String, reason: String } }",
        "#[cfg(test)] pub enum E { Bad { member: String, reason: String } }",
    ] {
        assert!(shapes(source).is_empty(), "{source}");
    }
    assert!(scan_in(
        "F",
        "elsewhere",
        "pub struct R { member: String, reason: String }"
    )
    .is_err_and(|error| error.to_string().contains("no layering policy")));
}

#[test]
#[trace("TC-3306", "FR-1067-AC-3")]
fn a_site_outside_the_baseline_and_a_stale_entry_each_fail() {
    let found = scanned("pub struct R { member: String, reason: String }");
    let origin = |rows: &[&str]| -> (String, u64) {
        let text: String = rows.iter().map(|row| format!("origin\t{row}\n")).collect();
        let pin = arch_lint::read_errors::origin_fingerprint(&text);
        (text, pin)
    };
    let (text, pin) = origin(&["src/lib.rs\tR", "src/lib.rs\tGone"]);
    let active = |rows: &[&str]| -> String {
        let mut all = format!("# a comment\n\n{text}");
        for row in rows {
            all.push_str(&format!("baseline\t{row}\n"));
        }
        all
    };
    assert!(judge(&found, &active(&["src/lib.rs\tR"]), pin).passed());
    let missing = judge(&found, &active(&[]), pin);
    assert_eq!(missing.new_shapes.len(), 1);
    assert!(!missing.passed());
    let stale = judge(&found, &active(&["src/lib.rs\tR", "src/lib.rs\tGone"]), pin);
    assert_eq!(stale.stale, ["src/lib.rs\tGone"]);
    assert!(!stale.passed());
    // An allowance added after the origin was pinned fails, even though a
    // site matches it.
    let grown = judge(&found, &active(&["src/lib.rs\tR", "src/lib.rs\tNew"]), pin);
    assert_eq!(grown.grown, ["src/lib.rs\tNew"]);
    assert!(!grown.passed());
    // Editing the origin section fails against its pin.
    let (edited, _) = origin(&["src/lib.rs\tR", "src/lib.rs\tGone", "src/lib.rs\tNew"]);
    let changed = judge(&found, &format!("{edited}baseline\tsrc/lib.rs\tR\n"), pin);
    assert!(changed.origin_changed.is_some());
    assert!(!changed.passed());
}

#[test]
#[trace("TC-3306", "FR-1067-AC-4")]
fn each_catch_all_arm_over_a_read_error_is_reported() {
    for body in [
        "match e { OutcomeReadError::A => 1, _ => 2 }",
        "match e { OutcomeReadError::A => 1, other => f(other) }",
        "match e { Err(OutcomeReadError::A) => 1, Err(_) => 2, Ok(_) => 3 }",
        "match e { Err(OutcomeReadError::A) => 1, Err(error) => 2, Ok(_) => 3 }",
        "match e { OutcomeReadError::A | _ => 1 }",
        "match e { OutcomeReadError::B(0) => 1, error => 2 }",
        "match e { Wrapper::Inner(OutcomeReadError::A) => 1, _ => 2 }",
        "match e { crate::OutcomeReadError::A => 1, _ => 2 }",
    ] {
        assert_eq!(
            catch_alls(&format!("fn f(e: u8) {{ {body} }}")),
            1,
            "{body}"
        );
    }
}

#[test]
#[trace("TC-3306", "FR-1067-AC-4")]
fn a_catch_all_in_the_impl_of_a_read_error_is_found_through_self() {
    let mapping = |arm: &str| {
        format!(
            "impl OutcomeReadError {{ fn label(&self) -> u8 {{ match self {{ Self::A => 1, {arm} }} }} }}"
        )
    };
    assert_eq!(catch_alls(&mapping("_ => 2")), 1);
    assert_eq!(catch_alls(&mapping("Self::B(_) => 2")), 0);
    // `Self` of another type names no read error.
    assert_eq!(
        catch_alls("impl Other { fn f(&self) -> u8 { match self { Self::A => 1, _ => 2 } } }"),
        0
    );
}

#[test]
#[trace("TC-3306", "FR-1067-AC-4")]
fn a_catch_all_is_found_when_the_variants_are_glob_imported() {
    let source = "use self::OutcomeReadError::*;\n\
                  fn f(e: u8) { match e { A => 1, _ => 2 }; }";
    assert_eq!(catch_alls(source), 1);
    let exhaustive = "use self::OutcomeReadError::*;\n\
                      fn f(e: u8) { match e { A => 1, B(_) => 2 }; }";
    assert_eq!(catch_alls(exhaustive), 0);
    // Without the glob a bare name is no mention.
    assert_eq!(catch_alls("fn f(e: u8) { match e { A => 1, _ => 2 }; }"), 0);
}

#[test]
#[trace("TC-3306", "FR-1067-AC-4")]
fn a_read_error_is_found_through_a_renamed_import() {
    let source = "use self::OutcomeReadError as Read;\n\
                  fn f(e: u8) { match e { Read::A => 1, _ => 2 }; }";
    assert_eq!(catch_alls(source), 1);
}

#[test]
#[trace("TC-3306", "FR-1067-AC-4")]
fn exhaustive_forwarding_guarded_and_foreign_matches_are_accepted() {
    for body in [
        "match e { OutcomeReadError::A => 1, OutcomeReadError::B(_) => 2 }",
        "match e { OutcomeReadError::A => 1, other => other }",
        "match e { OutcomeReadError::A => 1, error => Wrapper::Outcome(error) }",
        "match e { OutcomeReadError::A => 1, _ if flag => 2, OutcomeReadError::B(_) => 3 }",
        "match e { filament_canonical::ReadError::Limit(_) => 1, _ => 2 }",
        "match e { ReadError::Limit(_) => 1, _ => 2 }",
        "match e { TaskProductWireError => 1, _ => 2 }",
        "match e { ClockWireError::Gap => 1, _ => 2 }",
        "match e { 0 => 1, _ => 2 }",
    ] {
        assert_eq!(
            catch_alls(&format!("fn f(e: u8) {{ {body} }}")),
            0,
            "{body}"
        );
    }
}

#[test]
#[trace("TC-3306", "FR-1067-AC-4")]
fn a_catch_all_in_test_only_code_is_accepted() {
    for source in [
        "#[test] fn f(e: u8) { match e { OutcomeReadError::A => 1, _ => 2 }; }",
        "#[cfg(test)] mod tests { fn f(e: u8) { match e { OutcomeReadError::A => 1, _ => 2 }; } }",
        "#[cfg(test)] fn f(e: u8) { match e { OutcomeReadError::A => 1, _ => 2 }; }",
    ] {
        assert_eq!(catch_alls(source), 0, "{source}");
    }
}

#[test]
#[trace("TC-3306", "FR-1067-AC-4")]
fn catch_alls_in_nested_modules_are_reported_where_they_are() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "src/lib.rs", &format!("{DEFINES}mod child;"));
    write(
        dir.path(),
        "src/child.rs",
        "\nfn f(e: u8) { match e { OutcomeReadError::A => 1, _ => 2 }; }",
    );
    let member = Member {
        name: "subject".to_owned(),
        roots: vec![dir.path().join("src/lib.rs")],
    };
    let found = scan(dir.path(), &policy("F"), &[member], &RULES).unwrap();
    let at: Vec<_> = found
        .catch_alls
        .iter()
        .map(|found| (found.file.as_str(), found.line))
        .collect();
    assert_eq!(at, [("src/child.rs", 2)]);
}

#[test]
#[trace("TC-3306", "FR-1067-AC-5")]
fn a_broken_input_fails_the_scan_without_a_clean_result() {
    assert!(scan_in("F", "subject", "fn f( {").is_err());
    assert!(scan_in("F", "subject", "mod missing;").is_err());
    assert!(scan_in("nowhere", "subject", "").is_err());
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "src/lib.rs", "pub struct Other;");
    let member = Member {
        name: "subject".to_owned(),
        roots: vec![dir.path().join("src/lib.rs")],
    };
    let error = scan(dir.path(), &policy("F"), &[member], &RULES).unwrap_err();
    assert!(error.to_string().contains("OutcomeReadError"), "{error}");
    let member = Member {
        name: "subject".to_owned(),
        roots: Vec::new(),
    };
    assert!(scan(dir.path(), &policy("F"), &[member], &RULES).is_err());
    let member = Member {
        name: "subject".to_owned(),
        roots: vec![dir.path().join("src/gone.rs")],
    };
    assert!(scan(dir.path(), &policy("F"), &[member], &RULES).is_err());
}

#[test]
#[trace("TC-3306", "FR-1067-AC-1")]
fn this_workspace_passes_its_baseline() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let output = Command::new(env!("CARGO_BIN_EXE_arch-lint"))
        .args(["read-errors", "--fsl"])
        .arg(&root)
        .output()
        .unwrap();
    let report = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success(),
        "{report}{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(report.contains("PASS"), "{report}");
}
