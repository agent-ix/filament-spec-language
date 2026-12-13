// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1066: `arch-lint string-errors` over fixture sources and this workspace.

use std::{fs, path::Path, process::Command};

use arch_lint::layering::Policy;
use arch_lint::string_errors::{scan, Scan, WorkspacePackage};
use ix_trace_rs::trace;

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

/// Scan a package named `name` in `layer` whose library is `library`.
fn scan_as(name: &str, layer: &str, library: &str) -> arch_lint::error::Result<Scan> {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "src/lib.rs", library);
    let member = WorkspacePackage {
        name: name.to_owned(),
        roots: vec![dir.path().join("src/lib.rs")],
    };
    scan(dir.path(), &policy(layer), &[member])
}

fn findings(library: &str) -> Vec<(String, usize)> {
    scan_as("subject", "F", library)
        .unwrap()
        .findings
        .into_iter()
        .map(|finding| (finding.file, finding.line))
        .collect()
}

#[test]
#[trace("TC-3305", "FR-1066-AC-2")]
fn each_string_typed_error_is_reported_at_its_line() {
    for source in [
        "fn f() -> Result<(), String> {}",
        "fn f() -> Result<(), &'static str> {}",
        "fn f() -> Result<(), Box<str>> {}",
        "fn f() -> Result<(), std::borrow::Cow<'static, str>> {}",
        "fn f() -> Result<(), (u8, String)> {}",
        "fn f() -> Result<(), Option<String>> {}",
        "use std::string::String as Text; fn f() -> Result<(), Text> {}",
        "type Text = String; fn f() -> Result<(), Text> {}",
        "type Fixed<T> = Result<T, String>; fn f() -> Fixed<u8> {}",
        "type Flipped<E, T> = Result<T, E>; fn f() -> Flipped<String, u8> {}",
        "impl TryFrom<u8> for S { type Error = &'static str; }",
        "impl std::str::FromStr for S { type Err = String; }",
        "fn f(g: &dyn Fn() -> Result<(), String>) {}",
        "fn f() { let _ = it.collect::<Result<Vec<u8>, String>>(); }",
        "#[cfg(not(test))] fn f() -> Result<(), String> {}",
    ] {
        // An alias that fixes a string is reported where it is declared and
        // where it is used.
        let mut found = findings(source);
        found.dedup();
        assert_eq!(found, [("src/lib.rs".to_owned(), 1)], "{source}");
    }
}

#[test]
#[trace("TC-3305", "FR-1066-AC-2")]
fn string_errors_in_nested_modules_are_reported_where_they_are() {
    const BAD: &str = "\nfn f() -> Result<(), String> {}";
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "src/lib.rs",
        "mod child;\n#[path = \"elsewhere/moved.rs\"] mod moved;\nmod inline {\n    \
         fn f() -> Result<(), String> {}\n    mod deeper;\n}",
    );
    write(dir.path(), "src/child.rs", BAD);
    write(dir.path(), "src/elsewhere/moved.rs", BAD);
    write(dir.path(), "src/inline/deeper.rs", BAD);
    let member = WorkspacePackage {
        name: "subject".to_owned(),
        roots: vec![dir.path().join("src/lib.rs")],
    };
    let found: Vec<_> = scan(dir.path(), &policy("F"), &[member])
        .unwrap()
        .findings
        .into_iter()
        .map(|finding| (finding.file, finding.line))
        .collect();
    let expected = [
        ("src/child.rs", 2),
        ("src/elsewhere/moved.rs", 2),
        ("src/inline/deeper.rs", 2),
        ("src/lib.rs", 4),
    ]
    .map(|(file, line)| (file.to_owned(), line));
    assert_eq!(found, expected);
}

#[test]
#[trace("TC-3305", "FR-1066-AC-3")]
fn a_type_past_the_alias_limit_fails_the_scan() {
    let chain = |length: usize| {
        let mut source: String = (0..length)
            .map(|index| format!("type A{index} = A{};\n", index + 1))
            .collect();
        source.push_str(&format!(
            "type A{length} = String;\nfn f() -> Result<(), A0> {{}}\n"
        ));
        source
    };
    assert!(!findings(&chain(8)).is_empty());
    assert!(scan_as("subject", "F", &chain(70)).is_err());
}

#[test]
#[trace("TC-3305", "FR-1066-AC-3")]
fn a_module_qualified_alias_does_not_expand_itself_forever() {
    let source = "mod vocabulary { pub struct ZoneCertificate<O, Z = ()>(O, Z); }\n\
                  type ZoneCertificate<O, Z = ()> = vocabulary::ZoneCertificate<O, Z>;\n\
                  fn f() -> Result<(), ZoneCertificate<u8>> { todo!() }\n";
    assert_eq!(findings(source), []);
}

#[test]
#[trace("TC-3305", "FR-1066-AC-2")]
fn nested_generic_alias_substitutions_are_not_mistaken_for_a_cycle() {
    let source = "type Id<T> = T;\nfn f() -> Result<(), Id<Id<String>>> { todo!() }\n";
    assert_eq!(findings(source), [("src/lib.rs".to_owned(), 2)]);
}

#[test]
#[trace("TC-3305", "FR-1066-AC-2")]
fn other_uses_of_a_string_are_accepted() {
    for source in [
        "fn f() -> Result<String, Refusal> {}",
        "struct Refusal(String); fn f() -> Result<(), Refusal> {}",
        "struct Named<T>(T); type Wrapped<E> = Result<(), Named<E>>; fn f() -> Wrapped<String> {}",
        "fn f() -> std::fmt::Result {}",
        "// Result<(), String>\nfn f() { let _ = \"Result<(), String>\"; }",
        "#[test] fn f() -> Result<(), String> {}",
        "#[cfg(test)] mod tests { fn f() -> Result<(), String> {} }",
        "#[cfg(feature = \"test-support\")] pub fn f() -> Result<(), String> {}",
        "#[cfg(all(unix, test))] mod missing;",
    ] {
        assert_eq!(findings(source), [], "{source}");
    }
}

#[test]
#[trace("TC-3305", "FR-1066-AC-2")]
fn packages_outside_production_are_not_read() {
    for layer in ["repository-tool", "acceptance-support", "test-support"] {
        let dir = tempfile::tempdir().unwrap();
        write(dir.path(), "tool.rs", "fn f() -> Result<(), String> {}");
        write(dir.path(), "src/lib.rs", "");
        let two = Policy::parse(&format!(
            "version = 1\nexternal = []\ngoverned_prefixes = []\n\
             [[packages]]\nname = \"subject\"\nlayer = \"F\"\ncore = false\nnormal = []\n\
             dev = []\nbuild = []\n\
             [[packages]]\nname = \"tool\"\nlayer = \"{layer}\"\ncore = false\nnormal = []\n\
             dev = []\nbuild = []\n"
        ))
        .unwrap();
        let member = |name: &str, root: &str| WorkspacePackage {
            name: name.to_owned(),
            roots: vec![dir.path().join(root)],
        };
        let members = [member("subject", "src/lib.rs"), member("tool", "tool.rs")];
        let scanned = scan(dir.path(), &two, &members).unwrap();
        assert_eq!(scanned.packages, ["subject"]);
        assert_eq!(scanned.findings, []);
    }
}

#[test]
#[trace("TC-3305", "FR-1066-AC-3")]
fn an_incomplete_scan_fails() {
    for (name, layer, library) in [
        ("subject", "F", "fn broken("),
        ("subject", "F", "mod missing;"),
        ("subject", "F", "#[path = \"absent.rs\"] mod moved;"),
        ("unlisted", "F", ""),
        ("subject", "unheard-of", ""),
        ("subject", "repository-tool", ""),
    ] {
        assert!(
            scan_as(name, layer, library).is_err(),
            "{name} {layer} {library}"
        );
    }
    let dir = tempfile::tempdir().unwrap();
    let unreadable = WorkspacePackage {
        name: "subject".to_owned(),
        roots: vec![dir.path().join("src/lib.rs")],
    };
    assert!(scan(dir.path(), &policy("F"), &[unreadable]).is_err());
}

fn run(root: &Path) -> (Option<i32>, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_arch-lint"))
        .args(["string-errors", "--fsl"])
        .arg(root)
        .output()
        .unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    (output.status.code(), text)
}

#[test]
#[trace("TC-3305", "FR-1066-AC-2")]
fn the_command_reads_library_targets_and_not_test_targets() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(
        root,
        "Cargo.toml",
        "[package]\nname = \"subject\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[workspace]\n",
    );
    write(
        root,
        "spec/architecture/layering.toml",
        "version = 1\nexternal = []\ngoverned_prefixes = []\n[[packages]]\nname = \"subject\"\n\
         layer = \"F\"\ncore = false\nnormal = []\ndev = []\nbuild = []\n",
    );
    for target in ["tests/t.rs", "benches/b.rs", "examples/e.rs"] {
        write(root, target, "fn main() -> Result<(), String> { Ok(()) }");
    }
    write(root, "src/lib.rs", "");
    let (code, text) = run(root);
    assert_eq!(code, Some(0), "{text}");

    write(root, "src/lib.rs", "pub fn f() -> Result<(), String> {}");
    let (code, text) = run(root);
    assert_eq!(code, Some(1), "{text}");
    assert!(
        text.contains("src/lib.rs:1: string error type in `Result < () , String >`"),
        "{text}"
    );

    write(root, "src/lib.rs", "mod missing;");
    let (code, text) = run(root);
    assert!(code.is_some_and(|code| code > 1), "{text}");
}

#[test]
#[trace("TC-3305", "FR-1066-AC-1")]
fn this_workspace_has_no_string_typed_error() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let policy = fs::read_to_string(root.join("spec/architecture/layering.toml")).unwrap();
    let policy: toml::Value = toml::from_str(&policy).unwrap();
    let other = ["repository-tool", "acceptance-support", "test-support"];
    let production = policy["packages"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|row| !other.contains(&row["layer"].as_str().unwrap()))
        .count();
    let (code, text) = run(&root);
    assert_eq!(code, Some(0), "{text}");
    assert!(
        text.contains(&format!("{production} production packages")),
        "{text}"
    );
    assert!(text.contains("PASS"), "{text}");
}
