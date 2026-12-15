// SPDX-License-Identifier: AGPL-3.0-or-later
//! Workspace-wide limit on the size of an integration test binary, and the
//! reason every root-crate test module has for being there (NFR-145).
//!
//! The targets come from `cargo metadata`. Each integration test target is
//! walked from its crate root through every `mod x;` declaration and every
//! `#[path = "..."]` attribute with `syn`, and the lines of all distinct
//! `.rs` files reached are summed. A file counts whatever `cfg` gates its
//! `mod` line, so the total is the conservative upper bound over every
//! feature set. There are no exceptions.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::process::Command;

use ix_trace_rs::implements;

/// Largest permitted integration test binary, in lines.
pub const MAX_BINARY_LINES: usize = 60_000;

/// The workspace-relative file holding each root test module's reason.
pub const ROOT_MODULE_REASONS: &str = "tools/arch-lint/root-test-modules.txt";

/// The reason categories a root test module may give.
const CATEGORIES: [&str; 5] = [
    "root-surface",
    "repo-wide",
    "cross-crate",
    "dev-cycle",
    "feature-gated",
];

/// One integration test target and the files its module tree reaches.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Binary {
    /// Package name.
    pub package: String,
    /// Target name.
    pub target: String,
    /// Workspace-relative crate root.
    pub root: String,
    /// Total lines of every distinct file in the module tree.
    pub lines: usize,
    /// Number of distinct files in the module tree.
    pub files: usize,
    /// Names of the modules declared directly in the crate root that hold a
    /// test, for the root package only.
    pub top_modules: Vec<String>,
    /// Workspace-relative path of every distinct file in the module tree.
    pub paths: Vec<String>,
    /// Whether the package is the workspace root package.
    pub in_root_package: bool,
}

/// Measure every integration test binary of the workspace at `workspace_root`.
pub fn measure(workspace_root: &Path) -> Result<Vec<Binary>, String> {
    let metadata = cargo_metadata(workspace_root)?;
    let root = workspace_root
        .canonicalize()
        .map_err(|error| format!("io: {error} ({})", workspace_root.display()))?;
    let mut binaries = Vec::new();
    for package in metadata["packages"].as_array().into_iter().flatten() {
        let name = package["name"].as_str().unwrap_or_default();
        let manifest = Path::new(package["manifest_path"].as_str().unwrap_or_default());
        let in_root_package = manifest.parent() == Some(root.as_path());
        for target in package["targets"].as_array().into_iter().flatten() {
            let is_test = target["kind"]
                .as_array()
                .into_iter()
                .flatten()
                .any(|kind| kind == "test");
            if !is_test {
                continue;
            }
            let src = Path::new(target["src_path"].as_str().unwrap_or_default());
            let walked = walk_binary(src)?;
            binaries.push(Binary {
                package: name.to_owned(),
                target: target["name"].as_str().unwrap_or_default().to_owned(),
                root: display(&root, src),
                lines: walked.lines,
                files: walked.files,
                paths: {
                    let mut paths: Vec<String> = walked
                        .paths
                        .iter()
                        .map(|path| display(&root, path))
                        .collect();
                    paths.sort();
                    paths
                },
                top_modules: if in_root_package {
                    modules_with_tests(&walked)?
                } else {
                    Vec::new()
                },
                in_root_package,
            });
        }
    }
    binaries.sort_by(|a, b| (&a.package, &a.target).cmp(&(&b.package, &b.target)));
    Ok(binaries)
}

/// Check the size limit and the root-module reasons for the workspace at
/// `workspace_root`, reading the reasons from [`ROOT_MODULE_REASONS`].
#[implements("NFR-145-AC-1")]
#[implements("NFR-145-AC-2")]
pub fn run(workspace_root: &Path) -> Result<String, String> {
    let reasons_path = workspace_root.join(ROOT_MODULE_REASONS);
    let reasons = fs::read_to_string(&reasons_path)
        .map_err(|error| format!("io: {error} ({})", reasons_path.display()))?;
    check(&measure(workspace_root)?, &reasons)
}

/// Check measured binaries against the limit and the root-module reasons.
pub fn check(binaries: &[Binary], reasons: &str) -> Result<String, String> {
    let mut report = format!(
        "test-binary-size: {} integration test binaries checked (limit {MAX_BINARY_LINES})\n",
        binaries.len()
    );
    let mut problems = Vec::new();
    for binary in binaries {
        if binary.lines > MAX_BINARY_LINES {
            problems.push(format!(
                "test-binary-size: {}::{} ({}) has {} lines over {} files, limit {MAX_BINARY_LINES}",
                binary.package, binary.target, binary.root, binary.lines, binary.files
            ));
        }
    }
    problems.extend(check_reasons(binaries, reasons));
    if problems.is_empty() {
        return Ok(report);
    }
    for problem in &problems {
        let _ = writeln!(report, "{problem}");
    }
    Err(report)
}

fn check_reasons(binaries: &[Binary], reasons: &str) -> Vec<String> {
    let mut problems = Vec::new();
    let mut listed = BTreeMap::new();
    for (index, line) in reasons.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let number = index + 1;
        let Some((key, reason)) = line.split_once('\t') else {
            problems.push(format!(
                "test-binary-size: {ROOT_MODULE_REASONS}:{number}: expected `target::module<TAB>category: reason`"
            ));
            continue;
        };
        let category = reason.split(':').next().unwrap_or_default().trim();
        let text = reason.split_once(':').map_or("", |(_, text)| text.trim());
        if !CATEGORIES.contains(&category) || text.is_empty() {
            problems.push(format!(
                "test-binary-size: {ROOT_MODULE_REASONS}:{number}: `{key}` needs a reason `category: text` with category one of {CATEGORIES:?}"
            ));
        }
        if category == "feature-gated" && !key.starts_with("it_handoff::") {
            problems.push(format!(
                "test-binary-size: {ROOT_MODULE_REASONS}:{number}: `{key}` is not feature gated"
            ));
        }
        if listed.insert(key.to_owned(), number).is_some() {
            problems.push(format!(
                "test-binary-size: {ROOT_MODULE_REASONS}:{number}: `{key}` is listed twice"
            ));
        }
    }
    let mut present = BTreeSet::new();
    for binary in binaries.iter().filter(|binary| binary.in_root_package) {
        for module in &binary.top_modules {
            present.insert(format!("{}::{module}", binary.target));
        }
    }
    for key in &present {
        if !listed.contains_key(key) {
            problems.push(format!(
                "test-binary-size: root test module `{key}` has no reason in {ROOT_MODULE_REASONS}; move the test to its owning crate or give the reason"
            ));
        }
    }
    for key in listed.keys() {
        if !present.contains(key) {
            problems.push(format!(
                "test-binary-size: {ROOT_MODULE_REASONS} lists `{key}`, which is not a root test module"
            ));
        }
    }
    problems
}

struct Walked {
    lines: usize,
    files: usize,
    paths: Vec<PathBuf>,
    sources: Vec<String>,
    /// The modules declared directly in the crate root, with their files.
    top_modules: Vec<(String, PathBuf, PathBuf)>,
}

fn walk_binary(root_file: &Path) -> Result<Walked, String> {
    let root_dir = root_file
        .parent()
        .ok_or_else(|| format!("test-binary-size: no directory for {}", root_file.display()))?;
    walk_from(root_file, root_dir, true)
}

#[implements("NFR-145-AC-1")]
fn walk_from(root_file: &Path, root_dir: &Path, collect_top: bool) -> Result<Walked, String> {
    let mut seen = BTreeSet::new();
    let mut lines = 0_usize;
    let mut sources = Vec::new();
    let mut paths = Vec::new();
    let mut top_modules = Vec::new();
    let mut stack = vec![(root_file.to_path_buf(), root_dir.to_path_buf(), collect_top)];
    while let Some((file, child_dir, is_root)) = stack.pop() {
        let canonical = file
            .canonicalize()
            .map_err(|error| format!("io: {error} ({})", file.display()))?;
        if !seen.insert(canonical) {
            continue;
        }
        let source = fs::read_to_string(&file)
            .map_err(|error| format!("io: {error} ({})", file.display()))?;
        lines += source.lines().count();
        let parsed = syn::parse_file(&source)
            .map_err(|error| format!("source-parse: {error} ({})", file.display()))?;
        let mut declared = Vec::new();
        collect_mods(&parsed.items, &mut Vec::new(), &mut declared);
        sources.push(source);
        paths.push(file.clone());
        for module in declared {
            let Some(target) = resolve(&file, &child_dir, &module)? else {
                continue;
            };
            if is_root && module.depth == 0 {
                top_modules.push((
                    module.name.clone(),
                    target.file.clone(),
                    target.child_dir.clone(),
                ));
            }
            stack.push((target.file, target.child_dir, false));
        }
    }
    Ok(Walked {
        lines,
        files: seen.len(),
        paths,
        sources,
        top_modules,
    })
}

/// Whether `source` declares a test: an attribute whose path ends in `test`
/// (`#[test]`, `#[tokio::test]`) or a `proptest!` invocation. Comments and
/// strings that mention the attribute do not count.
fn declares_tests(source: &str) -> bool {
    use syn::visit::Visit;

    #[derive(Default)]
    struct Finder {
        found: bool,
    }
    impl<'ast> Visit<'ast> for Finder {
        fn visit_attribute(&mut self, attribute: &'ast syn::Attribute) {
            if attribute
                .path()
                .segments
                .last()
                .is_some_and(|segment| segment.ident == "test")
            {
                self.found = true;
            }
        }
        fn visit_macro(&mut self, mac: &'ast syn::Macro) {
            if mac
                .path
                .segments
                .last()
                .is_some_and(|segment| segment.ident == "proptest")
            {
                self.found = true;
            }
            syn::visit::visit_macro(self, mac);
        }
    }

    let Ok(file) = syn::parse_file(source) else {
        return source.contains("#[test]");
    };
    let mut finder = Finder::default();
    finder.visit_file(&file);
    finder.found
}

/// The root modules that hold a test: a module of shared helpers needs no
/// reason, because it adds no test to the binary.
fn modules_with_tests(walked: &Walked) -> Result<Vec<String>, String> {
    let mut names = Vec::new();
    for (name, file, child_dir) in &walked.top_modules {
        if walk_from(file, child_dir, false)?
            .sources
            .iter()
            .any(|source| declares_tests(source))
        {
            names.push(name.clone());
        }
    }
    names.sort();
    names.dedup();
    Ok(names)
}

#[derive(Clone)]
enum Inline {
    Name(String),
    Path(String),
}

struct Declared {
    name: String,
    path_attr: Option<String>,
    /// Inline modules between the file and the declaration: each is its name
    /// or, when it carries `#[path]`, the directory that attribute names.
    inline: Vec<Inline>,
    depth: usize,
}

#[implements("NFR-145-AC-1")]
fn collect_mods(items: &[syn::Item], inline: &mut Vec<Inline>, out: &mut Vec<Declared>) {
    for item in items {
        let syn::Item::Mod(module) = item else {
            continue;
        };
        match &module.content {
            Some((_, nested)) => {
                inline.push(match path_attribute(&module.attrs) {
                    Some(path) => Inline::Path(path),
                    None => Inline::Name(module.ident.to_string()),
                });
                collect_mods(nested, inline, out);
                inline.pop();
            }
            None => out.push(Declared {
                name: module.ident.to_string(),
                path_attr: path_attribute(&module.attrs),
                inline: inline.iter().map(Inline::clone).collect(),
                depth: inline.len(),
            }),
        }
    }
}

fn path_attribute(attrs: &[syn::Attribute]) -> Option<String> {
    attrs.iter().find_map(|attr| {
        if !attr.path().is_ident("path") {
            return None;
        }
        match &attr.meta {
            syn::Meta::NameValue(syn::MetaNameValue {
                value:
                    syn::Expr::Lit(syn::ExprLit {
                        lit: syn::Lit::Str(text),
                        ..
                    }),
                ..
            }) => Some(text.value()),
            _ => None,
        }
    })
}

struct Resolved {
    file: PathBuf,
    child_dir: PathBuf,
}

/// Resolve a `mod name;` declared in `file`. `dir` is the directory in which
/// `file`'s own children live: the file's directory for a crate root or
/// `mod.rs`, and `<dir>/<stem>` otherwise.
fn resolve(file: &Path, dir: &Path, module: &Declared) -> Result<Option<Resolved>, String> {
    let mut base = dir.to_path_buf();
    for (index, segment) in module.inline.iter().enumerate() {
        match segment {
            Inline::Name(name) => base.push(name),
            // A `#[path]` on an outermost inline module is relative to the
            // directory of the file that holds it.
            Inline::Path(path) => {
                let anchor = if index == 0 {
                    file.parent().unwrap_or(dir).to_path_buf()
                } else {
                    base
                };
                base = normalize(&anchor.join(path));
            }
        }
    }
    if let Some(attr) = &module.path_attr {
        // A `#[path]` outside an inline block is relative to the directory of
        // the file that holds it; inside one it follows the inline names.
        let anchor = if module.inline.is_empty() {
            file.parent().unwrap_or(dir).to_path_buf()
        } else {
            base
        };
        let target = normalize(&anchor.join(attr));
        if !target.is_file() {
            return Err(format!(
                "test-binary-size: `#[path = {attr:?}]` in {} names no file",
                file.display()
            ));
        }
        // rustc treats a file named by `#[path]` as owning its directory.
        let child_dir = target.parent().unwrap_or(Path::new("")).to_path_buf();
        return Ok(Some(Resolved {
            file: target,
            child_dir,
        }));
    }
    let flat = base.join(format!("{}.rs", module.name));
    let nested = base.join(&module.name).join("mod.rs");
    if flat.is_file() {
        let child_dir = base.join(&module.name);
        return Ok(Some(Resolved {
            file: flat,
            child_dir,
        }));
    }
    if nested.is_file() {
        let child_dir = base.join(&module.name);
        return Ok(Some(Resolved {
            file: nested,
            child_dir,
        }));
    }
    Err(format!(
        "test-binary-size: module `{}` declared in {} has no file at {} or {}",
        module.name,
        file.display(),
        flat.display(),
        nested.display()
    ))
}

fn normalize(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for component in path.components() {
        match component {
            Component::ParentDir => {
                out.pop();
            }
            Component::CurDir => {}
            other => out.push(other.as_os_str()),
        }
    }
    out
}

fn display(root: &Path, path: &Path) -> String {
    path.strip_prefix(root)
        .unwrap_or(path)
        .display()
        .to_string()
}

fn cargo_metadata(workspace_root: &Path) -> Result<serde_json::Value, String> {
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let output = Command::new(cargo)
        .args([
            "metadata",
            "--format-version",
            "1",
            "--no-deps",
            "--offline",
        ])
        .current_dir(workspace_root)
        .output()
        .map_err(|error| format!("io: {error} (cargo metadata)"))?;
    if !output.status.success() {
        return Err(format!(
            "cargo-metadata-failed: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    serde_json::from_slice(&output.stdout)
        .map_err(|error| format!("invalid-metadata: cargo metadata is not JSON: {error}"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn write(root: &Path, path: &str, text: &str) {
        let path = root.join(path);
        fs::create_dir_all(path.parent().expect("parent")).expect("directory");
        fs::write(path, text).expect("file");
    }

    fn lines(count: usize) -> String {
        "// filler\n".repeat(count)
    }

    type WorkspaceMember<'name, 'files, 'path, 'manifest> =
        (&'name str, &'files [(&'path str, String)], &'manifest str);

    fn workspace(members: &[WorkspaceMember<'_, '_, '_, '_>]) -> tempfile::TempDir {
        let dir = tempfile::tempdir().expect("workspace");
        let names: Vec<String> = members
            .iter()
            .map(|(name, _, _)| format!("{name:?}"))
            .collect();
        write(
            dir.path(),
            "Cargo.toml",
            &format!(
                "[workspace]\nmembers = [{}]\nresolver = \"2\"\n",
                names.join(", ")
            ),
        );
        for (name, files, manifest_extra) in members {
            write(
                dir.path(),
                &format!("{name}/Cargo.toml"),
                &format!(
                    "[package]\nname = {name:?}\nversion = \"0.1.0\"\nedition = \"2021\"\n{manifest_extra}\n[lib]\npath = \"lib.rs\"\n"
                ),
            );
            write(dir.path(), &format!("{name}/lib.rs"), "");
            for (path, text) in *files {
                write(dir.path(), &format!("{name}/{path}"), text);
            }
        }
        dir
    }

    #[test]
    #[trace("NFR-145-AC-1")]
    fn a_binary_over_the_limit_fails_with_its_name_and_size() {
        let big = "mod a;\nmod b;\n".to_string();
        let dir = workspace(&[(
            "sample",
            &[
                ("tests/it/main.rs", big),
                ("tests/it/a.rs", lines(40_000)),
                ("tests/it/b.rs", lines(30_000)),
            ],
            "",
        )]);
        let binaries = measure(dir.path()).expect("measured");
        assert_eq!(binaries.len(), 1);
        assert_eq!(binaries[0].lines, 70_002);
        let report = check(&binaries, "").expect_err("over the limit");
        assert!(report.contains("sample::it"), "{report}");
        assert!(report.contains("70002 lines"), "{report}");
    }

    #[test]
    #[trace("NFR-145-AC-1")]
    fn the_limit_has_no_exception_at_exactly_the_boundary() {
        let dir = workspace(&[(
            "sample",
            &[
                ("tests/it/main.rs", "mod a;\n".to_owned()),
                ("tests/it/a.rs", lines(MAX_BINARY_LINES - 1)),
            ],
            "",
        )]);
        let binaries = measure(dir.path()).expect("measured");
        assert_eq!(binaries[0].lines, MAX_BINARY_LINES);
        check(&binaries, "").expect("exactly the limit passes");
        let more = workspace(&[(
            "sample",
            &[
                ("tests/it/main.rs", "mod a;\n".to_owned()),
                ("tests/it/a.rs", lines(MAX_BINARY_LINES)),
            ],
            "",
        )]);
        check(&measure(more.path()).expect("measured"), "").expect_err("one line over fails");
    }

    #[test]
    #[trace("NFR-145-AC-1")]
    fn path_attributes_and_nested_modules_count_once_per_distinct_file() {
        let dir = workspace(&[(
            "sample",
            &[
                (
                    "tests/it/main.rs",
                    "mod a;\n#[path = \"../support/s.rs\"]\nmod s;\n#[path = \"../support/s.rs\"]\nmod again;\n#[cfg(feature = \"never\")]\nmod gated;\n"
                        .to_owned(),
                ),
                ("tests/it/a.rs", "mod inner;\n".to_owned()),
                ("tests/it/a/inner.rs", lines(5)),
                ("tests/it/gated.rs", lines(7)),
                ("tests/support/s.rs", lines(11)),
            ],
            "",
        )]);
        let binaries = measure(dir.path()).expect("measured");
        // main (7) + a (1) + inner (5) + s (11, once) + gated (7, any cfg).
        assert_eq!(binaries[0].lines, 7 + 1 + 5 + 11 + 7);
        assert_eq!(binaries[0].files, 5);
    }

    #[test]
    #[trace("NFR-145-AC-1")]
    fn a_declared_module_without_a_file_is_an_error() {
        let dir = workspace(&[(
            "sample",
            &[("tests/it/main.rs", "mod missing;\n".to_owned())],
            "",
        )]);
        let error = measure(dir.path()).expect_err("missing module file");
        assert!(error.contains("missing"), "{error}");
    }

    #[test]
    #[trace("NFR-145-AC-1")]
    fn explicit_test_targets_are_measured_by_their_declared_path() {
        let dir = workspace(&[(
            "sample",
            &[
                ("tests/wide/root.rs", "mod part;\n".to_owned()),
                ("tests/wide/part.rs", lines(3)),
            ],
            "[[test]]\nname = \"wide\"\npath = \"tests/wide/root.rs\"\n",
        )]);
        let binaries = measure(dir.path()).expect("measured");
        assert_eq!(binaries.len(), 1);
        assert_eq!(binaries[0].target, "wide");
        assert_eq!(binaries[0].lines, 4);
    }

    fn root_workspace() -> tempfile::TempDir {
        let dir = tempfile::tempdir().expect("workspace");
        write(
            dir.path(),
            "Cargo.toml",
            "[workspace]\nmembers = [\".\"]\nresolver = \"2\"\n[package]\nname = \"rootpkg\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[lib]\npath = \"lib.rs\"\n",
        );
        write(dir.path(), "lib.rs", "");
        write(
            dir.path(),
            "tests/it/main.rs",
            "mod helper;\nmod one;\nmod two;\n",
        );
        write(dir.path(), "tests/it/helper.rs", "pub fn shared() {}\n");
        write(dir.path(), "tests/it/one.rs", "#[test]\nfn a() {}\n");
        write(dir.path(), "tests/it/two/mod.rs", "mod inner;\n");
        write(dir.path(), "tests/it/two/inner.rs", "#[test]\nfn b() {}\n");
        dir
    }

    #[test]
    #[trace("NFR-145-AC-2")]
    fn every_root_test_module_needs_a_reason_and_no_stale_reason_stays() {
        let dir = root_workspace();
        let binaries = measure(dir.path()).expect("measured");
        assert!(binaries[0].in_root_package);
        // `helper` holds no test, so it needs no reason; `two` holds one in a nested file.
        assert_eq!(binaries[0].top_modules, ["one", "two"]);
        let ok = "it::one\troot-surface: tests the root crate\nit::two\tdev-cycle: needs a crate that depends on this one\n";
        check(&binaries, ok).expect("both modules have reasons");
        let missing = check(&binaries, "it::one\troot-surface: tests the root crate\n")
            .expect_err("it::two has no reason");
        assert!(missing.contains("`it::two` has no reason"), "{missing}");
        let stale = check(
            &binaries,
            &format!("{ok}it::gone\trepo-wide: a removed module\n"),
        )
        .expect_err("it::gone is not a module");
        assert!(stale.contains("`it::gone`"), "{stale}");
        let bad = check(&binaries, &format!("{ok}it::one\tbecause\n"))
            .expect_err("a reason needs a category");
        assert!(bad.contains("category"), "{bad}");
        let gate = check(
            &binaries,
            "it::one\tfeature-gated: not a handoff module\nit::two\troot-surface: tests the root crate\n",
        )
        .expect_err("feature-gated belongs to it_handoff only");
        assert!(gate.contains("not feature gated"), "{gate}");
    }

    #[test]
    #[trace("NFR-145-AC-2")]
    fn non_root_packages_need_no_reasons() {
        let dir = workspace(&[(
            "sample",
            &[
                ("tests/it/main.rs", "mod a;\n".to_owned()),
                ("tests/it/a.rs", String::new()),
            ],
            "",
        )]);
        let binaries = measure(dir.path()).expect("measured");
        assert!(!binaries[0].in_root_package);
        check(&binaries, "").expect("no reasons for a member crate");
    }

    #[test]
    #[trace("NFR-145-AC-2")]
    fn only_real_test_declarations_make_a_module_need_a_reason() {
        assert!(declares_tests("#[test]\nfn a() {}"));
        assert!(declares_tests("#[tokio::test]\nasync fn a() {}"));
        assert!(declares_tests("proptest! { fn a(x in 0..1) {} }"));
        assert!(!declares_tests(
            "// a note about #[test] attributes\nfn a() {}"
        ));
        assert!(!declares_tests(
            "/// see `#[test]`\nfn a() { let _ = \"#[test]\"; }"
        ));
        assert!(!declares_tests("#[cfg(test)]\nfn a() {}"));
    }
}
