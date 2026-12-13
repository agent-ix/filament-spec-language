// SPDX-License-Identifier: AGPL-3.0-or-later
//! Dependency, feature and license-grant inventories over the workspace.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use ix_trace_rs::trace;
use serde_json::Value;
use syn::visit::Visit;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("xtask is one level below the workspace")
        .to_path_buf()
}

fn cargo(arguments: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO"))
        .current_dir(root())
        .args(arguments)
        .output()
        .unwrap_or_else(|error| panic!("run cargo {arguments:?}: {error}"))
}

/// Cargo's resolution of the locked manifests, with every feature enabled so
/// that optional dependencies appear. It reads every platform's crates, so the
/// registry cache must hold them (`cargo fetch`).
fn metadata() -> Value {
    cargo_metadata(&["--all-features"])
}

/// The workspace members' manifests alone. No dependency is resolved, so no
/// crate outside the workspace needs to be in the registry cache.
fn member_manifests() -> Value {
    cargo_metadata(&["--no-deps"])
}

fn cargo_metadata(selection: &[&str]) -> Value {
    let mut arguments = vec!["metadata", "--locked", "--offline", "--format-version", "1"];
    arguments.extend(selection);
    let output = cargo(&arguments);
    assert!(
        output.status.success(),
        "cargo metadata: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).expect("cargo metadata JSON")
}

fn array<'value>(value: &'value Value, name: &str) -> &'value [Value] {
    value[name]
        .as_array()
        .unwrap_or_else(|| panic!("metadata array `{name}`"))
}

fn text<'value>(value: &'value Value, name: &str) -> &'value str {
    value[name]
        .as_str()
        .unwrap_or_else(|| panic!("metadata string `{name}`"))
}

fn package<'value>(metadata: &'value Value, id: &str) -> &'value Value {
    array(metadata, "packages")
        .iter()
        .find(|package| package["id"] == id)
        .unwrap_or_else(|| panic!("metadata package {id}"))
}

/// The packages `id` depends on directly, by the crate name its source uses.
fn direct_dependencies<'value>(
    metadata: &'value Value,
    id: &str,
) -> BTreeMap<&'value str, &'value str> {
    let node = array(&metadata["resolve"], "nodes")
        .iter()
        .find(|node| node["id"] == id)
        .unwrap_or_else(|| panic!("resolve node {id}"));
    array(node, "deps")
        .iter()
        .map(|dependency| (text(dependency, "name"), text(dependency, "pkg")))
        .collect()
}

/// Verifier-toolchain crates are not Cargo dependencies; the package manifest
/// records their root and the cfg that must guard every import.
fn verifier_only_dependencies(package: &Value) -> BTreeMap<String, String> {
    package["metadata"]["ix-dependency-inventory"]["verifier-only"]
        .as_object()
        .into_iter()
        .flatten()
        .map(|(name, cfg)| {
            (
                name.clone(),
                cfg.as_str()
                    .unwrap_or_else(|| panic!("verifier dependency `{name}` cfg is a string"))
                    .to_owned(),
            )
        })
        .collect()
}

/// The crate roots a set of source files imports, and the names those files
/// declare themselves.
#[derive(Default)]
struct Imports {
    roots: BTreeSet<String>,
    declared: BTreeSet<String>,
    unguarded_verifier_imports: Vec<String>,
    verifier_cfg: bool,
    source_path: String,
}

impl Imports {
    fn read(&mut self, path: &str, source: &str) {
        let file = syn::parse_file(source).unwrap_or_else(|error| panic!("{path}: {error}"));
        if is_never_compiled(&file.attrs) {
            return;
        }
        let previous_source_path = std::mem::replace(&mut self.source_path, path.to_owned());
        let previous_verifier_cfg = self.verifier_cfg;
        self.verifier_cfg |= has_verus_keep_ghost_cfg(&file.attrs);
        self.visit_file(&file);
        self.verifier_cfg = previous_verifier_cfg;
        self.source_path = previous_source_path;
    }

    /// The imported roots that are neither declared dependencies, names the
    /// sources declare, the sysroot, nor path keywords. A root starting with
    /// an upper-case letter is a type in scope, never a crate.
    fn undeclared(
        &self,
        dependencies: &BTreeSet<String>,
        verifier_dependencies: &BTreeSet<String>,
    ) -> Vec<&str> {
        const BUILT_IN: [&str; 8] = [
            "alloc",
            "core",
            "crate",
            "proc_macro",
            "self",
            "std",
            "super",
            "test",
        ];
        self.roots
            .iter()
            .filter(|root| {
                !root.starts_with(|first: char| first.is_ascii_uppercase())
                    && !BUILT_IN.contains(&root.as_str())
                    && !dependencies.contains(root.as_str())
                    && !verifier_dependencies.contains(root.as_str())
                    && !self.declared.contains(root.as_str())
            })
            .map(String::as_str)
            .collect()
    }

    /// Record the first segment of each path of one `use` tree.
    fn use_roots(&mut self, tree: &syn::UseTree) {
        match tree {
            syn::UseTree::Path(path) => {
                self.record_import(&path.ident.to_string());
                self.use_names(&path.tree);
            }
            syn::UseTree::Name(name) => {
                self.record_import(&name.ident.to_string());
            }
            syn::UseTree::Rename(rename) => {
                self.record_import(&rename.ident.to_string());
                self.declared.insert(rename.rename.to_string());
            }
            syn::UseTree::Group(group) => {
                for tree in &group.items {
                    self.use_roots(tree);
                }
            }
            syn::UseTree::Glob(_) => {}
        }
    }

    fn record_import(&mut self, root: &str) {
        self.roots.insert(root.to_owned());
        if root == "vstd" && !self.verifier_cfg {
            self.unguarded_verifier_imports.push(format!(
                "{}: `vstd` import is not under `cfg(verus_keep_ghost)`",
                self.source_path
            ));
        }
    }

    /// Visit the types of a qualified path, whose own first segment is an
    /// item of the qualifying type.
    fn visit_qualified(&mut self, qualified: &syn::QSelf, path: &syn::Path) {
        self.visit_type(&qualified.ty);
        for segment in &path.segments {
            self.visit_path_arguments(&segment.arguments);
        }
    }

    /// Record the names one `use` tree brings into scope below its root.
    fn use_names(&mut self, tree: &syn::UseTree) {
        match tree {
            syn::UseTree::Path(path) => self.use_names(&path.tree),
            syn::UseTree::Name(name) => {
                self.declared.insert(name.ident.to_string());
            }
            syn::UseTree::Rename(rename) => {
                self.declared.insert(rename.rename.to_string());
            }
            syn::UseTree::Group(group) => {
                for tree in &group.items {
                    self.use_names(tree);
                }
            }
            syn::UseTree::Glob(_) => {}
        }
    }
}

impl<'ast> Visit<'ast> for Imports {
    /// Source behind `#[cfg(any())]` is never compiled, so its imports name no
    /// dependency of the built crate (a held integration, QSL-4148).
    fn visit_item(&mut self, item: &'ast syn::Item) {
        if !item_attributes(item).is_some_and(is_never_compiled) {
            syn::visit::visit_item(self, item);
        }
    }

    fn visit_item_use(&mut self, item: &'ast syn::ItemUse) {
        let previous_verifier_cfg = self.verifier_cfg;
        self.verifier_cfg |= has_verus_keep_ghost_cfg(&item.attrs);
        self.use_roots(&item.tree);
        self.verifier_cfg = previous_verifier_cfg;
    }

    fn visit_item_extern_crate(&mut self, item: &'ast syn::ItemExternCrate) {
        let previous_verifier_cfg = self.verifier_cfg;
        self.verifier_cfg |= has_verus_keep_ghost_cfg(&item.attrs);
        self.record_import(&item.ident.to_string());
        if let Some((_, rename)) = &item.rename {
            self.declared.insert(rename.to_string());
        }
        self.verifier_cfg = previous_verifier_cfg;
    }

    fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
        let previous_verifier_cfg = self.verifier_cfg;
        self.verifier_cfg |= has_verus_keep_ghost_cfg(&item.attrs);
        self.declared.insert(item.ident.to_string());
        syn::visit::visit_item_mod(self, item);
        self.verifier_cfg = previous_verifier_cfg;
    }

    fn visit_item_macro(&mut self, item: &'ast syn::ItemMacro) {
        if let Some(name) = &item.ident {
            self.declared.insert(name.to_string());
        }
    }

    /// The path of `<Type>::item` starts with `::` but names no crate.
    fn visit_expr_path(&mut self, expression: &'ast syn::ExprPath) {
        match &expression.qself {
            Some(qualified) => self.visit_qualified(qualified, &expression.path),
            None => syn::visit::visit_expr_path(self, expression),
        }
    }

    fn visit_type_path(&mut self, path: &'ast syn::TypePath) {
        match &path.qself {
            Some(qualified) => self.visit_qualified(qualified, &path.path),
            None => syn::visit::visit_type_path(self, path),
        }
    }

    fn visit_path(&mut self, path: &'ast syn::Path) {
        if path.leading_colon.is_some() {
            if let Some(first) = path.segments.first() {
                self.roots.insert(first.ident.to_string());
            }
        }
        syn::visit::visit_path(self, path);
    }
}

/// Whether the attributes include `#[cfg(any())]`, which is always false.
fn is_never_compiled(attributes: &[syn::Attribute]) -> bool {
    attributes.iter().any(|attribute| {
        attribute.path().is_ident("cfg")
            && attribute.parse_args::<syn::ExprCall>().is_ok_and(|call| {
                call.args.is_empty()
                    && matches!(&*call.func, syn::Expr::Path(path) if path.path.is_ident("any"))
            })
    })
}

/// The outer attributes of an item, for the kinds that carry them.
fn item_attributes(item: &syn::Item) -> Option<&[syn::Attribute]> {
    Some(match item {
        syn::Item::Const(item) => &item.attrs,
        syn::Item::Enum(item) => &item.attrs,
        syn::Item::ExternCrate(item) => &item.attrs,
        syn::Item::Fn(item) => &item.attrs,
        syn::Item::Impl(item) => &item.attrs,
        syn::Item::Mod(item) => &item.attrs,
        syn::Item::Static(item) => &item.attrs,
        syn::Item::Struct(item) => &item.attrs,
        syn::Item::Trait(item) => &item.attrs,
        syn::Item::Type(item) => &item.attrs,
        syn::Item::Use(item) => &item.attrs,
        _ => return None,
    })
}

fn has_verus_keep_ghost_cfg(attributes: &[syn::Attribute]) -> bool {
    attributes.iter().any(|attribute| {
        attribute.path().is_ident("cfg")
            && attribute
                .parse_args::<syn::Ident>()
                .is_ok_and(|cfg| cfg == "verus_keep_ghost")
    })
}

/// All authored Rust sources of the package in `directory`, including flat
/// target roots, tests and build scripts, without nested packages or output.
fn package_sources(directory: &Path) -> Vec<PathBuf> {
    use arch_lint::walk::{self, Kind};

    // Some members put lib.rs and main.rs beside Cargo.toml, rather than
    // under src/. Keep test and verifier sources too: this inventory covers
    // imports under every cfg, not only a production module tree.
    walk::rs_files(directory, |path, kind| match kind {
        Kind::Dir => {
            !path.join("Cargo.toml").is_file()
                && !path
                    .file_name()
                    .is_some_and(|name| name == "target" || name.to_string_lossy().starts_with('.'))
        }
        Kind::File => walk::is_rs(path),
        Kind::Symlink => false,
    })
    .unwrap_or_else(|error| panic!("{}: {}", error.path.display(), error.source))
}

#[test]
#[trace("NFR-002-M-1")]
fn source_inventory_includes_flat_targets_and_all_cfgs_but_not_nested_packages() {
    let directory = tempfile::tempdir().expect("source inventory fixture");
    for file in [
        "lib.rs",
        "main.rs",
        "checks.rs",
        "src/conditional.rs",
        "tests/it/case.rs",
        "nested/src/lib.rs",
        "target/generated.rs",
    ] {
        let path = directory.path().join(file);
        fs::create_dir_all(path.parent().expect("source directory")).unwrap();
        fs::write(path, "").unwrap();
    }
    fs::write(directory.path().join("Cargo.toml"), "[package]\n").unwrap();
    fs::write(directory.path().join("nested/Cargo.toml"), "[package]\n").unwrap();
    let sources: BTreeSet<_> = package_sources(directory.path())
        .into_iter()
        .map(|path| path.strip_prefix(directory.path()).unwrap().to_path_buf())
        .collect();
    assert_eq!(
        sources,
        BTreeSet::from([
            PathBuf::from("lib.rs"),
            PathBuf::from("main.rs"),
            PathBuf::from("checks.rs"),
            PathBuf::from("src/conditional.rs"),
            PathBuf::from("tests/it/case.rs"),
        ])
    );
}

/// Every crate a workspace member's sources import, in any target and under
/// any `cfg`, is a direct dependency that its manifest declares and the
/// lockfile resolves.
#[test]
#[trace("NFR-002-M-1")]
fn every_imported_crate_is_a_declared_and_locked_dependency() {
    let metadata = metadata();
    let members = array(&metadata, "workspace_members");
    assert!(!members.is_empty(), "the workspace has members");
    let mut findings = Vec::new();
    for member in members {
        let id = member.as_str().expect("member id");
        let package = package(&metadata, id);
        let package_name = text(package, "name");
        let mut dependencies: BTreeSet<String> = direct_dependencies(&metadata, id)
            .keys()
            .map(|name| (*name).to_owned())
            .collect();
        // A package's own library is in scope in its other targets.
        dependencies.extend(
            array(package, "targets")
                .iter()
                .map(|target| text(target, "name").replace('-', "_")),
        );
        let verifier_only = verifier_only_dependencies(package);
        for (name, cfg) in &verifier_only {
            assert_eq!(
                (package_name, name.as_str(), cfg.as_str()),
                ("fsl-eval", "vstd", "verus_keep_ghost"),
                "unreviewed verifier-only dependency declaration"
            );
        }
        let directory = Path::new(text(package, "manifest_path"))
            .parent()
            .expect("manifest directory");
        let mut imports = Imports::default();
        let sources = package_sources(directory);
        assert!(!sources.is_empty(), "{} has sources", text(package, "name"));
        for source in sources {
            let content = fs::read_to_string(&source)
                .unwrap_or_else(|error| panic!("{}: {error}", source.display()));
            imports.read(&source.display().to_string(), &content);
        }
        let verifier_roots: BTreeSet<String> = verifier_only.keys().cloned().collect();
        findings.extend(
            imports
                .undeclared(&dependencies, &verifier_roots)
                .into_iter()
                .map(|root| format!("{package_name}: `{root}`")),
        );
        findings.extend(imports.unguarded_verifier_imports);
        findings.extend(verifier_roots.difference(&imports.roots).map(|root| {
            format!("{package_name}: verifier-only crate `{root}` is declared but not imported")
        }));
    }
    assert!(
        findings.is_empty(),
        "imported crates that no manifest declares: {findings:#?}"
    );
}

#[test]
#[trace("NFR-002-M-1")]
fn the_import_scan_reports_only_undeclared_crates() {
    let mut imports = Imports::default();
    imports.read(
        "fixture.rs",
        "use serde::Serialize;
         use missing_use::Thing;
         extern crate missing_extern;
         mod local;
         use local::item;
         use std::fs;
         use Kind::First;
         fn qualified() { let _ = <[u8]>::len(&[]); let _: <u8>::Item = <u8>::try_from(1); }
         #[cfg(feature = \"never\")]
         fn hidden() { use missing_cfg::{a, b}; let _ = ::missing_path::value(); }",
    );
    assert_eq!(
        imports.undeclared(&BTreeSet::from(["serde".to_owned()]), &BTreeSet::new()),
        [
            "missing_cfg",
            "missing_extern",
            "missing_path",
            "missing_use"
        ]
    );

    // Source that `#[cfg(any())]` removes from every build names no dependency;
    // only that exact, always-false predicate is skipped.
    let mut held = Imports::default();
    held.read(
        "held.rs",
        "#[cfg(any())]\nuse held_item::Thing;\n\
         #[cfg(any())]\nmod held_mod { use held_nested::Thing; }\n\
         #[cfg(any())]\nfn held_fn() { let _ = ::held_path::value(); }\n\
         use sibling_of_held::Thing;",
    );
    assert_eq!(
        held.undeclared(&BTreeSet::new(), &BTreeSet::new()),
        ["sibling_of_held"]
    );
    let mut held_file = Imports::default();
    held_file.read("held_file.rs", "#![cfg(any())]\nuse held_file_item::Thing;");
    assert!(held_file
        .undeclared(&BTreeSet::new(), &BTreeSet::new())
        .is_empty());
    let mut compiled = Imports::default();
    compiled.read(
        "compiled.rs",
        "#[cfg(not(any()))]\nuse not_held::Thing;\n\
         #[cfg_attr(unix, cfg(any()))]\nuse cfg_attr_item::Thing;\n\
         #[cfg(feature = \"never\")]\nuse feature_item::Thing;",
    );
    assert_eq!(
        compiled.undeclared(&BTreeSet::new(), &BTreeSet::new()),
        ["cfg_attr_item", "feature_item", "not_held"]
    );

    let verifier_roots = BTreeSet::from(["vstd".to_owned()]);
    let mut guarded_verifier_import = Imports::default();
    guarded_verifier_import.read(
        "ghost.rs",
        "#![cfg(verus_keep_ghost)]\nuse vstd::prelude::*;",
    );
    assert!(guarded_verifier_import
        .unguarded_verifier_imports
        .is_empty());
    assert!(guarded_verifier_import
        .undeclared(&BTreeSet::new(), &verifier_roots)
        .is_empty());

    let mut unguarded_verifier_import = Imports::default();
    unguarded_verifier_import.read("ordinary.rs", "use vstd::prelude::*;");
    assert_eq!(
        unguarded_verifier_import.unguarded_verifier_imports,
        ["ordinary.rs: `vstd` import is not under `cfg(verus_keep_ghost)`"]
    );

    let mut guarded_extern_crate = Imports::default();
    guarded_extern_crate.read(
        "ghost_extern.rs",
        "#[cfg(verus_keep_ghost)] extern crate vstd;",
    );
    assert!(guarded_extern_crate.unguarded_verifier_imports.is_empty());

    let mut unguarded_extern_crate = Imports::default();
    unguarded_extern_crate.read("ordinary_extern.rs", "extern crate vstd;");
    assert_eq!(
        unguarded_extern_crate.unguarded_verifier_imports,
        ["ordinary_extern.rs: `vstd` import is not under `cfg(verus_keep_ghost)`"]
    );
}

/// The grant and notices of two third-party packages xtask depends on, at
/// whatever versions the lockfile resolves, are the reviewed ones.
#[test]
#[trace("NFR-004-M-2")]
fn locked_registry_dependencies_retain_their_grants_and_notices() {
    let metadata = metadata();
    let lock: toml::Value =
        toml::from_str(&fs::read_to_string(root().join("Cargo.lock")).expect("read lockfile"))
            .expect("parse lockfile");
    let xtask = array(&metadata, "workspace_members")
        .iter()
        .filter_map(Value::as_str)
        .find(|id| package(&metadata, id)["name"] == "xtask")
        .expect("xtask is a workspace member");
    let dependencies = direct_dependencies(&metadata, xtask);
    for (name, license) in [
        ("toml", "MIT OR Apache-2.0"),
        ("serde", "MIT OR Apache-2.0"),
    ] {
        let id = dependencies
            .get(name)
            .unwrap_or_else(|| panic!("xtask depends on {name}"));
        let resolved = package(&metadata, id);
        let version = text(resolved, "version");
        let locked = lock["package"]
            .as_array()
            .expect("lock packages")
            .iter()
            .find(|package| {
                package["name"].as_str() == Some(name)
                    && package["version"].as_str() == Some(version)
            })
            .unwrap_or_else(|| panic!("{name} {version} is locked"));
        assert!(locked["source"]
            .as_str()
            .is_some_and(|source| source.starts_with("registry+")));
        assert!(locked["checksum"]
            .as_str()
            .is_some_and(|checksum| !checksum.is_empty()));
        assert_eq!(
            resolved["license"].as_str(),
            Some(license),
            "{name} {version} retains its reviewed grant"
        );
        let directory = Path::new(text(resolved, "manifest_path"))
            .parent()
            .expect("crate directory");
        for notice in ["LICENSE-MIT", "LICENSE-APACHE"] {
            let notice = directory.join(notice);
            let contents = fs::read_to_string(&notice)
                .unwrap_or_else(|error| panic!("{}: {error}", notice.display()));
            assert!(!contents.trim().is_empty(), "{} is empty", notice.display());
        }
    }
}

/// The workspace, and each member that has default features, builds with every
/// default feature off and no feature named.
#[test]
#[ignore = "runs in make test-deep-measurements (part of make ci)"]
#[trace("NFR-002-M-3")]
fn the_native_build_requires_no_optional_feature() {
    let metadata = member_manifests();
    let members = array(&metadata, "workspace_members");
    let with_defaults: Vec<&str> = members
        .iter()
        .filter_map(Value::as_str)
        .map(|id| package(&metadata, id))
        .filter(|package| {
            package["features"]["default"]
                .as_array()
                .is_some_and(|features| !features.is_empty())
        })
        .map(|package| text(package, "name"))
        .collect();
    assert!(
        !with_defaults.is_empty(),
        "the inventory found the members with default features"
    );
    let selections = std::iter::once(vec!["--workspace"])
        .chain(with_defaults.iter().map(|name| vec!["--package", *name]));
    for selection in selections {
        let mut arguments = vec!["build", "--locked", "--offline", "--no-default-features"];
        arguments.extend(selection);
        let output = cargo(&arguments);
        assert!(
            output.status.success(),
            "cargo {arguments:?} needs a feature: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

/// Every tracked implementation file records NFR-004's selected grant,
/// AGPL-3.0-or-later, on its first line (after a script's interpreter line).
/// The inventory is every tracked Rust source, shell script and Makefile; all
/// are first-party, and the repository tracks no generated or third-party one.
#[test]
#[trace("NFR-004-M-1")]
fn every_tracked_implementation_file_records_its_selected_grant() {
    let root = root();
    let output = Command::new("git")
        .current_dir(&root)
        .args(["ls-files", "-z"])
        .output()
        .expect("list the tracked files");
    assert!(
        output.status.success(),
        "git ls-files: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let tracked = String::from_utf8(output.stdout).expect("UTF-8 tracked paths");
    let mut inventoried = BTreeSet::new();
    let mut missing = Vec::new();
    for path in tracked.split_terminator('\0') {
        let file = Path::new(path);
        let comment = match file.extension().and_then(|extension| extension.to_str()) {
            Some("rs") => "//",
            Some("sh" | "mk") => "#",
            _ if file.file_name().is_some_and(|name| name == "Makefile") => "#",
            _ => continue,
        };
        let content =
            fs::read_to_string(root.join(file)).unwrap_or_else(|error| panic!("{path}: {error}"));
        let first = content.lines().find(|line| !line.starts_with("#!/"));
        if first
            != Some(&format!(
                "{comment} SPDX-License-Identifier: AGPL-3.0-or-later"
            ))
        {
            missing.push(path);
        }
        inventoried.insert(path);
    }
    for expected in [
        "Makefile",
        "src/lib.rs",
        "fsl-semantics-model/src/model/dispatch.rs",
        "tools/check-no-committed-binaries.sh",
    ] {
        assert!(inventoried.contains(expected), "{expected} is inventoried");
    }
    assert!(
        missing.is_empty(),
        "implementation files without the selected grant: {missing:#?}"
    );
}
