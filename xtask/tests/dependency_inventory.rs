// SPDX-License-Identifier: AGPL-3.0-or-later
//! Dependency, feature and license-grant inventories over the workspace.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::ops::ControlFlow;
use std::path::{Path, PathBuf};
use std::process::Command;

use arch_lint::walk::ModuleLocation;
use ix_trace_rs::{implements, trace};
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
        self.read_with_guard(path, source, false, SourceKind::File);
    }

    fn read_with_guard(
        &mut self,
        path: &str,
        source: &str,
        inherited_verifier_cfg: bool,
        kind: SourceKind,
    ) {
        let syntax = parse_source(source, kind).unwrap_or_else(|error| panic!("{path}: {error}"));
        if is_never_compiled(syntax.attributes()) {
            return;
        }
        let previous_source_path = std::mem::replace(&mut self.source_path, path.to_owned());
        let previous_verifier_cfg = self.verifier_cfg;
        self.verifier_cfg |=
            inherited_verifier_cfg || has_verus_keep_ghost_cfg(syntax.attributes());
        match &syntax {
            SourceSyntax::File(file) => self.visit_file(file),
            SourceSyntax::Expression(expression) => self.visit_expr(expression),
        }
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
        syn::Item::Macro(item) => &item.attrs,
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

/// Grammar context supplied by the actual Rust include occurrence.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum SourceKind {
    File,
    Expression,
    Statement,
}

enum SourceSyntax {
    File(syn::File),
    Expression(syn::Expr),
}

impl SourceSyntax {
    fn attributes(&self) -> &[syn::Attribute] {
        match self {
            Self::File(file) => &file.attrs,
            Self::Expression(expression) => expression_attributes(expression),
        }
    }
}

fn parse_source(source: &str, kind: SourceKind) -> syn::Result<SourceSyntax> {
    let syntax = match kind {
        SourceKind::File => syn::parse_file(source).map(SourceSyntax::File),
        SourceKind::Expression => syn::parse_str(source).map(SourceSyntax::Expression),
        SourceKind::Statement => match syn::parse_file(source) {
            Ok(file) => Ok(SourceSyntax::File(file)),
            Err(mut items_error) => match syn::parse_str(source) {
                Ok(expression) => Ok(SourceSyntax::Expression(expression)),
                Err(expression_error) => {
                    items_error.combine(expression_error);
                    Err(items_error)
                }
            },
        },
    }?;
    if let SourceSyntax::Expression(expression @ syn::Expr::Verbatim(_)) = &syntax {
        return Err(syn::Error::new_spanned(
            expression,
            "unsupported verbatim include expression",
        ));
    }
    Ok(syntax)
}

/// Attributes on the expression itself, not those of a nested operand.
fn expression_attributes(expression: &syn::Expr) -> &[syn::Attribute] {
    match expression {
        syn::Expr::Array(node) => &node.attrs,
        syn::Expr::Assign(node) => &node.attrs,
        syn::Expr::Async(node) => &node.attrs,
        syn::Expr::Await(node) => &node.attrs,
        syn::Expr::Binary(node) => &node.attrs,
        syn::Expr::Block(node) => &node.attrs,
        syn::Expr::Break(node) => &node.attrs,
        syn::Expr::Call(node) => &node.attrs,
        syn::Expr::Cast(node) => &node.attrs,
        syn::Expr::Closure(node) => &node.attrs,
        syn::Expr::Const(node) => &node.attrs,
        syn::Expr::Continue(node) => &node.attrs,
        syn::Expr::Field(node) => &node.attrs,
        syn::Expr::ForLoop(node) => &node.attrs,
        syn::Expr::Group(node) => &node.attrs,
        syn::Expr::If(node) => &node.attrs,
        syn::Expr::Index(node) => &node.attrs,
        syn::Expr::Infer(node) => &node.attrs,
        syn::Expr::Let(node) => &node.attrs,
        syn::Expr::Lit(node) => &node.attrs,
        syn::Expr::Loop(node) => &node.attrs,
        syn::Expr::Macro(node) => &node.attrs,
        syn::Expr::Match(node) => &node.attrs,
        syn::Expr::MethodCall(node) => &node.attrs,
        syn::Expr::Paren(node) => &node.attrs,
        syn::Expr::Path(node) => &node.attrs,
        syn::Expr::Range(node) => &node.attrs,
        syn::Expr::RawAddr(node) => &node.attrs,
        syn::Expr::Reference(node) => &node.attrs,
        syn::Expr::Repeat(node) => &node.attrs,
        syn::Expr::Return(node) => &node.attrs,
        syn::Expr::Struct(node) => &node.attrs,
        syn::Expr::Try(node) => &node.attrs,
        syn::Expr::TryBlock(node) => &node.attrs,
        syn::Expr::Tuple(node) => &node.attrs,
        syn::Expr::Unary(node) => &node.attrs,
        syn::Expr::Unsafe(node) => &node.attrs,
        syn::Expr::While(node) => &node.attrs,
        syn::Expr::Yield(node) => &node.attrs,
        _ => &[],
    }
}

/// Actual Cargo-target owners, separate from the physical source census.
#[derive(Default)]
struct SourceOwnership {
    owners: BTreeMap<PathBuf, BTreeSet<String>>,
    sources: BTreeMap<String, BTreeSet<OwnerSource>>,
}

#[derive(Eq, Ord, PartialEq, PartialOrd)]
struct OwnerSource {
    path: PathBuf,
    target: PathBuf,
    lexical: String,
    verifier_cfg: bool,
    kind: SourceKind,
}

#[derive(Clone)]
struct OwnerModule {
    location: ModuleLocation,
    target: PathBuf,
    lexical: String,
    verifier_cfg: bool,
    ancestry: BTreeSet<PathBuf>,
}

enum OwnerJob {
    Items(OwnerModule, Vec<syn::Item>),
    Expression(OwnerModule, syn::Expr),
}

struct OwnerWalk<'a> {
    package: &'a str,
    ownership: &'a mut SourceOwnership,
    pending: Vec<OwnerJob>,
}

impl OwnerWalk<'_> {
    fn read_source(
        &mut self,
        mut context: OwnerModule,
        kind: SourceKind,
        edge: &str,
    ) -> Result<Option<OwnerJob>, String> {
        let source = &context.location.source;
        let content =
            fs::read_to_string(source).map_err(|error| format!("{}: {error}", source.display()))?;
        let syntax = parse_source(&content, kind)
            .map_err(|error| format!("{}: {error}", source.display()))?;
        if is_never_compiled(syntax.attributes()) {
            return Ok(None);
        }
        let physical = source
            .canonicalize()
            .map_err(|error| format!("{}: {error}", source.display()))?;
        if context.ancestry.contains(&physical) {
            return Err(format!(
                "{}: {edge} cycle at {} ({})",
                source.display(),
                context.lexical,
                physical.display()
            ));
        }
        context.ancestry.insert(physical.clone());
        context.verifier_cfg |= has_verus_keep_ghost_cfg(syntax.attributes());
        self.ownership
            .owners
            .entry(physical.clone())
            .or_default()
            .insert(self.package.to_owned());
        self.ownership
            .sources
            .entry(self.package.to_owned())
            .or_default()
            .insert(OwnerSource {
                path: physical,
                target: context.target.clone(),
                lexical: context.lexical.clone(),
                verifier_cfg: context.verifier_cfg,
                kind,
            });
        Ok(Some(match syntax {
            SourceSyntax::File(file) => OwnerJob::Items(context, file.items),
            SourceSyntax::Expression(expression) => OwnerJob::Expression(context, expression),
        }))
    }

    fn schedule(&mut self, nested: NestedOwnership, context: &OwnerModule) -> Result<(), String> {
        for include in nested.includes {
            let Some(kind) = include.kind else {
                return Err(format!(
                    "{}: {}: unsupported executable include! position",
                    context.location.source.display(),
                    context.lexical
                ));
            };
            let literal = include
                .syntax
                .parse_body::<syn::LitStr>()
                .map_err(|error| {
                    format!(
                        "{}: {}: unsupported nonliteral include! path: {error}",
                        context.location.source.display(),
                        context.lexical
                    )
                })?;
            let resolved = context.location.include_path(Path::new(&literal.value()));
            // Included text owns its physical child and include bases;
            // package, target, lexical identity and guard remain caller-owned.
            let child = OwnerModule {
                location: ModuleLocation::root(&resolved),
                target: context.target.clone(),
                lexical: context.lexical.clone(),
                verifier_cfg: include.verifier_cfg,
                ancestry: context.ancestry.clone(),
            };
            let job = self.read_source(child, kind, "include").map_err(|error| {
                format!(
                    "{}: include! {:?}: {error}",
                    context.location.source.display(),
                    literal.value()
                )
            })?;
            if let Some(job) = job {
                self.pending.push(job);
            }
        }
        for (module, verifier_cfg) in nested.modules {
            let mut parent = context.clone();
            parent.verifier_cfg = verifier_cfg;
            self.pending
                .push(OwnerJob::Items(parent, vec![syn::Item::Mod(module)]));
        }
        Ok(())
    }
}

impl arch_lint::walk::ModuleVisitor for OwnerWalk<'_> {
    type Ctx = OwnerModule;
    type Stop = String;

    fn module(
        &mut self,
        module: &syn::ItemMod,
        inline: bool,
        parent: &mut OwnerModule,
    ) -> ControlFlow<String, arch_lint::walk::Entry<OwnerModule>> {
        if is_never_compiled(&module.attrs) {
            return ControlFlow::Continue(arch_lint::walk::Entry::Skip);
        }
        let name = module.ident.to_string();
        let lexical = format!("{}::{name}", parent.lexical);
        let verifier_cfg = parent.verifier_cfg || has_verus_keep_ghost_cfg(&module.attrs);
        if inline {
            return ControlFlow::Continue(arch_lint::walk::Entry::Inline(OwnerModule {
                location: parent.location.inline(module),
                target: parent.target.clone(),
                lexical,
                verifier_cfg,
                ancestry: parent.ancestry.clone(),
            }));
        }
        let location = match parent.location.file(module) {
            Ok(location) => location,
            Err(expected) => {
                return ControlFlow::Break(format!(
                    "{}: module {lexical} has no source file; expected {}",
                    parent.location.source.display(),
                    expected.display()
                ))
            }
        };
        let child = OwnerModule {
            location,
            target: parent.target.clone(),
            lexical,
            verifier_cfg,
            ancestry: parent.ancestry.clone(),
        };
        match self.read_source(child, SourceKind::File, "module") {
            Ok(Some(OwnerJob::Items(context, items))) => {
                ControlFlow::Continue(arch_lint::walk::Entry::File(context, items))
            }
            Ok(Some(OwnerJob::Expression(_, _))) => {
                ControlFlow::Break("module source is not a Rust item file".to_owned())
            }
            Ok(None) => ControlFlow::Continue(arch_lint::walk::Entry::Skip),
            Err(error) => ControlFlow::Break(error),
        }
    }

    fn item(&mut self, item: syn::Item, context: &mut OwnerModule) -> ControlFlow<String> {
        let mut nested = NestedOwnership {
            verifier_cfg: context.verifier_cfg,
            ..NestedOwnership::default()
        };
        nested.visit_item(&item);
        match self.schedule(nested, context) {
            Ok(()) => ControlFlow::Continue(()),
            Err(error) => ControlFlow::Break(error),
        }
    }

    fn exit_module(&mut self, _: OwnerModule, _: Option<&mut OwnerModule>) -> ControlFlow<String> {
        ControlFlow::Continue(())
    }
}

struct RustInclude {
    syntax: syn::Macro,
    kind: Option<SourceKind>,
    verifier_cfg: bool,
}

/// Find real nested code, retaining each include occurrence's grammar and guard.
#[derive(Default)]
struct NestedOwnership {
    verifier_cfg: bool,
    modules: Vec<(syn::ItemMod, bool)>,
    includes: Vec<RustInclude>,
}

impl NestedOwnership {
    #[implements("NFR-002-M-1")]
    fn with_attributes(&mut self, attributes: &[syn::Attribute], visit: impl FnOnce(&mut Self)) {
        if is_never_compiled(attributes) {
            return;
        }
        let previous = self.verifier_cfg;
        self.verifier_cfg |= has_verus_keep_ghost_cfg(attributes);
        visit(self);
        self.verifier_cfg = previous;
    }

    fn include(&mut self, syntax: &syn::Macro, kind: Option<SourceKind>) {
        if syntax
            .path
            .segments
            .last()
            .is_some_and(|segment| segment.ident == "include")
        {
            self.includes.push(RustInclude {
                syntax: syntax.clone(),
                kind,
                verifier_cfg: self.verifier_cfg,
            });
        }
    }
}

impl<'ast> Visit<'ast> for NestedOwnership {
    #[implements("NFR-002-M-1")]
    fn visit_item(&mut self, item: &'ast syn::Item) {
        let attributes = item_attributes(item).unwrap_or_default();
        self.with_attributes(attributes, |visitor| syn::visit::visit_item(visitor, item));
    }

    fn visit_item_mod(&mut self, module: &'ast syn::ItemMod) {
        self.modules.push((module.clone(), self.verifier_cfg));
    }

    fn visit_item_macro(&mut self, node: &'ast syn::ItemMacro) {
        self.include(&node.mac, Some(SourceKind::File));
    }

    #[implements("NFR-002-M-1")]
    fn visit_expr(&mut self, expression: &'ast syn::Expr) {
        let attributes = expression_attributes(expression);
        self.with_attributes(attributes, |visitor| {
            syn::visit::visit_expr(visitor, expression)
        });
    }

    fn visit_expr_macro(&mut self, node: &'ast syn::ExprMacro) {
        self.include(&node.mac, Some(SourceKind::Expression));
    }

    #[implements("NFR-002-M-1")]
    fn visit_stmt_macro(&mut self, node: &'ast syn::StmtMacro) {
        self.with_attributes(&node.attrs, |visitor| {
            visitor.include(&node.mac, Some(SourceKind::Statement))
        });
    }

    #[implements("NFR-002-M-1")]
    fn visit_local(&mut self, node: &'ast syn::Local) {
        self.with_attributes(&node.attrs, |visitor| {
            syn::visit::visit_local(visitor, node)
        });
    }

    #[implements("NFR-002-M-1")]
    fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
        self.with_attributes(&node.attrs, |visitor| {
            syn::visit::visit_impl_item_fn(visitor, node)
        });
    }

    #[implements("NFR-002-M-1")]
    fn visit_trait_item_fn(&mut self, node: &'ast syn::TraitItemFn) {
        self.with_attributes(&node.attrs, |visitor| {
            syn::visit::visit_trait_item_fn(visitor, node)
        });
    }

    #[implements("NFR-002-M-1")]
    fn visit_impl_item_const(&mut self, node: &'ast syn::ImplItemConst) {
        self.with_attributes(&node.attrs, |visitor| {
            syn::visit::visit_impl_item_const(visitor, node)
        });
    }

    #[implements("NFR-002-M-1")]
    fn visit_trait_item_const(&mut self, node: &'ast syn::TraitItemConst) {
        self.with_attributes(&node.attrs, |visitor| {
            syn::visit::visit_trait_item_const(visitor, node)
        });
    }

    #[implements("NFR-002-M-1")]
    fn visit_arm(&mut self, node: &'ast syn::Arm) {
        self.with_attributes(&node.attrs, |visitor| syn::visit::visit_arm(visitor, node));
    }

    #[implements("NFR-002-M-1")]
    fn visit_variant(&mut self, node: &'ast syn::Variant) {
        self.with_attributes(&node.attrs, |visitor| {
            syn::visit::visit_variant(visitor, node)
        });
    }

    #[implements("NFR-002-M-1")]
    fn visit_field(&mut self, node: &'ast syn::Field) {
        self.with_attributes(&node.attrs, |visitor| {
            syn::visit::visit_field(visitor, node)
        });
    }

    #[implements("NFR-002-M-1")]
    fn visit_field_value(&mut self, node: &'ast syn::FieldValue) {
        self.with_attributes(&node.attrs, |visitor| {
            syn::visit::visit_field_value(visitor, node)
        });
    }

    #[implements("NFR-002-M-1")]
    fn visit_type_param(&mut self, node: &'ast syn::TypeParam) {
        self.with_attributes(&node.attrs, |visitor| {
            syn::visit::visit_type_param(visitor, node)
        });
    }

    #[implements("NFR-002-M-1")]
    fn visit_const_param(&mut self, node: &'ast syn::ConstParam) {
        self.with_attributes(&node.attrs, |visitor| {
            syn::visit::visit_const_param(visitor, node)
        });
    }

    #[implements("NFR-002-M-1")]
    fn visit_pat_type(&mut self, node: &'ast syn::PatType) {
        self.with_attributes(&node.attrs, |visitor| {
            syn::visit::visit_pat_type(visitor, node)
        });
    }

    #[implements("NFR-002-M-1")]
    fn visit_bare_fn_arg(&mut self, node: &'ast syn::BareFnArg) {
        self.with_attributes(&node.attrs, |visitor| {
            syn::visit::visit_bare_fn_arg(visitor, node)
        });
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        self.include(node, None);
    }
}

fn source_ownership(workspace: &Path, metadata: &Value) -> Result<SourceOwnership, String> {
    let mut ownership = SourceOwnership::default();
    for member in array(metadata, "workspace_members") {
        let id = member.as_str().expect("member id");
        let package = package(metadata, id);
        for target in array(package, "targets") {
            let source = workspace.join(text(target, "src_path"));
            let mut walk = OwnerWalk {
                package: id,
                ownership: &mut ownership,
                pending: Vec::new(),
            };
            let context = OwnerModule {
                location: ModuleLocation::root(&source),
                target: source.clone(),
                lexical: text(target, "name").to_owned(),
                verifier_cfg: false,
                ancestry: BTreeSet::new(),
            };
            if let Some(root) = walk.read_source(context, SourceKind::File, "module")? {
                walk.pending.push(root);
            }
            while let Some(job) = walk.pending.pop() {
                match job {
                    OwnerJob::Items(context, items) => {
                        if let ControlFlow::Break(error) =
                            arch_lint::walk::walk_modules(context, items, &mut walk)
                        {
                            return Err(error);
                        }
                    }
                    OwnerJob::Expression(context, expression) => {
                        let mut nested = NestedOwnership {
                            verifier_cfg: context.verifier_cfg,
                            ..NestedOwnership::default()
                        };
                        nested.visit_expr(&expression);
                        walk.schedule(nested, &context)?;
                    }
                }
            }
        }
    }
    for member in array(metadata, "workspace_members") {
        let id = member.as_str().expect("member id");
        let package = package(metadata, id);
        let directory = Path::new(text(package, "manifest_path"))
            .parent()
            .expect("manifest directory");
        let physical = package_sources(directory);
        assert!(
            !physical.is_empty(),
            "{} has sources",
            text(package, "name")
        );
        for source in physical {
            let source = source
                .canonicalize()
                .map_err(|error| format!("{}: {error}", source.display()))?;
            if !ownership.owners.contains_key(&source) {
                ownership
                    .sources
                    .entry(id.to_owned())
                    .or_default()
                    .insert(OwnerSource {
                        path: source,
                        target: PathBuf::new(),
                        lexical: "authored orphan".to_owned(),
                        verifier_cfg: false,
                        kind: SourceKind::File,
                    });
            }
        }
    }
    Ok(ownership)
}

/// Every crate a workspace member's sources import, in any target and under
/// any `cfg`, is a direct dependency that its manifest declares and the
/// lockfile resolves.
#[test]
#[trace("NFR-002-M-1")]
fn every_imported_crate_is_a_declared_and_locked_dependency() {
    let metadata = metadata();
    let findings =
        import_findings(&root(), &metadata).expect("Cargo-target source ownership resolves");
    assert!(
        findings.is_empty(),
        "imported crates that no manifest declares: {findings:#?}"
    );
}

fn import_findings(workspace: &Path, metadata: &Value) -> Result<Vec<String>, String> {
    let ownership = source_ownership(workspace, metadata)?;
    let members = array(metadata, "workspace_members");
    assert!(!members.is_empty(), "the workspace has members");
    let mut findings = Vec::new();
    for member in members {
        let id = member.as_str().expect("member id");
        let package = package(metadata, id);
        let package_name = text(package, "name");
        let mut dependencies: BTreeSet<String> = direct_dependencies(metadata, id)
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
        let mut imports = Imports::default();
        for source in ownership.sources.get(id).into_iter().flatten() {
            let content = fs::read_to_string(&source.path)
                .map_err(|error| format!("{}: {error}", source.path.display()))?;
            imports.read_with_guard(
                &source.path.display().to_string(),
                &content,
                source.verifier_cfg,
                source.kind,
            );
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
    Ok(findings)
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

struct OwnerFixture(tempfile::TempDir);

impl OwnerFixture {
    fn new(host: &str) -> Self {
        let fixture = Self(tempfile::tempdir().expect("owner fixture"));
        fixture.write(
            "Cargo.toml",
            "[workspace]\nmembers=['host','stored','dependency']\nresolver='2'\n",
        );
        fixture.write("host/Cargo.toml", &format!(
            "[package]\nname='{host}'\nversion='0.1.0'\nedition='2021'\nbuild='build.rs'\n\
             [features]\nrare=[]\ntest-support=[]\n\
             [dependencies]\nreviewed-dependency={{path='../dependency'}}\n\
             [build-dependencies]\nreviewed-dependency={{path='../dependency'}}\n\
             [dev-dependencies]\nreviewed-dependency={{path='../dependency'}}\n\
             [[bin]]\nname='owner-bin'\npath='src/main.rs'\n\
             [[test]]\nname='owner-test'\npath='tests/route.rs'\n\
             [[example]]\nname='owner-example'\npath='examples/demo.rs'\nrequired-features=['rare']\n\
             [[bench]]\nname='owner-bench'\npath='benches/measure.rs'\nharness=false\n"
        ));
        for (directory, name) in [
            ("stored", "stored-source"),
            ("dependency", "reviewed-dependency"),
        ] {
            fixture.write(
                &format!("{directory}/Cargo.toml"),
                &format!("[package]\nname='{name}'\nversion='0.1.0'\nedition='2021'\n"),
            );
            fixture.write(&format!("{directory}/src/lib.rs"), "pub fn present() {}\n");
        }
        for file in ["host/src/lib.rs", "host/tests/route.rs"] {
            fixture.write(file, "pub fn present() {}\n");
        }
        for file in [
            "host/src/main.rs",
            "host/examples/demo.rs",
            "host/benches/measure.rs",
            "host/build.rs",
        ] {
            fixture.write(file, "fn main() {}\n");
        }
        fixture.write("Cargo.lock", &format!(
            "version=4\n[[package]]\nname='{host}'\nversion='0.1.0'\ndependencies=['reviewed-dependency']\n\
             [[package]]\nname='reviewed-dependency'\nversion='0.1.0'\n\
             [[package]]\nname='stored-source'\nversion='0.1.0'\n"
        ));
        fixture
    }

    fn root(&self) -> &Path {
        self.0.path()
    }

    fn write(&self, relative: &str, source: &str) {
        let path = self.root().join(relative);
        fs::create_dir_all(path.parent().expect("fixture parent")).unwrap();
        fs::write(path, source).unwrap();
    }

    fn metadata(&self) -> Value {
        let output = Command::new(env!("CARGO"))
            .current_dir(self.root())
            .args([
                "metadata",
                "--locked",
                "--offline",
                "--all-features",
                "--format-version",
                "1",
            ])
            .output()
            .expect("read real fixture target metadata");
        assert!(
            output.status.success(),
            "fixture metadata: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        serde_json::from_slice(&output.stdout).expect("fixture metadata JSON")
    }

    fn id(metadata: &Value, name: &str) -> String {
        let package = array(metadata, "packages")
            .iter()
            .find(|package| package["name"] == name)
            .expect("fixture package");
        text(package, "id").to_owned()
    }
}

#[test]
#[trace("NFR-002-M-1")]
fn logical_owners_follow_all_cargo_targets_and_cfgs() {
    let fixture = OwnerFixture::new("logical-host");
    let targets = [
        ("src/lib.rs", "lib", "#[cfg(test)]", "../../"),
        ("src/main.rs", "bin", "#[cfg(windows)]", "../../"),
        ("tests/route.rs", "test", "", "../../"),
        (
            "examples/demo.rs",
            "example",
            "#[cfg(feature=\"rare\")]",
            "../../",
        ),
        (
            "benches/measure.rs",
            "bench",
            "#[cfg(feature=\"test-support\")]",
            "../../",
        ),
        ("build.rs", "custom-build", "#[cfg(test)]", "../"),
    ];
    for (file, kind, cfg, prefix) in targets {
        fixture.write(
            &format!("stored/src/route_{kind}.rs"),
            "use reviewed_dependency::present;\n",
        );
        fixture.write(
            &format!("host/{file}"),
            &format!(
                "{cfg}\n#[path=\"{prefix}stored/src/route_{kind}.rs\"]\nmod shared;\nfn main() {{}}\n"
            ),
        );
    }
    let metadata = fixture.metadata();
    let host = OwnerFixture::id(&metadata, "logical-host");
    let storage = OwnerFixture::id(&metadata, "stored-source");
    let storage_targets: BTreeSet<_> = array(package(&metadata, &storage), "targets")
        .iter()
        .map(|target| {
            Path::new(text(target, "src_path"))
                .canonicalize()
                .expect("storage target source")
        })
        .collect();
    let kinds: BTreeSet<_> = array(package(&metadata, &host), "targets")
        .iter()
        .flat_map(|target| {
            array(target, "kind")
                .iter()
                .map(|kind| kind.as_str().unwrap())
        })
        .collect();
    assert_eq!(
        kinds,
        BTreeSet::from(["lib", "bin", "test", "example", "bench", "custom-build"])
    );
    let ownership =
        source_ownership(fixture.root(), &metadata).expect("all cfg module sources resolve");
    for (_, kind, _, _) in targets {
        let source = fixture
            .root()
            .join(format!("stored/src/route_{kind}.rs"))
            .canonicalize()
            .unwrap();
        assert!(
            !storage_targets.contains(&source),
            "{kind} helper must not be a storage-package target root"
        );
        assert_eq!(
            ownership.owners[&source],
            BTreeSet::from([host.clone()]),
            "{kind}"
        );
    }
    assert!(import_findings(fixture.root(), &metadata)
        .unwrap()
        .is_empty());
}

#[test]
#[trace("NFR-002-M-1")]
fn logical_owners_check_every_compiling_package() {
    let fixture = OwnerFixture::new("logical-host");
    fixture.write(
        "stored/src/shared.rs",
        "use reviewed_dependency::present;\n",
    );
    fixture.write(
        "host/src/lib.rs",
        "#[path=\"../../stored/src/shared.rs\"] mod shared;\n",
    );
    let metadata = fixture.metadata();
    assert!(import_findings(fixture.root(), &metadata)
        .unwrap()
        .is_empty());
    fixture.write("stored/src/lib.rs", "mod shared;\n");
    let source = fixture
        .root()
        .join("stored/src/shared.rs")
        .canonicalize()
        .unwrap();
    let ownership = source_ownership(fixture.root(), &metadata).unwrap();
    assert_eq!(
        ownership.owners[&source],
        BTreeSet::from([
            OwnerFixture::id(&metadata, "logical-host"),
            OwnerFixture::id(&metadata, "stored-source"),
        ])
    );
    assert_eq!(
        import_findings(fixture.root(), &metadata).unwrap(),
        ["stored-source: `reviewed_dependency`"]
    );
}

#[test]
#[trace("NFR-002-M-1")]
fn logical_owners_preserve_text_read_orphan_fallback() {
    let fixture = OwnerFixture::new("logical-host");
    fixture.write(
        "stored/src/shared.rs",
        "use reviewed_dependency::present;\n",
    );
    fixture.write(
        "host/src/lib.rs",
        "\
        /// ../../stored/src/shared.rs is fixture text, not a module.\n\
        const TEXT: &str = include_str!(\"../../stored/src/shared.rs\");\n\
        const BYTES: &[u8] = include_bytes!(\"../../stored/src/shared.rs\");\n\
        const PATH: &str = \"../../stored/src/shared.rs\";\n",
    );
    let metadata = fixture.metadata();
    let source = fixture
        .root()
        .join("stored/src/shared.rs")
        .canonicalize()
        .unwrap();
    let ownership = source_ownership(fixture.root(), &metadata).unwrap();
    assert!(!ownership.owners.contains_key(&source));
    assert_eq!(
        import_findings(fixture.root(), &metadata).unwrap(),
        ["stored-source: `reviewed_dependency`"]
    );
}

#[test]
#[trace("NFR-002-M-1")]
fn logical_owners_retain_unregistered_sources() {
    let fixture = OwnerFixture::new("logical-host");
    fixture.write(
        "stored/src/orphan.rs",
        "use missing_orphan_dependency::Thing;\n",
    );
    let metadata = fixture.metadata();
    assert_eq!(
        import_findings(fixture.root(), &metadata).unwrap(),
        ["stored-source: `missing_orphan_dependency`"]
    );
}

#[test]
#[trace("NFR-002-M-1")]
fn logical_owners_preserve_each_verifier_context() {
    let fixture = OwnerFixture::new("fsl-eval");
    let manifest = fs::read_to_string(fixture.root().join("host/Cargo.toml")).unwrap();
    fixture.write("host/Cargo.toml", &format!(
        "{manifest}\n[package.metadata.ix-dependency-inventory.verifier-only]\nvstd='verus_keep_ghost'\n"
    ));
    fixture.write(
        "stored/src/ghost.rs",
        "#![cfg(verus_keep_ghost)]\nuse vstd::prelude::*;\n",
    );
    fixture.write(
        "host/src/lib.rs",
        "#[path=\"../../stored/src/ghost.rs\"] mod ghost;\n",
    );
    let metadata = fixture.metadata();
    assert!(import_findings(fixture.root(), &metadata)
        .unwrap()
        .is_empty());
    fixture.write("stored/src/ghost.rs", "use vstd::prelude::*;\n");
    fixture.write(
        "host/src/lib.rs",
        "#[cfg(verus_keep_ghost)]\n#[path=\"../../stored/src/ghost.rs\"] mod guarded;\n",
    );
    assert!(import_findings(fixture.root(), &metadata)
        .unwrap()
        .is_empty());
    fixture.write(
        "host/src/lib.rs",
        "\
        #[cfg(verus_keep_ghost)]\n#[path=\"../../stored/src/ghost.rs\"] mod guarded;\n\
        #[path=\"../../stored/src/ghost.rs\"] mod unguarded;\n",
    );
    let source = fixture
        .root()
        .join("stored/src/ghost.rs")
        .canonicalize()
        .unwrap();
    let ownership = source_ownership(fixture.root(), &metadata).unwrap();
    let id = OwnerFixture::id(&metadata, "fsl-eval");
    let contexts: BTreeSet<_> = ownership.sources[&id]
        .iter()
        .filter(|context| context.path == source)
        .map(|context| context.verifier_cfg)
        .collect();
    assert_eq!(contexts, BTreeSet::from([false, true]));
    assert_eq!(
        import_findings(fixture.root(), &metadata).unwrap(),
        [format!(
            "{}: `vstd` import is not under `cfg(verus_keep_ghost)`",
            source.display()
        )]
    );
}

#[test]
#[trace("NFR-002-M-1")]
fn logical_owners_follow_shared_includes_in_distinct_logical_hosts() {
    let fixture = OwnerFixture::new("logical-host");
    fixture.write(
        "host/src/lib.rs",
        "\
        mod inline_host { include!(\"../../stored/src/shared/body.rs\"); }\n\
        #[path=\"hosts/path_host.rs\"] mod path_host;\n",
    );
    fixture.write(
        "host/src/hosts/path_host.rs",
        "include!(\"../../../stored/src/shared/body.rs\");\n",
    );
    fixture.write(
        "stored/src/shared/body.rs",
        "\
        use reviewed_dependency::present as _;\nmod ordinary;\n\
        #[path=\"selected.rs\"] mod selected;\ninclude!(\"nested/middle.rs\");\n",
    );
    fixture.write(
        "stored/src/shared/ordinary.rs",
        "use reviewed_dependency::present as _;\nmod leaf;\n",
    );
    fixture.write(
        "stored/src/shared/ordinary/leaf.rs",
        "use reviewed_dependency::present as _;\n",
    );
    fixture.write(
        "stored/src/shared/selected.rs",
        "use reviewed_dependency::present as _;\n",
    );
    fixture.write(
        "stored/src/shared/nested/middle.rs",
        "include!(\"leaf.rs\");\n",
    );
    fixture.write(
        "stored/src/shared/nested/leaf.rs",
        "use reviewed_dependency::present as _;\n",
    );
    let decoys = [
        "host/src/inline_host/ordinary.rs",
        "host/src/inline_host/selected.rs",
        "host/src/hosts/ordinary.rs",
        "host/src/hosts/selected.rs",
        "stored/src/shared/body/ordinary.rs",
        "stored/src/shared/body/selected.rs",
    ];
    for source in decoys {
        fixture.write(source, "pub fn sentinel() {}\n");
    }
    let metadata = fixture.metadata();
    let owner = OwnerFixture::id(&metadata, "logical-host");
    let ownership = source_ownership(fixture.root(), &metadata).unwrap();
    for relative in [
        "body.rs",
        "ordinary.rs",
        "ordinary/leaf.rs",
        "selected.rs",
        "nested/middle.rs",
        "nested/leaf.rs",
    ] {
        let source = fixture
            .root()
            .join("stored/src/shared")
            .join(relative)
            .canonicalize()
            .unwrap();
        assert_eq!(
            ownership.owners[&source],
            BTreeSet::from([owner.clone()]),
            "{relative}"
        );
    }
    let body = fixture
        .root()
        .join("stored/src/shared/body.rs")
        .canonicalize()
        .unwrap();
    let hosts: BTreeSet<_> = ownership.sources[&owner]
        .iter()
        .filter(|source| source.path == body)
        .map(|source| source.lexical.rsplit("::").next().unwrap())
        .collect();
    assert_eq!(hosts, BTreeSet::from(["inline_host", "path_host"]));
    for relative in decoys {
        assert!(
            !ownership
                .owners
                .contains_key(&fixture.root().join(relative).canonicalize().unwrap()),
            "{relative}"
        );
    }
    assert!(import_findings(fixture.root(), &metadata)
        .unwrap()
        .is_empty());
}

#[test]
#[trace("NFR-002-M-1")]
fn logical_owners_read_statement_and_expression_include_fragments() {
    let fixture = OwnerFixture::new("logical-host");
    fixture.write(
        "host/src/lib.rs",
        "\
        const VALUE: u8 = include!(\"../../stored/src/block.expr\");\n\
        fn f() { include!(\"../../stored/src/block.expr\"); }\n",
    );
    fixture.write(
        "stored/src/block.expr",
        "{ use reviewed_dependency::present; include!(\"value.expr\") }",
    );
    fixture.write(
        "stored/src/value.expr",
        "{ use reviewed_dependency::present; 7u8 }",
    );
    let metadata = fixture.metadata();
    let owner = OwnerFixture::id(&metadata, "logical-host");
    let ownership = source_ownership(fixture.root(), &metadata).unwrap();
    let source = fixture
        .root()
        .join("stored/src/block.expr")
        .canonicalize()
        .unwrap();
    let kinds: BTreeSet<_> = ownership.sources[&owner]
        .iter()
        .filter(|context| context.path == source)
        .map(|context| context.kind)
        .collect();
    assert_eq!(
        kinds,
        BTreeSet::from([SourceKind::Expression, SourceKind::Statement])
    );
    let nested = fixture
        .root()
        .join("stored/src/value.expr")
        .canonicalize()
        .unwrap();
    assert_eq!(ownership.owners[&nested], BTreeSet::from([owner]));
    assert!(import_findings(fixture.root(), &metadata)
        .unwrap()
        .is_empty());
}

#[test]
#[trace("NFR-002-M-1")]
fn logical_owners_preserve_include_level_and_parent_verifier_guards() {
    let fixture = OwnerFixture::new("fsl-eval");
    let manifest = fs::read_to_string(fixture.root().join("host/Cargo.toml")).unwrap();
    fixture.write("host/Cargo.toml", &format!(
        "{manifest}\n[package.metadata.ix-dependency-inventory.verifier-only]\nvstd='verus_keep_ghost'\n"
    ));
    fixture.write("stored/src/ghost.rs", "use vstd::prelude::*;\n");
    fixture.write(
        "host/src/lib.rs",
        "\
        #[cfg(verus_keep_ghost)] include!(\"../../stored/src/ghost.rs\");\n\
        #[cfg(any())] include!(\"missing-item.rs\");\n\
        fn held_statement() { #[cfg(any())] include!(\"missing-statement.rs\"); }\n",
    );
    let metadata = fixture.metadata();
    assert!(import_findings(fixture.root(), &metadata)
        .unwrap()
        .is_empty());
    fixture.write(
        "host/src/lib.rs",
        "\
        #[cfg(verus_keep_ghost)] mod guarded { include!(\"../../stored/src/ghost.rs\"); }\n",
    );
    assert!(import_findings(fixture.root(), &metadata)
        .unwrap()
        .is_empty());
    fixture.write(
        "host/src/lib.rs",
        "\
        #[cfg(verus_keep_ghost)] mod guarded { include!(\"../../stored/src/ghost.rs\"); }\n\
        include!(\"../../stored/src/ghost.rs\");\n",
    );
    let source = fixture
        .root()
        .join("stored/src/ghost.rs")
        .canonicalize()
        .unwrap();
    assert_eq!(
        import_findings(fixture.root(), &metadata).unwrap(),
        [format!(
            "{}: `vstd` import is not under `cfg(verus_keep_ghost)`",
            source.display()
        )]
    );
    fixture.write("stored/src/ghost.expr", "{ use vstd::prelude::*; 7u8 }");
    fixture.write(
        "host/src/lib.rs",
        "\
        #[cfg(verus_keep_ghost)] include!(\"../../stored/src/ghost.rs\");\n\
        fn f() { #[cfg(verus_keep_ghost)] include!(\"../../stored/src/ghost.expr\"); }\n",
    );
    assert!(import_findings(fixture.root(), &metadata)
        .unwrap()
        .is_empty());
}

#[test]
#[trace("NFR-002-M-1")]
fn logical_owners_preserve_nested_parent_include_guards() {
    let fixture = OwnerFixture::new("fsl-eval");
    let manifest = fs::read_to_string(fixture.root().join("host/Cargo.toml")).unwrap();
    fixture.write("host/Cargo.toml", &format!(
        "{manifest}\n[package.metadata.ix-dependency-inventory.verifier-only]\nvstd='verus_keep_ghost'\n"
    ));
    fixture.write("stored/src/ghost.expr", "{ use vstd::prelude::*; 7 }");
    let metadata = fixture.metadata();
    let owner = OwnerFixture::id(&metadata, "fsl-eval");
    let ghost = fixture
        .root()
        .join("stored/src/ghost.expr")
        .canonicalize()
        .unwrap();
    let routes = [
        ("local", "fn f() {", "let _ =", ";", "let _ =", "; }"),
        (
            "impl method",
            "struct S; impl S {",
            "fn f() { let _ =",
            "; }",
            "fn g() { let _ =",
            "; } }",
        ),
        (
            "trait default method",
            "trait T {",
            "fn f() { let _ =",
            "; }",
            "fn g() { let _ =",
            "; } }",
        ),
        (
            "impl const",
            "struct S; impl S {",
            "const G: u8 =",
            ";",
            "const U: u8 =",
            "; }",
        ),
        (
            "trait default const",
            "trait T {",
            "const G: u8 =",
            ";",
            "const U: u8 =",
            "; }",
        ),
        (
            "match arm",
            "fn f(x: u8) -> u8 { match x {",
            "0 =>",
            ",",
            "1 =>",
            ", _ => 0 } }",
        ),
        ("variant", "enum E {", "G =", "+1,", "U =", "+2, Z = 0 }"),
        ("field", "struct S {", "g: [u8;", "],", "u: [u8;", "] }"),
        (
            "field value",
            "#[derive(Default)] struct S { g: u8, u: u8 } fn f() { let _ = S {",
            "g:",
            ",",
            "u:",
            ", ..S::default() }; }",
        ),
        (
            "type parameter",
            "trait T<",
            "G = [u8;",
            "],",
            "U = [u8;",
            "]> {}",
        ),
        (
            "const parameter",
            "trait T<",
            "const G: usize = {",
            "},",
            "const U: usize = {",
            "}> {}",
        ),
        (
            "typed argument",
            "fn f(",
            "_: [u8;",
            "],",
            "_: [u8;",
            "]) {}",
        ),
        (
            "bare fn argument",
            "type F = fn(",
            "[u8;",
            "],",
            "[u8;",
            "]);",
        ),
    ];
    for (route, prefix, first, between, second, suffix) in routes {
        let render =
            |first_guard: &str, first_path: &str, second_guard: &str, second_path: &str| {
                format!(
                    "{prefix}{first_guard} {first} include!(\"{first_path}\"){between}\n\
                 {second_guard} {second} include!(\"{second_path}\"){suffix}"
                )
            };
        fixture.write(
            "host/src/lib.rs",
            &render(
                "#[cfg(any())]",
                "absent-first.expr",
                "#[cfg(any())]",
                "absent-second.expr",
            ),
        );
        let findings = import_findings(fixture.root(), &metadata).unwrap();
        assert_eq!(
            findings,
            ["fsl-eval: verifier-only crate `vstd` is declared but not imported"],
            "{route}: excluded parents must not open included files; findings: {findings:#?}"
        );
        fixture.write(
            "host/src/lib.rs",
            &render(
                "#[cfg(verus_keep_ghost)]",
                "../../stored/src/ghost.expr",
                "#[cfg(any())]",
                "absent-second.expr",
            ),
        );
        let ownership = source_ownership(fixture.root(), &metadata).unwrap();
        assert_eq!(
            ownership.owners[&ghost],
            BTreeSet::from([owner.clone()]),
            "{route}"
        );
        let guards: BTreeSet<_> = ownership.sources[&owner]
            .iter()
            .filter(|source| source.path == ghost)
            .map(|source| source.verifier_cfg)
            .collect();
        assert_eq!(guards, BTreeSet::from([true]), "{route}");
        let findings = import_findings(fixture.root(), &metadata).unwrap();
        assert!(
            findings.is_empty(),
            "{route}: the included import retains its parent guard; findings: {findings:#?}"
        );
        fixture.write(
            "host/src/lib.rs",
            &render(
                "#[cfg(verus_keep_ghost)]",
                "../../stored/src/ghost.expr",
                "",
                "../../stored/src/ghost.expr",
            ),
        );
        let ownership = source_ownership(fixture.root(), &metadata).unwrap();
        let guards: BTreeSet<_> = ownership.sources[&owner]
            .iter()
            .filter(|source| source.path == ghost)
            .map(|source| source.verifier_cfg)
            .collect();
        assert_eq!(guards, BTreeSet::from([false, true]), "{route}");
        assert_eq!(
            import_findings(fixture.root(), &metadata).unwrap(),
            [format!(
                "{}: `vstd` import is not under `cfg(verus_keep_ghost)`",
                ghost.display()
            )],
            "{route}: the first parent's guard must not reach its sibling"
        );
    }
}

#[test]
#[trace("NFR-002-M-1")]
fn logical_owners_reject_nonliteral_missing_and_cyclic_includes() {
    let fixture = OwnerFixture::new("logical-host");
    let metadata = fixture.metadata();
    fixture.write(
        "host/src/lib.rs",
        "include!(concat!(env!(\"CARGO_MANIFEST_DIR\"), \"/body.rs\"));",
    );
    let error = import_findings(fixture.root(), &metadata)
        .err()
        .expect("nonliteral include paths are not guessed");
    assert!(
        error.contains("unsupported nonliteral include!") && error.contains("host/src/lib.rs"),
        "{error}"
    );
    fixture.write("host/src/lib.rs", "include!(\"missing.rs\");");
    let error = import_findings(fixture.root(), &metadata)
        .err()
        .expect("unreadable included sources fail");
    assert!(
        error.contains("host/src/lib.rs") && error.contains("missing.rs"),
        "{error}"
    );
    fixture.write("host/src/lib.rs", "type Unknown = include!(\"type.rs\");");
    let error = import_findings(fixture.root(), &metadata)
        .err()
        .expect("unsupported include grammar fails without assigning an owner");
    assert!(
        error.contains("unsupported executable include! position")
            && error.contains("host/src/lib.rs"),
        "{error}"
    );
    fixture.write("host/src/lib.rs", "include!(\"../../stored/src/a.rs\");");
    fixture.write("stored/src/a.rs", "include!(\"b.rs\");");
    fixture.write("stored/src/b.rs", "include!(\"a.rs\");");
    let error = import_findings(fixture.root(), &metadata)
        .err()
        .expect("ancestry-local include cycles fail");
    assert!(
        error.contains("include cycle") && error.contains("stored/src/a.rs"),
        "{error}"
    );
    fixture.write(
        "host/src/lib.rs",
        "const VALUE: u8 = include!(\"../../stored/src/bad.expr\");",
    );
    fixture.write("stored/src/bad.expr", "let not_an_expression = 0;");
    let error = import_findings(fixture.root(), &metadata)
        .err()
        .expect("invalid expression fragments fail");
    assert!(
        error.contains("host/src/lib.rs") && error.contains("bad.expr"),
        "{error}"
    );
}

#[test]
#[trace("NFR-002-M-1")]
fn logical_owners_preserve_never_compiled_and_resolution_failures() {
    let fixture = OwnerFixture::new("logical-host");
    let metadata = fixture.metadata();
    fixture.write("host/src/lib.rs", "mod missing;\n");
    let error = import_findings(fixture.root(), &metadata)
        .err()
        .expect("missing registered modules fail");
    assert!(
        error.contains("host/src/lib.rs") && error.contains("missing/mod.rs"),
        "{error}"
    );
    fixture.write("host/src/lib.rs", "#[path=\"lib.rs\"] mod recursive;\n");
    let error = import_findings(fixture.root(), &metadata)
        .err()
        .expect("module cycles fail");
    assert!(
        error.contains("module cycle") && error.contains("host/src/lib.rs"),
        "{error}"
    );
    fixture.write(
        "stored/src/held.rs",
        "#![cfg(any())]\nuse excluded_dependency::Thing;\n",
    );
    fixture.write(
        "host/src/lib.rs",
        "\
        #[path=\"../../stored/src/held.rs\"] mod held_file;\n\
        #[cfg(any())] #[path=\"absent.rs\"] mod held_module;\n\
        #[cfg(any())] fn held_function() { include!(\"absent.rs\"); }\n",
    );
    assert!(import_findings(fixture.root(), &metadata)
        .unwrap()
        .is_empty());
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
