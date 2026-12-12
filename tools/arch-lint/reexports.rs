// SPDX-License-Identifier: AGPL-3.0-or-later
//! Path resolution by ownership over the FSL crates: which module defines the
//! item a path reaches.
//!
//! [`Workspace::load`] reads the module tree of every `<root>/fsl-*/src/lib.rs`,
//! under the crate name its manifest gives, with `mod x;` files, `#[path]` and `include!`d files, and leaves out
//! `#[cfg(test)]` and `test-support` items. [`Workspace::definitions`] follows
//! `pub use` re-exports (renames, nested groups, globs), `type` aliases and a
//! module's own `use` bindings until it reaches the defining module. A crate
//! renamed by `extern crate .. as` at the root, or by a `package =`
//! dependency, is read as the crate it renames.
//!
//! Names a macro generates are not seen: such a path resolves as far as the
//! last re-export that names it.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use ix_trace_rs::implements;
use proc_macro2::{Delimiter, TokenStream, TokenTree};
use syn::spanned::Spanned;
use syn::visit::Visit;

use crate::error::{Code, Error, Result};
use crate::walk::{item_attributes, test_only, UseLeafKind};

/// A path as its segments, the first one a crate name once it is absolute.
pub type Segments = Vec<String>;

/// Bound on the alias hops of one resolution, so that a self-feeding alias
/// ends.
const MAX_HOPS: usize = 4096;

/// How a reference is written.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Form {
    /// A `use` leaf that binds one name.
    Use,
    /// A glob `use`; the segments name the module it globs.
    Glob,
    /// A path in an item, an expression, a type, a pattern or a macro's
    /// arguments.
    Path,
    /// The name of a method call, `receiver.name(..)`; one segment.
    Method,
}

/// One path written in shipped code.
#[derive(Clone, Debug)]
pub struct Reference {
    /// The file, relative to the workspace root.
    pub file: String,
    /// The 1-based line.
    pub line: usize,
    /// The module that writes it.
    pub module: Segments,
    /// The segments as written.
    pub written: Segments,
    /// How it is written.
    pub form: Form,
    /// A `use` other modules can name: any visibility but private.
    pub exported: bool,
}

/// A name a `use` or a `type` alias binds in a module.
#[derive(Clone, Debug)]
struct Binding {
    /// Plain `pub`: other crates can name it.
    public: bool,
    /// As written, until [`Workspace::absolutize`].
    target: Segments,
    /// The target started with `::`.
    external: bool,
}

#[derive(Debug, Default)]
struct Module {
    /// Names of the items defined here, and whether each is plain `pub`.
    defines: BTreeMap<String, bool>,
    /// Module-level `use` and `type` alias bindings.
    uses: BTreeMap<String, Vec<Binding>>,
    /// `use` bindings written inside a body: no other module sees them.
    local: BTreeMap<String, Vec<Binding>>,
    /// Glob `use`s.
    globs: Vec<Binding>,
}

/// The module trees of the FSL crates.
#[derive(Debug, Default)]
pub struct Workspace {
    /// Boundary checks also inspect default-off production feature code.
    include_test_support: bool,
    modules: BTreeMap<Segments, Module>,
    references: Vec<Reference>,
    /// For each crate, the other names it knows crates by: its manifest's
    /// `package =` dependencies and its root's `extern crate .. as`.
    renames: BTreeMap<String, BTreeMap<String, String>>,
    /// The paths written in the public signatures of each module's items, as
    /// (module, item or `impl` self type as written, path as written).
    signature_paths: Vec<(Segments, Segments, Segments)>,
    /// `signature_paths`, by the item's defining path.
    signatures: BTreeMap<Segments, Vec<(Segments, Segments)>>,
}

/// One module body still to read.
struct Pending {
    module: Segments,
    /// The file the items are in, relative to the workspace root.
    file: PathBuf,
    /// The directory the module's `mod x;` files are in.
    children: PathBuf,
    items: Vec<syn::Item>,
}

fn parse(root: &Path, file: &Path) -> Result<Vec<syn::Item>> {
    let path = root.join(file);
    let source = fs::read_to_string(&path).map_err(|source| Error::io(&path, source))?;
    syn::parse_file(&source)
        .map(|parsed| parsed.items)
        .map_err(|source| Error::source_parse(&path, source))
}

fn path_attribute(attrs: &[syn::Attribute]) -> Option<String> {
    attrs.iter().find_map(|attr| match &attr.meta {
        syn::Meta::NameValue(meta) if meta.path.is_ident("path") => match &meta.value {
            syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Str(value),
                ..
            }) => Some(value.value()),
            _ => None,
        },
        _ => None,
    })
}

/// The directory a file's `mod x;` children are in.
fn child_dir(file: &Path) -> PathBuf {
    let parent = file.parent().unwrap_or_else(|| Path::new(""));
    match file.file_stem().and_then(|stem| stem.to_str()) {
        Some("lib" | "main" | "mod") | None => parent.to_path_buf(),
        Some(stem) => parent.join(stem),
    }
}

/// The manifest in `directory`, or an empty one when there is none.
fn manifest(directory: &Path) -> Result<toml::Table> {
    let path = directory.join("Cargo.toml");
    if !path.is_file() {
        return Ok(toml::Table::new());
    }
    let source = fs::read_to_string(&path).map_err(|source| Error::io(&path, source))?;
    source.parse().map_err(|source| {
        Error::new(
            Code::InvalidMetadata,
            format!("{source} ({})", path.display()),
        )
    })
}

fn ident(name: &str) -> String {
    name.replace('-', "_")
}

/// The `key = value` string of `table`.
#[ix_trace_rs::string_edge]
fn text<'a>(table: Option<&'a toml::Value>, key: &str) -> Option<&'a str> {
    table?.get(key)?.as_str()
}

/// The dependency renames of `manifest`, as (name in code, package). A
/// `workspace = true` entry takes its package from `shared`. Dev-dependencies
/// are not shipped.
#[implements("FR-400-AC-79")]
#[ix_trace_rs::string_edge]
fn dependency_renames(manifest: &toml::Table, shared: &toml::Table) -> Vec<(String, String)> {
    let inherited = shared
        .get("workspace")
        .and_then(|workspace| workspace.get("dependencies"));
    let targets = manifest
        .get("target")
        .and_then(toml::Value::as_table)
        .into_iter()
        .flat_map(|targets| targets.values())
        .filter_map(|target| target.get("dependencies"));
    manifest
        .get("dependencies")
        .into_iter()
        .chain(targets)
        .filter_map(toml::Value::as_table)
        .flatten()
        .filter_map(|(key, entry)| {
            let entry = if entry.get("workspace").and_then(toml::Value::as_bool) == Some(true) {
                inherited.and_then(|inherited| inherited.get(key))
            } else {
                Some(entry)
            };
            text(entry, "package").map(|package| (ident(key), package.to_owned()))
        })
        .collect()
}

impl Workspace {
    /// Read every `<root>/fsl-*/src/lib.rs` module tree. A crate is named by
    /// its manifest's `[lib]` or package name, or by its directory when it
    /// has no manifest.
    #[implements("FR-400-AC-79")]
    pub fn load(root: &Path) -> Result<Self> {
        Self::load_scoped(root, false)
    }

    /// Read the same module trees, retaining default-off `test-support` code.
    /// Actual `#[test]` and predicates requiring `test` remain excluded.
    #[implements("FR-059-AC-25")]
    pub fn load_with_test_support(root: &Path) -> Result<Self> {
        Self::load_scoped(root, true)
    }

    #[implements("FR-400-AC-79", "FR-059-AC-25")]
    fn load_scoped(root: &Path, include_test_support: bool) -> Result<Self> {
        let mut workspace = Self {
            include_test_support,
            ..Self::default()
        };
        let entries = fs::read_dir(root).map_err(|source| Error::io(root, source))?;
        let mut crates = Vec::new();
        for entry in entries {
            let entry = entry.map_err(|source| Error::io(root, source))?;
            let name = entry.file_name().to_string_lossy().into_owned();
            if name.starts_with("fsl-") && entry.path().join("src/lib.rs").is_file() {
                crates.push(name);
            }
        }
        crates.sort();
        let mut packages = BTreeMap::new();
        let mut manifests = Vec::new();
        for directory in crates {
            let manifest = manifest(&root.join(&directory))?;
            let package = text(manifest.get("package"), "name")
                .unwrap_or(&directory)
                .to_owned();
            let name = ident(text(manifest.get("lib"), "name").unwrap_or(&package));
            packages.insert(package, name.clone());
            manifests.push((directory, name, manifest));
        }
        let shared = self::manifest(root)?;
        for (directory, name, manifest) in manifests {
            let renames = workspace.renames.entry(name.clone()).or_default();
            for (alias, package) in dependency_renames(&manifest, &shared) {
                let target = packages
                    .get(&package)
                    .cloned()
                    .unwrap_or_else(|| ident(&package));
                renames.insert(alias, target);
            }
            let file = PathBuf::from(&directory).join("src/lib.rs");
            let items = parse(root, &file)?;
            workspace.read_crate(
                root,
                Pending {
                    module: vec![name],
                    children: child_dir(&file),
                    file,
                    items,
                },
            )?;
        }
        workspace.absolutize();
        workspace.index_signatures();
        Ok(workspace)
    }

    /// Whether the resolver loaded this crate's actual library root.
    #[implements("FR-059-AC-25")]
    pub fn has_crate(&self, krate: &str) -> bool {
        self.modules.contains_key(&vec![krate.to_owned()])
    }

    #[implements("FR-059-AC-25")]
    fn test_only(&self, attributes: &[syn::Attribute]) -> bool {
        if !self.include_test_support {
            return test_only(attributes);
        }
        attributes.iter().any(|attribute| {
            attribute.path().is_ident("test")
                || (attribute.path().is_ident("cfg")
                    && attribute.parse_args::<syn::Meta>().is_ok_and(|predicate| {
                        crate::walk::cfg_implies(&predicate, crate::walk::is_test_atom)
                    }))
        })
    }

    /// The paths written in the shipped code of the crate named `krate`.
    pub fn references<'a>(&'a self, krate: &'a str) -> impl Iterator<Item = &'a Reference> + 'a {
        self.references
            .iter()
            .filter(move |reference| reference.module.first().is_some_and(|first| first == krate))
    }

    #[implements("FR-400-AC-79", "FR-059-AC-25")]
    fn read_crate(&mut self, root: &Path, first: Pending) -> Result<()> {
        let mut pending = vec![first];
        while let Some(body) = pending.pop() {
            self.modules.entry(body.module.clone()).or_default();
            for item in body.items {
                if item_attributes(&item).is_some_and(|attrs| self.test_only(attrs)) {
                    continue;
                }
                match item {
                    syn::Item::Mod(item) => {
                        self.define(&body.module, &item.ident, &item.vis);
                        let mut module = body.module.clone();
                        module.push(item.ident.to_string());
                        let (file, children, items) = match item.content {
                            Some((_, items)) => (
                                body.file.clone(),
                                body.children.join(item.ident.to_string()),
                                items,
                            ),
                            None => {
                                let file = match path_attribute(&item.attrs) {
                                    Some(path) => body
                                        .file
                                        .parent()
                                        .unwrap_or_else(|| Path::new(""))
                                        .join(path),
                                    None => {
                                        let flat = body.children.join(format!("{}.rs", item.ident));
                                        if root.join(&flat).is_file() {
                                            flat
                                        } else {
                                            body.children
                                                .join(item.ident.to_string())
                                                .join("mod.rs")
                                        }
                                    }
                                };
                                let items = parse(root, &file)?;
                                (file.clone(), child_dir(&file), items)
                            }
                        };
                        pending.push(Pending {
                            module,
                            file,
                            children,
                            items,
                        });
                    }
                    syn::Item::Macro(item) if item.mac.path.is_ident("include") => {
                        // A generated file (`concat!(env!("OUT_DIR"), ..)`)
                        // is not in the source tree.
                        let Ok(path) = item.mac.parse_body::<syn::LitStr>() else {
                            continue;
                        };
                        let file = body
                            .file
                            .parent()
                            .unwrap_or_else(|| Path::new(""))
                            .join(path.value());
                        let items = parse(root, &file)?;
                        pending.push(Pending {
                            module: body.module.clone(),
                            children: body.children.clone(),
                            file,
                            items,
                        });
                    }
                    item => self.read_item(&body.module, &body.file, &item),
                }
            }
        }
        Ok(())
    }

    /// Key each recorded signature path by the item it belongs to.
    fn index_signatures(&mut self) {
        let mut signatures: BTreeMap<Segments, Vec<(Segments, Segments)>> = BTreeMap::new();
        for (module, item, written) in &self.signature_paths {
            for candidate in self.from_module(module, item) {
                for defined in self.definitions(&candidate) {
                    let entry = signatures.entry(defined).or_default();
                    entry.push((module.clone(), written.clone()));
                }
            }
        }
        self.signatures = signatures;
    }

    /// The definitions that the public signature of the item defined at
    /// `defined` names: a function's types and bounds; a type's public
    /// fields, variants, trait items and public inherent methods.
    #[implements("FR-060-AC-14")]
    pub fn signature_definitions(&self, defined: &[String]) -> BTreeSet<Segments> {
        let mut names = BTreeSet::new();
        for (module, written) in self.signatures.get(defined).into_iter().flatten() {
            for candidate in self.from_module(module, written) {
                names.extend(self.definitions(&candidate));
            }
        }
        names
    }

    fn define(&mut self, module: &[String], ident: &syn::Ident, vis: &syn::Visibility) {
        let public = matches!(vis, syn::Visibility::Public(_));
        let defines = &mut self.modules.entry(module.to_vec()).or_default().defines;
        *defines.entry(ident.to_string()).or_default() |= public;
    }

    fn bind(&mut self, module: &[String], name: String, binding: Binding) {
        let uses = &mut self.modules.entry(module.to_vec()).or_default().uses;
        uses.entry(name).or_default().push(binding);
    }

    fn read_item(&mut self, module: &[String], file: &Path, item: &syn::Item) {
        match item {
            syn::Item::Struct(item) => self.define(module, &item.ident, &item.vis),
            syn::Item::Enum(item) => self.define(module, &item.ident, &item.vis),
            syn::Item::Union(item) => self.define(module, &item.ident, &item.vis),
            syn::Item::Trait(item) => self.define(module, &item.ident, &item.vis),
            syn::Item::Fn(item) => self.define(module, &item.sig.ident, &item.vis),
            syn::Item::Const(item) => self.define(module, &item.ident, &item.vis),
            syn::Item::Static(item) => self.define(module, &item.ident, &item.vis),
            syn::Item::Type(item) => match &*item.ty {
                // An alias of a path is another spelling of that item.
                syn::Type::Path(path) if path.qself.is_none() => {
                    let binding = Binding {
                        public: matches!(item.vis, syn::Visibility::Public(_)),
                        target: segments_of(&path.path),
                        external: path.path.leading_colon.is_some(),
                    };
                    self.bind(module, item.ident.to_string(), binding);
                }
                _ => self.define(module, &item.ident, &item.vis),
            },
            syn::Item::ExternCrate(item) => self.extern_crate(module, item),
            _ => {}
        }
        if let Some((owner, paths)) = signature_of(item) {
            let written = paths
                .into_iter()
                .map(|path| (module.to_vec(), owner.clone(), path));
            self.signature_paths.extend(written);
        }
        let mut collector = Collector {
            workspace: self,
            module,
            file: file.to_string_lossy().into_owned(),
            in_body: 0,
        };
        collector.visit_item(item);
    }

    /// `extern crate` binds a name in its module; at the crate root, in every
    /// module of the crate.
    #[implements("FR-400-AC-79")]
    fn extern_crate(&mut self, module: &[String], item: &syn::ItemExternCrate) {
        let Some(krate) = module.first() else {
            return;
        };
        let name = item
            .rename
            .as_ref()
            .map_or(&item.ident, |(_, rename)| rename)
            .to_string();
        let written = vec![item.ident.to_string()];
        let target = if item.ident == "self" {
            vec![krate.clone()]
        } else {
            self.crate_path(krate, &written)
        };
        if let ([_], [renamed]) = (module, target.as_slice()) {
            let renames = self.renames.entry(krate.clone()).or_default();
            renames.insert(name.clone(), renamed.clone());
        }
        let binding = Binding {
            public: matches!(item.vis, syn::Visibility::Public(_)),
            target,
            external: true,
        };
        self.bind(module, name, binding);
    }

    /// `path`, which starts with a crate's name as `krate` knows it, under
    /// the name that crate has itself.
    fn crate_path(&self, krate: &str, path: &[String]) -> Segments {
        let mut path = path.to_vec();
        if let Some(first) = path.first_mut() {
            if let Some(renamed) = self.renames.get(krate).and_then(|names| names.get(first)) {
                first.clone_from(renamed);
            }
        }
        path
    }

    /// Rewrite every binding target to start with a crate name.
    fn absolutize(&mut self) {
        let mut rewritten = Vec::new();
        for (path, module) in &self.modules {
            let all = module
                .uses
                .iter()
                .chain(&module.local)
                .flat_map(|(name, list)| list.iter().map(move |binding| (name.as_str(), binding)))
                .chain(module.globs.iter().map(|binding| ("*", binding)));
            for (name, binding) in all {
                rewritten.push(self.absolute(path, &binding.target, binding.external, name));
            }
        }
        let mut rewritten = rewritten.into_iter();
        for module in self.modules.values_mut() {
            let all = module
                .uses
                .values_mut()
                .chain(module.local.values_mut())
                .flatten()
                .chain(&mut module.globs);
            for binding in all {
                if let Some(target) = rewritten.next() {
                    binding.target = target;
                }
            }
        }
    }

    /// `target`, written in `module` for the binding `name`, from a crate
    /// name on.
    fn absolute(
        &self,
        module: &[String],
        target: &[String],
        external: bool,
        name: &str,
    ) -> Segments {
        let Some((first, rest)) = target.split_first() else {
            return Vec::new();
        };
        let under = |base: &[String], rest: &[String]| base.iter().chain(rest).cloned().collect();
        let krate = module.first().map_or("", String::as_str);
        match first.as_str() {
            _ if external => self.crate_path(krate, target),
            "crate" => under(&module[..1], rest),
            "self" => under(module, rest),
            "super" => {
                let supers = target
                    .iter()
                    .take_while(|segment| *segment == "super")
                    .count();
                let keep = module.len().saturating_sub(supers).max(1);
                under(&module[..keep], &target[supers..])
            }
            _ => {
                let local = self.modules.get(module).is_some_and(|here| {
                    here.defines.contains_key(first)
                        || (!rest.is_empty() && first != name && here.uses.contains_key(first))
                });
                if local {
                    under(module, target)
                } else {
                    self.crate_path(krate, target)
                }
            }
        }
    }

    /// `written`, as a path of `module`, from a crate name on. A path whose
    /// first segment the module does not bind is taken as a crate path.
    #[implements("FR-400-AC-79")]
    pub fn from_module(&self, module: &[String], written: &[String]) -> Vec<Segments> {
        let Some((first, rest)) = written.split_first() else {
            return Vec::new();
        };
        if matches!(first.as_str(), "crate" | "self" | "super") {
            return vec![self.absolute(module, written, false, "")];
        }
        let here = self.modules.get(module);
        if let Some(bound) = here.and_then(|here| here.local.get(first)) {
            return bound
                .iter()
                .map(|binding| binding.target.iter().chain(rest).cloned().collect())
                .collect();
        }
        let relative: Segments = module.iter().chain(written).cloned().collect();
        let known = here.is_some_and(|here| {
            here.defines.contains_key(first)
                || here.uses.contains_key(first)
                || (!here.globs.is_empty() && self.found(&relative))
        });
        let krate = module.first().map_or("", String::as_str);
        vec![if known {
            relative
        } else {
            self.crate_path(krate, written)
        }]
    }

    /// Whether `path` reaches a definition through the loaded crates.
    fn found(&self, path: &[String]) -> bool {
        !self.walk(path).0.is_empty()
    }

    /// The paths that define what the absolute `path` reaches: each is the
    /// defining module, the item and any associated segments. A path that
    /// leaves the loaded crates, or names nothing they declare, is returned
    /// as far as it resolved.
    #[implements("FR-400-AC-79")]
    pub fn definitions(&self, path: &[String]) -> BTreeSet<Segments> {
        let (found, outside) = self.walk(path);
        if found.is_empty() {
            outside
        } else {
            found
        }
    }

    /// The definitions `path` reaches in the loaded crates, and the paths
    /// where it left them.
    fn walk(&self, path: &[String]) -> (BTreeSet<Segments>, BTreeSet<Segments>) {
        let mut found = BTreeSet::new();
        let mut outside = BTreeSet::new();
        let mut seen = BTreeSet::new();
        let mut candidates = vec![path.to_vec()];
        'candidates: while let Some(path) = candidates.pop() {
            if seen.len() >= MAX_HOPS || !seen.insert(path.clone()) {
                continue;
            }
            let mut length = 1;
            while length <= path.len() {
                let Some(module) = self.modules.get(&path[..length]) else {
                    outside.insert(path.clone());
                    continue 'candidates;
                };
                let Some(segment) = path.get(length) else {
                    break;
                };
                let rest = &path[length + 1..];
                if self.modules.contains_key(&path[..=length]) {
                    length += 1;
                } else if module.defines.contains_key(segment) {
                    break;
                } else if let Some(bound) = module.uses.get(segment) {
                    for binding in bound {
                        candidates.push(binding.target.iter().chain(rest).cloned().collect());
                    }
                    continue 'candidates;
                } else {
                    for glob in &module.globs {
                        candidates
                            .push(glob.target.iter().chain(&path[length..]).cloned().collect());
                    }
                    if module.globs.is_empty() {
                        outside.insert(path.clone());
                    }
                    continue 'candidates;
                }
            }
            found.insert(path);
        }
        (found, outside)
    }

    /// Every name a glob of the module at `path` brings into another crate,
    /// each as a path under the module that declares or binds it.
    #[implements("FR-400-AC-79")]
    pub fn glob_names(&self, path: &[String]) -> BTreeSet<Segments> {
        let mut names = BTreeSet::new();
        let mut seen = BTreeSet::new();
        let mut modules: Vec<Segments> = self.definitions(path).into_iter().collect();
        while let Some(path) = modules.pop() {
            if !seen.insert(path.clone()) {
                continue;
            }
            let Some(module) = self.modules.get(&path) else {
                continue;
            };
            let defined = module
                .defines
                .iter()
                .filter_map(|(name, public)| public.then_some(name));
            let bound = module
                .uses
                .iter()
                .filter(|(_, bound)| bound.iter().any(|binding| binding.public))
                .map(|(name, _)| name);
            for name in defined.chain(bound) {
                let mut item = path.clone();
                item.push(name.clone());
                names.insert(item);
            }
            for glob in module.globs.iter().filter(|glob| glob.public) {
                modules.extend(self.definitions(&glob.target));
            }
        }
        names
    }
}

/// The paths of the types in the signatures and fields visited.
#[derive(Default)]
struct TypePaths(Vec<Segments>);

impl<'ast> Visit<'ast> for TypePaths {
    fn visit_path(&mut self, path: &'ast syn::Path) {
        self.0.push(segments_of(path));
        syn::visit::visit_path(self, path);
    }

    // An array length is a value, not part of the named types.
    fn visit_expr(&mut self, _: &'ast syn::Expr) {}

    fn visit_vis_restricted(&mut self, _: &'ast syn::VisRestricted) {}
}

/// The item whose public signature `item` states, as its name or `impl` self
/// type is written, and the paths that signature names. `None` for an item
/// that is private or states none. A trait `impl` adds nothing: its signatures
/// are the trait's.
fn signature_of(item: &syn::Item) -> Option<(Segments, Vec<Segments>)> {
    let public = |vis: &syn::Visibility| matches!(vis, syn::Visibility::Public(_));
    let mut found = TypePaths::default();
    let name = match item {
        syn::Item::Fn(item) if public(&item.vis) => {
            found.visit_signature(&item.sig);
            &item.sig.ident
        }
        syn::Item::Const(item) if public(&item.vis) => {
            found.visit_type(&item.ty);
            &item.ident
        }
        syn::Item::Static(item) if public(&item.vis) => {
            found.visit_type(&item.ty);
            &item.ident
        }
        // An alias of a path is resolved as a re-export instead.
        syn::Item::Type(item) if public(&item.vis) => {
            found.visit_type(&item.ty);
            &item.ident
        }
        syn::Item::Struct(item) if public(&item.vis) => {
            found.visit_generics(&item.generics);
            for field in item.fields.iter().filter(|field| public(&field.vis)) {
                found.visit_type(&field.ty);
            }
            &item.ident
        }
        syn::Item::Enum(item) if public(&item.vis) => {
            found.visit_generics(&item.generics);
            for field in item.variants.iter().flat_map(|variant| &variant.fields) {
                found.visit_type(&field.ty);
            }
            &item.ident
        }
        syn::Item::Trait(item) if public(&item.vis) => {
            found.visit_generics(&item.generics);
            for bound in &item.supertraits {
                found.visit_type_param_bound(bound);
            }
            for member in &item.items {
                match member {
                    syn::TraitItem::Fn(member) => found.visit_signature(&member.sig),
                    syn::TraitItem::Const(member) => found.visit_type(&member.ty),
                    _ => {}
                }
            }
            &item.ident
        }
        syn::Item::Impl(item) if item.trait_.is_none() => {
            let syn::Type::Path(own) = &*item.self_ty else {
                return None;
            };
            for member in &item.items {
                match member {
                    syn::ImplItem::Fn(member)
                        if public(&member.vis) && !test_only(&member.attrs) =>
                    {
                        found.visit_signature(&member.sig);
                    }
                    syn::ImplItem::Const(member) if public(&member.vis) => {
                        found.visit_type(&member.ty);
                    }
                    _ => {}
                }
            }
            return Some((segments_of(&own.path), found.0));
        }
        _ => return None,
    };
    Some((vec![name.to_string()], found.0))
}

fn segments_of(path: &syn::Path) -> Segments {
    path.segments
        .iter()
        .map(|segment| segment.ident.to_string())
        .collect()
}

/// Records the paths one item writes, and the `use`s that bind in its module.
struct Collector<'a> {
    workspace: &'a mut Workspace,
    module: &'a [String],
    file: String,
    /// How many function or block bodies are open.
    in_body: usize,
}

impl Collector<'_> {
    fn reference(&mut self, line: usize, written: Segments, form: Form) {
        self.exportable_reference(line, written, form, false);
    }

    fn exportable_reference(&mut self, line: usize, written: Segments, form: Form, exported: bool) {
        self.workspace.references.push(Reference {
            file: self.file.clone(),
            line,
            module: self.module.to_vec(),
            written,
            form,
            exported,
        });
    }
}

impl<'ast> Visit<'ast> for Collector<'_> {
    #[implements("FR-400-AC-79", "FR-059-AC-25")]
    fn visit_item(&mut self, item: &'ast syn::Item) {
        if !item_attributes(item).is_some_and(|attrs| self.workspace.test_only(attrs)) {
            syn::visit::visit_item(self, item);
        }
    }

    #[implements("FR-400-AC-79", "FR-059-AC-25")]
    fn visit_impl_item_fn(&mut self, item: &'ast syn::ImplItemFn) {
        if !self.workspace.test_only(&item.attrs) {
            syn::visit::visit_impl_item_fn(self, item);
        }
    }

    fn visit_block(&mut self, block: &'ast syn::Block) {
        self.in_body += 1;
        syn::visit::visit_block(self, block);
        self.in_body -= 1;
    }

    fn visit_item_use(&mut self, item: &'ast syn::ItemUse) {
        let public = matches!(item.vis, syn::Visibility::Public(_));
        let external = item.leading_colon.is_some();
        for leaf in crate::walk::use_leaves(&item.tree) {
            let mut written: Segments = leaf.prefix.iter().map(ToString::to_string).collect();
            let (span, ident, rename) = match leaf.kind {
                UseLeafKind::Name(name) => (name.ident.span(), Some(&name.ident), None),
                UseLeafKind::Rename(rename) => (
                    rename.ident.span(),
                    Some(&rename.ident),
                    Some(&rename.rename),
                ),
                UseLeafKind::Glob(glob) => (glob.span(), None, None),
            };
            let name = ident.map(|ident| {
                // `use a::b::{self}` binds `b` itself.
                if ident == "self" {
                    written.last().cloned().unwrap_or_default()
                } else {
                    written.push(ident.to_string());
                    ident.to_string()
                }
            });
            let binding = Binding {
                public,
                target: written.clone(),
                external,
            };
            let module = self
                .workspace
                .modules
                .entry(self.module.to_vec())
                .or_default();
            let form = match name {
                None => {
                    module.globs.push(binding);
                    Form::Glob
                }
                Some(name) => {
                    let name = rename.map_or(name, ToString::to_string);
                    let table = if self.in_body == 0 {
                        &mut module.uses
                    } else {
                        &mut module.local
                    };
                    table.entry(name).or_default().push(binding);
                    Form::Use
                }
            };
            let exported = !matches!(item.vis, syn::Visibility::Inherited);
            self.exportable_reference(span.start().line, written, form, exported);
        }
    }

    fn visit_expr_method_call(&mut self, call: &'ast syn::ExprMethodCall) {
        let line = call.method.span().start().line;
        self.reference(line, vec![call.method.to_string()], Form::Method);
        syn::visit::visit_expr_method_call(self, call);
    }

    fn visit_vis_restricted(&mut self, _: &'ast syn::VisRestricted) {}

    fn visit_path(&mut self, path: &'ast syn::Path) {
        self.reference(path.span().start().line, segments_of(path), Form::Path);
        syn::visit::visit_path(self, path);
    }

    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        for (line, written, form) in token_paths(mac.tokens.clone()) {
            self.reference(line, written, form);
        }
        syn::visit::visit_macro(self, mac);
    }
}

/// Every `a::b` run and `.name(..)` call in a macro's arguments, which `syn`
/// does not parse.
#[implements("FR-356-AC-10")]
fn token_paths(stream: TokenStream) -> Vec<(usize, Segments, Form)> {
    let mut paths = Vec::new();
    let mut streams = vec![stream];
    while let Some(stream) = streams.pop() {
        let trees: Vec<TokenTree> = stream.into_iter().collect();
        let colon = |index: usize| matches!(trees.get(index), Some(TokenTree::Punct(punct)) if punct.as_char() == ':');
        let mut index = 0;
        while let Some(tree) = trees.get(index) {
            index += 1;
            match tree {
                TokenTree::Group(group) => streams.push(group.stream()),
                TokenTree::Ident(first) => {
                    let mut segments = vec![first.to_string()];
                    while colon(index) && colon(index + 1) {
                        let Some(TokenTree::Ident(next)) = trees.get(index + 2) else {
                            break;
                        };
                        segments.push(next.to_string());
                        index += 3;
                    }
                    let dotted = index >= 2
                        && matches!(trees.get(index - 2), Some(TokenTree::Punct(punct)) if punct.as_char() == '.');
                    let called = matches!(trees.get(index), Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::Parenthesis);
                    if segments.len() > 1 {
                        paths.push((first.span().start().line, segments, Form::Path));
                    } else if dotted && called {
                        paths.push((first.span().start().line, segments, Form::Method));
                    }
                }
                _ => {}
            }
        }
    }
    paths
}
