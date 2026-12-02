// SPDX-License-Identifier: AGPL-3.0-or-later
//! The module and item index of a workspace, and the path resolution over it
//! (FR-1051 "Names and detection"): `use` trees with globs, `self`, nested
//! groups and aliases, `extern crate` aliases, qualified paths, `type`
//! aliases and `pub use` re-exports, each resolved to the item it names.
//! Resolution is by module path only: nothing is type-checked.

use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    fs,
    ops::ControlFlow,
    path::{Path, PathBuf},
    rc::Rc,
};

use arch_lint::walk::{walk_modules, Entry, ModuleVisitor};
use ix_trace_rs::implements;
use serde_json::Value;
use syn::spanned::Spanned;

use crate::{
    api_surface::use_leaves,
    error::{Code, Error, Result},
    metadata,
};

/// A workspace member package.
#[derive(Debug)]
pub(super) struct Package {
    pub(super) name: String,
    /// The manifest directory relative to the workspace root; `""` for the
    /// root package.
    pub(super) dir: String,
}

/// One compiled target of a package: a library, a binary or a build script.
#[derive(Debug)]
pub(super) struct Target {
    /// The first segment of every canonical path of the target's items.
    pub(super) ident: String,
    pub(super) package: usize,
    root_file: PathBuf,
    root: usize,
    /// The crate names this target's code may name, to the crate each names.
    deps: HashMap<String, String>,
}

/// A source file of a scanned target.
#[derive(Clone)]
pub(super) struct SourceFile {
    /// Relative to the workspace root, `/`-separated.
    pub(super) relative: String,
    pub(super) syntax: syn::File,
}

/// One module: a file or an inline `mod`.
#[derive(Debug)]
pub(super) struct Module {
    pub(super) target: usize,
    pub(super) path: String,
    pub(super) file: usize,
    parent: Option<usize>,
    items: BTreeMap<String, Vec<Def>>,
    imports: BTreeMap<String, Vec<Import>>,
    globs: Vec<Import>,
}

#[derive(Clone, Debug)]
struct Import {
    leading_colon: bool,
    segments: Vec<String>,
}

#[derive(Clone, Copy, Debug)]
enum Def {
    Module(usize),
    Type(usize),
    Value(usize),
}

/// What kind of item a path names.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum Kind {
    /// A struct, enum, union, trait or type alias (an enum variant names its
    /// enum).
    Type,
    /// A function or method.
    Function,
    /// A constant or static, free or associated.
    Const,
}

/// A struct, enum, union, trait or type alias.
#[derive(Clone)]
pub(super) struct TypeItem {
    pub(super) item: ItemInfo,
    variants: BTreeSet<String>,
    assoc: BTreeMap<String, usize>,
    /// The target of a `type` alias.
    alias: Option<syn::Type>,
    /// A trait's supertraits.
    pub(super) supertraits: Vec<syn::TypeParamBound>,
    /// The names of the traits implemented for the type.
    pub(super) implements: BTreeSet<String>,
    /// Every field of a struct or of an enum's variants, with its name.
    pub(super) fields: Vec<Field>,
    /// Every trait impl block for the type.
    pub(super) trait_impls: Vec<TraitImpl>,
}

/// A field with its declared visibility.
#[derive(Clone)]
pub(super) struct Field {
    pub(super) name: String,
    pub(super) ty: syn::Type,
    pub(super) visibility: syn::Visibility,
}

/// One `impl Trait for Type` block: the trait as written, with its generic
/// arguments, the associated types it sets and every method it defines.
#[derive(Clone)]
pub(super) struct TraitImpl {
    pub(super) module: usize,
    pub(super) path: syn::Path,
    pub(super) generics: syn::Generics,
    /// `(name, type)` of each associated type.
    pub(super) types: Vec<(String, syn::Type)>,
    /// The index of each method in [`Index::values`], including a method
    /// whose name an inherent or earlier item already holds.
    pub(super) methods: Vec<usize>,
}

/// One item: where it is defined and what it is.
#[derive(Clone, Debug)]
pub(super) struct ItemInfo {
    /// The canonical path: target, defining module (or the type for an
    /// associated item) and name.
    pub(super) path: String,
    pub(super) kind: Kind,
    /// The module whose source holds the definition.
    pub(super) module: usize,
    /// Declared `pub`, without a restriction.
    pub(super) public: bool,
}

/// A function, method, constant or static.
#[derive(Clone)]
pub(super) struct ValueItem {
    pub(super) item: ItemInfo,
    /// A function's signature.
    pub(super) signature: Option<syn::Signature>,
    /// The `Self` type of a method, and its impl block's generics.
    pub(super) self_type: Option<usize>,
    pub(super) impl_generics: Option<syn::Generics>,
}

/// What a path resolves to.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Resolved {
    Module(usize),
    Type(usize),
    Value(usize),
    /// A path into a crate outside the workspace, canonical from its crate
    /// name.
    External(String),
    Unknown,
}

/// Where a bare name came from, which decides whether a bare path counts as
/// naming it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Binding {
    /// An item of the module itself.
    Local,
    /// A `use` leaf or glob import.
    Imported,
}

/// An `impl` block awaiting its `Self` type.
struct PendingImpl {
    module: usize,
    block: syn::ItemImpl,
}

/// The index of every module and item of a workspace's scanned targets.
#[derive(Default)]
pub(super) struct Index {
    pub(super) packages: Vec<Package>,
    pub(super) targets: Vec<Target>,
    pub(super) files: Vec<SourceFile>,
    pub(super) modules: Vec<Module>,
    pub(super) types: Vec<TypeItem>,
    pub(super) values: Vec<ValueItem>,
    by_ident: HashMap<String, usize>,
    /// Lookups in progress, so cyclic imports end.
    active: RefCell<HashSet<(usize, String)>>,
    cache: RefCell<LookupCache>,
}

const STANDARD_CRATES: [&str; 3] = ["std", "core", "alloc"];

/// What a name looked up in a module stands for.
type LookupCache = HashMap<(usize, String), Option<(Resolved, Binding)>>;

/// Whether a `cfg` predicate holds only in test builds.
fn implies_test(meta: &syn::Meta) -> bool {
    match meta {
        syn::Meta::Path(path) => path.is_ident("test") || path.is_ident("kani"),
        syn::Meta::List(list) => {
            let Ok(members) = list.parse_args_with(
                syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
            ) else {
                return false;
            };
            if list.path.is_ident("any") {
                !members.is_empty() && members.iter().all(implies_test)
            } else if list.path.is_ident("all") {
                members.iter().any(implies_test)
            } else {
                false
            }
        }
        syn::Meta::NameValue(_) => false,
    }
}

/// Whether `attrs` gate their item to test builds (FR-1051 "Classes of
/// code": `cfg(test)`, `cfg(kani)`, `cfg(any(test, kani))`).
pub(super) fn is_test_only(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|attribute| {
        attribute.path().is_ident("cfg")
            && attribute
                .parse_args::<syn::Meta>()
                .is_ok_and(|meta| implies_test(&meta))
    })
}

fn text<'a>(value: &'a Value, key: &str) -> Result<&'a str> {
    value.get(key).and_then(Value::as_str).ok_or_else(|| {
        Error::new(
            Code::InvalidMetadata,
            format!("cargo metadata has no `{key}`"),
        )
    })
}

fn array<'a>(value: &'a Value, key: &str) -> Result<&'a Vec<Value>> {
    value.get(key).and_then(Value::as_array).ok_or_else(|| {
        Error::new(
            Code::InvalidMetadata,
            format!("cargo metadata has no `{key}`"),
        )
    })
}

fn relative_to(root: &Path, path: &Path) -> String {
    path.strip_prefix(root)
        .unwrap_or(path)
        .to_string_lossy()
        .replace('\\', "/")
}

/// `path` with its `.` and `..` components applied.
fn normalized(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for component in path.components() {
        match component {
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                out.pop();
            }
            other => out.push(other),
        }
    }
    out
}

fn is_public(visibility: &syn::Visibility) -> bool {
    matches!(visibility, syn::Visibility::Public(_))
}

impl Index {
    /// Read the workspace at `root`, indexing every package `scanned`
    /// accepts. Every member is listed in `packages`.
    pub(super) fn load(root: &Path, scanned: impl Fn(&Package) -> bool) -> Result<Self> {
        let root = fs::canonicalize(root).map_err(|error| Error::io(root, error))?;
        let document = metadata::load_members(&root.join("Cargo.toml"))?;
        let mut index = Self::default();
        let members = array(&document, "packages")?;
        let mut libraries = HashMap::new();
        for package in members {
            for target in array(package, "targets")? {
                let kinds = array(target, "kind")?;
                if kinds.iter().any(|kind| {
                    matches!(
                        kind.as_str(),
                        Some("lib" | "rlib" | "proc-macro" | "staticlib" | "cdylib")
                    )
                }) {
                    libraries.insert(
                        text(package, "name")?.to_owned(),
                        text(target, "name")?.replace('-', "_"),
                    );
                }
            }
        }
        for package in members {
            let name = text(package, "name")?.to_owned();
            let manifest = PathBuf::from(text(package, "manifest_path")?);
            let directory = manifest.parent().unwrap_or(&root).to_path_buf();
            let record = Package {
                dir: relative_to(&root, &directory),
                name: name.clone(),
            };
            let scan = scanned(&record);
            let package_id = index.packages.len();
            index.packages.push(record);
            if !scan {
                continue;
            }
            let library = libraries.get(&name).cloned();
            let mut deps = HashMap::new();
            for dependency in array(package, "dependencies")? {
                if dependency.get("kind").and_then(Value::as_str) == Some("dev") {
                    continue;
                }
                let real = text(dependency, "name")?;
                let canonical = libraries
                    .get(real)
                    .cloned()
                    .unwrap_or_else(|| real.replace('-', "_"));
                let local = dependency
                    .get("rename")
                    .and_then(Value::as_str)
                    .map_or_else(|| canonical.clone(), |rename| rename.replace('-', "_"));
                deps.insert(local, canonical);
            }
            for target in array(package, "targets")? {
                let kinds: Vec<&str> = array(target, "kind")?
                    .iter()
                    .filter_map(Value::as_str)
                    .collect();
                if kinds
                    .iter()
                    .any(|kind| matches!(*kind, "test" | "bench" | "example"))
                {
                    continue;
                }
                let target_name = text(target, "name")?.replace('-', "_");
                let is_library = library.as_deref() == Some(target_name.as_str())
                    && !kinds.contains(&"bin")
                    && !kinds.contains(&"custom-build");
                let ident = if is_library || library.is_none() && kinds.contains(&"bin") {
                    target_name.clone()
                } else {
                    format!("{}#{target_name}", name.replace('-', "_"))
                };
                let mut target_deps = deps.clone();
                if let Some(library) = library.as_ref().filter(|_| !is_library) {
                    target_deps.insert(library.clone(), library.clone());
                }
                index.targets.push(Target {
                    ident,
                    package: package_id,
                    root_file: PathBuf::from(text(target, "src_path")?),
                    root: 0,
                    deps: target_deps,
                });
            }
        }
        let mut impls = Vec::new();
        for target in 0..index.targets.len() {
            let file = index.targets[target].root_file.clone();
            let ident = index.targets[target].ident.clone();
            index.by_ident.insert(ident.clone(), target);
            let module = index.load_file(&root, target, &file, ident, &mut impls)?;
            if let Some(module) = module {
                index.targets[target].root = module;
            }
        }
        index.attach_impls(impls);
        Ok(index)
    }

    /// Read and index the module file `file` as module `path` of `target`,
    /// then every module and item below it, in declaration order.
    #[implements("FR-356-AC-10")]
    fn load_file(
        &mut self,
        root: &Path,
        target: usize,
        file: &Path,
        path: String,
        impls: &mut Vec<PendingImpl>,
    ) -> Result<Option<usize>> {
        let Some((scope, items)) = self.open_file(root, target, file, path, None, true)? else {
            return Ok(None);
        };
        let module = scope.module;
        let mut loader = Loader {
            open: BTreeSet::from([scope.source.clone()]),
            index: self,
            root,
            impls,
        };
        match walk_modules(scope, items, &mut loader) {
            ControlFlow::Continue(()) => Ok(Some(module)),
            ControlFlow::Break(error) => Err(error),
        }
    }

    /// Read the module file `file`, record it and its module, and return the
    /// module's scope and items; a test-only file is not indexed.
    fn open_file(
        &mut self,
        root: &Path,
        target: usize,
        file: &Path,
        path: String,
        parent: Option<usize>,
        is_mod_root: bool,
    ) -> Result<Option<(ModuleScope, Vec<syn::Item>)>> {
        let source = fs::read_to_string(file).map_err(|error| Error::io(file, error))?;
        let syntax = syn::parse_file(&source).map_err(|error| Error::source_parse(file, error))?;
        if is_test_only(&syntax.attrs) {
            return Ok(None);
        }
        let file_id = self.files.len();
        let items = syntax.items.clone();
        self.files.push(SourceFile {
            relative: relative_to(root, file),
            syntax,
        });
        let module = self.add_module(target, path, file_id, parent);
        let directory = file.parent().unwrap_or(root);
        let children = if is_mod_root || file.file_name().is_some_and(|name| name == "mod.rs") {
            directory.to_path_buf()
        } else {
            directory.join(file.file_stem().unwrap_or_default())
        };
        Ok(Some((
            ModuleScope {
                module,
                file_directory: directory.to_path_buf(),
                child_directory: children,
                name: None,
                source: file.to_path_buf(),
                opened: true,
            },
            items,
        )))
    }

    fn add_module(
        &mut self,
        target: usize,
        path: String,
        file: usize,
        parent: Option<usize>,
    ) -> usize {
        self.modules.push(Module {
            target,
            path,
            file,
            parent,
            items: BTreeMap::new(),
            imports: BTreeMap::new(),
            globs: Vec::new(),
        });
        self.modules.len() - 1
    }

    fn define(&mut self, module: usize, name: String, def: Def) {
        self.modules[module]
            .items
            .entry(name)
            .or_default()
            .push(def);
    }

    #[allow(clippy::too_many_arguments)]
    fn add_type(
        &mut self,
        module: usize,
        ident: &syn::Ident,
        visibility: &syn::Visibility,
        variants: BTreeSet<String>,
        alias: Option<syn::Type>,
        fields: Vec<Field>,
    ) -> usize {
        let name = ident.to_string();
        let id = self.types.len();
        self.types.push(TypeItem {
            item: ItemInfo {
                path: format!("{}::{name}", self.modules[module].path),
                kind: Kind::Type,
                module,
                public: is_public(visibility),
            },
            variants,
            assoc: BTreeMap::new(),
            alias,
            supertraits: Vec::new(),
            implements: BTreeSet::new(),
            fields,
            trait_impls: Vec::new(),
        });
        self.define(module, name, Def::Type(id));
        id
    }

    #[allow(clippy::too_many_arguments)]
    fn push_value(
        &mut self,
        module: usize,
        path: String,
        kind: Kind,
        public: bool,
        signature: Option<syn::Signature>,
        self_type: Option<usize>,
        impl_generics: Option<syn::Generics>,
    ) -> usize {
        self.values.push(ValueItem {
            item: ItemInfo {
                path,
                kind,
                module,
                public,
            },
            signature,
            self_type,
            impl_generics,
        });
        self.values.len() - 1
    }

    fn add_free_value(
        &mut self,
        module: usize,
        ident: &syn::Ident,
        kind: Kind,
        visibility: &syn::Visibility,
        signature: Option<syn::Signature>,
    ) {
        let name = ident.to_string();
        let path = format!("{}::{name}", self.modules[module].path);
        let id = self.push_value(
            module,
            path,
            kind,
            is_public(visibility),
            signature,
            None,
            None,
        );
        self.define(module, name, Def::Value(id));
    }

    fn add_use(&mut self, module: usize, leading_colon: bool, tree: &syn::UseTree) {
        let mut leaves = Vec::new();
        use_leaves(tree, &mut leaves);
        for (mut segments, mut bound, _) in leaves {
            if segments.last().is_some_and(|last| last == "self") {
                segments.pop();
                if bound == "self" {
                    bound = segments.last().cloned().unwrap_or_default();
                }
            }
            if bound == "*" {
                segments.pop();
                self.modules[module].globs.push(Import {
                    leading_colon,
                    segments,
                });
            } else if bound != "_" {
                self.modules[module]
                    .imports
                    .entry(bound)
                    .or_default()
                    .push(Import {
                        leading_colon,
                        segments,
                    });
            }
        }
    }

    /// Index one item of `module` other than a module.
    #[implements("FR-356-AC-10")]
    fn add_items(&mut self, module: usize, item: &syn::Item, impls: &mut Vec<PendingImpl>) {
        match item {
            syn::Item::Use(node) if !is_test_only(&node.attrs) => {
                self.add_use(module, node.leading_colon.is_some(), &node.tree);
            }
            syn::Item::ExternCrate(node) if !is_test_only(&node.attrs) => {
                let name = node
                    .rename
                    .as_ref()
                    .map_or_else(|| node.ident.to_string(), |(_, alias)| alias.to_string());
                self.modules[module]
                    .imports
                    .entry(name)
                    .or_default()
                    .push(Import {
                        leading_colon: true,
                        segments: vec![node.ident.to_string()],
                    });
            }
            syn::Item::Struct(node) if !is_test_only(&node.attrs) => {
                let fields = fields_of(&node.fields, None);
                self.add_type(
                    module,
                    &node.ident,
                    &node.vis,
                    BTreeSet::new(),
                    None,
                    fields,
                );
            }
            syn::Item::Union(node) if !is_test_only(&node.attrs) => {
                let fields = node
                    .fields
                    .named
                    .iter()
                    .map(|field| Field {
                        name: field
                            .ident
                            .as_ref()
                            .map(ToString::to_string)
                            .unwrap_or_default(),
                        ty: field.ty.clone(),
                        visibility: field.vis.clone(),
                    })
                    .collect();
                self.add_type(
                    module,
                    &node.ident,
                    &node.vis,
                    BTreeSet::new(),
                    None,
                    fields,
                );
            }
            syn::Item::Enum(node) if !is_test_only(&node.attrs) => {
                let variants = node
                    .variants
                    .iter()
                    .map(|variant| variant.ident.to_string())
                    .collect();
                let fields = node
                    .variants
                    .iter()
                    .filter(|variant| !is_test_only(&variant.attrs))
                    .flat_map(|variant| fields_of(&variant.fields, Some(&variant.ident)))
                    .collect();
                self.add_type(module, &node.ident, &node.vis, variants, None, fields);
            }
            syn::Item::Type(node) if !is_test_only(&node.attrs) => {
                self.add_type(
                    module,
                    &node.ident,
                    &node.vis,
                    BTreeSet::new(),
                    Some((*node.ty).clone()),
                    Vec::new(),
                );
            }
            syn::Item::Trait(node) if !is_test_only(&node.attrs) => {
                let id = self.add_type(
                    module,
                    &node.ident,
                    &node.vis,
                    BTreeSet::new(),
                    None,
                    Vec::new(),
                );
                self.types[id].supertraits = node.supertraits.iter().cloned().collect();
                for member in &node.items {
                    let (ident, kind, signature) = match member {
                        syn::TraitItem::Fn(method) if !is_test_only(&method.attrs) => {
                            (&method.sig.ident, Kind::Function, Some(method.sig.clone()))
                        }
                        syn::TraitItem::Const(constant) if !is_test_only(&constant.attrs) => {
                            (&constant.ident, Kind::Const, None)
                        }
                        _ => continue,
                    };
                    let path = format!("{}::{ident}", self.types[id].item.path);
                    let value = self.push_value(
                        module,
                        path,
                        kind,
                        is_public(&node.vis),
                        signature,
                        Some(id),
                        Some(node.generics.clone()),
                    );
                    self.types[id].assoc.insert(ident.to_string(), value);
                }
            }
            syn::Item::Fn(node) if !is_test_only(&node.attrs) => self.add_free_value(
                module,
                &node.sig.ident,
                Kind::Function,
                &node.vis,
                Some(node.sig.clone()),
            ),
            syn::Item::Const(node) if !is_test_only(&node.attrs) && node.ident != "_" => {
                self.add_free_value(module, &node.ident, Kind::Const, &node.vis, None);
            }
            syn::Item::Static(node) if !is_test_only(&node.attrs) => {
                self.add_free_value(module, &node.ident, Kind::Const, &node.vis, None);
            }
            syn::Item::Impl(node) if !is_test_only(&node.attrs) => impls.push(PendingImpl {
                module,
                block: node.clone(),
            }),
            _ => {}
        }
    }

    /// How the module tree continues at `declaration`, a module item of
    /// `parent`: a test-only module, and a module file in a test directory,
    /// are not indexed. A module file already `open` on the module path is
    /// refused: the declaration closes a `#[path]` cycle.
    #[implements("FR-356-AC-10")]
    fn add_mod(
        &mut self,
        root: &Path,
        parent: &ModuleScope,
        declaration: &syn::ItemMod,
        inline: bool,
        open: &BTreeSet<PathBuf>,
    ) -> Result<Entry<ModuleScope>> {
        if is_test_only(&declaration.attrs) {
            return Ok(Entry::Skip);
        }
        let module = parent.module;
        let name = declaration.ident.to_string();
        let path = format!("{}::{name}", self.modules[module].path);
        let target = self.modules[module].target;
        if inline {
            let file = self.modules[module].file;
            let child = self.add_module(target, path, file, Some(module));
            let nested = parent.child_directory.join(&name);
            return Ok(Entry::Inline(ModuleScope {
                module: child,
                file_directory: nested.clone(),
                child_directory: nested,
                name: Some(name),
                source: parent.source.clone(),
                opened: false,
            }));
        }
        let attribute = declaration.attrs.iter().find_map(|attribute| {
            let syn::Meta::NameValue(pair) = &attribute.meta else {
                return None;
            };
            match (&pair.value, pair.path.is_ident("path")) {
                (
                    syn::Expr::Lit(syn::ExprLit {
                        lit: syn::Lit::Str(value),
                        ..
                    }),
                    true,
                ) => Some(value.value()),
                _ => None,
            }
        });
        let (file, is_mod_root) = match attribute {
            Some(value) => (normalized(&parent.file_directory.join(value)), true),
            None => {
                let flat = parent.child_directory.join(format!("{name}.rs"));
                if flat.is_file() {
                    (flat, false)
                } else {
                    (parent.child_directory.join(&name).join("mod.rs"), false)
                }
            }
        };
        let package = &self.packages[self.targets[target].package];
        let package_relative = relative_to(&root.join(&package.dir), &file);
        let in_test_directory = package_relative
            .split('/')
            .next()
            .is_some_and(|first| matches!(first, "tests" | "benches" | "examples"));
        if in_test_directory {
            return Ok(Entry::Skip);
        }
        if open.contains(&file) {
            return Err(Error::new(
                Code::SourceParse,
                format!(
                    "{} declares module `{name}` as {}, which is already open on its \
                     module path: a `#[path]` cycle",
                    parent.source.display(),
                    file.display()
                ),
            ));
        }
        Ok(
            match self.open_file(root, target, &file, path, Some(module), is_mod_root)? {
                Some((mut scope, items)) => {
                    scope.name = Some(name);
                    Entry::File(scope, items)
                }
                None => Entry::Skip,
            },
        )
    }

    /// Record every impl block's associated items on its `Self` type.
    fn attach_impls(&mut self, impls: Vec<PendingImpl>) {
        for pending in impls {
            let syn::Type::Path(self_path) = pending.block.self_ty.as_ref() else {
                continue;
            };
            let Resolved::Type(id) = self.resolve_path(pending.module, &self_path.path, None)
            else {
                continue;
            };
            let trait_impl = pending.block.trait_.is_some();
            let mut recorded = pending.block.trait_.as_ref().map(|(_, path, _)| TraitImpl {
                module: pending.module,
                path: path.clone(),
                generics: pending.block.generics.clone(),
                types: Vec::new(),
                methods: Vec::new(),
            });
            if let Some((_, path, _)) = &pending.block.trait_ {
                let name = match self.resolve_path(pending.module, path, None) {
                    Resolved::Type(implemented) => Some(self.name_of(implemented).to_owned()),
                    _ => path
                        .segments
                        .last()
                        .map(|segment| segment.ident.to_string()),
                };
                self.types[id].implements.extend(name);
            }
            for member in &pending.block.items {
                if let (Some(recorded), syn::ImplItem::Type(assoc)) = (recorded.as_mut(), member) {
                    recorded
                        .types
                        .push((assoc.ident.to_string(), assoc.ty.clone()));
                }
                let (ident, kind, signature, visibility) = match member {
                    syn::ImplItem::Fn(method) if !is_test_only(&method.attrs) => (
                        &method.sig.ident,
                        Kind::Function,
                        Some(method.sig.clone()),
                        &method.vis,
                    ),
                    syn::ImplItem::Const(constant) if !is_test_only(&constant.attrs) => {
                        (&constant.ident, Kind::Const, None, &constant.vis)
                    }
                    _ => continue,
                };
                let name = ident.to_string();
                // A trait impl's items are reached through the trait's
                // visibility; an inherent item of the same name wins path
                // lookup, but the shadowed method is still indexed.
                let shadowed = trait_impl && self.types[id].assoc.contains_key(&name);
                let path = format!("{}::{name}", self.types[id].item.path);
                let value = self.push_value(
                    pending.module,
                    path,
                    kind,
                    trait_impl || is_public(visibility),
                    signature,
                    Some(id),
                    Some(pending.block.generics.clone()),
                );
                if let Some(recorded) = recorded.as_mut() {
                    recorded.methods.push(value);
                }
                if !shadowed {
                    self.types[id].assoc.insert(name, value);
                }
            }
            self.types[id].trait_impls.extend(recorded);
        }
        self.cache.borrow_mut().clear();
    }

    /// The root module of the target named `ident`.
    fn root_of(&self, ident: &str) -> Option<usize> {
        self.by_ident
            .get(ident)
            .map(|&target| self.targets[target].root)
    }

    fn external(&self, name: &str) -> Resolved {
        match self.root_of(name) {
            Some(root) => Resolved::Module(root),
            None => Resolved::External(name.to_owned()),
        }
    }

    /// The crate `name` names from `module`'s target, if it is one.
    fn extern_crate(&self, module: usize, name: &str) -> Option<Resolved> {
        let target = &self.targets[self.modules[module].target];
        if let Some(canonical) = target.deps.get(name) {
            return Some(self.external(canonical));
        }
        STANDARD_CRATES
            .contains(&name)
            .then(|| Resolved::External(name.to_owned()))
    }
    /// What `name` stands for in `module`'s namespace.
    pub(super) fn lookup(&self, module: usize, name: &str) -> Option<(Resolved, Binding)> {
        self.run(Call::Lookup {
            module,
            name: name.to_owned(),
        })
        .into_lookup()
    }

    /// Run one resolver call, and every call it makes, on the walker's heap
    /// stack.
    #[implements("FR-356-AC-10")]
    fn run(&self, call: Call) -> Ret {
        let mut resolver = Resolver {
            index: self,
            ret: None,
        };
        let ControlFlow::Continue(()) = filament_walk::walk(&mut resolver, (call, false));
        resolver.ret.unwrap_or(Ret::Resolved(Resolved::Unknown))
    }

    /// Continue `call` with `input`, the value of the call it last made.
    fn resume(&self, call: Call, input: Option<Ret>) -> Next {
        match call {
            Call::Lookup { module, name } => self.lookup_stage(module, name),
            Call::LookupDone { key } => {
                let found = input.and_then(Ret::into_lookup);
                self.active.borrow_mut().remove(&key);
                // A failure found while another lookup is open may be only
                // that lookup's cycle guard, so it is not remembered.
                if found.is_some() || self.active.borrow().is_empty() {
                    self.cache.borrow_mut().insert(key, found.clone());
                }
                Next::Return(Ret::Lookup(found))
            }
            Call::Uncached { module, name, at } => self.lookup_uncached(module, name, at, input),
            Call::ResolveAliased(frame) => self.resolve_aliased_stage(frame, input),
            Call::Step { current, name, at } => self.step_stage(current, name, at, input),
            Call::Dealias(frame) => self.dealias_stage(frame, input),
        }
    }

    #[implements("FR-356-AC-10")]
    fn lookup_stage(&self, module: usize, name: String) -> Next {
        let key = (module, name);
        if let Some(found) = self.cache.borrow().get(&key) {
            return Next::Return(Ret::Lookup(found.clone()));
        }
        if !self.active.borrow_mut().insert(key.clone()) {
            return Next::Return(Ret::Lookup(None));
        }
        Next::call(
            Call::Uncached {
                module,
                name: key.1.clone(),
                at: Uncached::Start,
            },
            Call::LookupDone { key },
        )
    }

    #[implements("FR-356-AC-10")]
    fn lookup_uncached(
        &self,
        module: usize,
        name: String,
        mut at: Uncached,
        mut input: Option<Ret>,
    ) -> Next {
        let record = &self.modules[module];
        let found = |resolved| Next::Return(Ret::Lookup(Some((resolved, Binding::Imported))));
        loop {
            let then = |at| Call::Uncached {
                module,
                name: name.clone(),
                at,
            };
            at = match at {
                Uncached::Start => {
                    if let Some(defs) = record.items.get(&name) {
                        let def = defs
                            .iter()
                            .find(|def| !matches!(def, Def::Value(_)))
                            .or_else(|| defs.first());
                        return Next::Return(Ret::Lookup(def.map(|def| {
                            (
                                match *def {
                                    Def::Module(id) => Resolved::Module(id),
                                    Def::Type(id) => Resolved::Type(id),
                                    Def::Value(id) => Resolved::Value(id),
                                },
                                Binding::Local,
                            )
                        })));
                    }
                    Uncached::Import(0)
                }
                Uncached::Import(index) => {
                    match record
                        .imports
                        .get(&name)
                        .and_then(|imports| imports.get(index))
                    {
                        Some(import) => {
                            return Next::call(
                                Self::resolve_import(module, import),
                                then(Uncached::ImportResolved(index)),
                            )
                        }
                        None => Uncached::Glob(0),
                    }
                }
                Uncached::ImportResolved(index) => {
                    let resolved = Ret::into_resolved(input.take());
                    if resolved != Resolved::Unknown {
                        return found(resolved);
                    }
                    Uncached::Import(index + 1)
                }
                Uncached::Glob(index) => match record.globs.get(index) {
                    Some(glob) => {
                        return Next::call(
                            Self::resolve_import(module, glob),
                            then(Uncached::GlobResolved(index)),
                        )
                    }
                    None => return Next::Return(Ret::Lookup(None)),
                },
                Uncached::GlobResolved(index) => match Ret::into_resolved(input.take()) {
                    Resolved::Module(target) if target != module => {
                        return Next::call(
                            Call::Lookup {
                                module: target,
                                name: name.clone(),
                            },
                            then(Uncached::GlobLookup(index)),
                        )
                    }
                    aliased @ Resolved::Type(_) => {
                        return Next::call(
                            Call::Dealias(Dealias::new(aliased)),
                            then(Uncached::GlobDealiased(index)),
                        )
                    }
                    _ => Uncached::Glob(index + 1),
                },
                Uncached::GlobLookup(index) => {
                    if let Some((resolved, _)) = input.take().and_then(Ret::into_lookup) {
                        return found(resolved);
                    }
                    Uncached::Glob(index + 1)
                }
                Uncached::GlobDealiased(index) => match Ret::into_resolved(input.take()) {
                    Resolved::Type(id) if self.types[id].variants.contains(&name) => {
                        return found(Resolved::Type(id));
                    }
                    _ => Uncached::Glob(index + 1),
                },
            };
        }
    }

    /// An imported `type` alias stays the alias, so that its written type can
    /// still be read; [`Self::resolve`] follows it.
    #[implements("FR-356-AC-10")]
    fn resolve_import(module: usize, import: &Import) -> Call {
        Call::ResolveAliased(ResolveAliased::new(
            module,
            import.leading_colon,
            &import.segments,
            None,
        ))
    }

    /// The name of a type item below its module.
    pub(super) fn name_of(&self, id: usize) -> &str {
        let path = &self.types[id].item.path;
        path.rsplit("::").next().unwrap_or(path)
    }

    /// The function, constant or type `name` also stands for in `module`
    /// where it names a module there too: modules are their own namespace, so
    /// `mod x; pub use x::x;` binds both.
    pub(super) fn namesake(&self, module: usize, name: &str) -> Option<Resolved> {
        self.namesake_in(module, name, &mut HashSet::new())
    }

    /// [`Self::namesake`], following each module a name is brought in from,
    /// depth first, and each module of `seen` once.
    #[implements("FR-356-AC-10")]
    fn namesake_in(
        &self,
        module: usize,
        name: &str,
        seen: &mut HashSet<usize>,
    ) -> Option<Resolved> {
        let mut namesakes = Namesakes { index: self, seen };
        match filament_walk::walk(
            &mut namesakes,
            Namesake {
                module,
                name: name.to_owned(),
                next: None,
            },
        ) {
            ControlFlow::Break(found) => Some(found),
            ControlFlow::Continue(()) => None,
        }
    }

    /// The next `(module, name)` that `module`'s `name` is brought in from,
    /// at or after `cursor` (imports, then globs), with the cursor after it.
    fn namesake_source(
        &self,
        module: usize,
        name: &str,
        mut cursor: usize,
    ) -> Option<((usize, String), usize)> {
        let record = &self.modules[module];
        let imports = record.imports.get(name).map_or(&[][..], Vec::as_slice);
        while let Some(import) = imports.get(cursor) {
            cursor += 1;
            let Some((last, prefix)) = import.segments.split_last() else {
                continue;
            };
            if prefix.is_empty() {
                continue;
            }
            if let Resolved::Module(from) =
                self.resolve_aliased(module, import.leading_colon, prefix, None)
            {
                return Some(((from, last.clone()), cursor));
            }
        }
        while let Some(glob) = record.globs.get(cursor - imports.len()) {
            cursor += 1;
            match self
                .run(Self::resolve_import(module, glob))
                .into_resolved_ret()
            {
                Resolved::Module(from) if from != module => {
                    return Some(((from, name.to_owned()), cursor));
                }
                _ => {}
            }
        }
        None
    }

    /// Resolve `path` from `module`, with `self_type` as `Self`.
    pub(super) fn resolve_path(
        &self,
        module: usize,
        path: &syn::Path,
        self_type: Option<usize>,
    ) -> Resolved {
        let segments: Vec<String> = path
            .segments
            .iter()
            .map(|segment| segment.ident.to_string())
            .collect();
        self.resolve(module, path.leading_colon.is_some(), &segments, self_type)
    }

    /// Resolve `segments` from `module`, following a `type` alias at the end
    /// to the item it stands for.
    pub(super) fn resolve(
        &self,
        module: usize,
        leading_colon: bool,
        segments: &[String],
        self_type: Option<usize>,
    ) -> Resolved {
        self.dealias(self.resolve_aliased(module, leading_colon, segments, self_type))
    }

    /// [`Self::resolve`], leaving a `type` alias at the end as the alias.
    pub(super) fn resolve_aliased(
        &self,
        module: usize,
        leading_colon: bool,
        segments: &[String],
        self_type: Option<usize>,
    ) -> Resolved {
        self.run(Call::ResolveAliased(ResolveAliased::new(
            module,
            leading_colon,
            segments,
            self_type,
        )))
        .into_resolved_ret()
    }

    #[implements("FR-356-AC-10")]
    fn resolve_aliased_stage(&self, mut frame: ResolveAliased, mut input: Option<Ret>) -> Next {
        loop {
            match frame.at {
                Fold::Start => {
                    let Some(first) = frame.segments.first() else {
                        return Next::Return(Ret::Resolved(Resolved::Unknown));
                    };
                    let module = frame.module;
                    let start = if frame.leading_colon {
                        self.external(first)
                    } else {
                        match first.as_str() {
                            "crate" | "$crate" => {
                                Resolved::Module(self.targets[self.modules[module].target].root)
                            }
                            "self" => Resolved::Module(module),
                            "super" => self.modules[module]
                                .parent
                                .map_or(Resolved::Unknown, Resolved::Module),
                            "Self" => frame.self_type.map_or(Resolved::Unknown, Resolved::Type),
                            name => {
                                let name = name.to_owned();
                                frame.at = Fold::First;
                                return Next::call(
                                    Call::Lookup { module, name },
                                    Call::ResolveAliased(frame),
                                );
                            }
                        }
                    };
                    frame.at = Fold::Segment(1, start);
                }
                Fold::First => {
                    let start = match input.take().and_then(Ret::into_lookup) {
                        Some((resolved, _)) => resolved,
                        None => self
                            .extern_crate(frame.module, &frame.segments[0])
                            .unwrap_or(Resolved::Unknown),
                    };
                    frame.at = Fold::Segment(1, start);
                }
                Fold::Segment(index, current) => {
                    let Some(name) = frame.segments.get(index) else {
                        return Next::Return(Ret::Resolved(current));
                    };
                    let name = name.clone();
                    frame.at = Fold::Stepped(index);
                    return Next::call(
                        Call::Step {
                            current,
                            name,
                            at: Step::Start,
                        },
                        Call::ResolveAliased(frame),
                    );
                }
                Fold::Stepped(index) => {
                    frame.at = Fold::Segment(index + 1, Ret::into_resolved(input.take()));
                }
            }
        }
    }

    /// One more path segment after `current`.
    pub(super) fn step(&self, current: Resolved, name: &str) -> Resolved {
        self.run(Call::Step {
            current,
            name: name.to_owned(),
            at: Step::Start,
        })
        .into_resolved_ret()
    }

    #[implements("FR-356-AC-10")]
    fn step_stage(
        &self,
        mut current: Resolved,
        name: String,
        at: Step,
        input: Option<Ret>,
    ) -> Next {
        match at {
            Step::Start => {}
            Step::LookedUp => {
                return Next::Return(Ret::Resolved(
                    input
                        .and_then(Ret::into_lookup)
                        .map_or(Resolved::Unknown, |(resolved, _)| resolved),
                ))
            }
            Step::Dealiased => match Ret::into_resolved(input) {
                Resolved::Type(id) => {
                    return Next::Return(Ret::Resolved(match self.types[id].assoc.get(&name) {
                        Some(&value) => Resolved::Value(value),
                        // A variant, or an item a derive or trait provides.
                        None => Resolved::Type(id),
                    }));
                }
                // The step again from what the alias stands for.
                other => current = other,
            },
        }
        let next = match current {
            Resolved::Module(module) => {
                if name == "super" {
                    return Next::Return(Ret::Resolved(
                        self.modules[module]
                            .parent
                            .map_or(Resolved::Unknown, Resolved::Module),
                    ));
                }
                Call::Lookup {
                    module,
                    name: name.clone(),
                }
            }
            Resolved::Type(id) => Call::Dealias(Dealias::new(Resolved::Type(id))),
            Resolved::External(path) => {
                return Next::Return(Ret::Resolved(Resolved::External(format!("{path}::{name}"))))
            }
            Resolved::Value(_) | Resolved::Unknown => {
                return Next::Return(Ret::Resolved(Resolved::Unknown))
            }
        };
        let at = if matches!(next, Call::Lookup { .. }) {
            Step::LookedUp
        } else {
            Step::Dealiased
        };
        Next::call(
            next,
            Call::Step {
                current: Resolved::Unknown,
                name,
                at,
            },
        )
    }

    /// The item a `type` alias stands for; anything else unchanged.
    pub(super) fn dealias(&self, resolved: Resolved) -> Resolved {
        self.run(Call::Dealias(Dealias::new(resolved)))
            .into_resolved_ret()
    }

    #[implements("FR-356-AC-10")]
    fn dealias_stage(&self, mut frame: Dealias, mut input: Option<Ret>) -> Next {
        loop {
            match std::mem::replace(&mut frame.at, DealiasAt::Alias) {
                DealiasAt::Alias => {
                    let Resolved::Type(id) = frame.resolved else {
                        return Next::Return(Ret::Resolved(frame.resolved));
                    };
                    let record = &self.types[id];
                    let Some(syn::Type::Path(target)) = &record.alias else {
                        return Next::Return(Ret::Resolved(frame.resolved));
                    };
                    if !frame.seen.insert(id) || target.qself.is_some() {
                        return Next::Return(Ret::Resolved(frame.resolved));
                    }
                    let segments: Rc<[String]> = target
                        .path
                        .segments
                        .iter()
                        .map(|segment| segment.ident.to_string())
                        .collect();
                    let Some(first) = segments.first() else {
                        return Next::Return(Ret::Resolved(frame.resolved));
                    };
                    let module = record.item.module;
                    let start = match first.as_str() {
                        "crate" => Resolved::Module(self.targets[self.modules[module].target].root),
                        "self" => Resolved::Module(module),
                        "super" => self.modules[module]
                            .parent
                            .map_or(Resolved::Unknown, Resolved::Module),
                        name => {
                            let name = name.to_owned();
                            frame.at = DealiasAt::First(segments, module);
                            return Next::call(Call::Lookup { module, name }, Call::Dealias(frame));
                        }
                    };
                    frame.at = DealiasAt::Segment(segments, 1, start);
                }
                DealiasAt::First(segments, module) => {
                    let start = match input.take().and_then(Ret::into_lookup) {
                        Some((found, _)) => found,
                        None => self
                            .extern_crate(module, &segments[0])
                            .unwrap_or(Resolved::Unknown),
                    };
                    frame.at = DealiasAt::Segment(segments, 1, start);
                }
                DealiasAt::Segment(segments, index, current) => {
                    if let Some(name) = segments.get(index) {
                        let name = name.clone();
                        frame.at = DealiasAt::Stepped(segments, index);
                        return Next::call(
                            Call::Step {
                                current,
                                name,
                                at: Step::Start,
                            },
                            Call::Dealias(frame),
                        );
                    }
                    if current == Resolved::Unknown {
                        return Next::Return(Ret::Resolved(frame.resolved));
                    }
                    frame.resolved = current;
                }
                DealiasAt::Stepped(segments, index) => {
                    frame.at =
                        DealiasAt::Segment(segments, index + 1, Ret::into_resolved(input.take()));
                }
            }
        }
    }

    /// The `type` alias definition of `id`, if it is an alias.
    pub(super) fn alias_of(&self, id: usize) -> Option<&syn::Type> {
        self.types[id].alias.as_ref()
    }

    /// Every item of the index.
    pub(super) fn items(&self) -> impl Iterator<Item = &ItemInfo> {
        self.types
            .iter()
            .map(|record| &record.item)
            .chain(self.values.iter().map(|record| &record.item))
    }

    pub(super) fn file_of(&self, module: usize) -> &str {
        &self.files[self.modules[module].file].relative
    }

    pub(super) fn package_of(&self, module: usize) -> &Package {
        &self.packages[self.targets[self.modules[module].target].package]
    }

    /// The module named `name` declared directly inside `parent`.
    pub(super) fn module_named(&self, parent: usize, name: &str) -> Option<usize> {
        self.modules[parent]
            .items
            .get(name)?
            .iter()
            .find_map(|def| match def {
                Def::Module(id) => Some(*id),
                _ => None,
            })
    }
}

fn fields_of(fields: &syn::Fields, variant: Option<&syn::Ident>) -> Vec<Field> {
    fields
        .iter()
        .enumerate()
        .filter(|(_, field)| !is_test_only(&field.attrs))
        .map(|(position, field)| {
            let name = field
                .ident
                .as_ref()
                .map_or_else(|| position.to_string(), ToString::to_string);
            let name = match variant {
                Some(variant) => format!("{variant}.{name}"),
                None => name,
            };
            Field {
                name,
                ty: field.ty.clone(),
                visibility: field.vis.clone(),
            }
        })
        .collect()
}

/// The 1-based line a syntax node starts on.
pub(super) fn line_of(node: &impl Spanned) -> usize {
    node.span().start().line
}

/// One open module of [`Index::load_file`]'s walk.
struct ModuleScope {
    module: usize,
    /// The directory a `#[path]` in the module is relative to.
    file_directory: PathBuf,
    /// The directory the module's child module files live in.
    child_directory: PathBuf,
    /// The module's name in its parent, which defines it once it is indexed;
    /// `None` for a target's root.
    name: Option<String>,
    /// The file the module is written in: its own, or for an inline module
    /// its parent's.
    source: PathBuf,
    /// Whether the module opened `source`, which closes with it.
    opened: bool,
}

/// [`Index::load_file`]'s walk of one target's module tree.
struct Loader<'i, 'r> {
    index: &'i mut Index,
    root: &'r Path,
    impls: &'i mut Vec<PendingImpl>,
    /// The module files open on the walk's module path.
    open: BTreeSet<PathBuf>,
}

impl ModuleVisitor for Loader<'_, '_> {
    type Ctx = ModuleScope;
    type Stop = Error;

    fn module(
        &mut self,
        module: &syn::ItemMod,
        inline: bool,
        parent: &mut ModuleScope,
    ) -> ControlFlow<Error, Entry<ModuleScope>> {
        match self
            .index
            .add_mod(self.root, parent, module, inline, &self.open)
        {
            Ok(entry) => {
                if let Entry::File(scope, _) = &entry {
                    self.open.insert(scope.source.clone());
                }
                ControlFlow::Continue(entry)
            }
            Err(error) => ControlFlow::Break(error),
        }
    }

    fn item(&mut self, item: syn::Item, scope: &mut ModuleScope) -> ControlFlow<Error> {
        self.index.add_items(scope.module, &item, self.impls);
        ControlFlow::Continue(())
    }

    fn exit_module(
        &mut self,
        scope: ModuleScope,
        parent: Option<&mut ModuleScope>,
    ) -> ControlFlow<Error> {
        if scope.opened {
            self.open.remove(&scope.source);
        }
        if let (Some(parent), Some(name)) = (parent, scope.name) {
            self.index
                .define(parent.module, name, Def::Module(scope.module));
        }
        ControlFlow::Continue(())
    }
}

/// The value a resolver call returns to the call that made it.
enum Ret {
    Lookup(Option<(Resolved, Binding)>),
    Resolved(Resolved),
}

impl Ret {
    fn into_lookup(self) -> Option<(Resolved, Binding)> {
        match self {
            Self::Lookup(found) => found,
            Self::Resolved(_) => None,
        }
    }

    fn into_resolved_ret(self) -> Resolved {
        match self {
            Self::Resolved(resolved) => resolved,
            Self::Lookup(_) => Resolved::Unknown,
        }
    }

    fn into_resolved(input: Option<Self>) -> Resolved {
        input.map_or(Resolved::Unknown, Self::into_resolved_ret)
    }
}

/// What a resolver call does next.
enum Next {
    /// Return to the call that made it.
    Return(Ret),
    /// Make the first call, then continue with the second, which receives
    /// the first's value.
    Call(Box<(Call, Call)>),
}

impl Next {
    fn call(call: Call, then: Call) -> Self {
        Self::Call(Box::new((call, then)))
    }
}

/// One resolver call, at the point it continues from. Every resolution
/// cycle passes through [`Call::Lookup`], so each is a stage of one walk.
enum Call {
    /// [`Index::lookup`].
    Lookup { module: usize, name: String },
    /// A lookup's uncached result is in: close and maybe cache it.
    LookupDone { key: (usize, String) },
    /// The uncached lookup of `name` in `module`.
    Uncached {
        module: usize,
        name: String,
        at: Uncached,
    },
    /// [`Index::resolve_aliased`].
    ResolveAliased(ResolveAliased),
    /// [`Index::step`].
    Step {
        current: Resolved,
        name: String,
        at: Step,
    },
    /// [`Index::dealias`].
    Dealias(Dealias),
}

/// Where an uncached lookup continues: the definitions, then each import of
/// the name in order, then each glob in order.
#[derive(Clone, Copy)]
enum Uncached {
    Start,
    Import(usize),
    ImportResolved(usize),
    Glob(usize),
    GlobResolved(usize),
    GlobLookup(usize),
    GlobDealiased(usize),
}

struct ResolveAliased {
    module: usize,
    leading_colon: bool,
    segments: Rc<[String]>,
    self_type: Option<usize>,
    at: Fold,
}

impl ResolveAliased {
    fn new(
        module: usize,
        leading_colon: bool,
        segments: &[String],
        self_type: Option<usize>,
    ) -> Self {
        Self {
            module,
            leading_colon,
            segments: segments.into(),
            self_type,
            at: Fold::Start,
        }
    }
}

/// Where a path resolution continues.
enum Fold {
    Start,
    /// The first segment's lookup is in.
    First,
    /// Step from `.1` through the segment at `.0`.
    Segment(usize, Resolved),
    /// The step through the segment at `.0` is in.
    Stepped(usize),
}

/// Where a step continues.
enum Step {
    Start,
    LookedUp,
    Dealiased,
}

struct Dealias {
    resolved: Resolved,
    seen: HashSet<usize>,
    at: DealiasAt,
}

impl Dealias {
    fn new(resolved: Resolved) -> Self {
        Self {
            resolved,
            seen: HashSet::new(),
            at: DealiasAt::Alias,
        }
    }
}

/// Where a dealias continues: at the alias `resolved` names, or partway
/// through resolving its written path (segments, from module).
enum DealiasAt {
    Alias,
    First(Rc<[String]>, usize),
    Segment(Rc<[String]>, usize, Resolved),
    Stepped(Rc<[String]>, usize),
}

/// The resolver walk: each node is a call to start, or a call to continue
/// with the value of the call it last made.
struct Resolver<'i> {
    index: &'i Index,
    ret: Option<Ret>,
}

impl filament_walk::Walk for Resolver<'_> {
    type Node = (Call, bool);
    type Frame = ();
    type Stop = std::convert::Infallible;

    fn enter(
        &mut self,
        (call, resumed): (Call, bool),
        children: &mut filament_walk::Children<'_, (Call, bool)>,
    ) -> ControlFlow<Self::Stop> {
        let input = if resumed { self.ret.take() } else { None };
        match self.index.resume(call, input) {
            Next::Return(ret) => self.ret = Some(ret),
            Next::Call(pair) => {
                let (call, then) = *pair;
                children.push((call, false));
                children.push((then, true));
            }
        }
        ControlFlow::Continue(())
    }

    fn exit(&mut self, (): ()) -> ControlFlow<Self::Stop> {
        ControlFlow::Continue(())
    }
}

/// A module to search for a namesake of `name`: entered first with `next`
/// `None`, then continued at each later module it is brought in from.
struct Namesake {
    module: usize,
    name: String,
    next: Option<usize>,
}

struct Namesakes<'i, 's> {
    index: &'i Index,
    seen: &'s mut HashSet<usize>,
}

impl filament_walk::Walk for Namesakes<'_, '_> {
    type Node = Namesake;
    type Frame = ();
    type Stop = Resolved;

    fn enter(
        &mut self,
        node: Namesake,
        children: &mut filament_walk::Children<'_, Namesake>,
    ) -> ControlFlow<Resolved> {
        let index = self.index;
        let cursor = match node.next {
            Some(cursor) => cursor,
            None => {
                if !self.seen.insert(node.module) {
                    return ControlFlow::Continue(());
                }
                let local = index.modules[node.module]
                    .items
                    .get(&node.name)
                    .into_iter()
                    .flatten()
                    .find_map(|def| match *def {
                        Def::Type(id) => Some(Resolved::Type(id)),
                        Def::Value(id) => Some(Resolved::Value(id)),
                        Def::Module(_) => None,
                    });
                if let Some(local) = local {
                    return ControlFlow::Break(local);
                }
                0
            }
        };
        let Some(((from, bound), after)) = index.namesake_source(node.module, &node.name, cursor)
        else {
            return ControlFlow::Continue(());
        };
        if let Some((found @ (Resolved::Type(_) | Resolved::Value(_)), _)) =
            index.lookup(from, &bound)
        {
            return ControlFlow::Break(found);
        }
        children.push(Namesake {
            module: from,
            name: bound,
            next: None,
        });
        children.push(Namesake {
            next: Some(after),
            ..node
        });
        ControlFlow::Continue(())
    }

    fn exit(&mut self, (): ()) -> ControlFlow<Resolved> {
        ControlFlow::Continue(())
    }
}

/// An index of one target, `c`, whose root module is module 0 and whose
/// dependencies are `deps`, for tests that add modules to it directly.
#[cfg(test)]
pub(super) fn one_target(deps: &[&str]) -> Index {
    let mut index = Index::default();
    index.targets.push(Target {
        ident: "c".to_owned(),
        package: 0,
        root_file: PathBuf::new(),
        root: 0,
        deps: deps
            .iter()
            .map(|name| ((*name).to_owned(), (*name).to_owned()))
            .collect(),
    });
    index.add_module(0, "c".to_owned(), 0, None);
    index
}

#[cfg(test)]
mod deep_tests {
    use super::*;
    use ix_trace_rs::trace;

    const DEEP: usize = 100_000;

    /// Modules `m1` to `mDEEP` below the root, each importing `name` from
    /// the next as `crate::m{i+1}::name`; the last defines it as `defs`.
    fn import_chain(name: &str, defs: Vec<Def>) -> Index {
        let mut index = one_target(&[]);
        for module in 1..=DEEP {
            let child = index.add_module(0, format!("c::m{module}"), 0, Some(0));
            index.define(0, format!("m{module}"), Def::Module(child));
            if module < DEEP {
                index.modules[child]
                    .imports
                    .entry(name.to_owned())
                    .or_default()
                    .push(Import {
                        leading_colon: false,
                        segments: vec![
                            "crate".to_owned(),
                            format!("m{}", module + 1),
                            name.to_owned(),
                        ],
                    });
            }
        }
        for def in defs {
            index.define(DEEP, name.to_owned(), def);
        }
        index
    }

    fn on_small_stack<T: Send + 'static>(test: impl FnOnce() -> T + Send + 'static) -> T {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(test)
            .expect("spawn the small-stack thread")
            .join()
            .expect("the small-stack thread finishes")
    }

    /// FR-356-AC-10: a name re-exported through 100,000 modules resolves,
    /// on a 512 KiB stack, to the type the last one defines.
    #[test]
    #[trace("TC-3246", "FR-356-AC-10")]
    fn a_100000_long_reexport_chain_resolves_on_a_small_stack() {
        let found = on_small_stack(|| {
            let index = import_chain("T", vec![Def::Type(7)]);
            index.lookup(1, "T")
        });
        assert_eq!(found, Some((Resolved::Type(7), Binding::Imported)));
    }

    /// FR-356-AC-10: a name that is a module at every one of 100,000 links
    /// and a function at the last is found as that function's namesake on
    /// a 512 KiB stack.
    #[test]
    #[trace("TC-3246", "FR-356-AC-10")]
    fn a_100000_long_namesake_chain_resolves_on_a_small_stack() {
        let found = on_small_stack(|| {
            let index = import_chain("x", vec![Def::Module(0), Def::Value(3)]);
            index.namesake(1, "x")
        });
        assert_eq!(found, Some(Resolved::Value(3)));
    }
}
