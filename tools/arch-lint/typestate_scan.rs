// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-013 §7 S-3: the whole-tree scans behind the typestate,
//! cross-package key and qualified-name criteria that are claims about where
//! an item is defined, what its fields are, and who calls what.
//!
//! `scan` parses every shipped `.rs` file under the named directories and
//! records, per item, only what those criteria ask about: each struct's
//! fields (name, whether private, and every type name its type mentions),
//! each enum's variants, each function's return type and every path it
//! names, and each `use` item.
//!
//! **Shipped code.** An item under `#[cfg(test)]` is skipped, and so is a
//! file declared by a `#[cfg(test)] mod x;` (with or without `#[path]`),
//! together with every file below that module. A file's name decides
//! nothing: a `forge_tests.rs` no `#[cfg(test)]` declaration reaches is
//! scanned. `tests/` directories (integration tests) are not scanned.
//!
//! **Aliases.** A `use … as X` rename and a `type X = …;` alias, in any
//! scanned file, make `X` stand for every name its target mentions. Every
//! recorded name set is closed over them, so `type Forged = CheckedPackage;`
//! and `use filament_exact::NodeKey as Nk;` are seen through. The alias table is
//! global, not per scope, so a name reused for two aliases over-approximates.
//!
//! **Known limits.** A macro body is read as flat tokens, so no name set
//! sees inside it. A value
//! handed out through an out-parameter (`&mut Option<T>`) or a callback is
//! not an owned return. A function reached only through a function pointer
//! or trait object is recorded where it is defined, with no call graph. A
//! `#[cfg(test)]` spelled inside `cfg_attr` or `any(...)` is not recognized,
//! so such code is scanned, which errs toward reporting it.

use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Component, Path, PathBuf};

use syn::visit::Visit;

use crate::error::Result;
use crate::walk::has_cfg_test;
use crate::workspace::{parse_file, source_files};

/// One struct field or tuple-struct element.
#[derive(Clone, Debug)]
pub struct Field {
    /// The field's name; `None` for a tuple field.
    pub name: Option<String>,
    /// Whether the field has no visibility qualifier (private to its module).
    pub private: bool,
    /// Every path segment name the field's type mentions, at any depth.
    pub type_names: BTreeSet<String>,
    /// Every type name the key type of a `BTreeMap`, `HashMap` or
    /// `IndexMap` in the field's type mentions.
    pub map_keys: BTreeSet<String>,
}

/// One struct definition.
#[derive(Clone, Debug)]
pub struct Struct {
    /// The struct's name.
    pub name: String,
    /// The file it is defined in, relative to the workspace root.
    pub file: String,
    /// Whether it declares a type or const generic parameter (a lifetime is
    /// not a state parameter).
    pub generic: bool,
    /// Its fields, in declaration order.
    pub fields: Vec<Field>,
}

/// One enum definition.
#[derive(Clone, Debug)]
pub struct Enum {
    /// The enum's name.
    pub name: String,
    /// The file it is defined in, relative to the workspace root.
    pub file: String,
    /// Each variant's name and fields, in declaration order.
    pub variants: Vec<(String, Vec<Field>)>,
}

/// One function, method, trait default method, `static` or `const`.
#[derive(Clone, Debug)]
pub struct Function {
    /// The file it is defined in, relative to the workspace root.
    pub file: String,
    /// The `impl` block's `Self` type name, or the trait's name.
    pub self_type: Option<String>,
    /// The item's name.
    pub name: String,
    /// Every type name its return type (a `static`'s or `const`'s own type)
    /// mentions outside a reference: the types it hands back owned.
    pub owned_return: BTreeSet<String>,
    /// Every type name the key type of a map in its return type mentions.
    pub return_map_keys: BTreeSet<String>,
    /// Every path segment name its signature and body mention.
    pub names: BTreeSet<String>,
}

/// One `use` item.
#[derive(Clone, Debug)]
pub struct Use {
    /// The file it is in, relative to the workspace root.
    pub file: String,
    /// Whether it is a `pub` (or `pub(..)`) re-export.
    pub public: bool,
    /// Every path segment name it mentions, `*` for a glob.
    pub names: BTreeSet<String>,
}

/// Everything `scan` records.
#[derive(Clone, Debug, Default)]
pub struct Items {
    /// Every shipped struct.
    pub structs: Vec<Struct>,
    /// Every shipped enum.
    pub enums: Vec<Enum>,
    /// Every shipped function, method, `static` and `const`.
    pub functions: Vec<Function>,
    /// Every shipped `use` item.
    pub uses: Vec<Use>,
}

impl Items {
    /// Every struct named `name`.
    pub fn structs_named<'a>(&'a self, name: &'a str) -> impl Iterator<Item = &'a Struct> + 'a {
        self.structs.iter().filter(move |item| item.name == name)
    }
}

/// The alias table, from `use … as X` and `type X = …;`.
#[derive(Default)]
struct Aliases {
    /// Alias name -> every name its target mentions.
    targets: BTreeMap<String, BTreeSet<String>>,
    /// `type` alias name -> every name its target's map key types mention.
    map_keys: BTreeMap<String, BTreeSet<String>>,
}

impl Aliases {
    /// `names` closed over the alias table.
    fn close(&self, names: &BTreeSet<String>) -> BTreeSet<String> {
        let mut closed = names.clone();
        let mut pending: Vec<String> = names.iter().cloned().collect();
        while let Some(name) = pending.pop() {
            for target in self.targets.get(&name).into_iter().flatten() {
                if closed.insert(target.clone()) {
                    pending.push(target.clone());
                }
            }
        }
        closed
    }

    /// The map key names of a type that mentions `type_names` and whose own
    /// map keys are `direct`: `direct` plus the keys of every map-typed
    /// alias it names, closed over the alias table.
    fn map_keys(
        &self,
        type_names: &BTreeSet<String>,
        direct: &BTreeSet<String>,
    ) -> BTreeSet<String> {
        let mut keys = direct.clone();
        for name in self.close(type_names) {
            keys.extend(self.map_keys.get(&name).into_iter().flatten().cloned());
        }
        self.close(&keys)
    }
}

impl<'ast> Visit<'ast> for Aliases {
    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        if !has_cfg_test(&node.attrs) {
            syn::visit::visit_item_mod(self, node);
        }
    }

    fn visit_use_rename(&mut self, node: &'ast syn::UseRename) {
        self.targets
            .entry(node.rename.to_string())
            .or_default()
            .insert(node.ident.to_string());
    }

    fn visit_item_type(&mut self, node: &'ast syn::ItemType) {
        if !has_cfg_test(&node.attrs) {
            let mut collector = NameCollector::default();
            collector.visit_type(&node.ty);
            let name = node.ident.to_string();
            self.targets
                .entry(name.clone())
                .or_default()
                .extend(collector.names);
            self.map_keys
                .entry(name)
                .or_default()
                .extend(collector.map_keys);
        }
    }
}

#[derive(Default)]
struct NameCollector {
    names: BTreeSet<String>,
    map_keys: BTreeSet<String>,
    skip_references: bool,
}

impl<'ast> Visit<'ast> for NameCollector {
    fn visit_path_segment(&mut self, node: &'ast syn::PathSegment) {
        self.names.insert(node.ident.to_string());
        if ["BTreeMap", "HashMap", "IndexMap"].contains(&node.ident.to_string().as_str()) {
            if let syn::PathArguments::AngleBracketed(arguments) = &node.arguments {
                if let Some(syn::GenericArgument::Type(key)) = arguments.args.first() {
                    self.map_keys.extend(type_names(key));
                }
            }
        }
        syn::visit::visit_path_segment(self, node);
    }

    fn visit_type_reference(&mut self, node: &'ast syn::TypeReference) {
        if !self.skip_references {
            syn::visit::visit_type_reference(self, node);
        }
    }

    fn visit_use_name(&mut self, node: &'ast syn::UseName) {
        self.names.insert(node.ident.to_string());
    }

    fn visit_use_rename(&mut self, node: &'ast syn::UseRename) {
        self.names.insert(node.ident.to_string());
        self.names.insert(node.rename.to_string());
    }

    fn visit_use_path(&mut self, node: &'ast syn::UsePath) {
        self.names.insert(node.ident.to_string());
        syn::visit::visit_use_path(self, node);
    }

    fn visit_use_glob(&mut self, _: &'ast syn::UseGlob) {
        self.names.insert("*".to_owned());
    }
}

/// Every path segment name `ty` mentions, at any depth.
fn type_names(ty: &syn::Type) -> BTreeSet<String> {
    let mut collector = NameCollector::default();
    collector.visit_type(ty);
    collector.names
}

/// `ty`'s owned type names (references skipped) and its map key names.
fn owned_type_names(ty: &syn::Type) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut owned = NameCollector {
        skip_references: true,
        ..NameCollector::default()
    };
    owned.visit_type(ty);
    let mut keys = NameCollector::default();
    keys.visit_type(ty);
    (owned.names, keys.map_keys)
}

struct BodyScan {
    names: BTreeSet<String>,
}

impl<'ast> Visit<'ast> for BodyScan {
    fn visit_path_segment(&mut self, node: &'ast syn::PathSegment) {
        self.names.insert(node.ident.to_string());
        syn::visit::visit_path_segment(self, node);
    }
}

struct Scanner<'a> {
    file: &'a str,
    aliases: &'a Aliases,
    items: &'a mut Items,
    self_type: Option<String>,
}

impl Scanner<'_> {
    fn record(
        &mut self,
        name: String,
        output: Option<&syn::Type>,
        visit: impl FnOnce(&mut BodyScan),
    ) {
        let (mut owned_return, return_map_keys) = output.map(owned_type_names).unwrap_or_default();
        if owned_return.remove("Self") {
            owned_return.extend(self.self_type.clone());
        }
        let mut body = BodyScan {
            names: BTreeSet::new(),
        };
        visit(&mut body);
        self.items.functions.push(Function {
            file: self.file.to_owned(),
            self_type: self.self_type.clone(),
            name,
            owned_return: self.aliases.close(&owned_return),
            return_map_keys: self.aliases.map_keys(&owned_return, &return_map_keys),
            names: self.aliases.close(&body.names),
        });
    }

    fn function(&mut self, sig: &syn::Signature, block: &syn::Block) {
        let output = match &sig.output {
            syn::ReturnType::Default => None,
            syn::ReturnType::Type(_, ty) => Some(&**ty),
        };
        self.record(sig.ident.to_string(), output, |body| {
            body.visit_signature(sig);
            body.visit_block(block);
        });
        // Items declared inside the body are items too.
        let previous = self.self_type.take();
        syn::visit::visit_block(self, block);
        self.self_type = previous;
    }

    fn fields(&self, fields: &syn::Fields) -> Vec<Field> {
        fields
            .iter()
            .map(|field| {
                let mut collector = NameCollector::default();
                collector.visit_type(&field.ty);
                Field {
                    name: field.ident.as_ref().map(ToString::to_string),
                    private: matches!(field.vis, syn::Visibility::Inherited),
                    type_names: self.aliases.close(&collector.names),
                    map_keys: self.aliases.map_keys(&collector.names, &collector.map_keys),
                }
            })
            .collect()
    }
}

impl<'ast> Visit<'ast> for Scanner<'_> {
    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        if !has_cfg_test(&node.attrs) {
            syn::visit::visit_item_mod(self, node);
        }
    }

    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        let previous = self
            .self_type
            .replace(fsl_string_edge::impl_self_name(&node.self_ty));
        syn::visit::visit_item_impl(self, node);
        self.self_type = previous;
    }

    fn visit_item_trait(&mut self, node: &'ast syn::ItemTrait) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        let previous = self.self_type.replace(node.ident.to_string());
        syn::visit::visit_item_trait(self, node);
        self.self_type = previous;
    }

    fn visit_trait_item_fn(&mut self, node: &'ast syn::TraitItemFn) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        if let Some(block) = &node.default {
            self.function(&node.sig, block);
        }
    }

    fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
        if !has_cfg_test(&node.attrs) {
            self.function(&node.sig, &node.block);
        }
    }

    fn visit_impl_item_const(&mut self, node: &'ast syn::ImplItemConst) {
        if !has_cfg_test(&node.attrs) {
            self.record(node.ident.to_string(), Some(&node.ty), |body| {
                body.visit_expr(&node.expr);
            });
        }
    }

    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        if !has_cfg_test(&node.attrs) {
            let previous = self.self_type.take();
            self.function(&node.sig, &node.block);
            self.self_type = previous;
        }
    }

    fn visit_item_static(&mut self, node: &'ast syn::ItemStatic) {
        if !has_cfg_test(&node.attrs) {
            self.record(node.ident.to_string(), Some(&node.ty), |body| {
                body.visit_expr(&node.expr);
            });
        }
    }

    fn visit_item_const(&mut self, node: &'ast syn::ItemConst) {
        if !has_cfg_test(&node.attrs) {
            self.record(node.ident.to_string(), Some(&node.ty), |body| {
                body.visit_expr(&node.expr);
            });
        }
    }

    fn visit_item_struct(&mut self, node: &'ast syn::ItemStruct) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        let fields = self.fields(&node.fields);
        self.items.structs.push(Struct {
            name: node.ident.to_string(),
            file: self.file.to_owned(),
            generic: node
                .generics
                .params
                .iter()
                .any(|param| !matches!(param, syn::GenericParam::Lifetime(_))),
            fields,
        });
    }

    fn visit_item_enum(&mut self, node: &'ast syn::ItemEnum) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        let variants = node
            .variants
            .iter()
            .map(|variant| (variant.ident.to_string(), self.fields(&variant.fields)))
            .collect();
        self.items.enums.push(Enum {
            name: node.ident.to_string(),
            file: self.file.to_owned(),
            variants,
        });
    }

    fn visit_item_use(&mut self, node: &'ast syn::ItemUse) {
        if has_cfg_test(&node.attrs) {
            return;
        }
        let mut collector = NameCollector::default();
        collector.visit_use_tree(&node.tree);
        self.items.uses.push(Use {
            file: self.file.to_owned(),
            public: !matches!(node.vis, syn::Visibility::Inherited),
            names: collector.names,
        });
    }
}

/// `path` with `.` and `..` components resolved lexically.
fn normalize(path: &Path) -> PathBuf {
    let mut normalized = PathBuf::new();
    for component in path.components() {
        match component {
            Component::CurDir => {}
            Component::ParentDir => {
                normalized.pop();
            }
            other => normalized.push(other),
        }
    }
    normalized
}

/// The directory a file's `mod x;` children live in: the file's own
/// directory for `lib.rs`, `main.rs` and `mod.rs`, else `<dir>/<stem>/`.
fn child_dir(file: &Path) -> PathBuf {
    let parent = file.parent().unwrap_or_else(|| Path::new(""));
    match file.file_stem().and_then(|stem| stem.to_str()) {
        Some("lib" | "main" | "mod") | None => parent.to_path_buf(),
        Some(stem) => parent.join(stem),
    }
}

/// The `#[path = "..."]` value on a `mod` item, if any.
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

/// A test-only include does not make a file test-only if production uses it too.
#[implements("FR-356-AC-10")]
fn included_files(file: &Path, items: &[syn::Item], shipped: bool, out: &mut BTreeSet<PathBuf>) {
    let mut pending = vec![items];
    while let Some(items) = pending.pop() {
        for item in items {
            match item {
                syn::Item::Macro(item)
                    if item.mac.path.is_ident("include")
                        && !(shipped && has_cfg_test(&item.attrs)) =>
                {
                    if let Ok(path) = syn::parse2::<syn::LitStr>(item.mac.tokens.clone()) {
                        let path = crate::walk::ModuleLocation::root(file)
                            .include_path(Path::new(&path.value()));
                        out.insert(normalize(&path));
                    }
                }
                syn::Item::Mod(item) if !(shipped && has_cfg_test(&item.attrs)) => {
                    if let Some((_, children)) = &item.content {
                        pending.push(children);
                    }
                }
                _ => {}
            }
        }
    }
}

/// Every file (and directory prefix) a `#[cfg(test)] mod x;` in `items`
/// declares, resolved from `file`'s location; `dir` is the directory the
/// current module's children live in.
#[implements("FR-356-AC-10")]
fn test_modules(file: &Path, dir: &Path, items: &[syn::Item], out: &mut BTreeSet<PathBuf>) {
    /// The children directories of the open inline modules, innermost last.
    struct TestModules<'p, 'o> {
        file: &'p Path,
        dirs: Vec<PathBuf>,
        out: &'o mut BTreeSet<PathBuf>,
    }
    impl<'a> crate::walk::ModuleItems<'a> for TestModules<'_, '_> {
        fn item(&mut self, _: &'a syn::Item) {}

        fn module(&mut self, module: &'a syn::ItemMod) -> bool {
            let name = module.ident.to_string();
            let Some(dir) = self.dirs.last() else {
                return false;
            };
            match (&module.content, has_cfg_test(&module.attrs)) {
                (None, true) => {
                    if let Some(path) = path_attribute(&module.attrs) {
                        let parent = self.file.parent().unwrap_or_else(|| Path::new(""));
                        self.out.insert(normalize(&parent.join(path)));
                    } else {
                        self.out.insert(dir.join(format!("{name}.rs")));
                        self.out.insert(dir.join(&name));
                    }
                    false
                }
                (Some((_, items)), true) => {
                    included_files(self.file, items, false, self.out);
                    false
                }
                (Some(_), false) => {
                    let child = dir.join(&name);
                    self.dirs.push(child);
                    true
                }
                _ => false,
            }
        }

        fn exit_module(&mut self, _: &'a syn::ItemMod) {
            self.dirs.pop();
        }
    }
    crate::walk::module_items(
        items,
        &mut TestModules {
            file,
            dirs: vec![dir.to_path_buf()],
            out,
        },
    );
}

/// Parse every `.rs` file under each of `dirs` (relative to
/// `workspace_root`; `tests/` directories excluded) and record the items of
/// the shipped ones (this module's doc, "Shipped code").
pub fn scan(workspace_root: &Path, dirs: &[&str]) -> Result<Items> {
    let shipped = shipped_files(workspace_root, dirs)?;
    let mut aliases = Aliases::default();
    for (_, ast) in &shipped {
        aliases.visit_file(ast);
    }
    let mut items = Items::default();
    for (file, ast) in &shipped {
        Scanner {
            file,
            aliases: &aliases,
            items: &mut items,
            self_type: None,
        }
        .visit_file(ast);
    }
    Ok(items)
}

/// A source file may be reached by both a test include and a normal mod
/// declaration. Follow shipped mounts before excluding any such file.
#[implements("FR-356-AC-10")]
fn shipped_mounts(
    root: &Path,
    parsed: &[(String, syn::File)],
    test_only: &BTreeSet<PathBuf>,
) -> BTreeSet<PathBuf> {
    use crate::walk::ModuleLocation;
    let files: BTreeMap<_, _> = parsed
        .iter()
        .map(|(name, ast)| {
            (
                normalize(&root.join(name)),
                (Path::new(name), ast.items.as_slice()),
            )
        })
        .collect();
    let mut pending = Vec::new();
    let mut mounted = BTreeSet::new();
    let mut visited = BTreeSet::new();
    for (file, (name, items)) in &files {
        if !test_only.iter().any(|excluded| name.starts_with(excluded))
            && matches!(
                name.file_name().and_then(|n| n.to_str()),
                Some("lib.rs" | "main.rs" | "mod.rs")
            )
        {
            pending.push((ModuleLocation::root(file), *items));
        }
    }
    while let Some((location, items)) = pending.pop() {
        for item in items {
            let (child, owns_directory) = match item {
                syn::Item::Mod(module) if !crate::walk::test_only(&module.attrs) => {
                    if let Some((_, items)) = &module.content {
                        pending.push((location.inline(module), items.as_slice()));
                        continue;
                    }
                    let Ok(child) = location.file(module) else {
                        continue;
                    };
                    let owns_directory =
                        path_attribute(&module.attrs).is_some() || child.source.ends_with("mod.rs");
                    (child, owns_directory)
                }
                syn::Item::Macro(mac)
                    if mac.mac.path.is_ident("include") && !crate::walk::test_only(&mac.attrs) =>
                {
                    let Ok(literal) = syn::parse2::<syn::LitStr>(mac.mac.tokens.clone()) else {
                        continue;
                    };
                    (location.included(Path::new(&literal.value())), true)
                }
                _ => continue,
            };
            let Some((name, children)) = files.get(&normalize(&child.source)) else {
                continue;
            };
            if visited.insert((*name, owns_directory)) {
                mounted.insert(name.to_path_buf());
                pending.push((child, *children));
            }
        }
    }
    mounted
}

/// Every shipped `.rs` file under each of `dirs` (relative to
/// `workspace_root`; `tests/` directories excluded), parsed, with its path
/// relative to `workspace_root` (this module's doc, "Shipped code").
#[implements("FR-356-AC-10")]
pub fn shipped_files(workspace_root: &Path, dirs: &[&str]) -> Result<Vec<(String, syn::File)>> {
    let mut parsed = Vec::new();
    for dir in dirs {
        for file in source_files(workspace_root, dir)? {
            let ast = parse_file(workspace_root, &file)?;
            parsed.push((file, (*ast).clone()));
        }
    }
    let mut test_only = BTreeSet::new();
    for (file, ast) in &parsed {
        let path = Path::new(file);
        test_modules(path, &child_dir(path), &ast.items, &mut test_only);
    }
    fn is_test_only(path: &Path, test_only: &BTreeSet<PathBuf>) -> bool {
        test_only.iter().any(|excluded| path.starts_with(excluded))
    }
    loop {
        let previous_len = test_only.len();
        for (file, ast) in &parsed {
            let path = Path::new(file);
            if is_test_only(path, &test_only) {
                included_files(path, &ast.items, false, &mut test_only);
            }
        }
        if test_only.len() == previous_len {
            break;
        }
    }
    let mut included_in_shipped = shipped_mounts(workspace_root, &parsed, &test_only);
    loop {
        let previous_len = included_in_shipped.len();
        for (file, ast) in &parsed {
            let path = Path::new(file);
            if !is_test_only(path, &test_only) || included_in_shipped.contains(path) {
                included_files(path, &ast.items, true, &mut included_in_shipped);
            }
        }
        if included_in_shipped.len() == previous_len {
            break;
        }
    }
    Ok(parsed
        .into_iter()
        .filter(|(file, _)| {
            let path = Path::new(file);
            !is_test_only(path, &test_only) || included_in_shipped.contains(path)
        })
        .collect())
}

/// One stage constructor: the file that defines it, its `Self` type and its
/// name.
#[derive(Clone, Copy, Debug)]
pub struct StageConstructor {
    /// The defining file, relative to the workspace root.
    pub file: &'static str,
    /// The `impl` block's `Self` type: the stage's input.
    pub receiver: &'static str,
    /// The method's name.
    pub name: &'static str,
}

/// The S3 stage constructor, the first row of TC-244's constructor table:
/// `PackageDeclarations::check`. Its receiver is the S3 input, which
/// `checked_input` treats as a pre-check representation (FR-270).
pub const S3_CONSTRUCTOR: StageConstructor = StageConstructor {
    file: "fsl-semantics-check/src/check/mod.rs",
    receiver: "PackageDeclarations",
    name: "check",
};

/// Every S3 entry point on [`S3_CONSTRUCTOR`]'s receiver, TC-244's
/// constructor table rows for the checker: the strict check, the same under
/// a caller's cancel handle, the per-protocol-results forms (FR-383), the
/// unit-level continuation form (FR-503) and the one check all of them
/// delegate to. CK-4 flags a stage-entry crate calling any of them.
pub const S3_ENTRY_NAMES: [&str; 6] = [
    S3_CONSTRUCTOR.name,
    "check_with_cancel",
    "check_with_protocol_results",
    "check_with_protocol_results_and_cancel",
    "check_with_protocol_continuation_and_cancel",
    "check_retaining_protocols",
];

/// The layer crates ADR-011 §6.1 places the canonical stage types in:
/// layer 3 `fsl-semantics` and its `fsl-semantics-model`,
/// `fsl-semantics-library` and `fsl-semantics-check` members, layer 4
/// `fsl-package` and its base, reader and writer members, layer 5 `fsl-eval`
/// and layer 6 `fsl-replay`.
pub const LAYER_CRATES: [&str; 18] = [
    "fsl-semantics/src",
    "fsl-semantics-model/src",
    "fsl-semantics-library/src",
    "fsl-semantics-check/src",
    "fsl-package/src",
    "fsl-package-base/src",
    "fsl-package-read/src",
    "fsl-package-write/src",
    "fsl-eval/src",
    "fsl-replay/src",
    "fsl-replay-base/src",
    "fsl-replay-spine/src",
    "fsl-replay-certificate-check/src",
    "fsl-replay-engine/src",
    "fsl-replay-clause/src",
    "fsl-replay-settle/src",
    "fsl-replay-outcome/src",
    "fsl-replay-planner/src",
];

/// Every crate of the FSL build a "whole crate" criterion covers: the root
/// crate and every workspace library crate. Not scanned: `xtask` and
/// `tools/arch-lint` (developer tooling) and `fsl-bench` (the benchmark
/// harness, which builds its fixture keys directly and ships nothing).
pub const FSL_CRATES: [&str; 25] = [
    "src",
    "fsl-foundation/src",
    "fsl-cst/src",
    "fsl-source/src",
    "fsl-forms/src",
    "fsl-semantics/src",
    "fsl-semantics-model/src",
    "fsl-semantics-library/src",
    "fsl-semantics-check/src",
    "fsl-package/src",
    "fsl-package-base/src",
    "fsl-package-read/src",
    "fsl-package-write/src",
    "fsl-route/src",
    "fsl-eval/src",
    "fsl-replay/src",
    "fsl-replay-base/src",
    "fsl-replay-spine/src",
    "fsl-replay-certificate-check/src",
    "fsl-replay-engine/src",
    "fsl-replay-clause/src",
    "fsl-replay-settle/src",
    "fsl-replay-outcome/src",
    "fsl-replay-planner/src",
    "fsl-analyze/src",
];

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn workspace_root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .expect("arch-lint has a workspace root parent")
            .to_path_buf()
    }

    fn fsl_items() -> Items {
        scan(&workspace_root(), &FSL_CRATES).expect("scan runs")
    }

    fn in_layer_crate(file: &str) -> bool {
        LAYER_CRATES.iter().any(|dir| file.starts_with(dir))
    }

    /// A scratch source tree of `files` (path, contents), scanned as one
    /// directory `src`.
    fn scan_tree(files: &[(&str, &str)]) -> Items {
        let root = tempfile::tempdir().expect("a temp dir");
        for (path, contents) in files {
            let path = root.path().join(path);
            std::fs::create_dir_all(path.parent().expect("a parent")).expect("dirs");
            std::fs::write(path, contents).expect("write");
        }
        scan(root.path(), &["src"]).expect("scan runs")
    }

    /// ADR-013 T-1's four new stage outputs and the file that owns each.
    const STAGE_TYPES: [(&str, &str); 4] = [
        ("SourceCheckedGraph", "fsl-semantics-check/src/check/mod.rs"),
        ("CheckedPackage", "fsl-package-base/src/checked_package.rs"),
        ("EmittedPackage", "fsl-package-base/src/checked.rs"),
        ("ImportView", "fsl-semantics-library/src/library/mod.rs"),
    ];

    /// FR-087-AC-1 (TC-243 steps 1-3) and ADR-013 T-1: each stage-output
    /// type has one definition in the layer crates, in the file that owns
    /// it, with every field private and no type or const generic
    /// parameter; elsewhere in the FSL crates there is no namesake. Private
    /// fields stay readable by the owning module's own child modules, so this does not prove step 4's
    /// accessor-only reads; TC-244's constructor allow-list covers the
    /// constructor half.
    #[trace("TC-243", "FR-087-AC-1")]
    #[test]
    fn tc_243_stage_types_have_one_owner_and_private_fields() {
        let items = fsl_items();
        for (name, owner) in STAGE_TYPES {
            let (layer, other): (Vec<&Struct>, Vec<&Struct>) = items
                .structs_named(name)
                .partition(|item| in_layer_crate(&item.file));
            assert_eq!(layer.len(), 1, "{name}: {layer:?}");
            let definition = layer[0];
            assert_eq!(
                definition.file, owner,
                "{name} is defined outside its owner"
            );
            assert!(
                !definition.generic,
                "{name} is generic over a state parameter"
            );
            assert!(
                !definition.fields.is_empty(),
                "{name} has no field to keep private"
            );
            for field in &definition.fields {
                assert!(field.private, "{name}.{:?} is not private", field.name);
            }
            let namesakes: Vec<&str> = other.iter().map(|item| item.file.as_str()).collect();
            assert!(
                namesakes.is_empty(),
                "{name} has a second definition at {namesakes:?}"
            );
        }
    }

    /// Every item allowed to hand back an owned stage-output type, by
    /// (file, `Self` type, name), and why.
    const STAGE_CONSTRUCTORS: [(&str, Option<&str>, &str); 42] = [
        // S3: the checker, every entry point of `S3_ENTRY_NAMES`.
        (
            S3_CONSTRUCTOR.file,
            Some(S3_CONSTRUCTOR.receiver),
            S3_CONSTRUCTOR.name,
        ),
        ("fsl-foundation/src/walk/fold.rs", Some("Adapter"), "enter"),
        ("fsl-foundation/src/walk/fold.rs", Some("Adapter"), "exit"),
        (
            S3_CONSTRUCTOR.file,
            Some(S3_CONSTRUCTOR.receiver),
            "check_with_cancel",
        ),
        (
            S3_CONSTRUCTOR.file,
            Some(S3_CONSTRUCTOR.receiver),
            "check_with_protocol_results",
        ),
        (
            S3_CONSTRUCTOR.file,
            Some(S3_CONSTRUCTOR.receiver),
            "check_with_protocol_results_and_cancel",
        ),
        (
            S3_CONSTRUCTOR.file,
            Some(S3_CONSTRUCTOR.receiver),
            "check_with_protocol_continuation_and_cancel",
        ),
        (
            S3_CONSTRUCTOR.file,
            Some(S3_CONSTRUCTOR.receiver),
            "check_retaining_protocols",
        ),
        // S3: the check proper behind `check_retaining_protocols`, taking the
        // caller's bounds and storage when there are any.
        (
            S3_CONSTRUCTOR.file,
            Some(S3_CONSTRUCTOR.receiver),
            "check_retaining_protocols_with_execution",
        ),
        // S3: the strict check, which turns refused protocols into the
        // unit's refusal list.
        (
            S3_CONSTRUCTOR.file,
            Some(S3_CONSTRUCTOR.receiver),
            "check_strict_with_execution",
        ),
        // S3: the source-use-budget entry under the caller's bounds and
        // storage, and the private step it shares with
        // `check_with_source_use_budget`; neither builds a graph itself.
        (
            "fsl-semantics-check/src/check/temporal_source.rs",
            Some(S3_CONSTRUCTOR.receiver),
            "check_with_source_use_budget_in_context",
        ),
        (
            "fsl-semantics-check/src/check/temporal_source.rs",
            Some(S3_CONSTRUCTOR.receiver),
            "check_source_with_execution",
        ),
        // S3: the protocol continuation's refusals reported on the graph the
        // checker returned; it takes an owned `SourceCheckedGraph`, hands the same
        // one back and never clears its refusals, so it forges none.
        (
            S3_CONSTRUCTOR.file,
            Some("SourceCheckedGraph"),
            "with_unit_refusals",
        ),
        (
            S3_CONSTRUCTOR.file,
            Some("SourceCheckedGraph"),
            "try_map_unit_refusals",
        ),
        // The bounded copy of a graph the checker returned, in place of
        // `Clone`: it copies that graph under the caller's bounds and storage
        // and builds none from unchecked input.
        (
            S3_CONSTRUCTOR.file,
            Some("SourceCheckedGraph"),
            "checked_copy",
        ),
        // S3: the Assembly stage of `check_retaining_protocols`; it builds the
        // one graph that entry point returns and is `pub(in crate::check)`.
        (
            "fsl-semantics-check/src/check/retaining/assembly.rs",
            None,
            "assemble",
        ),
        // Assembly retains the already checked graph while attaching its
        // generated emission keys; this helper constructs no graph.
        (
            "fsl-semantics-check/src/check/retaining/assembly.rs",
            None,
            "retain_emission_keys",
        ),
        // S3 (QSL-4167): the source-use-budget entry. It charges the budget,
        // then delegates to `check_with_protocol_continuation_and_cancel` or
        // `check_with_cancel`; it builds no graph itself.
        (
            "fsl-semantics-check/src/check/temporal_source.rs",
            Some(S3_CONSTRUCTOR.receiver),
            "check_with_source_use_budget",
        ),
        // The package route's owner for that entry: it runs
        // `check_with_source_use_budget` and records the graph's identity; it
        // builds no graph itself.
        (
            "fsl-package-write/src/emit/use_budget.rs",
            Some("UseEmissionBudget"),
            "check_source",
        ),
        // The same owner's entry under the caller's bounds and storage.
        (
            "fsl-package-write/src/emit/use_budget.rs",
            Some("UseEmissionBudget"),
            "check_source_with_execution",
        ),
        (
            "fsl-package-write/src/emit/source_writer.rs",
            Some("UseEmissionBudget"),
            "link",
        ),
        // S4 (QSL-4167): `link` and `link_with` after the prepared-owner
        // check; each delegates to them and attaches the owner.
        ("fsl-package-write/src/emit.rs", None, "link_prepared"),
        ("fsl-package-write/src/emit.rs", None, "link_with_prepared"),
        // S4: the link step, and its dependency-bearing form (E4).
        (
            "fsl-package-base/src/checked_package.rs",
            Some("CheckedPackage"),
            "link",
        ),
        ("fsl-package-write/src/emit.rs", None, "link_with"),
        // S4 wire: the v2 emitter's constructor.
        (
            "fsl-package-base/src/checked.rs",
            Some("EmittedPackage"),
            "new",
        ),
        // The source route's own S4 emission after strict readback. This
        // clones that emission's bytes; it constructs no checked graph or
        // checked package (FR-087-AC-2).
        ("fsl-analyze/src/provider.rs", None, "admitted_bytes"),
        // I2: the import view over a library package.
        (
            "fsl-semantics-library/src/library/mod.rs",
            Some("ImportView"),
            "of",
        ),
        // A shared handle to the graph `link` or `link_with` took, which an
        // importing package's E3 types an imported name from (ADR-015 D-5);
        // it builds no graph.
        (
            "fsl-package-base/src/checked_package.rs",
            Some("CheckedPackage"),
            "shared_graph",
        ),
        // The scanner also sees the dependency-chain fixture’s cached checked graph.
        ("fsl-package-base/src/checked_package.rs", None, "GRAPH"),
        // Base's fixture-only constructors are present in the shipped lib
        // tree under test-support and must remain explicit in this inventory.
        (
            "fsl-package-base/src/checked_package.rs",
            None,
            "dependency_chain",
        ),
        (
            "fsl-package-base/src/internal.rs",
            None,
            "dependency_chain_for_test",
        ),
        ("fsl-package-base/src/internal.rs", None, "emitted_package"),
        ("fsl-package-base/src/internal.rs", None, "linked"),
        (
            "fsl-package-base/src/checked_package.rs",
            Some("CheckedPackage"),
            "linked",
        ),
        // I2 over a library's own emission (ADR-015 D-1 step 6).
        ("fsl-package-read/src/read/mod.rs", None, "read_import_view"),
        ("fsl-package-write/src/emit.rs", None, "read_import_view"),
        // The spine's S3 and S4 step over one parsed unit, and the per-library
        // chain the S4 source resolution reruns for each library (ADR-015
        // D-1); each package comes from `link_with`.
        (
            "fsl-replay-spine/src/spine/lifecycle.rs",
            Some("Resolution"),
            "check_unit",
        ),
        (
            "fsl-replay-spine/src/spine/lifecycle.rs",
            Some("Resolution"),
            "finish_unit",
        ),
        // The same S3 and S4 step over an admitted unit list (FR-480), and
        // the import-resolving loop both unit forms run.
        (
            "fsl-replay-spine/src/spine/lifecycle.rs",
            Some("Resolution"),
            "check_unit_list",
        ),
        (
            "fsl-replay-spine/src/spine/lifecycle.rs",
            Some("Resolution"),
            "check_frame",
        ),
        (
            "fsl-replay-spine/src/spine/timed_fixture.rs",
            Some("Prepared"),
            "link",
        ),
        (
            "fsl-replay-spine/src/spine/writer.rs",
            Some("UseEmissionBudget"),
            "link",
        ),
    ];

    #[implements("FR-087-AC-2")]
    fn stage_returners(items: &Items) -> BTreeSet<(String, Option<String>, String)> {
        items
            .functions
            .iter()
            .filter(|function| {
                STAGE_TYPES
                    .iter()
                    .any(|(name, _)| function.owned_return.contains(*name))
            })
            .map(|function| {
                (
                    function.file.clone(),
                    function.self_type.clone(),
                    function.name.clone(),
                )
            })
            .collect()
    }

    /// FR-087-AC-1's constructor half and FR-087-AC-2 (TC-244 step 0): in
    /// the FSL crates, the only items returning an owned `SourceCheckedGraph`,
    /// `CheckedPackage`, `EmittedPackage` or
    /// `ImportView` are the named stage constructors; a `From` impl, decoder or other
    /// conversion into one fails here. Out-parameters are not seen.
    #[trace("TC-244", "FR-087-AC-2", "TC-243", "FR-087-AC-1")]
    #[test]
    fn tc_244_only_the_named_stage_constructors_return_stage_types() {
        let expected: BTreeSet<(String, Option<String>, String)> = STAGE_CONSTRUCTORS
            .iter()
            .map(|(file, self_type, name)| {
                (
                    (*file).to_owned(),
                    self_type.map(str::to_owned),
                    (*name).to_owned(),
                )
            })
            .collect();
        assert_eq!(stage_returners(&fsl_items()), expected);
    }

    /// TC-244 step 0's scan sees through an alias, a nested item and a
    /// trait default method, including the extracted replay crates; and an
    /// out-parameter is its stated blind spot.
    #[trace("TC-244", "FR-087-AC-2")]
    #[test]
    fn tc_244_scan_sees_aliased_and_nested_returners() {
        let items = scan_tree(&[(
            "src/lib.rs",
            "type Forged = CheckedPackage;\n\
             pub fn by_alias() -> Forged { todo!() }\n\
             pub fn outer() { fn nested() -> Option<ImportView> { None } }\n\
             pub trait Mint { fn made(&self) -> EmittedPackage { todo!() } }\n\
             pub fn unlisted_constructor() -> CheckedPackage { todo!() }\n\
             pub const CACHED: OnceLock<CheckedPackage> = OnceLock::new();\n\
             pub fn out_param(out: &mut Option<CheckedGraph>) { let _ = out; }\n",
        )]);
        let names: BTreeSet<String> = stage_returners(&items)
            .into_iter()
            .map(|(_, _, name)| name)
            .collect();
        assert_eq!(
            names,
            [
                "CACHED",
                "by_alias",
                "made",
                "nested",
                "unlisted_constructor"
            ]
            .map(str::to_owned)
            .into(),
            "out_param is the documented blind spot"
        );
        for replay_root in [
            "fsl-replay/src",
            "fsl-replay-base/src",
            "fsl-replay-spine/src",
            "fsl-replay-certificate-check/src",
            "fsl-replay-engine/src",
            "fsl-replay-clause/src",
            "fsl-replay-settle/src",
            "fsl-replay-outcome/src",
            "fsl-replay-planner/src",
        ] {
            let root = tempfile::tempdir().expect("a temp dir");
            for source_root in FSL_CRATES {
                std::fs::create_dir_all(root.path().join(source_root)).expect("dirs");
            }
            std::fs::create_dir_all(root.path().join(replay_root)).expect("fixture dir");
            let file = format!("{replay_root}/lib.rs");
            std::fs::write(
                root.path().join(&file),
                "type Forged = CheckedPackage; pub fn by_alias() -> Forged { todo!() }",
            )
            .expect("write");
            let expected = BTreeSet::from([(file.clone(), None, "by_alias".to_owned())]);
            for dirs in [&FSL_CRATES[..], &LAYER_CRATES[..]] {
                let items = scan(root.path(), dirs).expect("scan runs");
                assert_eq!(stage_returners(&items), expected, "{replay_root}");
            }
        }
    }

    /// FR-087-AC-8 (TC-247 steps 1-3, 6 and 7; step 4 by field
    /// name only): the one `EmittedPackage` is the canonical one in
    /// `fsl-package` (the native-v1 namesake is deleted); no root-crate file
    /// imports a canonical and a lane-private namesake together.
    #[trace("TC-247", "FR-087-AC-8")]
    #[test]
    fn tc_247_namesakes_stay_distinct_and_never_share_a_scope() {
        let items = fsl_items();
        let emitted: Vec<&Struct> = items.structs_named("EmittedPackage").collect();
        let mut files: Vec<&str> = emitted.iter().map(|item| item.file.as_str()).collect();
        files.sort_unstable();
        assert_eq!(files, ["fsl-package-base/src/checked.rs"]);

        let root_uses = || {
            items
                .uses
                .iter()
                .filter(|item| item.file.starts_with("src/"))
        };
        let imports_canonical = |item: &Use| {
            item.names.contains("fsl_package")
                && (item.names.contains("*")
                    || item.names.contains("EmittedPackage")
                    || item.names.contains("CheckedPackage"))
        };
        for item in root_uses().filter(|item| imports_canonical(item)) {
            let same_file_lane_import = root_uses().any(|other| {
                other.file == item.file
                    && other.names.contains("checking")
                    && (other.names.contains("CheckedPackage")
                        || other.names.contains("EmittedPackage")
                        || other.names.contains("*"))
            });
            assert!(
                !same_file_lane_import,
                "{} imports a canonical and a lane-private namesake",
                item.file
            );
        }
    }

    /// The scan skips exactly the files a `#[cfg(test)] mod` declares,
    /// with or without `#[path]`, and the files below them. A production
    /// include of one of those files makes its transitive includes shipped.
    /// A file whose name only looks like a test module is scanned.
    #[trace("FR-356-AC-10")]
    #[test]
    fn scan_skips_test_modules_by_declaration_not_by_file_name() {
        let items = scan_tree(&[
            (
                "src/lib.rs",
                "include!(\"support/shipped_fixture.rs\");\n\
                 #[cfg(test)] mod test_includes { include!(\"support/test_fixture.rs\"); }\n\
                 #[cfg(any(test, feature = \"test-support\"))] mod support_only;\n\
                 #[cfg(test)] #[path = \"support_only.rs\"] mod test_alias;\n\
                 pub mod live;\n\
                 #[path = \"support/alternate.rs\"] mod alternate;\n\
                 #[cfg(test)] mod dual { include!(\"live.rs\"); include!(\"support/alternate.rs\"); }\n\
                 mod forge_tests;\n\
                 mod parent;\n\
                 #[cfg(test)] mod tests;\n\
                 #[cfg(test)] mod external_tests;\n\
                 include!(\"external_tests.rs\");\n\
                 #[cfg(test)] #[path = \"support/fixture.rs\"] mod fixture;\n",
            ),
            (
                "src/support/shipped_fixture.rs",
                "pub fn included_shipped() {}",
            ),
            ("src/support/test_fixture.rs", "pub fn included_test() {}"),
            ("src/external_tests.rs", "include!(\"nested_test.rs\");\n"),
            ("src/nested_test.rs", "pub fn nested_included_test() {}"),
            ("src/support_only.rs", "pub fn support_only() {}"),
            ("src/live.rs", "pub fn live_body() {}"),
            ("src/support/alternate.rs", "pub fn alternate_body() {}"),
            ("src/forge_tests.rs", "pub fn shipped() {  }"),
            ("src/tests.rs", "pub fn test_only() {  }"),
            ("src/tests/deeper.rs", "pub fn below_test() {  }"),
            ("src/support/fixture.rs", "pub fn by_path() {  }"),
            (
                "src/parent.rs",
                "#[cfg(test)] mod child_tests;\npub fn parent() {}",
            ),
            ("src/parent/child_tests.rs", "pub fn child() {  }"),
        ]);
        let names: BTreeSet<String> = items.functions.iter().map(|f| f.name.clone()).collect();
        assert_eq!(
            names,
            BTreeSet::from([
                "live_body".to_owned(),
                "alternate_body".to_owned(),
                "included_shipped".to_owned(),
                "nested_included_test".to_owned(),
                "parent".to_owned(),
                "shipped".to_owned(),
            ])
        );
    }

    #[implements("FR-088-AC-6")]
    fn task_set_label(item: &Enum, variant: &str) -> bool {
        item.file == "fsl-replay-base/src/certificate/closed_form/task_set/vocabulary.rs"
            && item.name == "TaskSetRefusal"
            && variant == "Empty"
    }

    /// FR-088-AC-6 (TC-258, partial: steps 1 and 3 over the layer crates'
    /// struct and variant fields and function return types; step 4 is
    /// `value::expression::family`'s own test): no struct or variant has a
    /// `QualifiedName` as its only identity field, and no map field or map-returning
    /// function outside `check` is keyed by one, aliases seen through. Not
    /// seen: a name beside a filler field, a hand-written `PartialEq` or
    /// `Hash`, a local map, and the root crate's lane-private
    /// `QualifiedName` types.
    #[trace("TC-258", "FR-088-AC-6")]
    #[test]
    fn tc_258_a_qualified_name_is_never_an_identity_on_its_own() {
        let items = scan(&workspace_root(), &LAYER_CRATES).expect("scan runs");
        let embedding = items
            .structs
            .iter()
            .flat_map(|item| item.fields.iter())
            .filter(|field| field.type_names.contains("QualifiedName"))
            .count();
        assert!(
            embedding > 0,
            "the scan sees the fields that embed a QualifiedName"
        );
        let sole =
            |fields: &[Field]| fields.len() == 1 && fields[0].type_names.contains("QualifiedName");
        for item in &items.structs {
            assert!(
                !sole(&item.fields),
                "{} ({}) is a bare QualifiedName",
                item.name,
                item.file
            );
        }
        for item in &items.enums {
            // This refusal reports the caller's task-set label. It is not
            // an identity preimage and no checked node id is available to
            // TaskSet::new (FR-088-AC-6).
            for (variant, fields) in &item.variants {
                if task_set_label(item, variant) {
                    continue;
                }
                assert!(
                    !sole(fields),
                    "{}::{variant} ({}) is a bare QualifiedName",
                    item.name,
                    item.file
                );
            }
        }
        let outside_check = |file: &str| !file.starts_with("fsl-semantics-check/src/check/");
        for item in items
            .structs
            .iter()
            .filter(|item| outside_check(&item.file))
        {
            for field in &item.fields {
                assert!(
                    !field.map_keys.contains("QualifiedName"),
                    "{}.{:?} is a map keyed by QualifiedName",
                    item.name,
                    field.name
                );
            }
        }
        for function in items
            .functions
            .iter()
            .filter(|item| outside_check(&item.file))
        {
            assert!(
                !function.return_map_keys.contains("QualifiedName"),
                "{}::{} returns a map keyed by QualifiedName",
                function.file,
                function.name
            );
        }
    }

    /// The one exception is only `TaskSetRefusal::Empty` at its real
    /// definition; sibling variants and another identity type remain findings.
    #[trace("TC-258", "FR-088-AC-6")]
    #[test]
    fn tc_258_task_set_label_exception_is_variant_and_path_scoped() {
        let root = tempfile::tempdir().expect("a temp dir");
        let files = [
            (
                "fsl-replay-base/src/certificate/closed_form/task_set/vocabulary.rs",
                "pub enum TaskSetRefusal { Empty(QualifiedName), Other(QualifiedName) }\n",
            ),
            (
                "fsl-replay-base/src/other.rs",
                "pub enum OtherIdentity { Bare(QualifiedName) }\n",
            ),
        ];
        for (path, source) in files {
            let path = root.path().join(path);
            std::fs::create_dir_all(path.parent().expect("a parent")).expect("dirs");
            std::fs::write(path, source).expect("write");
        }
        let items = scan(root.path(), &["fsl-replay-base/src"]).expect("scan runs");
        let violations: BTreeSet<(String, String)> = items
            .enums
            .iter()
            .flat_map(|item| {
                item.variants
                    .iter()
                    .filter(|(variant, fields)| {
                        !task_set_label(item, variant)
                            && fields.len() == 1
                            && fields[0].type_names.contains("QualifiedName")
                    })
                    .map(|(variant, _)| (item.name.clone(), variant.clone()))
            })
            .collect();
        assert_eq!(
            violations,
            BTreeSet::from([
                ("OtherIdentity".to_owned(), "Bare".to_owned()),
                ("TaskSetRefusal".to_owned(), "Other".to_owned()),
            ]),
        );
    }

    /// TC-258's scan sees a map keyed by `QualifiedName` through a `type`
    /// alias of the map and through a `use … as` rename of the name.
    #[trace("TC-258", "FR-088-AC-6")]
    #[test]
    fn tc_258_scan_sees_aliased_maps() {
        let items = scan_tree(&[(
            "src/lib.rs",
            "use crate::QualifiedName as Name;\n\
             type ByName = std::collections::BTreeMap<QualifiedName, u8>;\n\
             pub struct A { by_name: ByName, n: u8 }\n\
             pub struct B { by_alias: BTreeMap<Name, u8>, n: u8 }\n\
             pub fn index() -> ByName { todo!() }\n",
        )]);
        let keyed: BTreeSet<&str> = items
            .structs
            .iter()
            .filter(|item| {
                item.fields
                    .iter()
                    .any(|field| field.map_keys.contains("QualifiedName"))
            })
            .map(|item| item.name.as_str())
            .collect();
        assert_eq!(keyed, ["A", "B"].into());
        assert!(items
            .functions
            .iter()
            .any(|function| function.name == "index"
                && function.return_map_keys.contains("QualifiedName")));
    }

    /// A bare string here is either a raw source spelling or diagnostic text,
    /// not a model field type. Keep each such field explicit so adjacent
    /// model records remain subject to TC-260.
    const BARE_TYPE_FIELD_ALLOWANCES: [(&str, &str, &str); 14] = [
        // Clock-place rows carry rendered source-path spellings, not
        // admitted model field types (FR-322 timed-model nodes).
        (
            "fsl-semantics-model/src/model/clock_reference.rs",
            "PlaceRow",
            "declaring_type",
        ),
        (
            "fsl-semantics-model/src/model/clock_reference.rs",
            "PlaceRow",
            "member_type",
        ),
        // Model-query refusals retain display text, not a model field type
        // (FR-090).
        (
            "fsl-semantics-model/src/model/model_query.rs",
            "ModelQueryHalt",
            "queried_type",
        ),
        (
            "fsl-semantics-model/src/model/model_query.rs",
            "ModelQueryHalt",
            "uncovered_subtypes",
        ),
        // The public raw view of a `record` member.
        (
            "fsl-semantics-model/src/model/observation.rs",
            "RawRecord",
            "type_identity",
        ),
        // The public raw view of a `variant` member.
        (
            "fsl-semantics-model/src/model/observation.rs",
            "RawVariant",
            "type_identity",
        ),
        // The public raw view of a `tuple` member.
        (
            "fsl-semantics-model/src/model/observation.rs",
            "RawTuple",
            "type_identity",
        ),
        // The arena node those views read.
        (
            "fsl-semantics-model/src/model/observation.rs",
            "RawNode",
            "type_identity",
        ),
        // The reader's in-progress `record` form.
        (
            "fsl-semantics-model/src/model/observation/tree.rs",
            "Open",
            "type_identity",
        ),
        // The domain-package intake reader's lookups over the raw `types[]`
        // wire: each node id string to the meaning string its `kind`
        // resolves to, and the node ids of `Rational` value types (FR-208).
        (
            "fsl-semantics-model/src/model/intake.rs",
            "TypeNodeReader",
            "type_meanings",
        ),
        (
            "fsl-semantics-model/src/model/intake.rs",
            "TypeNodeReader",
            "rational_types",
        ),
        // Raw types[] node ids index the wire and cache its Decimal-type
        // resolution; these keys are not model field types (FR-088-AC-8).
        (
            "fsl-semantics-model/src/model/intake.rs",
            "TypeNodeReader",
            "type_positions",
        ),
        (
            "fsl-semantics-model/src/model/intake.rs",
            "TypeNodeReader",
            "decimal_type_cache",
        ),
        // Authored supertype names and spans awaiting the unit's object
        // declarations; object-link resolution replaces them with checked
        // declaration keys before model admission (FR-088-AC-8).
        (
            "fsl-semantics-model/src/model/intake/model_unit.rs",
            "ObjectLinks",
            "supertypes",
        ),
    ];

    /// Every `file: Type.field` of a struct or an enum variant whose name
    /// contains `type` and whose type is a bare `NodeKey`, `String` or `str`,
    /// except [`BARE_TYPE_FIELD_ALLOWANCES`].
    fn bare_type_fields<'s>(
        structs: impl Iterator<Item = &'s Struct>,
        enums: impl Iterator<Item = &'s Enum>,
    ) -> Vec<String> {
        let structs = structs.map(|item| (&item.file, &item.name, item.fields.iter().collect()));
        let enums = enums.flat_map(|item| {
            item.variants
                .iter()
                .map(move |(_, fields)| (&item.file, &item.name, fields.iter().collect()))
        });
        let mut found = Vec::new();
        for (file, owner, fields) in structs.chain(enums) {
            let fields: Vec<&Field> = fields;
            for field in fields {
                let Some(name) = field.name.as_deref() else {
                    continue;
                };
                if !name.contains("type")
                    || BARE_TYPE_FIELD_ALLOWANCES.contains(&(file.as_str(), owner.as_str(), name))
                {
                    continue;
                }
                for bare in ["NodeKey", "String", "str"] {
                    if field.type_names.contains(bare) {
                        found.push(format!("{file}: {owner}.{name} is a bare {bare}"));
                    }
                }
            }
        }
        found
    }

    /// TC-260 step 3's scan, self-tested: it rejects a bare-string or
    /// bare-`NodeKey` type field in a struct and in an enum variant, and the
    /// field allowances cover only the named (file, type, field) triples.
    #[trace("TC-260", "FR-088-AC-8")]
    #[test]
    fn tc_260_scan_rejects_bare_type_fields_beyond_the_raw_wire_allowance() {
        let items = scan_tree(&[(
            "src/lib.rs",
            "pub struct Bad { field_type: String, other_type: NodeKey }\n\
             pub struct RawRecord<'v> { type_identity: &'v str }\n\
             pub enum Foo { A { field_type: NodeKey }, B { value_type: String }, C(String) }\n",
        )]);
        let found = bare_type_fields(items.structs.iter(), items.enums.iter());
        assert_eq!(found.len(), 5, "{found:?}");
        assert!(found
            .iter()
            .any(|f| f.contains("Foo.field_type is a bare NodeKey")));
        assert!(found
            .iter()
            .any(|f| f.contains("Foo.value_type is a bare String")));
        let root = tempfile::tempdir().expect("a temp dir");
        let dir = root.path().join("fsl-semantics-model/src/model");
        std::fs::create_dir_all(&dir).expect("dirs");
        std::fs::write(
            dir.join("observation.rs"),
            "pub struct RawRecord<'v> { type_identity: &'v str }\n\
             pub enum RawNode { Record { type_identity: String } }\n\
             pub struct Other { type_identity: String }\n\
             pub enum OtherNode { Record { type_identity: String } }\n",
        )
        .expect("write");
        std::fs::write(
            dir.join("clock_reference.rs"),
            "pub struct PlaceRow { declaring_type: String, member_type: String }\n\
             pub struct OtherPlace { declaring_type: String }\n",
        )
        .expect("write");
        std::fs::write(
            dir.join("model_query.rs"),
            "pub struct ModelQueryHalt { queried_type: String, uncovered_subtypes: String }\n\
             pub struct OtherQuery { queried_type: String }\n",
        )
        .expect("write");
        let allowed = scan(root.path(), &["fsl-semantics-model/src"]).expect("scan runs");
        let found = bare_type_fields(allowed.structs.iter(), allowed.enums.iter());
        assert_eq!(found.len(), 4, "{found:?}");
        for expected in [
            "Other.type_identity",
            "OtherNode.type_identity",
            "OtherPlace.declaring_type",
            "OtherQuery.queried_type",
        ] {
            assert!(
                found.iter().any(|field| field.contains(expected)),
                "{expected}: {found:?}"
            );
        }
    }

    /// FR-088-AC-8 (TC-260, partial: steps 1 and 2, and step 3 for fields
    /// whose name says they hold a type): `ValueTypeRef` is defined once in
    /// the FSL crates, as exactly `{Clock, Native(NativeValueType),
    /// Package(DeclarationKey), Unit(String), Resolved(StorageBox<ValueType>)}`.
    /// `Resolved` holds only source object member types (FR-569).
    /// `Clock` is a place in a timed
    /// model (FR-230) and carries no field; `Unit`'s string is a unit name the
    /// assembler resolves (FR-056-AC-42), not a type name. In `model`, every
    /// struct field and enum variant field whose name contains `type` names no
    /// `NodeKey` or string except the individually listed non-model-value
    /// fields; each of the three value-type records carries a `ValueTypeRef`.
    #[trace("TC-260", "FR-088-AC-8")]
    #[test]
    fn tc_260_value_type_ref_is_the_five_member_union() {
        let items = fsl_items();
        let definitions: Vec<&Enum> = items
            .enums
            .iter()
            .filter(|item| item.name == "ValueTypeRef")
            .collect();
        assert_eq!(definitions.len(), 1, "{definitions:?}");
        let variants: Vec<(&str, Vec<&BTreeSet<String>>)> = definitions[0]
            .variants
            .iter()
            .map(|(name, fields)| {
                (
                    name.as_str(),
                    fields.iter().map(|field| &field.type_names).collect(),
                )
            })
            .collect();
        let native: BTreeSet<String> = ["NativeValueType".to_owned()].into();
        let package: BTreeSet<String> = ["DeclarationKey".to_owned()].into();
        let unit: BTreeSet<String> = ["String".to_owned()].into();
        let resolved: BTreeSet<String> = ["StorageBox".to_owned(), "ValueType".to_owned()].into();
        assert_eq!(
            variants,
            [
                ("Clock", vec![]),
                ("Native", vec![&native]),
                ("Package", vec![&package]),
                ("Unit", vec![&unit]),
                ("Resolved", vec![&resolved]),
            ]
        );

        let model_structs = || {
            items
                .structs
                .iter()
                .filter(|item| item.file.starts_with("fsl-semantics-model/src/model/"))
        };
        let model_enums = items
            .enums
            .iter()
            .filter(|item| item.file.starts_with("fsl-semantics-model/src/model/"));
        let bare = bare_type_fields(model_structs(), model_enums);
        assert!(bare.is_empty(), "{bare:?}");
        for record in [
            "FieldMemberRecord",
            "OperationParameterRecord",
            "OperationResult",
        ] {
            let holds = model_structs()
                .filter(|item| item.name == record)
                .any(|item| {
                    item.fields.iter().any(|field| {
                        field.name.as_deref() == Some("value_type")
                            && field.type_names.contains("ValueTypeRef")
                    })
                });
            assert!(holds, "{record}.value_type is not a ValueTypeRef");
        }
    }
}
