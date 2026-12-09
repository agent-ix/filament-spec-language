// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1066: `arch-lint string-errors`, the check that no production code
//! uses a string as an error type.
//!
//! Production is the library and binary targets of every workspace package
//! whose layer in `spec/architecture/layering.toml` is not a tool or support
//! layer. Each target's module tree is read from its root, following
//! `mod x;` and `#[path]`; items that exist only under `test` or the
//! `test-support` feature are left out.
//!
//! The error type is read from the syntax tree: the second type argument of
//! `Result`, the one a `Result` alias of the same crate puts there once the
//! use's arguments are substituted, and an `Error` or `Err` associated type.
//!
//! **Known limits.** Macro bodies are not read, an alias declared in another
//! crate is not resolved, aliases are matched by name within a crate, and a
//! named type that wraps a string is not judged.

use std::{
    collections::BTreeMap,
    fs,
    ops::ControlFlow,
    path::{Path, PathBuf},
    process::Command,
    rc::Rc,
};

use ix_trace_rs::implements;
use syn::spanned::Spanned;
use syn::visit::Visit;

use crate::error::{Code, Error, Result};
use crate::layering::Policy;
use crate::walk::{self, Entry, UseLeafKind};

/// The layers of the layering policy whose packages ship.
const PRODUCTION_LAYERS: [&str; 17] = [
    "root",
    "F",
    "I3",
    "1",
    "2",
    "3",
    "3-adapter",
    "4",
    "5",
    "6",
    "A",
    "command",
    "H",
    "P",
    "R",
    "X",
    "product-support",
];

/// The layers whose packages are tools or test support.
const OTHER_LAYERS: [&str; 3] = ["repository-tool", "acceptance-support", "test-support"];

/// Wrappers that leave a string a string.
const CONTAINERS: [&str; 6] = ["Option", "Vec", "Box", "Rc", "Arc", "Cow"];

/// How many alias substitutions one type may take before it is left alone.
const ALIAS_STEPS: usize = 64;

/// A workspace package and the roots of its library and binary targets.
#[derive(Clone, Debug)]
pub struct Member {
    /// The package name the layering policy knows.
    pub name: String,
    /// The root source file of each library and binary target.
    pub roots: Vec<PathBuf>,
}

/// One string-typed error.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Finding {
    /// The file, relative to the workspace root.
    pub file: String,
    /// The line of the type.
    pub line: usize,
    /// The offending type as written.
    pub written: String,
}

/// What one scan read and found.
#[derive(Debug, Default)]
pub struct Scan {
    /// The production packages scanned.
    pub packages: Vec<String>,
    /// How many source files were read.
    pub files: usize,
    /// The string-typed errors, in file and line order.
    pub findings: Vec<Finding>,
}

fn fail(message: impl Into<Box<str>>) -> Error {
    Error::new(Code::StringErrors, message)
}

/// Whether an item with `attributes` exists only for tests or test support.
fn test_only(attributes: &[syn::Attribute]) -> bool {
    attributes.iter().any(|attribute| {
        attribute.path().is_ident("test")
            || (attribute.path().is_ident("cfg")
                && attribute.parse_args::<syn::Meta>().is_ok_and(|predicate| {
                    walk::cfg_implies(&predicate, |atom| {
                        walk::is_test_atom(atom) || is_test_support(atom)
                    })
                }))
    })
}

fn is_test_support(atom: &syn::Meta) -> bool {
    let syn::Meta::NameValue(pair) = atom else {
        return false;
    };
    pair.path.is_ident("feature")
        && matches!(
            &pair.value,
            syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Str(value),
                ..
            }) if value.value() == "test-support"
        )
}

fn path_attribute(attributes: &[syn::Attribute]) -> Option<String> {
    attributes.iter().find_map(|attribute| {
        let syn::Meta::NameValue(pair) = &attribute.meta else {
            return None;
        };
        match &pair.value {
            syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Str(value),
                ..
            }) if pair.path.is_ident("path") => Some(value.value()),
            _ => None,
        }
    })
}

/// One source file: its name in findings and the `use` renames it holds.
struct Source {
    name: String,
    renames: BTreeMap<String, String>,
}

/// A `type` alias: its parameters with their defaults, and its body.
struct Alias {
    parameters: Vec<(String, Option<syn::Type>)>,
    body: syn::Type,
}

/// The modules of one package, read.
#[derive(Default)]
struct Package {
    sources: Vec<Source>,
    items: Vec<(usize, syn::Item)>,
    aliases: BTreeMap<String, Vec<Alias>>,
}

impl Package {
    fn read(&mut self, root: &Path, path: &Path) -> Result<(usize, Vec<syn::Item>)> {
        let text = fs::read_to_string(path).map_err(|error| Error::io(path, error))?;
        let file = syn::parse_file(&text).map_err(|error| Error::source_parse(path, error))?;
        let name = path
            .strip_prefix(root)
            .unwrap_or(path)
            .to_string_lossy()
            .replace('\\', "/");
        self.sources.push(Source {
            name,
            renames: BTreeMap::new(),
        });
        let items = if test_only(&file.attrs) {
            Vec::new()
        } else {
            file.items
        };
        Ok((self.sources.len() - 1, items))
    }
}

/// Where the items of an open module come from and where its files are.
struct Module {
    source: usize,
    /// The directory a `mod x;` of this module looks in.
    children: PathBuf,
    /// The directory a `#[path]` of this module is relative to.
    paths: PathBuf,
}

struct Reader<'a> {
    root: &'a Path,
    package: &'a mut Package,
}

impl walk::ModuleVisitor for Reader<'_> {
    type Ctx = Module;
    type Stop = Error;

    fn module(
        &mut self,
        module: &syn::ItemMod,
        inline: bool,
        parent: &mut Module,
    ) -> ControlFlow<Error, Entry<Module>> {
        if test_only(&module.attrs) {
            return ControlFlow::Continue(Entry::Skip);
        }
        let name = module.ident.to_string();
        let name = name.trim_start_matches("r#");
        if inline {
            let directory = parent.children.join(name);
            return ControlFlow::Continue(Entry::Inline(Module {
                source: parent.source,
                children: directory.clone(),
                paths: directory,
            }));
        }
        let (file, owns_directory) = match path_attribute(&module.attrs) {
            Some(path) => (parent.paths.join(path), true),
            None => {
                let flat = parent.children.join(format!("{name}.rs"));
                if flat.is_file() {
                    (flat, false)
                } else {
                    (parent.children.join(name).join("mod.rs"), true)
                }
            }
        };
        if !file.is_file() {
            return ControlFlow::Break(fail(format!(
                "unresolved module `{name}` declared in {}: no file {}",
                self.package.sources[parent.source].name,
                file.display()
            )));
        }
        let directory = file.parent().map(Path::to_path_buf).unwrap_or_default();
        let children = if owns_directory {
            directory.clone()
        } else {
            directory.join(name)
        };
        match self.package.read(self.root, &file) {
            Ok((source, items)) => ControlFlow::Continue(Entry::File(
                Module {
                    source,
                    children,
                    paths: directory,
                },
                items,
            )),
            Err(error) => ControlFlow::Break(error),
        }
    }

    fn item(&mut self, item: syn::Item, ctx: &mut Module) -> ControlFlow<Error> {
        let mut names = Names {
            source: ctx.source,
            package: self.package,
        };
        names.visit_item(&item);
        self.package.items.push((ctx.source, item));
        ControlFlow::Continue(())
    }

    fn exit_module(&mut self, _: Module, _: Option<&mut Module>) -> ControlFlow<Error> {
        ControlFlow::Continue(())
    }
}

/// Collects the `use` renames and `type` aliases an item declares.
struct Names<'a> {
    source: usize,
    package: &'a mut Package,
}

impl<'ast> Visit<'ast> for Names<'_> {
    fn visit_item(&mut self, item: &'ast syn::Item) {
        if !item_attributes(item).is_some_and(test_only) {
            syn::visit::visit_item(self, item);
        }
    }

    fn visit_item_use(&mut self, item: &'ast syn::ItemUse) {
        for leaf in walk::use_leaves(&item.tree) {
            if let UseLeafKind::Rename(rename) = leaf.kind {
                self.package.sources[self.source]
                    .renames
                    .insert(rename.rename.to_string(), rename.ident.to_string());
            }
        }
    }

    fn visit_item_type(&mut self, item: &'ast syn::ItemType) {
        let parameters = item
            .generics
            .type_params()
            .map(|parameter| (parameter.ident.to_string(), parameter.default.clone()))
            .collect();
        self.package
            .aliases
            .entry(item.ident.to_string())
            .or_default()
            .push(Alias {
                parameters,
                body: (*item.ty).clone(),
            });
    }
}

/// The types an alias's parameters stand for at one use.
#[derive(Default)]
struct Bindings(BTreeMap<String, (syn::Type, Rc<Bindings>)>);

impl Bindings {
    fn of(alias: &Alias, arguments: &[syn::Type], outer: &Rc<Bindings>) -> Rc<Self> {
        let mut bound = BTreeMap::new();
        for (index, (name, default)) in alias.parameters.iter().enumerate() {
            let value = match (arguments.get(index), default) {
                (Some(argument), _) => (argument.clone(), Rc::clone(outer)),
                (None, Some(default)) => (default.clone(), Rc::default()),
                (None, None) => continue,
            };
            bound.insert(name.clone(), value);
        }
        Rc::new(Self(bound))
    }
}

fn type_arguments(segment: &syn::PathSegment) -> Vec<syn::Type> {
    let syn::PathArguments::AngleBracketed(arguments) = &segment.arguments else {
        return Vec::new();
    };
    arguments
        .args
        .iter()
        .filter_map(|argument| match argument {
            syn::GenericArgument::Type(ty) => Some(ty.clone()),
            _ => None,
        })
        .collect()
}

fn from_the_standard_library(path: &syn::Path) -> bool {
    path.segments.len() > 1
        && path
            .segments
            .first()
            .is_some_and(|first| first.ident == "std" || first.ident == "core")
}

/// The name resolution of one file of one package.
struct Resolver<'a> {
    package: &'a Package,
    source: usize,
}

impl Resolver<'_> {
    fn name(&self, segment: &syn::PathSegment) -> String {
        let written = segment.ident.to_string();
        self.package.sources[self.source]
            .renames
            .get(&written)
            .cloned()
            .unwrap_or(written)
    }

    /// The crate's aliases of `name` that take `arguments` arguments.
    fn aliases(&self, name: &str, arguments: usize) -> impl Iterator<Item = &Alias> {
        self.package
            .aliases
            .get(name)
            .into_iter()
            .flatten()
            .filter(move |alias| alias.parameters.len() >= arguments)
    }

    /// Whether `ty` under `bindings` is a string, directly or inside a
    /// wrapper.
    fn is_string(&self, ty: &syn::Type, bindings: &Rc<Bindings>) -> bool {
        let mut pending = vec![(ty.clone(), Rc::clone(bindings))];
        let mut steps = 0;
        while let Some((ty, bindings)) = pending.pop() {
            match ty {
                syn::Type::Reference(inner) => pending.push((*inner.elem, bindings)),
                syn::Type::Paren(inner) => pending.push((*inner.elem, bindings)),
                syn::Type::Group(inner) => pending.push((*inner.elem, bindings)),
                syn::Type::Array(inner) => pending.push((*inner.elem, bindings)),
                syn::Type::Slice(inner) => pending.push((*inner.elem, bindings)),
                syn::Type::Tuple(tuple) => pending.extend(
                    tuple
                        .elems
                        .into_iter()
                        .map(|element| (element, Rc::clone(&bindings))),
                ),
                syn::Type::Path(path) => {
                    let Some(last) = path.path.segments.last() else {
                        continue;
                    };
                    let arguments = type_arguments(last);
                    if path.path.segments.len() == 1 && arguments.is_empty() {
                        if let Some((bound, outer)) = bindings.0.get(&last.ident.to_string()) {
                            pending.push((bound.clone(), Rc::clone(outer)));
                            continue;
                        }
                    }
                    let name = self.name(last);
                    if name == "String" || name == "str" {
                        return true;
                    }
                    if CONTAINERS.contains(&name.as_str()) {
                        pending.extend(
                            arguments
                                .into_iter()
                                .map(|argument| (argument, Rc::clone(&bindings))),
                        );
                        continue;
                    }
                    if from_the_standard_library(&path.path) || steps >= ALIAS_STEPS {
                        continue;
                    }
                    for alias in self.aliases(&name, arguments.len()) {
                        steps += 1;
                        pending.push((
                            alias.body.clone(),
                            Bindings::of(alias, &arguments, &bindings),
                        ));
                    }
                }
                _ => {}
            }
        }
        false
    }

    /// Whether `segment` of `path`, with its type arguments, is a `Result`
    /// whose error type is a string.
    #[implements("FR-1066-AC-2")]
    fn has_string_error(&self, path: &syn::Path, segment: &syn::PathSegment) -> bool {
        let mut pending = vec![(path.clone(), segment.clone(), Rc::<Bindings>::default())];
        let mut steps = 0;
        while let Some((path, segment, bindings)) = pending.pop() {
            let name = self.name(&segment);
            let arguments = type_arguments(&segment);
            if name == "Result" && arguments.len() == 2 {
                if self.is_string(&arguments[1], &bindings) {
                    return true;
                }
                continue;
            }
            if from_the_standard_library(&path) || steps >= ALIAS_STEPS {
                continue;
            }
            for alias in self.aliases(&name, arguments.len()) {
                steps += 1;
                let syn::Type::Path(body) = &alias.body else {
                    continue;
                };
                if let Some(last) = body.path.segments.last() {
                    pending.push((
                        body.path.clone(),
                        last.clone(),
                        Bindings::of(alias, &arguments, &bindings),
                    ));
                }
            }
        }
        false
    }
}

fn item_attributes(item: &syn::Item) -> Option<&[syn::Attribute]> {
    use syn::Item;
    Some(match item {
        Item::Const(item) => &item.attrs,
        Item::Enum(item) => &item.attrs,
        Item::Fn(item) => &item.attrs,
        Item::Impl(item) => &item.attrs,
        Item::Macro(item) => &item.attrs,
        Item::Mod(item) => &item.attrs,
        Item::Static(item) => &item.attrs,
        Item::Struct(item) => &item.attrs,
        Item::Trait(item) => &item.attrs,
        Item::Type(item) => &item.attrs,
        Item::Union(item) => &item.attrs,
        Item::Use(item) => &item.attrs,
        _ => return None,
    })
}

/// Finds the string-typed errors of one item.
struct Errors<'a> {
    resolver: Resolver<'a>,
    findings: &'a mut Vec<Finding>,
}

impl Errors<'_> {
    fn report(&mut self, span: proc_macro2::Span, written: &impl quote::ToTokens) {
        self.findings.push(Finding {
            file: self.resolver.package.sources[self.resolver.source]
                .name
                .clone(),
            line: span.start().line,
            written: written.to_token_stream().to_string(),
        });
    }

    fn associated(&mut self, name: &syn::Ident, ty: &syn::Type) {
        if (name == "Error" || name == "Err") && self.resolver.is_string(ty, &Rc::default()) {
            self.report(ty.span(), ty);
        }
    }
}

impl<'ast> Visit<'ast> for Errors<'_> {
    fn visit_item(&mut self, item: &'ast syn::Item) {
        if !item_attributes(item).is_some_and(test_only) {
            syn::visit::visit_item(self, item);
        }
    }

    fn visit_impl_item(&mut self, item: &'ast syn::ImplItem) {
        let attributes = match item {
            syn::ImplItem::Const(item) => &item.attrs,
            syn::ImplItem::Fn(item) => &item.attrs,
            syn::ImplItem::Type(item) => &item.attrs,
            _ => return,
        };
        if test_only(attributes) {
            return;
        }
        if let syn::ImplItem::Type(item) = item {
            self.associated(&item.ident, &item.ty);
        }
        syn::visit::visit_impl_item(self, item);
    }

    fn visit_trait_item(&mut self, item: &'ast syn::TraitItem) {
        let attributes = match item {
            syn::TraitItem::Const(item) => &item.attrs,
            syn::TraitItem::Fn(item) => &item.attrs,
            syn::TraitItem::Type(item) => &item.attrs,
            _ => return,
        };
        if test_only(attributes) {
            return;
        }
        if let syn::TraitItem::Type(item) = item {
            if let Some((_, default)) = &item.default {
                self.associated(&item.ident, default);
            }
        }
        syn::visit::visit_trait_item(self, item);
    }

    fn visit_field(&mut self, field: &'ast syn::Field) {
        if !test_only(&field.attrs) {
            syn::visit::visit_field(self, field);
        }
    }

    fn visit_variant(&mut self, variant: &'ast syn::Variant) {
        if !test_only(&variant.attrs) {
            syn::visit::visit_variant(self, variant);
        }
    }

    fn visit_local(&mut self, local: &'ast syn::Local) {
        if !test_only(&local.attrs) {
            syn::visit::visit_local(self, local);
        }
    }

    fn visit_expr_block(&mut self, block: &'ast syn::ExprBlock) {
        if !test_only(&block.attrs) {
            syn::visit::visit_expr_block(self, block);
        }
    }

    fn visit_path(&mut self, path: &'ast syn::Path) {
        for segment in &path.segments {
            if matches!(segment.arguments, syn::PathArguments::AngleBracketed(_))
                && self.resolver.has_string_error(path, segment)
            {
                self.report(segment.span(), segment);
            }
        }
        syn::visit::visit_path(self, path);
    }
}

/// Scan the production packages among `members`, whose sources lie under
/// `root`, as `policy` classes them.
///
/// # Errors
///
/// A member without a policy row or with an unknown layer, an unreadable or
/// unparsable source, an unresolved module, and a scan that reads no file.
#[implements("FR-1066-AC-1", "FR-1066-AC-3")]
pub fn scan(root: &Path, policy: &Policy, members: &[Member]) -> Result<Scan> {
    let mut scan = Scan::default();
    for member in members {
        let layer = policy.layer(&member.name).ok_or_else(|| {
            fail(format!(
                "{}: workspace package has no layering policy",
                member.name
            ))
        })?;
        if OTHER_LAYERS.contains(&layer) {
            continue;
        }
        if !PRODUCTION_LAYERS.contains(&layer) {
            return Err(fail(format!("{}: unknown layer {layer}", member.name)));
        }
        scan.packages.push(member.name.clone());
        let mut package = Package::default();
        for target in &member.roots {
            let (source, items) = package.read(root, target)?;
            let directory = target.parent().map(Path::to_path_buf).unwrap_or_default();
            let module = Module {
                source,
                children: directory.clone(),
                paths: directory,
            };
            let mut reader = Reader {
                root,
                package: &mut package,
            };
            if let ControlFlow::Break(error) = walk::walk_modules(module, items, &mut reader) {
                return Err(error);
            }
        }
        scan.files += package.sources.len();
        for (source, item) in &package.items {
            Errors {
                resolver: Resolver {
                    package: &package,
                    source: *source,
                },
                findings: &mut scan.findings,
            }
            .visit_item(item);
        }
    }
    if scan.files == 0 {
        return Err(fail("no production source file was read"));
    }
    scan.findings.sort();
    scan.findings.dedup();
    Ok(scan)
}

/// The workspace members of the manifest at `root`.
fn members(root: &Path) -> Result<Vec<Member>> {
    let manifest = root.join("Cargo.toml");
    let output = Command::new("cargo")
        .args([
            "metadata",
            "--format-version=1",
            "--no-deps",
            "--offline",
            "--locked",
        ])
        .arg("--manifest-path")
        .arg(&manifest)
        .output()
        .map_err(|error| Error::io(&manifest, error))?;
    if !output.status.success() {
        return Err(Error::new(
            Code::CargoMetadata,
            String::from_utf8_lossy(&output.stderr).into_owned(),
        ));
    }
    let metadata: serde_json::Value = serde_json::from_slice(&output.stdout)
        .map_err(|error| Error::new(Code::InvalidMetadata, error.to_string()))?;
    let malformed = || Error::new(Code::InvalidMetadata, "unexpected cargo metadata shape");
    let mut members = Vec::new();
    for package in metadata["packages"].as_array().ok_or_else(malformed)? {
        let name = package["name"].as_str().ok_or_else(malformed)?;
        let mut roots = Vec::new();
        for target in package["targets"].as_array().ok_or_else(malformed)? {
            let ships = target["kind"]
                .as_array()
                .ok_or_else(malformed)?
                .iter()
                .any(|kind| {
                    !matches!(
                        kind.as_str(),
                        Some("test" | "bench" | "example" | "custom-build")
                    )
                });
            if ships {
                roots.push(PathBuf::from(
                    target["src_path"].as_str().ok_or_else(malformed)?,
                ));
            }
        }
        members.push(Member {
            name: name.to_owned(),
            roots,
        });
    }
    Ok(members)
}

/// FR-1066 over the workspace at `root`: the report and whether it passed.
///
/// # Errors
///
/// Those of [`scan`], and a failing `cargo metadata`.
#[implements("FR-1066-AC-1")]
pub fn run(root: &Path) -> Result<(String, bool)> {
    let root = fs::canonicalize(root).map_err(|error| Error::io(root, error))?;
    let policy = Policy::load(&root)?;
    let scan = scan(&root, &policy, &members(&root)?)?;
    let mut report = format!(
        "FR-1066 string errors: {} production packages, {} files\n",
        scan.packages.len(),
        scan.files
    );
    for finding in &scan.findings {
        report.push_str(&format!(
            "  {}:{}: string error type in `{}`\n",
            finding.file, finding.line, finding.written
        ));
    }
    let passed = scan.findings.is_empty();
    report.push_str(if passed {
        "  PASS: no string-typed error\n"
    } else {
        "  FAIL\n"
    });
    Ok((report, passed))
}
