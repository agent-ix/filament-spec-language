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
//! crate is not resolved, aliases are matched by name within a crate, a
//! named type that wraps a string is not judged, and a module path given by
//! `#[cfg_attr(…, path = …)]` is not followed.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::ControlFlow,
    path::Path,
    rc::Rc,
};

use filament_walk::{walk, Children, Walk};
use ix_trace_rs::implements;
use quote::ToTokens;
use syn::spanned::Spanned;
use syn::visit::Visit;

use crate::error::{Code, Error, Result};
pub use crate::layering::WorkspacePackage;
use crate::layering::{source_tree_error, workspace_members, Policy};
use crate::walk;

/// Wrappers that leave a string a string.
const CONTAINERS: [&str; 6] = ["Option", "Vec", "Box", "Rc", "Arc", "Cow"];

/// How many alias substitutions one type may take before the scan fails.
const ALIAS_STEPS: usize = 64;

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

/// A `type` alias: its parameters with their defaults, and its body.
struct Alias {
    parameters: Vec<(String, Option<syn::Type>)>,
    body: syn::Type,
}

/// The modules of one package, read, and its `type` aliases.
struct Package {
    tree: walk::SourceTree,
    aliases: BTreeMap<String, Vec<Alias>>,
}

impl Package {
    fn sources(&self) -> &[walk::SourceFile] {
        &self.tree.files
    }
}

/// Collects the `type` aliases an item declares.
struct Aliases<'a>(&'a mut BTreeMap<String, Vec<Alias>>);

impl<'ast> Visit<'ast> for Aliases<'_> {
    fn visit_item(&mut self, item: &'ast syn::Item) {
        if !walk::item_attributes(item).is_some_and(walk::test_only) {
            syn::visit::visit_item(self, item);
        }
    }

    fn visit_item_type(&mut self, item: &'ast syn::ItemType) {
        let parameters = item
            .generics
            .type_params()
            .map(|parameter| (parameter.ident.to_string(), parameter.default.clone()))
            .collect();
        self.0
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

type AliasKey = (usize, String);

#[implements("FR-1066-AC-3")]
fn binding_key(bindings: &Rc<Bindings>) -> String {
    bindings
        .0
        .iter()
        .map(|(name, (ty, outer))| format!("{name}={}", type_key(ty, outer, 0)))
        .collect::<Vec<_>>()
        .join(";")
}

#[implements("FR-1066-AC-3")]
fn type_key(ty: &syn::Type, bindings: &Rc<Bindings>, depth: usize) -> String {
    if depth > ALIAS_STEPS * 2 {
        return ty.to_token_stream().to_string();
    }
    let syn::Type::Path(path) = ty else {
        return ty.to_token_stream().to_string();
    };
    let Some(last) = path.path.segments.last() else {
        return ty.to_token_stream().to_string();
    };
    if path.path.segments.len() == 1 && matches!(last.arguments, syn::PathArguments::None) {
        if let Some((bound, outer)) = bindings.0.get(&last.ident.to_string()) {
            return type_key(bound, outer, depth + 1);
        }
    }
    path.path
        .segments
        .iter()
        .map(|segment| {
            let arguments = match &segment.arguments {
                syn::PathArguments::None => String::new(),
                syn::PathArguments::AngleBracketed(arguments) => format!(
                    "<{}>",
                    arguments
                        .args
                        .iter()
                        .map(|argument| match argument {
                            syn::GenericArgument::Type(ty) => {
                                type_key(ty, bindings, depth + 1)
                            }
                            argument => argument.to_token_stream().to_string(),
                        })
                        .collect::<Vec<_>>()
                        .join(",")
                ),
                syn::PathArguments::Parenthesized(arguments) => {
                    arguments.to_token_stream().to_string()
                }
            };
            format!("{}{arguments}", segment.ident)
        })
        .collect::<Vec<_>>()
        .join("::")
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
        self.package.tree.files[self.source]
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
    #[implements("FR-356-AC-10")]
    fn is_string(
        &self,
        ty: &syn::Type,
        bindings: &Rc<Bindings>,
    ) -> std::result::Result<bool, AliasLimit> {
        let mut types = Types {
            resolver: self,
            steps: 0,
            active_aliases: BTreeSet::new(),
        };
        match walk(&mut types, (ty.clone(), Rc::clone(bindings), None)) {
            ControlFlow::Continue(()) => Ok(false),
            ControlFlow::Break(Ending::Found) => Ok(true),
            ControlFlow::Break(Ending::Limit) => Err(AliasLimit),
        }
    }

    /// Whether `segment` of `path`, with its type arguments, is a `Result`
    /// whose error type is a string.
    #[implements("FR-1066-AC-2", "FR-356-AC-10")]
    fn has_string_error(
        &self,
        path: &syn::Path,
        segment: &syn::PathSegment,
    ) -> std::result::Result<bool, AliasLimit> {
        let mut results = Results {
            resolver: self,
            steps: 0,
            active_aliases: BTreeSet::new(),
        };
        let root = (
            path.clone(),
            segment.clone(),
            Rc::<Bindings>::default(),
            None,
        );
        match walk(&mut results, root) {
            ControlFlow::Continue(()) => Ok(false),
            ControlFlow::Break(Ending::Found) => Ok(true),
            ControlFlow::Break(Ending::Limit) => Err(AliasLimit),
        }
    }
}

/// A type that takes more than [`ALIAS_STEPS`] alias substitutions: it is
/// not known to be clean.
struct AliasLimit;

/// Why a walk over a type ended early.
enum Ending {
    /// A string error type was reached.
    Found,
    /// The alias substitutions ran out.
    Limit,
}

/// The walk over the parts of one type that may hold a string.
struct Types<'r, 'a> {
    resolver: &'r Resolver<'a>,
    steps: usize,
    active_aliases: BTreeSet<AliasKey>,
}

impl Walk for Types<'_, '_> {
    type Node = (syn::Type, Rc<Bindings>, Option<usize>);
    type Frame = Option<AliasKey>;
    type Stop = Ending;

    fn enter(
        &mut self,
        (ty, bindings, alias): Self::Node,
        children: &mut Children<'_, Self::Node>,
    ) -> ControlFlow<Ending, Self::Frame> {
        let alias_key = alias.map(|alias| (alias, binding_key(&bindings)));
        if let Some(key) = &alias_key {
            if !self.active_aliases.insert(key.clone()) {
                return ControlFlow::Continue(None);
            }
        }
        let frame = alias_key;
        match ty {
            syn::Type::Reference(inner) => children.push((*inner.elem, bindings, None)),
            syn::Type::Paren(inner) => children.push((*inner.elem, bindings, None)),
            syn::Type::Group(inner) => children.push((*inner.elem, bindings, None)),
            syn::Type::Array(inner) => children.push((*inner.elem, bindings, None)),
            syn::Type::Slice(inner) => children.push((*inner.elem, bindings, None)),
            syn::Type::Tuple(tuple) => children.extend(
                tuple
                    .elems
                    .into_iter()
                    .map(|element| (element, Rc::clone(&bindings), None)),
            ),
            syn::Type::Path(path) => {
                let Some(last) = path.path.segments.last() else {
                    return ControlFlow::Continue(frame);
                };
                let arguments = type_arguments(last);
                if path.path.segments.len() == 1 && arguments.is_empty() {
                    if let Some((bound, outer)) = bindings.0.get(&last.ident.to_string()) {
                        children.push((bound.clone(), Rc::clone(outer), None));
                        return ControlFlow::Continue(frame);
                    }
                }
                let name = self.resolver.name(last);
                if name == "String" || name == "str" {
                    return ControlFlow::Break(Ending::Found);
                }
                if CONTAINERS.contains(&name.as_str()) {
                    children.extend(
                        arguments
                            .into_iter()
                            .map(|argument| (argument, Rc::clone(&bindings), None)),
                    );
                } else if !from_the_standard_library(&path.path) {
                    for alias in self.resolver.aliases(&name, arguments.len()) {
                        if self.steps >= ALIAS_STEPS {
                            return ControlFlow::Break(Ending::Limit);
                        }
                        self.steps += 1;
                        children.push((
                            alias.body.clone(),
                            Bindings::of(alias, &arguments, &bindings),
                            Some(alias as *const Alias as usize),
                        ));
                    }
                }
            }
            _ => {}
        }
        ControlFlow::Continue(frame)
    }

    fn exit(&mut self, alias: Self::Frame) -> ControlFlow<Ending> {
        if let Some(alias) = alias {
            self.active_aliases.remove(&alias);
        }
        ControlFlow::Continue(())
    }
}

/// The walk from one path segment through the `Result` aliases it names.
struct Results<'r, 'a> {
    resolver: &'r Resolver<'a>,
    steps: usize,
    active_aliases: BTreeSet<AliasKey>,
}

impl Walk for Results<'_, '_> {
    type Node = (syn::Path, syn::PathSegment, Rc<Bindings>, Option<usize>);
    type Frame = Option<AliasKey>;
    type Stop = Ending;

    fn enter(
        &mut self,
        (path, segment, bindings, alias): Self::Node,
        children: &mut Children<'_, Self::Node>,
    ) -> ControlFlow<Ending, Self::Frame> {
        let alias_key = alias.map(|alias| (alias, binding_key(&bindings)));
        if let Some(key) = &alias_key {
            if !self.active_aliases.insert(key.clone()) {
                return ControlFlow::Continue(None);
            }
        }
        let frame = alias_key;
        let name = self.resolver.name(&segment);
        let arguments = type_arguments(&segment);
        if let ("Result", [_, error]) = (name.as_str(), arguments.as_slice()) {
            return match self.resolver.is_string(error, &bindings) {
                Ok(false) => ControlFlow::Continue(frame),
                Ok(true) => ControlFlow::Break(Ending::Found),
                Err(AliasLimit) => ControlFlow::Break(Ending::Limit),
            };
        }
        if from_the_standard_library(&path) {
            return ControlFlow::Continue(frame);
        }
        for alias in self.resolver.aliases(&name, arguments.len()) {
            if self.steps >= ALIAS_STEPS {
                return ControlFlow::Break(Ending::Limit);
            }
            self.steps += 1;
            let syn::Type::Path(body) = &alias.body else {
                continue;
            };
            if let Some(last) = body.path.segments.last() {
                children.push((
                    body.path.clone(),
                    last.clone(),
                    Bindings::of(alias, &arguments, &bindings),
                    Some(alias as *const Alias as usize),
                ));
            }
        }
        ControlFlow::Continue(frame)
    }

    fn exit(&mut self, alias: Self::Frame) -> ControlFlow<Ending> {
        if let Some(alias) = alias {
            self.active_aliases.remove(&alias);
        }
        ControlFlow::Continue(())
    }
}

/// Finds the string-typed errors of one item.
struct Errors<'a> {
    resolver: Resolver<'a>,
    findings: &'a mut Vec<Finding>,
    /// The first type whose aliases ran past [`ALIAS_STEPS`].
    unread: &'a mut Option<String>,
}

impl Errors<'_> {
    fn report(&mut self, span: proc_macro2::Span, written: &impl quote::ToTokens) {
        self.findings.push(Finding {
            file: self.resolver.package.tree.files[self.resolver.source]
                .name
                .clone(),
            line: span.start().line,
            written: written.to_token_stream().to_string(),
        });
    }

    /// Report `written` when it was read as a string error, or record that
    /// it could not be read.
    fn judge(
        &mut self,
        read: std::result::Result<bool, AliasLimit>,
        span: proc_macro2::Span,
        written: &impl quote::ToTokens,
    ) {
        match read {
            Ok(false) => {}
            Ok(true) => self.report(span, written),
            Err(AliasLimit) => {
                let file = &self.resolver.package.tree.files[self.resolver.source].name;
                self.unread.get_or_insert_with(|| {
                    format!(
                        "{file}:{}: more than {ALIAS_STEPS} alias substitutions in `{}`",
                        span.start().line,
                        written.to_token_stream()
                    )
                });
            }
        }
    }

    fn associated(&mut self, name: &syn::Ident, ty: &syn::Type) {
        if name == "Error" || name == "Err" {
            let read = self.resolver.is_string(ty, &Rc::default());
            self.judge(read, ty.span(), ty);
        }
    }
}

impl<'ast> Visit<'ast> for Errors<'_> {
    fn visit_item(&mut self, item: &'ast syn::Item) {
        if !walk::item_attributes(item).is_some_and(walk::test_only) {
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
        if walk::test_only(attributes) {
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
        if walk::test_only(attributes) {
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
        if !walk::test_only(&field.attrs) {
            syn::visit::visit_field(self, field);
        }
    }

    fn visit_variant(&mut self, variant: &'ast syn::Variant) {
        if !walk::test_only(&variant.attrs) {
            syn::visit::visit_variant(self, variant);
        }
    }

    fn visit_local(&mut self, local: &'ast syn::Local) {
        if !walk::test_only(&local.attrs) {
            syn::visit::visit_local(self, local);
        }
    }

    fn visit_expr_block(&mut self, block: &'ast syn::ExprBlock) {
        if !walk::test_only(&block.attrs) {
            syn::visit::visit_expr_block(self, block);
        }
    }

    fn visit_path(&mut self, path: &'ast syn::Path) {
        for segment in &path.segments {
            if matches!(segment.arguments, syn::PathArguments::AngleBracketed(_)) {
                let read = self.resolver.has_string_error(path, segment);
                self.judge(read, segment.span(), segment);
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
/// unparsable source, an unresolved module, a type past the alias limit, and
/// a scan that reads no file.
#[implements("FR-1066-AC-1", "FR-1066-AC-3")]
pub fn scan(root: &Path, policy: &Policy, members: &[WorkspacePackage]) -> Result<Scan> {
    let mut scan = Scan::default();
    let mut unread = None;
    for member in members {
        if !policy.production(&member.name, Code::StringErrors)? {
            continue;
        }
        scan.packages.push(member.name.clone());
        let mut tree = walk::SourceTree::default();
        for target in &member.roots {
            walk::read_source_tree(root, target, &mut tree)
                .map_err(|error| source_tree_error(Code::StringErrors, error))?;
        }
        let mut aliases = BTreeMap::new();
        for (_, item) in &tree.items {
            Aliases(&mut aliases).visit_item(item);
        }
        let package = Package { tree, aliases };
        scan.files += package.sources().len();
        for (source, item) in &package.tree.items {
            Errors {
                resolver: Resolver {
                    package: &package,
                    source: *source,
                },
                findings: &mut scan.findings,
                unread: &mut unread,
            }
            .visit_item(item);
        }
    }
    if let Some(unread) = unread {
        return Err(fail(unread));
    }
    if scan.files == 0 {
        return Err(fail("no production source file was read"));
    }
    scan.findings.sort();
    scan.findings.dedup();
    Ok(scan)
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
    let scan = scan(&root, &policy, &workspace_members(&root)?)?;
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
