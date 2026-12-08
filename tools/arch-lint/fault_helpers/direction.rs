// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-059: a `fault` module names nothing above the fault primitives.
//!
//! The rule is an allow-list, so a re-export cannot carry a domain item past
//! it. Every `use` leaf is read, and every path that has two or more segments
//! or starts with `crate`, `super`, `self` or `::`. A single-segment path can
//! reach an item only through a checked `use`, a local item or the prelude.

use std::{
    collections::BTreeSet,
    convert::Infallible,
    fmt, fs,
    ops::ControlFlow,
    path::{Path, PathBuf},
};

use arch_lint::error::{Code, Error, Result};
use arch_lint::walk::{self, Kind, ModuleItems, Next, TokenLevels, UseLeafKind};
use ix_trace_rs::implements;
use proc_macro2::{Spacing, TokenStream, TokenTree};
use syn::{visit::Visit, Item};

use super::{is_test_only, source_module};

/// The external paths a fault module may name.
const PERMITTED: &[&[&str]] = &[
    &["core"],
    &["alloc"],
    &["std"],
    &["ix_trace_rs"],
    &["filament_exact"],
    &["filament_semantic_value", "catalog"],
    &["fsl_foundation", "diagnostic"],
];

/// The `core`, `alloc` and `std` macros a fault module may invoke.
const STD_MACROS: &[&str] = &[
    "assert",
    "assert_eq",
    "assert_ne",
    "concat",
    "debug_assert",
    "debug_assert_eq",
    "debug_assert_ne",
    "format",
    "format_args",
    "matches",
    "panic",
    "stringify",
    "unreachable",
    "vec",
    "write",
    "writeln",
];

/// Namespaces that name a tool in an attribute, never an item.
const TOOLS: &[&str] = &["clippy", "diagnostic", "rustdoc", "rustfmt"];

/// First segments that need no import: the prelude and the primitive types.
const PRELUDE: &[&str] = &[
    "AsMut",
    "AsRef",
    "Box",
    "Clone",
    "Copy",
    "Default",
    "DoubleEndedIterator",
    "Drop",
    "Eq",
    "Err",
    "ExactSizeIterator",
    "Extend",
    "Fn",
    "FnMut",
    "FnOnce",
    "From",
    "Into",
    "IntoIterator",
    "Iterator",
    "None",
    "Ok",
    "Option",
    "Ord",
    "PartialEq",
    "PartialOrd",
    "Result",
    "Self",
    "Send",
    "Sized",
    "Some",
    "String",
    "Sync",
    "ToOwned",
    "ToString",
    "TryFrom",
    "TryInto",
    "Unpin",
    "Vec",
    "bool",
    "char",
    "f32",
    "f64",
    "i128",
    "i16",
    "i32",
    "i64",
    "i8",
    "isize",
    "str",
    "u128",
    "u16",
    "u32",
    "u64",
    "u8",
    "usize",
];

/// What a fault module did that the rule forbids.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Rule {
    Upward,
    Glob,
    ExternCrate,
    PathAttribute,
    Macro,
}

impl fmt::Display for Rule {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::Upward => "upward path",
            Self::Glob => "glob import",
            Self::ExternCrate => "extern crate",
            Self::PathAttribute => "#[path] module",
            Self::Macro => "macro",
        })
    }
}

/// One forbidden name in a fault module.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Violation {
    pub(super) file: String,
    pub(super) line: usize,
    pub(super) rule: Rule,
    pub(super) path: String,
}

/// What one scan read and refused.
#[derive(Debug, Default)]
pub(super) struct Report {
    /// `<member>:<module path>` of every fault module found.
    pub(super) modules: BTreeSet<String>,
    pub(super) violations: Vec<Violation>,
}

/// One non-module item of a fault module, or a module declared inside one.
struct FaultItem<'a> {
    /// The module that holds the item, from the crate root.
    module: Vec<String>,
    /// The module path up to and including `fault`.
    own: Vec<String>,
    item: &'a Item,
}

/// Collects the fault code of one file.
struct FaultCode<'a> {
    module: Vec<String>,
    items: Vec<FaultItem<'a>>,
    modules: BTreeSet<Vec<String>>,
    /// `#[path]` modules that are a fault module or are declared in one.
    redirected: Vec<(usize, String)>,
}

/// The line of a module's `#[path]` attribute.
fn path_attribute(module: &syn::ItemMod) -> Option<usize> {
    module
        .attrs
        .iter()
        .find(|attribute| attribute.path().is_ident("path"))
        .map(|attribute| line_of(attribute.path()))
}

fn own_path(module: &[String]) -> Option<Vec<String>> {
    let at = module.iter().position(|part| part == "fault")?;
    Some(module[..=at].to_vec())
}

impl<'a> FaultCode<'a> {
    fn keep(&mut self, item: &'a Item) {
        if let Some(own) = own_path(&self.module) {
            self.items.push(FaultItem {
                module: self.module.clone(),
                own,
                item,
            });
        }
    }
}

impl<'a> ModuleItems<'a> for FaultCode<'a> {
    fn item(&mut self, item: &'a Item) {
        self.keep(item);
    }

    fn module(&mut self, module: &'a syn::ItemMod) -> bool {
        if is_test_only(&module.attrs) {
            return false;
        }
        if let Some(line) = path_attribute(module) {
            if module.ident == "fault" || own_path(&self.module).is_some() {
                self.redirected.push((line, module.ident.to_string()));
            }
        }
        self.module.push(module.ident.to_string());
        if let Some(own) = own_path(&self.module) {
            self.modules.insert(own);
        }
        let inline = module.content.is_some();
        if !inline {
            self.module.pop();
        }
        inline
    }

    fn exit_module(&mut self, _module: &'a syn::ItemMod) {
        self.module.pop();
    }
}

/// The attributes of an item that can be marked test-only.
fn item_attrs(item: &Item) -> &[syn::Attribute] {
    match item {
        Item::Const(item) => &item.attrs,
        Item::Enum(item) => &item.attrs,
        Item::ExternCrate(item) => &item.attrs,
        Item::Fn(item) => &item.attrs,
        Item::Impl(item) => &item.attrs,
        Item::Macro(item) => &item.attrs,
        Item::Mod(item) => &item.attrs,
        Item::Static(item) => &item.attrs,
        Item::Struct(item) => &item.attrs,
        Item::Trait(item) => &item.attrs,
        Item::Type(item) => &item.attrs,
        Item::Use(item) => &item.attrs,
        _ => &[],
    }
}

fn item_name(item: &Item) -> Option<&syn::Ident> {
    match item {
        Item::Const(item) => Some(&item.ident),
        Item::Enum(item) => Some(&item.ident),
        Item::Fn(item) => Some(&item.sig.ident),
        Item::Mod(item) => Some(&item.ident),
        Item::Static(item) => Some(&item.ident),
        Item::Struct(item) => Some(&item.ident),
        Item::Trait(item) => Some(&item.ident),
        Item::Type(item) => Some(&item.ident),
        _ => None,
    }
}

/// The names a fault module binds itself: its items, its generic parameters
/// and the leaves of its permitted imports.
struct Names<'s> {
    scope: Scope<'s>,
    bound: BTreeSet<String>,
}

impl<'ast> Visit<'ast> for Names<'_> {
    fn visit_item_use(&mut self, item: &'ast syn::ItemUse) {
        for leaf in walk::use_leaves(&item.tree) {
            let mut path: Vec<String> = leaf.prefix.iter().map(ToString::to_string).collect();
            let bound = match leaf.kind {
                UseLeafKind::Name(name) if name.ident == "self" => path.last().cloned(),
                UseLeafKind::Name(name) => Some(name.ident.to_string()),
                UseLeafKind::Rename(rename) => Some(rename.rename.to_string()),
                UseLeafKind::Glob(_) => None,
            };
            match leaf.kind {
                UseLeafKind::Name(name) => path.push(name.ident.to_string()),
                UseLeafKind::Rename(rename) => path.push(rename.ident.to_string()),
                UseLeafKind::Glob(_) => {}
            }
            if self.scope.permits(&path, item.leading_colon.is_some()) {
                self.bound.extend(bound);
            }
        }
    }

    fn visit_type_param(&mut self, param: &'ast syn::TypeParam) {
        self.bound.insert(param.ident.to_string());
    }
}

/// Where a path is written: the module that holds it and its fault module.
#[derive(Clone, Copy)]
struct Scope<'s> {
    module: &'s [String],
    own: &'s [String],
}

impl Scope<'_> {
    /// Whether the path is permitted without any local binding.
    fn permits(&self, path: &[String], leading_colon: bool) -> bool {
        let first = path.first().map(String::as_str);
        if !leading_colon && matches!(first, Some("crate" | "self" | "super")) {
            let mut target = match first {
                Some("crate") => Vec::new(),
                _ => self.module.to_vec(),
            };
            for part in path {
                match part.as_str() {
                    "crate" | "self" => {}
                    "super" => {
                        target.pop();
                    }
                    other => target.push(other.to_owned()),
                }
            }
            return target.starts_with(self.own);
        }
        PERMITTED.iter().any(|prefix| {
            path.len() >= prefix.len() && prefix.iter().zip(path).all(|(a, b)| a == b)
        })
    }
}

/// Collects the paths written in a token stream.
struct TokenPaths {
    paths: Vec<(Vec<String>, bool, usize)>,
}

fn path_separator(trees: &[TokenTree], at: usize) -> bool {
    matches!(
        (trees.get(at), trees.get(at + 1)),
        (Some(TokenTree::Punct(first)), Some(TokenTree::Punct(second)))
            if first.as_char() == ':' && first.spacing() == Spacing::Joint && second.as_char() == ':'
    )
}

impl TokenLevels for TokenPaths {
    type Mode = ();
    type Stop = Infallible;

    fn visit(
        &mut self,
        trees: &[TokenTree],
        from: usize,
        (): &(),
    ) -> ControlFlow<Infallible, Next<()>> {
        let mut at = from;
        while let Some(tree) = trees.get(at) {
            if matches!(tree, TokenTree::Group(_)) {
                return ControlFlow::Continue(Next::Descend {
                    index: at,
                    mode: (),
                    resume: at + 1,
                });
            }
            let leading_colon = path_separator(trees, at);
            let mut next = if leading_colon { at + 2 } else { at };
            let mut path = Vec::new();
            let mut line = 0;
            while let Some(TokenTree::Ident(ident)) = trees.get(next) {
                if path.is_empty() {
                    line = ident.span().start().line;
                }
                path.push(ident.to_string());
                next += 1;
                if !path_separator(trees, next) {
                    break;
                }
                next += 2;
            }
            if path.is_empty() {
                at += 1;
                continue;
            }
            self.paths.push((path, leading_colon, line));
            at = next;
        }
        ControlFlow::Continue(Next::Done)
    }

    fn after(&mut self, _: &[TokenTree], _: usize, (): &()) -> ControlFlow<Infallible> {
        ControlFlow::Continue(())
    }
}

/// Checks the items of one fault module.
struct Checker<'s> {
    scope: Scope<'s>,
    bound: &'s BTreeSet<String>,
    file: &'s str,
    violations: &'s mut Vec<Violation>,
}

impl Checker<'_> {
    fn report(&mut self, rule: Rule, line: usize, path: String) {
        self.violations.push(Violation {
            file: self.file.to_owned(),
            line,
            rule,
            path,
        });
    }

    fn check(&mut self, path: &[String], leading_colon: bool, line: usize) {
        let Some(first) = path.first() else {
            return;
        };
        let relative = matches!(first.as_str(), "crate" | "super");
        if path.len() < 2 && !leading_colon && !relative {
            return;
        }
        let local = !leading_colon
            && (PRELUDE.contains(&first.as_str()) || self.bound.contains(first.as_str()));
        if !local && !self.scope.permits(path, leading_colon) {
            let root = if leading_colon { "::" } else { "" };
            self.report(Rule::Upward, line, format!("{root}{}", path.join("::")));
        }
    }

    /// Checks the paths of a token stream. In an attribute's arguments a path
    /// that starts with a tool namespace is a lint or tool name.
    fn check_tokens(&mut self, tokens: &TokenStream, in_attribute: bool) {
        let mut found = TokenPaths { paths: Vec::new() };
        let ControlFlow::Continue(()) = walk::token_levels(tokens.clone(), (), &mut found);
        for (path, leading_colon, line) in found.paths {
            if !(in_attribute && names_tool(&path, leading_colon)) {
                self.check(&path, leading_colon, line);
            }
        }
    }
}

fn segments(path: &syn::Path) -> Vec<String> {
    path.segments
        .iter()
        .map(|segment| segment.ident.to_string())
        .collect()
}

fn names_tool(path: &[String], leading_colon: bool) -> bool {
    !leading_colon
        && path
            .first()
            .is_some_and(|first| TOOLS.contains(&first.as_str()))
}

fn line_of(path: &syn::Path) -> usize {
    path.segments
        .first()
        .map_or(0, |segment| segment.ident.span().start().line)
}

impl<'ast> Visit<'ast> for Checker<'_> {
    fn visit_item(&mut self, item: &'ast Item) {
        if !is_test_only(item_attrs(item)) {
            syn::visit::visit_item(self, item);
        }
    }

    fn visit_impl_item_fn(&mut self, item: &'ast syn::ImplItemFn) {
        if !is_test_only(&item.attrs) {
            syn::visit::visit_impl_item_fn(self, item);
        }
    }

    // `pub(crate)` and `pub(super)` restrict visibility; they import nothing.
    fn visit_visibility(&mut self, _: &'ast syn::Visibility) {}

    fn visit_item_use(&mut self, item: &'ast syn::ItemUse) {
        for attribute in &item.attrs {
            self.visit_attribute(attribute);
        }
        let leading_colon = item.leading_colon.is_some();
        for leaf in walk::use_leaves(&item.tree) {
            let mut path: Vec<String> = leaf.prefix.iter().map(ToString::to_string).collect();
            let (line, rule) = match leaf.kind {
                UseLeafKind::Name(name) => {
                    path.push(name.ident.to_string());
                    (name.ident.span().start().line, Rule::Upward)
                }
                UseLeafKind::Rename(rename) => {
                    path.push(rename.ident.to_string());
                    (rename.ident.span().start().line, Rule::Upward)
                }
                UseLeafKind::Glob(glob) => {
                    path.push("*".to_owned());
                    (glob.star_token.spans[0].start().line, Rule::Glob)
                }
            };
            let through_binding = !leading_colon
                && path.len() > 1
                && path.first().is_some_and(|first| self.bound.contains(first));
            if rule == Rule::Glob || !(through_binding || self.scope.permits(&path, leading_colon))
            {
                self.report(rule, line, path.join("::"));
            }
        }
    }

    fn visit_item_extern_crate(&mut self, item: &'ast syn::ItemExternCrate) {
        let line = item.ident.span().start().line;
        self.report(Rule::ExternCrate, line, item.ident.to_string());
    }

    // A module's items are checked one by one by the file walk. Only a module
    // inside a function body is reached here.
    fn visit_item_mod(&mut self, module: &'ast syn::ItemMod) {
        if let Some(line) = path_attribute(module) {
            self.report(Rule::PathAttribute, line, module.ident.to_string());
        }
        syn::visit::visit_item_mod(self, module);
    }

    fn visit_attribute(&mut self, attribute: &'ast syn::Attribute) {
        let path = attribute.path();
        let name = segments(path);
        let leading_colon = path.leading_colon.is_some();
        if !names_tool(&name, leading_colon) {
            self.check(&name, leading_colon, line_of(path));
        }
        if let syn::Meta::List(list) = &attribute.meta {
            self.check_tokens(&list.tokens, true);
        }
    }

    fn visit_macro(&mut self, invocation: &'ast syn::Macro) {
        let path = segments(&invocation.path);
        let standard = match path.as_slice() {
            [name] => STD_MACROS.contains(&name.as_str()),
            [root, name] => {
                matches!(root.as_str(), "core" | "alloc" | "std")
                    && STD_MACROS.contains(&name.as_str())
            }
            _ => false,
        };
        if standard {
            self.check_tokens(&invocation.tokens, false);
        } else {
            self.report(Rule::Macro, line_of(&invocation.path), path.join("::"));
        }
    }

    fn visit_expr_path(&mut self, expression: &'ast syn::ExprPath) {
        self.visit_qualified(expression.qself.as_ref(), &expression.path);
    }

    fn visit_type_path(&mut self, ty: &'ast syn::TypePath) {
        self.visit_qualified(ty.qself.as_ref(), &ty.path);
    }

    fn visit_path(&mut self, path: &'ast syn::Path) {
        self.check(&segments(path), path.leading_colon.is_some(), line_of(path));
        syn::visit::visit_path(self, path);
    }
}

impl Checker<'_> {
    /// A path that may follow `<T>` or `<T as Trait>`. After a bare `<T>` the
    /// remaining segments name items of `T`, not a path from a root.
    fn visit_qualified(&mut self, qself: Option<&syn::QSelf>, path: &syn::Path) {
        let Some(qself) = qself else {
            self.visit_path(path);
            return;
        };
        self.visit_type(&qself.ty);
        if qself.position > 0 {
            self.visit_path(path);
            return;
        }
        for segment in &path.segments {
            self.visit_path_arguments(&segment.arguments);
        }
    }
}

/// Scans one file; `member` names its crate and `path` is workspace-relative.
#[implements("FR-059-AC-17")]
pub(super) fn scan_source(
    member: &str,
    path: &Path,
    source: &str,
    report: &mut Report,
) -> Result<()> {
    let parsed = syn::parse_file(source).map_err(|error| Error::source_parse(path, error))?;
    let module = source_module(path);
    let mut code = FaultCode {
        module: module.clone(),
        items: Vec::new(),
        modules: own_path(&module).into_iter().collect(),
        redirected: Vec::new(),
    };
    walk::module_items(&parsed.items, &mut code);

    let file = path.to_string_lossy().into_owned();
    for (line, name) in &code.redirected {
        report.violations.push(Violation {
            file: file.clone(),
            line: *line,
            rule: Rule::PathAttribute,
            path: name.clone(),
        });
    }
    for own in &code.modules {
        report
            .modules
            .insert(format!("{member}:{}", own.join("::")));
        let held = || code.items.iter().filter(|held| &held.own == own);
        let mut bound = BTreeSet::new();
        for held in held().filter(|held| !is_test_only(item_attrs(held.item))) {
            let mut names = Names {
                scope: Scope {
                    module: &held.module,
                    own,
                },
                bound: item_name(held.item)
                    .map(ToString::to_string)
                    .into_iter()
                    .collect(),
            };
            names.visit_item(held.item);
            bound.append(&mut names.bound);
        }
        for held in held() {
            let mut checker = Checker {
                scope: Scope {
                    module: &held.module,
                    own,
                },
                bound: &bound,
                file: &file,
                violations: &mut report.violations,
            };
            checker.visit_item(held.item);
        }
    }
    report.violations.sort();
    Ok(())
}

/// The workspace members of `root`, without the fixture consumer crates.
fn members(root: &Path) -> Result<Vec<String>> {
    let manifest = root.join("Cargo.toml");
    let text = fs::read_to_string(&manifest).map_err(|error| Error::io(&manifest, error))?;
    let table: toml::Table = text
        .parse()
        .map_err(|error| Error::new(Code::Io, format!("{}: {error}", manifest.display())))?;
    let members: Vec<String> = table
        .get("workspace")
        .and_then(|workspace| workspace.get("members"))
        .and_then(toml::Value::as_array)
        .map(|members| {
            members
                .iter()
                .filter_map(toml::Value::as_str)
                .filter(|member| !member.starts_with("tests/fixtures/"))
                .map(str::to_owned)
                .collect()
        })
        .unwrap_or_default();
    if members.is_empty() {
        return Err(Error::new(
            Code::Io,
            format!("{} names no workspace member", manifest.display()),
        ));
    }
    Ok(members)
}

/// Scans every fault module under the `src` of every workspace member.
#[implements("FR-059-AC-18")]
pub(super) fn scan_workspace(root: &Path) -> Result<Report> {
    let mut report = Report::default();
    for member in members(root)? {
        let relative = if member == "." {
            PathBuf::from("src")
        } else {
            Path::new(&member).join("src")
        };
        let directory = root.join(&relative);
        if !directory.is_dir() {
            continue;
        }
        let files = walk::rs_files(&directory, |path, kind| match kind {
            Kind::Dir => true,
            Kind::File => walk::is_rs(path),
            Kind::Symlink => false,
        })
        .map_err(|error| Error::io(&error.path, error.source))?;
        for file in files {
            let source = fs::read_to_string(&file).map_err(|error| Error::io(&file, error))?;
            let below = file.strip_prefix(&directory).unwrap_or(&file);
            scan_source(&member, &relative.join(below), &source, &mut report)?;
        }
    }
    Ok(report)
}

#[cfg(test)]
mod tests;
