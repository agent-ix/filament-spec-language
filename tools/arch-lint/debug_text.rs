// SPDX-License-Identifier: AGPL-3.0-or-later
//! Per-crate ratchet for debug format text in user-facing diagnostics.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
    path::{Path, PathBuf},
};

use serde::Deserialize;
use syn::visit::Visit;
use syn::{Expr, ItemImpl};

use crate::{walk, workspace};

const BASELINE: &str = include_str!("debug-text.toml");

#[derive(Deserialize)]
struct Policy {
    crates: BTreeMap<String, usize>,
}

#[derive(Default)]
struct Counter {
    count: usize,
    in_display_fmt: bool,
}

impl Counter {
    fn record(&mut self) {
        self.count = self.count.saturating_add(1);
    }
}

impl<'ast> Visit<'ast> for Counter {
    fn visit_item(&mut self, item: &'ast syn::Item) {
        if walk::item_attributes(item).is_some_and(is_test_code) {
            return;
        }
        syn::visit::visit_item(self, item);
    }

    fn visit_item_fn(&mut self, item: &'ast syn::ItemFn) {
        if is_test_code(&item.attrs) {
            return;
        }
        syn::visit::visit_item_fn(self, item);
    }

    fn visit_impl_item_fn(&mut self, item: &'ast syn::ImplItemFn) {
        if is_test_code(&item.attrs) {
            return;
        }
        syn::visit::visit_impl_item_fn(self, item);
    }

    fn visit_trait_item_fn(&mut self, item: &'ast syn::TraitItemFn) {
        if is_test_code(&item.attrs) {
            return;
        }
        syn::visit::visit_trait_item_fn(self, item);
    }

    fn visit_attribute(&mut self, attribute: &'ast syn::Attribute) {
        if attribute.path().is_ident("error") && token_stream_has_debug_string(attribute) {
            self.record();
        }
        syn::visit::visit_attribute(self, attribute);
    }

    fn visit_item_impl(&mut self, item: &'ast ItemImpl) {
        if item.trait_.as_ref().is_some_and(|(_, path, _)| {
            path.segments
                .last()
                .is_some_and(|segment| segment.ident == "Display")
        }) {
            for member in &item.items {
                let syn::ImplItem::Fn(method) = member else {
                    continue;
                };
                if method.sig.ident == "fmt" && !is_test_code(&method.attrs) {
                    let previous = self.in_display_fmt;
                    self.in_display_fmt = true;
                    syn::visit::visit_impl_item_fn(self, method);
                    self.in_display_fmt = previous;
                } else {
                    self.visit_impl_item(member);
                }
            }
        } else {
            syn::visit::visit_item_impl(self, item);
        }
    }

    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        if self.in_display_fmt
            && mac
                .path
                .segments
                .last()
                .is_some_and(|segment| segment.ident == "write")
            && macro_has_debug_string(mac)
        {
            self.record();
        }
        syn::visit::visit_macro(self, mac);
    }

    fn visit_expr_struct(&mut self, expression: &'ast syn::ExprStruct) {
        for field in &expression.fields {
            if field_name(&field.member).is_some_and(is_message_field)
                && matches!(&field.expr, Expr::Macro(mac) if macro_is_format_debug(&mac.mac))
            {
                self.record();
            }
            self.visit_expr(&field.expr);
        }
        if let Some(rest) = &expression.rest {
            self.visit_expr(rest);
        }
    }
}

// Kept as a simple syntactic predicate so the control detects the exact three
// source forms without resolving names or relying on compiler expansion.
fn format_string_has_debug_spec(value: &str) -> bool {
    let bytes = value.as_bytes();
    let mut index = 0;
    while index < bytes.len() {
        match bytes[index] {
            b'{' if bytes.get(index + 1) == Some(&b'{') => index += 2,
            b'}' if bytes.get(index + 1) == Some(&b'}') => index += 2,
            b'{' => {
                let start = index + 1;
                let Some(relative_end) = bytes[start..].iter().position(|byte| *byte == b'}')
                else {
                    return false;
                };
                let end = start + relative_end;
                if value[start..end].contains(":?") {
                    return true;
                }
                index = end + 1;
            }
            _ => index += 1,
        }
    }
    false
}

fn token_stream_has_debug_string(attribute: &syn::Attribute) -> bool {
    let syn::Meta::List(list) = &attribute.meta else {
        return false;
    };
    first_string_literal(list.tokens.clone())
        .is_some_and(|value| format_string_has_debug_spec(&value))
}

fn macro_is_format_debug(mac: &syn::Macro) -> bool {
    mac.path
        .segments
        .last()
        .is_some_and(|segment| segment.ident == "format")
        && macro_has_debug_string(mac)
}

fn macro_has_debug_string(mac: &syn::Macro) -> bool {
    first_string_literal(mac.tokens.clone())
        .is_some_and(|value| format_string_has_debug_spec(&value))
}

fn first_string_literal(tokens: proc_macro2::TokenStream) -> Option<String> {
    tokens.into_iter().find_map(|token| {
        let proc_macro2::TokenTree::Literal(_) = token else {
            return None;
        };
        syn::parse2::<syn::LitStr>(proc_macro2::TokenStream::from(token))
            .ok()
            .map(|literal| literal.value())
    })
}

fn field_name(member: &syn::Member) -> Option<&syn::Ident> {
    match member {
        syn::Member::Named(name) => Some(name),
        syn::Member::Unnamed(_) => None,
    }
}

fn is_message_field(name: &syn::Ident) -> bool {
    matches!(
        name.to_string().as_str(),
        "message" | "detail" | "reason" | "text" | "summary"
    )
}

fn is_test_code(attributes: &[syn::Attribute]) -> bool {
    walk::has_cfg_test(attributes)
        || attributes
            .iter()
            .any(|attribute| attribute.path().is_ident("test"))
}

fn crate_name(root: &Path) -> String {
    root.to_string_lossy().replace('/', "::")
}

fn collect(workspace_root: &Path) -> Result<BTreeMap<String, usize>, String> {
    let workspace_root = workspace_root
        .canonicalize()
        .map_err(|error| error.to_string())?;
    let members =
        crate::layering::workspace_members(&workspace_root).map_err(|error| error.to_string())?;
    let mut counts = BTreeMap::new();
    for root in workspace::crate_roots() {
        let root_path = workspace_root.join(&root);
        let name = crate_name(&root);
        let mut count = 0_usize;
        let targets = members
            .iter()
            .flat_map(|member| member.roots.iter())
            .filter(|target| target.starts_with(&root_path))
            .collect::<Vec<_>>();
        if targets.is_empty() {
            return Err(format!("no source targets under {name}"));
        }
        let mut seen_files = BTreeSet::new();
        for target in targets {
            let mut tree = walk::SourceTree::default();
            walk::read_source_tree_including_test_support(&workspace_root, target, &mut tree)
                .map_err(|error| format!("{name}: {error:?}"))?;
            let countable = tree
                .files
                .iter()
                .enumerate()
                .filter(|(_, file)| seen_files.insert(file.name.clone()))
                .map(|(index, _)| index)
                .collect::<BTreeSet<_>>();
            let mut pending = Vec::new();
            for (source, item) in &tree.items {
                if countable.contains(source) {
                    let mut counter = Counter::default();
                    counter.visit_item(item);
                    count = count.saturating_add(counter.count);
                    let file = workspace_root.join(&tree.files[*source].name);
                    let mut includes =
                        IncludePaths::new(file.parent().unwrap_or_else(|| Path::new(".")));
                    includes.visit_item(item);
                    pending.extend(includes.paths);
                }
            }
            while let Some(path) = pending.pop() {
                let canonical = path.canonicalize().map_err(|error| {
                    format!("cannot read included source {}: {error}", path.display())
                })?;
                let relative = canonical
                    .strip_prefix(&workspace_root)
                    .map_err(|_| {
                        format!(
                            "included source is outside workspace: {}",
                            canonical.display()
                        )
                    })?
                    .to_string_lossy()
                    .replace('\\', "/");
                if !seen_files.insert(relative) {
                    continue;
                }
                let text = std::fs::read_to_string(&canonical).map_err(|error| {
                    format!(
                        "cannot read included source {}: {error}",
                        canonical.display()
                    )
                })?;
                let file = syn::parse_file(&text).map_err(|error| {
                    format!(
                        "cannot parse included source {}: {error}",
                        canonical.display()
                    )
                })?;
                let mut counter = Counter::default();
                counter.visit_file(&file);
                count = count.saturating_add(counter.count);
                let mut includes =
                    IncludePaths::new(canonical.parent().unwrap_or_else(|| Path::new(".")));
                includes.visit_file(&file);
                pending.extend(includes.paths);
            }
        }
        counts.insert(name, count);
    }
    Ok(counts)
}

struct IncludePaths<'a> {
    parent: &'a Path,
    paths: Vec<PathBuf>,
}

impl<'a> IncludePaths<'a> {
    fn new(parent: &'a Path) -> Self {
        Self {
            parent,
            paths: Vec::new(),
        }
    }
}

impl<'ast> Visit<'ast> for IncludePaths<'_> {
    fn visit_item(&mut self, item: &'ast syn::Item) {
        if !walk::item_attributes(item).is_some_and(is_test_code) {
            syn::visit::visit_item(self, item);
        }
    }

    fn visit_expr(&mut self, expression: &'ast syn::Expr) {
        if !is_test_code(expression_attributes(expression)) {
            syn::visit::visit_expr(self, expression);
        }
    }

    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        if mac.path.is_ident("include") {
            if let Ok(path) = syn::parse2::<syn::LitStr>(mac.tokens.clone()) {
                self.paths.push(self.parent.join(path.value()));
            }
        }
        syn::visit::visit_macro(self, mac);
    }
}

fn expression_attributes(expression: &syn::Expr) -> &[syn::Attribute] {
    use syn::Expr;
    match expression {
        Expr::Array(node) => &node.attrs,
        Expr::Assign(node) => &node.attrs,
        Expr::Async(node) => &node.attrs,
        Expr::Await(node) => &node.attrs,
        Expr::Binary(node) => &node.attrs,
        Expr::Block(node) => &node.attrs,
        Expr::Break(node) => &node.attrs,
        Expr::Call(node) => &node.attrs,
        Expr::Cast(node) => &node.attrs,
        Expr::Closure(node) => &node.attrs,
        Expr::Const(node) => &node.attrs,
        Expr::Continue(node) => &node.attrs,
        Expr::Field(node) => &node.attrs,
        Expr::ForLoop(node) => &node.attrs,
        Expr::Group(node) => &node.attrs,
        Expr::If(node) => &node.attrs,
        Expr::Index(node) => &node.attrs,
        Expr::Infer(node) => &node.attrs,
        Expr::Let(node) => &node.attrs,
        Expr::Lit(node) => &node.attrs,
        Expr::Loop(node) => &node.attrs,
        Expr::Macro(node) => &node.attrs,
        Expr::Match(node) => &node.attrs,
        Expr::MethodCall(node) => &node.attrs,
        Expr::Paren(node) => &node.attrs,
        Expr::Path(node) => &node.attrs,
        Expr::Range(node) => &node.attrs,
        Expr::RawAddr(node) => &node.attrs,
        Expr::Reference(node) => &node.attrs,
        Expr::Repeat(node) => &node.attrs,
        Expr::Return(node) => &node.attrs,
        Expr::Struct(node) => &node.attrs,
        Expr::Try(node) => &node.attrs,
        Expr::TryBlock(node) => &node.attrs,
        Expr::Tuple(node) => &node.attrs,
        Expr::Unary(node) => &node.attrs,
        Expr::While(node) => &node.attrs,
        Expr::Yield(node) => &node.attrs,
        Expr::Verbatim(_) => &[],
        _ => &[],
    }
}

/// Scan production source and enforce a per-crate shrink-only ratchet.
pub fn run(workspace_root: &Path) -> Result<(String, bool), String> {
    let policy: Policy =
        toml::from_str(BASELINE).map_err(|error| format!("debug-text baseline: {error}"))?;
    let observed = collect(workspace_root)?;
    let (mut report, mut passed) = compare_counts(&observed, &policy.crates);
    for crate_id in policy.crates.keys() {
        if !workspace::crate_roots()
            .iter()
            .any(|root| crate_id == &crate_name(root))
        {
            passed = false;
            let _ = writeln!(report, "FAIL {crate_id}: baseline has no source root");
        }
    }
    Ok((report, passed))
}

fn compare_counts(
    observed: &BTreeMap<String, usize>,
    limits: &BTreeMap<String, usize>,
) -> (String, bool) {
    let mut report = String::new();
    let mut passed = true;
    for (crate_id, found) in observed {
        let Some(limit) = limits.get(crate_id).copied() else {
            passed = false;
            let _ = writeln!(report, "FAIL {crate_id}: baseline has no ratchet");
            continue;
        };
        if *found > limit {
            passed = false;
            let _ = writeln!(report, "FAIL {crate_id}: {found} above ratchet {limit}");
        } else {
            let _ = writeln!(report, "{crate_id}: {found} / {limit}");
        }
    }
    (report, passed)
}

#[cfg(test)]
mod tests {
    use super::{compare_counts, Counter};
    use std::collections::BTreeMap;
    use syn::visit::Visit;

    #[test]
    fn escaped_braces_do_not_look_like_debug_placeholders() {
        let file = syn::parse_file(
            r#"fn output() { let _ = Thing { message: format!("{{literal :?}}") }; }"#,
        )
        .expect("escaped-brace format fixture parses");
        let mut counter = Counter::default();
        counter.visit_file(&file);
        assert_eq!(
            counter.count, 0,
            "literal escaped braces are not placeholders"
        );
    }

    #[test]
    fn counts_only_the_three_debug_text_shapes_and_skips_test_items() {
        for (shape, source) in [
            (
                "error attribute",
                r#"#[error("failure: {cause:?}")] struct Error;"#,
            ),
            (
                "Display write",
                r#"impl std::fmt::Display for Error { fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "cause: {:?}", 1) } }"#,
            ),
            (
                "message field format",
                r#"fn output() { let _ = Thing { message: format!("{value:?}", value = 1) }; }"#,
            ),
        ] {
            let file = syn::parse_file(source).expect("single-shape fixture parses");
            let mut counter = Counter::default();
            counter.visit_file(&file);
            assert_eq!(counter.count, 1, "the {shape} form is counted");
        }

        let file = syn::parse_file(
            r#"
            #[derive(Debug)]
            #[error("failure: {cause:?}")]
            struct Error;
            impl std::fmt::Display for Error {
                fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                    write!(f, "cause: {:?}", 1)
                }
            }
            fn output() { let _ = Thing { message: format!("{value:?}", value = 1) }; }
            fn non_message_format() { let _ = Thing { other: format!("{value:?}", value = 1) }; }
            fn literal_punctuation() { let _ = format!("literal :? text"); }
            fn unrelated_write() { let _ = write!("{:?}", 1); }
            fn unrelated() { let _ = format!("{value:?}", value = 1); }
            #[cfg(test)] fn planted_test_control() {
                #[error("test {cause:?}")] struct TestError;
                let _ = Thing { text: format!("{value:?}", value = 1) };
            }
        "#,
        )
        .expect("fixture parses");
        let mut counter = Counter::default();
        counter.visit_file(&file);
        assert_eq!(counter.count, 3, "counts all three planted source shapes");

        let observed = BTreeMap::from([("planted::src".to_owned(), counter.count)]);
        let limits = BTreeMap::from([("planted::src".to_owned(), 2)]);
        let (report, passed) = compare_counts(&observed, &limits);
        assert!(!passed, "the planted control must fail the ratchet");
        assert!(
            report.contains("FAIL planted::src: 3 above ratchet 2"),
            "{report}"
        );
    }
}
