// SPDX-License-Identifier: AGPL-3.0-or-later
//! Per-crate ratchet for source-discarding `map_err(|_| ...)` closures.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
    path::Path,
};

use ix_trace_rs::implements;
use serde::Deserialize;
use syn::visit::Visit;
use syn::{Expr, ItemFn, Pat};

use crate::walk::{self, has_cfg_test, SourceTree};
use crate::workspace;

const BASELINE: &str = include_str!("discarded-error-ratchet.toml");

#[derive(Deserialize)]
struct Policy {
    crates: BTreeMap<String, usize>,
    #[serde(default)]
    families: BTreeMap<String, Family>,
}

#[derive(Deserialize)]
struct Family {
    crates: Vec<String>,
    limit: usize,
}

#[derive(Default)]
struct Counter {
    discarded: usize,
}

impl<'ast> Visit<'ast> for Counter {
    fn visit_item(&mut self, item: &'ast syn::Item) {
        if crate::walk::item_attributes(item).is_some_and(is_test_code) {
            return;
        }
        syn::visit::visit_item(self, item);
    }

    fn visit_item_fn(&mut self, item: &'ast ItemFn) {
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

    fn visit_impl_item(&mut self, item: &'ast syn::ImplItem) {
        let attributes = match item {
            syn::ImplItem::Const(item) => &item.attrs,
            syn::ImplItem::Fn(item) => &item.attrs,
            syn::ImplItem::Type(item) => &item.attrs,
            syn::ImplItem::Macro(item) => &item.attrs,
            _ => return,
        };
        if is_test_code(attributes) {
            return;
        }
        syn::visit::visit_impl_item(self, item);
    }

    fn visit_trait_item(&mut self, item: &'ast syn::TraitItem) {
        let attributes = match item {
            syn::TraitItem::Const(item) => &item.attrs,
            syn::TraitItem::Fn(item) => &item.attrs,
            syn::TraitItem::Type(item) => &item.attrs,
            syn::TraitItem::Macro(item) => &item.attrs,
            _ => return,
        };
        if is_test_code(attributes) {
            return;
        }
        syn::visit::visit_trait_item(self, item);
    }

    fn visit_local(&mut self, local: &'ast syn::Local) {
        if is_test_code(&local.attrs) {
            return;
        }
        syn::visit::visit_local(self, local);
    }

    fn visit_expr(&mut self, expression: &'ast syn::Expr) {
        if is_test_code(expression_attributes(expression)) {
            return;
        }
        syn::visit::visit_expr(self, expression);
    }

    fn visit_expr_method_call(&mut self, expression: &'ast syn::ExprMethodCall) {
        if expression.method == "map_err"
            && expression.args.first().is_some_and(|argument| {
                let Expr::Closure(closure) = argument else {
                    return false;
                };
                matches!(closure.inputs.first(), Some(Pat::Wild(_)))
            })
        {
            self.discarded = self.discarded.saturating_add(1);
        }
        syn::visit::visit_expr_method_call(self, expression);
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
        Expr::Unsafe(node) => &node.attrs,
        Expr::While(node) => &node.attrs,
        Expr::Yield(node) => &node.attrs,
        Expr::Verbatim(_) => &[],
        _ => &[],
    }
}

fn is_test_code(attributes: &[syn::Attribute]) -> bool {
    has_cfg_test(attributes)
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
        .map_err(|error| format!("cannot resolve workspace root: {error}"))?;
    let mut counts = BTreeMap::new();
    let members =
        crate::layering::workspace_members(&workspace_root).map_err(|error| error.to_string())?;
    for root in workspace::crate_roots() {
        let name = crate_name(&root);
        let mut count = 0_usize;
        let source_root = workspace_root.join(&root);
        let targets = members
            .iter()
            .flat_map(|member| member.roots.iter())
            .filter(|target| target.starts_with(&source_root))
            .collect::<Vec<_>>();
        if targets.is_empty() {
            return Err(format!("no source targets under {name}"));
        }
        let mut seen_files = BTreeSet::new();
        for target in targets {
            let mut tree = SourceTree::default();
            walk::read_source_tree_including_test_support(&workspace_root, target, &mut tree)
                .map_err(|error| format!("{name}: {error:?}"))?;
            count = count.saturating_add(count_tree_with_includes(
                &workspace_root,
                &tree,
                &mut seen_files,
            )?);
        }
        counts.insert(name, count);
    }
    Ok(counts)
}

#[implements("FR-090-AC-28")]
fn count_tree_with_includes(
    workspace_root: &Path,
    tree: &SourceTree,
    seen_files: &mut BTreeSet<String>,
) -> Result<usize, String> {
    let countable = tree
        .files
        .iter()
        .enumerate()
        .filter(|(_, file)| seen_files.insert(file.name.clone()))
        .map(|(index, _)| index)
        .collect::<BTreeSet<_>>();
    let mut count = 0_usize;
    let mut pending = Vec::new();
    for (source, item) in &tree.items {
        if countable.contains(source) {
            let mut counter = Counter::default();
            counter.visit_item(item);
            count = count.saturating_add(counter.discarded);

            let file = workspace_root.join(&tree.files[*source].name);
            let mut includes = IncludePaths::new(file.parent().unwrap_or_else(|| Path::new(".")));
            includes.visit_item(item);
            pending.extend(includes.paths);
        }
    }

    while let Some(path) = pending.pop() {
        let canonical = path
            .canonicalize()
            .map_err(|error| format!("cannot read included source {}: {error}", path.display()))?;
        let relative = canonical
            .strip_prefix(workspace_root)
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
        count = count.saturating_add(counter.discarded);

        let mut includes = IncludePaths::new(canonical.parent().unwrap_or_else(|| Path::new(".")));
        includes.visit_file(&file);
        pending.extend(includes.paths);
    }
    Ok(count)
}

struct IncludePaths<'a> {
    parent: &'a Path,
    paths: Vec<std::path::PathBuf>,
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

/// Scan production source files and check each crate's discarded-error count.
pub fn run(workspace_root: &Path) -> Result<(String, bool), String> {
    let policy: Policy = toml::from_str(BASELINE)
        .map_err(|error| format!("discarded-error-ratchet baseline: {error}"))?;
    let observed = collect(workspace_root)?;
    let mut report = String::new();
    let mut passed = true;
    for (crate_id, found) in &observed {
        let limit = policy.crates.get(crate_id).copied().unwrap_or(0);
        if *found > limit {
            passed = false;
            let _ = writeln!(report, "FAIL {crate_id}: {found} above ratchet {limit}");
        } else {
            let _ = writeln!(report, "{crate_id}: {found} / {limit}");
        }
    }
    for crate_id in policy.crates.keys() {
        if !workspace::crate_roots()
            .iter()
            .any(|root| crate_id == &crate_name(root))
        {
            passed = false;
            let _ = writeln!(report, "FAIL {crate_id}: baseline has no source root");
        }
    }
    for (family_name, family) in policy.families {
        let Some(total) = family_total(&observed, &family) else {
            for crate_id in &family.crates {
                if !observed.contains_key(crate_id) {
                    passed = false;
                    let _ = writeln!(
                        report,
                        "FAIL {family_name}: member {crate_id} has no measured source root"
                    );
                }
            }
            continue;
        };
        if total > family.limit {
            passed = false;
            let _ = writeln!(
                report,
                "FAIL {family_name}: {total} above aggregate ratchet {}",
                family.limit
            );
        } else {
            let _ = writeln!(
                report,
                "{family_name}: {total} / {} aggregate",
                family.limit
            );
        }
    }
    Ok((report, passed))
}

#[cfg(test)]
mod family_tests {
    use super::{family_total, Family};
    use ix_trace_rs::trace;
    use std::collections::BTreeMap;

    #[trace("FR-090-AC-28")]
    #[test]
    fn family_measurement_requires_every_member_and_sums_the_full_denominator() {
        let family = Family {
            crates: vec![
                "base".into(),
                "checker".into(),
                "spine".into(),
                "upper".into(),
            ],
            limit: 1_364,
        };
        let observed = BTreeMap::from([
            ("base".into(), 157),
            ("checker".into(), 942),
            ("spine".into(), 78),
            ("upper".into(), 194),
        ]);
        assert_eq!(family_total(&observed, &family), Some(1_371));
        assert_eq!(family.limit, 1_364);
        assert_eq!(family_total(&BTreeMap::new(), &family), None);
    }
}

fn family_total(observed: &BTreeMap<String, usize>, family: &Family) -> Option<usize> {
    family.crates.iter().try_fold(0_usize, |total, crate_id| {
        observed
            .get(crate_id)
            .map(|count| total.saturating_add(*count))
    })
}

#[cfg(test)]
mod tests {
    use super::{is_test_code, Counter};
    use ix_trace_rs::trace;
    use std::collections::BTreeSet;
    use syn::visit::Visit;
    use tempfile::tempdir;

    #[trace("FR-090-AC-28")]
    #[test]
    fn counts_production_ignored_errors_and_skips_test_modules() {
        let file = syn::parse_file(
            r#"
                fn production() { result.map_err(|_| fault()); }
                #[cfg(test)]
                mod tests {
                    fn regression() { result.map_err(|_| fault()); }
                }
            "#,
        )
        .expect("fixture parses");
        let mut counter = Counter::default();
        counter.visit_file(&file);
        assert_eq!(counter.discarded, 1);
    }

    #[trace("FR-090-AC-28")]
    #[test]
    fn excludes_cfg_test_and_test_functions_but_counts_test_support_feature_code() {
        let file = syn::parse_file(
            r#"
                fn production() { result.map_err(|_| fault()); }
                #[cfg(all(test, feature = "extra"))]
                mod unit_tests {
                    fn nested() { result.map_err(|_| fault()); }
                }
                #[cfg(any(test, feature = "test-support"))]
                mod support_api {
                    fn support() { result.map_err(|_| fault()); }
                }
                #[test]
                fn external_style_test() { result.map_err(|_| fault()); }
            "#,
        )
        .expect("fixture parses");
        let mut counter = Counter::default();
        counter.visit_file(&file);
        assert_eq!(counter.discarded, 2);
        assert!(is_test_code(&vec![
            syn::parse_quote!(#[cfg(all(test, feature = "extra"))])
        ]));
        assert!(!is_test_code(&vec![
            syn::parse_quote!(#[cfg(any(test, feature = "test-support"))])
        ]));
        assert!(is_test_code(&vec![syn::parse_quote!(#[test])]));
    }

    #[trace("FR-090-AC-28")]
    #[test]
    fn excludes_test_expressions_but_counts_test_support_expressions() {
        let file = syn::parse_file(
            r#"
                fn production() {
                    #[cfg(test)] { result.map_err(|_| fault()); }
                    #[cfg(any(test, feature = "test-support"))] {
                        supported.map_err(|_| fault());
                    }
                    #[cfg(test)] ordinary.map_err(|_| fault());
                    #[cfg(any(test, feature = "test-support"))]
                    supported.map_err(|_| fault());
                }
            "#,
        )
        .expect("fixture parses");
        let mut counter = Counter::default();
        counter.visit_file(&file);
        assert_eq!(counter.discarded, 2);
    }

    #[trace("FR-090-AC-28")]
    #[test]
    fn explicit_once_lock_rejection_is_not_a_discarded_error_but_result_map_err_is() {
        let file = syn::parse_file(
            r#"
                fn keep_result_error(output: &std::sync::OnceLock<u8>, value: u8) {
                    if output.set(value).is_err() { return; }
                    result.map_err(|_| fault());
                }
            "#,
        )
        .expect("fixture parses");
        let mut counter = Counter::default();
        counter.visit_file(&file);
        assert_eq!(counter.discarded, 1);
    }

    #[trace("FR-090-AC-28")]
    #[test]
    fn module_walk_skips_cfg_test_and_keeps_parent_test_support_modules() {
        let root = tempdir().expect("fixture root");
        let source = root.path().join("src/lib.rs");
        std::fs::create_dir_all(source.parent().expect("source parent")).expect("source dir");
        std::fs::write(
            &source,
            "#[cfg(test)] mod tests;\n#[cfg(any(test, feature = \"test-support\"))] mod support_tests;\n",
        )
        .expect("write crate root");
        std::fs::write(
            source.parent().unwrap().join("tests.rs"),
            "fn discarded() { result.map_err(|_| fault()); }\n",
        )
        .expect("write test module");
        std::fs::write(
            source.parent().unwrap().join("support_tests.rs"),
            "fn supported() { result.map_err(|_| fault()); }\n",
        )
        .expect("write support module");

        let mut tree = crate::walk::SourceTree::default();
        crate::walk::read_source_tree_including_test_support(root.path(), &source, &mut tree)
            .expect("walk test and support modules");
        let mut counter = Counter::default();
        for (_, item) in &tree.items {
            counter.visit_item(item);
        }
        assert_eq!(counter.discarded, 1);
        assert!(tree
            .files
            .iter()
            .any(|file| file.name.ends_with("/support_tests.rs")));
        assert!(!tree
            .files
            .iter()
            .any(|file| file.name.ends_with("/tests.rs")));
    }

    #[trace("FR-090-AC-28")]
    #[test]
    fn moved_owner_root_counts_discarded_errors_through_nested_includes() {
        let root = tempdir().expect("fixture root");
        let source = root.path().join("fsl-engine-protocol/src/lib.rs");
        std::fs::create_dir_all(source.parent().expect("source parent")).expect("source dir");
        std::fs::write(
            &source,
            "include!(\"ops.rs\");\n#[cfg(test)] mod tests { include!(\"tests.rs\"); }\n",
        )
        .expect("write crate root");
        std::fs::write(
            source.parent().expect("source parent").join("ops.rs"),
            "include!(\"nested.rs\");\n",
        )
        .expect("write first include");
        std::fs::write(
            source.parent().expect("source parent").join("nested.rs"),
            "fn production() { result.map_err(|_| fault()); }\n",
        )
        .expect("write nested include");

        let mut tree = crate::walk::SourceTree::default();
        crate::walk::read_source_tree_including_test_support(root.path(), &source, &mut tree)
            .expect("walk moved crate root");
        let measured = super::count_tree_with_includes(root.path(), &tree, &mut BTreeSet::new())
            .expect("count included production sources");
        assert_eq!(measured, 1);

        let old_owner = root.path().join("fsl-replay/src/lib.rs");
        std::fs::create_dir_all(old_owner.parent().expect("old owner parent"))
            .expect("old owner dir");
        std::fs::write(&old_owner, "pub fn old_owner() {}\n").expect("write old owner root");
        let mut old_tree = crate::walk::SourceTree::default();
        crate::walk::read_source_tree_including_test_support(
            root.path(),
            &old_owner,
            &mut old_tree,
        )
        .expect("walk old owner root");
        let old_count =
            super::count_tree_with_includes(root.path(), &old_tree, &mut BTreeSet::new())
                .expect("count old owner sources");
        assert_eq!(old_count, 0);
    }
}
