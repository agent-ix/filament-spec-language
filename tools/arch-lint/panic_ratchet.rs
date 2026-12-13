// SPDX-License-Identifier: AGPL-3.0-or-later
//! Production panic-site and unchecked-operation count ratchets (QSL-4454).

use std::{collections::BTreeMap, fmt::Write as _, fs, path::Path};

use syn::{ext::IdentExt, visit::Visit};

const CRATES: [&str; 9] = [
    "fsl-semantics",
    "fsl-semantics-library",
    "fsl-semantics-check",
    "fsl-eval",
    "fsl-replay",
    "fsl-analyze",
    "fsl-package",
    "fsl-command",
    "fsl-export",
];
// Charge moved replay sites to the original ceiling. Resolve test-only
// module paths independently in each root.
const REPLAY_SPLITS: [&str; 8] = [
    "fsl-replay-base",
    "fsl-replay-spine",
    "fsl-replay-certificate-check",
    "fsl-replay-engine",
    "fsl-replay-clause",
    "fsl-replay-settle",
    "fsl-replay-outcome",
    "fsl-replay-planner",
];
// Charge moved package sites to the original package ceiling.
const PACKAGE_SPLITS: [&str; 3] = ["fsl-package-base", "fsl-package-read", "fsl-package-write"];
const METRICS: [&str; 6] = [
    "unwrap_used",
    "expect_used",
    "panic_macro",
    "unreachable_macro",
    "indexing_slicing",
    "arithmetic_side_effects",
];

/// Checked-in per-crate maximum counts for production source.
pub const BASELINE: &str = include_str!("panic-ratchet.baseline");

/// One crate's counts for the six guarded source constructs.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct Counts {
    unwrap_used: usize,
    expect_used: usize,
    panic_macro: usize,
    unreachable_macro: usize,
    indexing_slicing: usize,
    arithmetic_side_effects: usize,
}

impl Counts {
    fn get(self, metric: &str) -> usize {
        match metric {
            "unwrap_used" => self.unwrap_used,
            "expect_used" => self.expect_used,
            "panic_macro" => self.panic_macro,
            "unreachable_macro" => self.unreachable_macro,
            "indexing_slicing" => self.indexing_slicing,
            "arithmetic_side_effects" => self.arithmetic_side_effects,
            _ => 0,
        }
    }

    fn increment(&mut self, metric: &str) {
        match metric {
            "unwrap_used" => self.unwrap_used += 1,
            "expect_used" => self.expect_used += 1,
            "panic_macro" => self.panic_macro += 1,
            "unreachable_macro" => self.unreachable_macro += 1,
            "indexing_slicing" => self.indexing_slicing += 1,
            "arithmetic_side_effects" => self.arithmetic_side_effects += 1,
            _ => {}
        }
    }
}

/// Check tracked production crates against the frozen count baseline.
pub fn run(workspace_root: &Path) -> Result<String, String> {
    check_with_baseline(workspace_root, BASELINE)
}

/// Produce current counts in baseline format for reviewed ratchet reductions.
pub fn baseline_snapshot(workspace_root: &Path) -> Result<String, String> {
    let observed = collect(workspace_root)?;
    let mut output = String::from(
        "# Production AST site-count ceilings for QSL-4454.\n\
         # Existing sites consume their per-crate budgets; no location exceptions are granted.\n",
    );
    for crate_name in CRATES {
        let counts = observed.get(crate_name).copied().unwrap_or_default();
        writeln!(output, "\n[{crate_name:?}]").expect("writing to String cannot fail");
        for metric in METRICS {
            writeln!(output, "{metric} = {}", counts.get(metric))
                .expect("writing to String cannot fail");
        }
    }
    Ok(output)
}

fn check_with_baseline(workspace_root: &Path, baseline_text: &str) -> Result<String, String> {
    let baseline = parse_baseline(baseline_text)?;
    let observed = collect(workspace_root)?;
    let mut report = String::new();
    let mut passed = true;
    for crate_name in CRATES {
        let actual = observed.get(crate_name).copied().unwrap_or_default();
        let ceilings = &baseline[crate_name];
        for metric in METRICS {
            let count = actual.get(metric);
            let ceiling = ceilings.get(metric).copied().unwrap_or(0);
            if count > ceiling {
                passed = false;
                writeln!(
                    report,
                    "FAIL {crate_name} {metric}: {count} is above ratchet {ceiling}"
                )
                .expect("writing to String cannot fail");
            }
        }
    }
    if passed {
        Ok(format!(
            "panic-ratchet: all tracked production crates within baseline\n{report}"
        ))
    } else {
        Err(report)
    }
}

fn collect(workspace_root: &Path) -> Result<BTreeMap<String, Counts>, String> {
    let mut all = BTreeMap::<String, Counts>::new();
    let roots = CRATES
        .into_iter()
        .map(|name| (name, name))
        .chain(REPLAY_SPLITS.into_iter().map(|name| ("fsl-replay", name)))
        .chain(PACKAGE_SPLITS.into_iter().map(|name| ("fsl-package", name)));
    for (budget, crate_name) in roots {
        let relative_root = format!("{crate_name}/src");
        let source_root = workspace_root.join(&relative_root);
        let files = arch_lint::workspace::source_files(workspace_root, &relative_root)
            .map_err(|error| error.to_string())?;
        let modules: Vec<_> = files
            .iter()
            .map(|path| {
                let path = workspace_root.join(path);
                let relative = path.strip_prefix(&source_root).unwrap_or(&path);
                let module = crate::api_surface::module_path_of(relative);
                (path, module)
            })
            .collect();
        let test_only = test_only_files(&modules)?;
        let mut counts = Counts::default();
        for (path, _) in modules {
            if is_test_file(&path)
                || test_only.contains(&path.canonicalize().unwrap_or_else(|_| path.clone()))
            {
                continue;
            }
            let parsed = match arch_lint::workspace::shared_syntax_path(&path) {
                Some(parsed) => parsed.map_err(|error| error.to_string())?,
                None => {
                    let text = fs::read_to_string(&path)
                        .map_err(|error| format!("io: {error} ({})", path.display()))?;
                    syn::parse_file(&text)
                        .map_err(|error| format!("source-parse: {error} ({})", path.display()))?
                        .into()
                }
            };
            let mut visitor = SiteCounter::default();
            visitor.visit_file(&parsed);
            counts.add(visitor.counts);
        }
        all.entry(budget.to_owned()).or_default().add(counts);
    }
    Ok(all)
}

fn test_only_module_declarations(
    modules: &[(std::path::PathBuf, String)],
) -> Result<std::collections::BTreeSet<String>, String> {
    fn collect(
        items: &[syn::Item],
        prefix: &str,
        parent_test_only: bool,
        out: &mut std::collections::BTreeSet<String>,
    ) {
        for item in items {
            let syn::Item::Mod(module) = item else {
                continue;
            };
            let path = if prefix.is_empty() {
                module.ident.to_string()
            } else {
                format!("{prefix}::{}", module.ident)
            };
            let test_only = parent_test_only || has_test_only_cfg(&module.attrs);
            if let Some((_, items)) = &module.content {
                collect(items, &path, test_only, out);
            } else if test_only
                && !module
                    .attrs
                    .iter()
                    .any(|attribute| attribute.path().is_ident("path"))
            {
                out.insert(path);
            }
        }
    }

    let mut out = std::collections::BTreeSet::new();
    for (path, module) in modules {
        let parsed = match arch_lint::workspace::shared_syntax_path(path) {
            Some(parsed) => parsed.map_err(|error| error.to_string())?,
            None => {
                let text = fs::read_to_string(path)
                    .map_err(|error| format!("io: {error} ({})", path.display()))?;
                syn::parse_file(&text)
                    .map_err(|error| format!("source-parse: {error} ({})", path.display()))?
                    .into()
            }
        };
        collect(&parsed.items, module, false, &mut out);
    }
    Ok(out)
}

fn test_only_files(
    modules: &[(std::path::PathBuf, String)],
) -> Result<std::collections::BTreeSet<std::path::PathBuf>, String> {
    let test_modules = test_only_module_declarations(modules)?;
    let mut test_only = std::collections::BTreeSet::new();
    let mut children = BTreeMap::new();
    let module_files: BTreeMap<_, _> = modules
        .iter()
        .map(|(path, module)| {
            (
                module.clone(),
                path.canonicalize().unwrap_or_else(|_| path.clone()),
            )
        })
        .collect();
    for (path, module) in modules {
        let file = path.canonicalize().unwrap_or_else(|_| path.clone());
        if test_modules.iter().any(|test_module| {
            module == test_module || module.starts_with(&format!("{test_module}::"))
        }) {
            test_only.insert(file.clone());
        }
        let parsed = match arch_lint::workspace::shared_syntax_path(path) {
            Some(parsed) => parsed.map_err(|error| error.to_string())?,
            None => {
                let text = fs::read_to_string(path)
                    .map_err(|error| format!("io: {error} ({})", path.display()))?;
                syn::parse_file(&text)
                    .map_err(|error| format!("source-parse: {error} ({})", path.display()))?
                    .into()
            }
        };
        let parent = path.parent().unwrap_or(Path::new("."));
        let mut visitor = IncludePathCollector {
            parent,
            children: if module.is_empty() || path.ends_with("mod.rs") {
                parent.to_owned()
            } else {
                path.with_extension("")
            },
            inline: false,
            module: module.clone(),
            module_files: &module_files,
            in_test_module: false,
            test_only: &mut test_only,
            production: children.entry(file).or_default(),
        };
        visitor.visit_file(&parsed);
    }
    // A non-test declaration or include overrides a test name or alias, but
    // only if its declaring file can itself ship. Follow shared files too.
    let mut pending: Vec<_> = children
        .keys()
        .filter(|path| !test_only.contains(*path))
        .cloned()
        .collect();
    while let Some(parent) = pending.pop() {
        if let Some(paths) = children.remove(&parent) {
            for path in paths {
                if test_only.remove(&path) {
                    pending.push(path);
                }
            }
        }
    }
    Ok(test_only)
}

struct IncludePathCollector<'a> {
    parent: &'a Path,
    children: std::path::PathBuf,
    inline: bool,
    module: String,
    module_files: &'a BTreeMap<String, std::path::PathBuf>,
    in_test_module: bool,
    test_only: &'a mut std::collections::BTreeSet<std::path::PathBuf>,
    production: &'a mut std::collections::BTreeSet<std::path::PathBuf>,
}

impl<'ast> Visit<'ast> for IncludePathCollector<'_> {
    fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
        let previous_test = self.in_test_module;
        let previous_module = self.module.clone();
        let test_only = previous_test || has_test_only_cfg(&item.attrs);
        let child_module = if previous_module.is_empty() {
            item.ident.to_string()
        } else {
            format!("{previous_module}::{}", item.ident)
        };

        if let Some((_, items)) = &item.content {
            // Inline modules own a directory for #[path]. An include! still
            // resolves from the containing source file at every depth.
            let directory = self.children.join(item.ident.unraw().to_string());
            let previous_children = std::mem::replace(&mut self.children, directory);
            let previous_inline = std::mem::replace(&mut self.inline, true);
            self.in_test_module = test_only;
            self.module = child_module;
            for child in items {
                syn::visit::Visit::visit_item(self, child);
            }
            self.children = previous_children;
            self.inline = previous_inline;
        } else {
            let paths = if self.inline {
                &self.children
            } else {
                self.parent
            };
            let path_attribute = item
                .attrs
                .iter()
                .find(|attribute| attribute.path().is_ident("path"))
                .and_then(|attribute| match &attribute.meta {
                    syn::Meta::NameValue(value) => match &value.value {
                        syn::Expr::Lit(syn::ExprLit {
                            lit: syn::Lit::Str(path),
                            ..
                        }) => Some(path),
                        _ => None,
                    },
                    _ => None,
                })
                .map(|path| paths.join(path.value()));
            let path = path_attribute.or_else(|| self.module_files.get(&child_module).cloned());
            if let Some(path) = path {
                let path = path.canonicalize().unwrap_or(path);
                if test_only {
                    self.test_only.insert(path);
                } else {
                    self.production.insert(path);
                }
            }
        }

        if item.content.is_some() {
            self.in_test_module = previous_test;
            self.module = previous_module;
        }
    }

    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        if mac.path.is_ident("include") {
            if let Ok(literal) = syn::parse2::<syn::LitStr>(mac.tokens.clone()) {
                let path = self.parent.join(literal.value());
                let path = path.canonicalize().unwrap_or(path);
                if self.in_test_module {
                    self.test_only.insert(path);
                } else {
                    self.production.insert(path);
                }
            }
        }
        syn::visit::visit_macro(self, mac);
    }
}

fn has_test_only_cfg(attributes: &[syn::Attribute]) -> bool {
    fn is_test_only(meta: &syn::Meta) -> bool {
        match meta {
            syn::Meta::Path(path) => path.is_ident("test"),
            syn::Meta::NameValue(_) => false,
            syn::Meta::List(list) => {
                let Ok(nested) = list.parse_args_with(
                    syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
                ) else {
                    return false;
                };
                if list.path.is_ident("all") {
                    nested.iter().any(is_test_only)
                } else if list.path.is_ident("any") {
                    !nested.is_empty() && nested.iter().all(is_test_only)
                } else {
                    // Negated and unknown predicates may be enabled in a
                    // production build, so they do not establish test-only
                    // code on their own.
                    false
                }
            }
        }
    }

    attributes
        .iter()
        .filter(|attribute| attribute.path().is_ident("cfg"))
        .filter_map(|attribute| attribute.parse_args::<syn::Meta>().ok())
        .any(|meta| is_test_only(&meta))
}

fn is_test_file(path: &Path) -> bool {
    path.file_stem()
        .and_then(std::ffi::OsStr::to_str)
        .is_some_and(|stem| stem == "tests" || stem.ends_with("_tests"))
}

impl Counts {
    fn add(&mut self, other: Self) {
        self.unwrap_used += other.unwrap_used;
        self.expect_used += other.expect_used;
        self.panic_macro += other.panic_macro;
        self.unreachable_macro += other.unreachable_macro;
        self.indexing_slicing += other.indexing_slicing;
        self.arithmetic_side_effects += other.arithmetic_side_effects;
    }
}

#[derive(Default)]
struct SiteCounter {
    counts: Counts,
}

impl<'ast> Visit<'ast> for SiteCounter {
    fn visit_file(&mut self, file: &'ast syn::File) {
        if has_test_only_cfg(&file.attrs) {
            return;
        }
        syn::visit::visit_file(self, file);
    }

    fn visit_item(&mut self, item: &'ast syn::Item) {
        if item_attrs(item).is_some_and(has_test_only_cfg) {
            return;
        }
        syn::visit::visit_item(self, item);
    }

    fn visit_impl_item(&mut self, item: &'ast syn::ImplItem) {
        if impl_item_attrs(item).is_some_and(has_test_only_cfg) {
            return;
        }
        syn::visit::visit_impl_item(self, item);
    }

    fn visit_trait_item(&mut self, item: &'ast syn::TraitItem) {
        if trait_item_attrs(item).is_some_and(has_test_only_cfg) {
            return;
        }
        syn::visit::visit_trait_item(self, item);
    }

    fn visit_foreign_item(&mut self, item: &'ast syn::ForeignItem) {
        if foreign_item_attrs(item).is_some_and(has_test_only_cfg) {
            return;
        }
        syn::visit::visit_foreign_item(self, item);
    }

    fn visit_expr_method_call(&mut self, expression: &'ast syn::ExprMethodCall) {
        match expression.method.unraw().to_string().as_str() {
            "unwrap" => self.counts.increment("unwrap_used"),
            "expect" => self.counts.increment("expect_used"),
            _ => {}
        }
        syn::visit::visit_expr_method_call(self, expression);
    }

    fn visit_expr_macro(&mut self, expression: &'ast syn::ExprMacro) {
        self.count_macro(&expression.mac);
        syn::visit::visit_expr_macro(self, expression);
    }

    fn visit_stmt_macro(&mut self, statement: &'ast syn::StmtMacro) {
        if has_test_only_cfg(&statement.attrs) {
            return;
        }
        self.count_macro(&statement.mac);
        syn::visit::visit_stmt_macro(self, statement);
    }

    fn visit_expr_index(&mut self, expression: &'ast syn::ExprIndex) {
        self.counts.increment("indexing_slicing");
        syn::visit::visit_expr_index(self, expression);
    }

    fn visit_expr_binary(&mut self, expression: &'ast syn::ExprBinary) {
        if is_arithmetic(expression.op) {
            self.counts.increment("arithmetic_side_effects");
        }
        syn::visit::visit_expr_binary(self, expression);
    }

    fn visit_expr_unary(&mut self, expression: &'ast syn::ExprUnary) {
        if matches!(expression.op, syn::UnOp::Neg(_)) {
            self.counts.increment("arithmetic_side_effects");
        }
        syn::visit::visit_expr_unary(self, expression);
    }
}

impl SiteCounter {
    fn count_macro(&mut self, mac: &syn::Macro) {
        match mac
            .path
            .segments
            .last()
            .map(|segment| segment.ident.unraw().to_string())
        {
            Some(name) if name == "panic" => self.counts.increment("panic_macro"),
            Some(name) if name == "unreachable" => self.counts.increment("unreachable_macro"),
            _ => {}
        }
        use syn::parse::Parser as _;
        let parser = syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated;
        if let Ok(arguments) = parser.parse2(mac.tokens.clone()) {
            for expression in &arguments {
                self.visit_expr(expression);
            }
        }
    }
}

fn is_arithmetic(operator: syn::BinOp) -> bool {
    matches!(
        operator,
        syn::BinOp::Add(_)
            | syn::BinOp::Sub(_)
            | syn::BinOp::Mul(_)
            | syn::BinOp::Div(_)
            | syn::BinOp::Rem(_)
            | syn::BinOp::Shl(_)
            | syn::BinOp::Shr(_)
            | syn::BinOp::AddAssign(_)
            | syn::BinOp::SubAssign(_)
            | syn::BinOp::MulAssign(_)
            | syn::BinOp::DivAssign(_)
            | syn::BinOp::RemAssign(_)
            | syn::BinOp::ShlAssign(_)
            | syn::BinOp::ShrAssign(_)
    )
}

fn item_attrs(item: &syn::Item) -> Option<&[syn::Attribute]> {
    match item {
        syn::Item::Const(item) => Some(&item.attrs),
        syn::Item::Enum(item) => Some(&item.attrs),
        syn::Item::ExternCrate(item) => Some(&item.attrs),
        syn::Item::Fn(item) => Some(&item.attrs),
        syn::Item::ForeignMod(item) => Some(&item.attrs),
        syn::Item::Impl(item) => Some(&item.attrs),
        syn::Item::Macro(item) => Some(&item.attrs),
        syn::Item::Mod(item) => Some(&item.attrs),
        syn::Item::Static(item) => Some(&item.attrs),
        syn::Item::Struct(item) => Some(&item.attrs),
        syn::Item::Trait(item) => Some(&item.attrs),
        syn::Item::TraitAlias(item) => Some(&item.attrs),
        syn::Item::Type(item) => Some(&item.attrs),
        syn::Item::Union(item) => Some(&item.attrs),
        syn::Item::Use(item) => Some(&item.attrs),
        _ => None,
    }
}

fn impl_item_attrs(item: &syn::ImplItem) -> Option<&[syn::Attribute]> {
    match item {
        syn::ImplItem::Const(item) => Some(&item.attrs),
        syn::ImplItem::Fn(item) => Some(&item.attrs),
        syn::ImplItem::Macro(item) => Some(&item.attrs),
        syn::ImplItem::Type(item) => Some(&item.attrs),
        syn::ImplItem::Verbatim(_) => None,
        _ => None,
    }
}

fn trait_item_attrs(item: &syn::TraitItem) -> Option<&[syn::Attribute]> {
    match item {
        syn::TraitItem::Const(item) => Some(&item.attrs),
        syn::TraitItem::Fn(item) => Some(&item.attrs),
        syn::TraitItem::Macro(item) => Some(&item.attrs),
        syn::TraitItem::Type(item) => Some(&item.attrs),
        syn::TraitItem::Verbatim(_) => None,
        _ => None,
    }
}

fn foreign_item_attrs(item: &syn::ForeignItem) -> Option<&[syn::Attribute]> {
    match item {
        syn::ForeignItem::Fn(item) => Some(&item.attrs),
        syn::ForeignItem::Static(item) => Some(&item.attrs),
        syn::ForeignItem::Type(item) => Some(&item.attrs),
        syn::ForeignItem::Macro(item) => Some(&item.attrs),
        syn::ForeignItem::Verbatim(_) => None,
        _ => None,
    }
}

fn parse_baseline(text: &str) -> Result<BTreeMap<&'static str, BTreeMap<String, usize>>, String> {
    let value: toml::Value = text
        .parse()
        .map_err(|error| format!("panic-ratchet: invalid baseline TOML: {error}"))?;
    let tables = value
        .as_table()
        .ok_or_else(|| "panic-ratchet: baseline root must be a table".to_owned())?;
    if tables.len() != CRATES.len() {
        return Err(format!(
            "panic-ratchet: baseline must contain exactly {} crate tables",
            CRATES.len()
        ));
    }
    let mut parsed = BTreeMap::new();
    for crate_name in CRATES {
        let table = tables
            .get(crate_name)
            .and_then(toml::Value::as_table)
            .ok_or_else(|| format!("panic-ratchet: missing [{crate_name}] baseline table"))?;
        if table.len() != METRICS.len() {
            return Err(format!(
                "panic-ratchet: [{crate_name}] must contain exactly {} metrics",
                METRICS.len()
            ));
        }
        let mut metrics = BTreeMap::new();
        for metric in METRICS {
            let count = table
                .get(metric)
                .and_then(toml::Value::as_integer)
                .and_then(|value| usize::try_from(value).ok())
                .ok_or_else(|| format!("panic-ratchet: [{crate_name}] missing {metric}"))?;
            metrics.insert(metric.to_owned(), count);
        }
        parsed.insert(crate_name, metrics);
    }
    Ok(parsed)
}

#[cfg(test)]
mod tests {
    use super::{
        check_with_baseline, parse_baseline, Counts, SiteCounter, CRATES, METRICS, PACKAGE_SPLITS,
        REPLAY_SPLITS,
    };
    use std::fs;
    use syn::visit::Visit;
    use tempfile::TempDir;

    fn counts(source: &str) -> Counts {
        let parsed = syn::parse_file(source).expect("fixture parses");
        let mut visitor = SiteCounter::default();
        visitor.visit_file(&parsed);
        visitor.counts
    }

    fn fixture(source: &str) -> TempDir {
        let root = tempfile::tempdir().expect("fixture directory");
        for crate_name in CRATES
            .into_iter()
            .chain(REPLAY_SPLITS)
            .chain(PACKAGE_SPLITS)
        {
            let src = root.path().join(crate_name).join("src");
            fs::create_dir_all(&src).expect("crate source directory");
            fs::write(
                src.join("lib.rs"),
                if crate_name == CRATES[0] { source } else { "" },
            )
            .expect("fixture source");
        }
        root
    }

    fn zero_baseline() -> String {
        let mut text = String::new();
        for crate_name in CRATES {
            use std::fmt::Write as _;
            writeln!(text, "\n[{crate_name}]").expect("string write");
            for metric in METRICS {
                writeln!(text, "{metric} = 0").expect("string write");
            }
        }
        text
    }

    fn one_site_baseline(metric: &str) -> String {
        let mut text = String::new();
        for crate_name in CRATES {
            use std::fmt::Write as _;
            writeln!(text, "\n[{crate_name}]").expect("string write");
            for name in METRICS {
                let count = usize::from(crate_name == CRATES[0] && name == metric);
                writeln!(text, "{name} = {count}").expect("string write");
            }
        }
        text
    }

    fn assert_new_site_fails(source: &str, metric: &str) {
        let root = fixture(source);
        let baseline = zero_baseline();
        let result = check_with_baseline(root.path(), &baseline);
        let failure = result.expect_err("new site must exceed its baseline");
        assert!(failure.contains(metric), "{failure}");

        let accepted_baseline = one_site_baseline(metric);
        assert!(check_with_baseline(root.path(), &accepted_baseline).is_ok());
    }

    #[test]
    fn new_unwrap_site_is_rejected_by_count_comparison() {
        assert_new_site_fails(
            "fn f(value: Option<u8>) { let _ = value.unwrap(); }",
            "unwrap_used",
        );
    }

    #[test]
    fn raw_unwrap_site_is_rejected_by_count_comparison() {
        assert_new_site_fails(
            "fn f(value: Option<u8>) { let _ = value.r#unwrap(); }",
            "unwrap_used",
        );
    }

    #[test]
    fn new_expect_site_is_rejected_by_count_comparison() {
        assert_new_site_fails(
            "fn f(value: Option<u8>) { let _ = value.expect(\"ok\"); }",
            "expect_used",
        );
    }

    #[test]
    fn raw_expect_site_is_rejected_by_count_comparison() {
        assert_new_site_fails(
            "fn f(value: Option<u8>) { let _ = value.r#expect(\"ok\"); }",
            "expect_used",
        );
    }

    #[test]
    fn new_panic_macro_site_is_rejected_by_count_comparison() {
        assert_new_site_fails("fn f() { panic!(\"stop\"); }", "panic_macro");

        let root = fixture("");
        for package in [
            "fsl-replay",
            "fsl-replay-base",
            "fsl-replay-spine",
            "fsl-replay-certificate-check",
            "fsl-replay-engine",
            "fsl-replay-clause",
            "fsl-replay-settle",
            "fsl-replay-outcome",
            "fsl-replay-planner",
        ] {
            fs::write(
                root.path().join(package).join("src/lib.rs"),
                "fn f() { panic!(\"stop\"); }",
            )
            .expect("replay source");
        }
        let error = check_with_baseline(root.path(), &zero_baseline())
            .expect_err("all replay sites must consume the original budget");
        assert_eq!(
            error.trim(),
            "FAIL fsl-replay panic_macro: 9 is above ratchet 0"
        );
    }

    #[test]
    fn package_split_sites_consume_the_original_package_budget() {
        let root = fixture("");
        for package in [
            "fsl-package",
            "fsl-package-base",
            "fsl-package-read",
            "fsl-package-write",
        ] {
            fs::write(
                root.path().join(package).join("src/lib.rs"),
                "fn f(value: Option<u8>) { let _ = value.expect(\"ok\"); }",
            )
            .expect("package source");
        }
        let baseline = zero_baseline().replace(
            "[fsl-package]\nunwrap_used = 0\nexpect_used = 0",
            "[fsl-package]\nunwrap_used = 0\nexpect_used = 1",
        );
        let failure = check_with_baseline(root.path(), &baseline)
            .expect_err("split sites exceed the original package budget");
        assert_eq!(
            failure.trim(),
            "FAIL fsl-package expect_used: 4 is above ratchet 1"
        );
    }

    #[test]
    fn raw_panic_macro_site_is_rejected_by_count_comparison() {
        assert_new_site_fails("fn f() { r#panic!(\"stop\"); }", "panic_macro");
    }

    #[test]
    fn new_unreachable_macro_site_is_rejected_by_count_comparison() {
        assert_new_site_fails("fn f() { unreachable!(); }", "unreachable_macro");
    }

    #[test]
    fn raw_unreachable_macro_site_is_rejected_by_count_comparison() {
        assert_new_site_fails("fn f() { r#unreachable!(); }", "unreachable_macro");
    }

    #[test]
    fn new_indexing_site_is_rejected_by_count_comparison() {
        assert_new_site_fails(
            "fn f(values: &[u8]) { let _ = values[0]; }",
            "indexing_slicing",
        );
    }

    #[test]
    fn new_arithmetic_site_is_rejected_by_count_comparison() {
        assert_new_site_fails(
            "fn f(left: i32, right: i32) { let _ = left + right; }",
            "arithmetic_side_effects",
        );
    }

    #[test]
    fn source_at_its_baseline_is_accepted() {
        let root = fixture("fn f() {}");
        let baseline = zero_baseline();
        assert!(check_with_baseline(root.path(), &baseline).is_ok());
    }

    #[test]
    fn out_of_line_cfg_test_modules_do_not_consume_production_budget() {
        let root =
            fixture("#[cfg(test)] mod test_helpers; #[cfg(test)] mod harness { mod helper; }");
        let source = root.path().join(CRATES[0]).join("src");
        fs::write(
            source.join("test_helpers.rs"),
            "mod nested; fn fixture() { panic!(\"test\"); }",
        )
        .expect("test helper source");
        fs::create_dir(source.join("test_helpers")).expect("test helper directory");
        fs::write(
            source.join("test_helpers/nested.rs"),
            "fn nested_fixture() { panic!(\"nested\"); }",
        )
        .expect("nested test helper source");
        fs::create_dir_all(source.join("harness/helper")).expect("inline harness directory");
        fs::write(source.join("harness/helper.rs"), "mod nested;").expect("external helper");
        fs::write(
            source.join("harness/helper/nested.rs"),
            "fn fixture() { panic!(\"fixture\"); }",
        )
        .expect("inline harness descendant");
        let baseline = zero_baseline();
        assert!(check_with_baseline(root.path(), &baseline).is_ok());
        fs::write(
            source.join("lib.rs"),
            r#"#[cfg(test)] mod test_helpers;
               #[cfg(test)] mod harness { mod helper; }
               #[cfg(not(test))] mod harness {
                   #[path = "helper/nested.rs"] mod shipped;
                   include!("test_helpers/nested.rs");
               }"#,
        )
        .expect("production alias and file-relative include");
        let error = check_with_baseline(root.path(), &baseline)
            .expect_err("the production alias and include both consume the budget");
        assert_eq!(
            error.trim(),
            "FAIL fsl-semantics panic_macro: 2 is above ratchet 0"
        );
    }

    #[test]
    fn feature_gated_test_support_code_reachable_in_shipped_builds_is_counted() {
        let root = fixture(
            "#[cfg(any(test, feature = \"test-support\"))] fn test_support_any(value: Option<u8>) { value.expect(\"fixture\"); panic!(\"fixture\"); } #[cfg(all(test, unix))] fn test_support_all(value: Option<u8>) { value.unwrap(); panic!(\"fixture\"); } #[cfg(all(feature = \"test-support\", unix))] fn feature_support_all() { panic!(\"fixture\"); }",
        );
        let source = root.path().join("fsl-package-read/src");
        fs::write(
            source.join("lib.rs"),
            "#[cfg(feature = \"test-support\")] #[path = \"test_support.rs\"] mod tests;",
        )
        .expect("feature-gated module declaration");
        fs::write(
            source.join("test_support.rs"),
            "fn fixture(value: Option<u8>) { value.expect(\"fixture\"); panic!(\"fixture\"); }",
        )
        .expect("test-support module source");
        let writer = root.path().join("fsl-package-write/src");
        fs::write(
            writer.join("lib.rs"),
            "#[cfg(any(test, feature = \"test-support\"))] mod test_support;",
        )
        .expect("feature-gated module declaration");
        fs::write(
            writer.join("test_support.rs"),
            "fn fixture(value: Option<u8>) { value.unwrap(); value.expect(\"fixture\"); panic!(\"fixture\"); }",
        )
        .expect("feature-gated module source");
        let error = check_with_baseline(root.path(), &zero_baseline())
            .expect_err("feature-only configurations remain production reachable");
        assert_eq!(
            error.trim(),
            "FAIL fsl-semantics expect_used: 1 is above ratchet 0\n\
             FAIL fsl-semantics panic_macro: 2 is above ratchet 0\n\
             FAIL fsl-package unwrap_used: 1 is above ratchet 0\n\
             FAIL fsl-package expect_used: 2 is above ratchet 0\n\
             FAIL fsl-package panic_macro: 2 is above ratchet 0"
        );
    }

    #[test]
    fn shared_module_path_is_retained_when_a_test_alias_uses_it() {
        let root = fixture("mod live; #[cfg(test)] #[path = \"live.rs\"] mod fixture;");
        let source = root.path().join(CRATES[0]).join("src");
        fs::write(
            source.join("live.rs"),
            "fn shipped() { panic!(\"shipped\"); }",
        )
        .expect("shared live module source");
        let error = check_with_baseline(root.path(), &zero_baseline())
            .expect_err("the production module must consume its panic budget");
        assert_eq!(
            error.trim(),
            "FAIL fsl-semantics panic_macro: 1 is above ratchet 0"
        );
    }

    #[test]
    fn production_module_survives_test_only_inline_stub_with_the_same_name() {
        let root = fixture("#[cfg(test)] mod live {} #[cfg(not(test))] mod live;");
        let source = root.path().join(CRATES[0]).join("src");
        fs::write(
            source.join("live.rs"),
            "fn shipped() { panic!(\"shipped\"); }",
        )
        .expect("production module source");
        let error = check_with_baseline(root.path(), &zero_baseline())
            .expect_err("a test-only inline stub must not hide the shipped module");
        assert_eq!(
            error.trim(),
            "FAIL fsl-semantics panic_macro: 1 is above ratchet 0"
        );
    }

    #[test]
    fn production_path_alias_survives_test_only_module_with_the_default_name() {
        let root = fixture("#[cfg(test)] mod live; #[path = \"live.rs\"] mod shipped;");
        let source = root.path().join(CRATES[0]).join("src");
        fs::write(
            source.join("live.rs"),
            "fn shipped() { panic!(\"shipped\"); }",
        )
        .expect("shared module source");
        let error = check_with_baseline(root.path(), &zero_baseline())
            .expect_err("a production path alias must override a test-only module name");
        assert_eq!(
            error.trim(),
            "FAIL fsl-semantics panic_macro: 1 is above ratchet 0"
        );
    }

    #[test]
    fn negative_and_mixed_cfg_predicates_remain_in_the_production_budget() {
        let root = fixture(
            "#[cfg(not(feature = \"test-support\"))] fn shipped_when_support_is_off() { panic!(\"shipped\"); } #[cfg(any(test, unix))] fn shipped_on_unix() { panic!(\"shipped\"); }",
        );
        let error = check_with_baseline(root.path(), &zero_baseline())
            .expect_err("negative and mixed predicates may include production code");
        assert_eq!(
            error.trim(),
            "FAIL fsl-semantics panic_macro: 2 is above ratchet 0"
        );
    }

    #[test]
    fn baseline_rejects_an_unlisted_metric_row() {
        let changed = zero_baseline().replace("unwrap_used = 0", "unlisted_metric = 0");
        let error = parse_baseline(&changed).expect_err("unknown metric row");
        assert!(error.contains("missing unwrap_used"), "{error}");
    }

    #[test]
    fn cfg_test_items_do_not_consume_production_budget() {
        let found = counts(
            "#[cfg(test)] mod tests { fn fixture() { panic!(\"test-only\"); let _ = [0u8][0]; } }",
        );
        assert_eq!(found.panic_macro, 0);
        assert_eq!(found.indexing_slicing, 0);
    }
}
