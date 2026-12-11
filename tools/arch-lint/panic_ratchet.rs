// SPDX-License-Identifier: AGPL-3.0-or-later
//! Production panic-site and unchecked-operation count ratchets (QSL-4454).

use std::{collections::BTreeMap, fmt::Write as _, fs, path::Path};

use syn::{ext::IdentExt, visit::Visit};

const CRATES: [&str; 10] = [
    "fsl-semantics",
    "fsl-semantics-library",
    "fsl-semantics-check",
    "fsl-eval",
    "fsl-replay",
    "fsl-analyze",
    "fsl-package",
    "fsl-package-read",
    "fsl-command",
    "fsl-export",
];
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

/// Fingerprint of the ratchet data; new allowances require an explicit code review.
pub const BASELINE_FINGERPRINT: u64 = 0xdce79b3621692f4c;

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
    check_with_baseline(workspace_root, BASELINE, BASELINE_FINGERPRINT)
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

fn check_with_baseline(
    workspace_root: &Path,
    baseline_text: &str,
    expected_fingerprint: u64,
) -> Result<String, String> {
    let baseline = parse_baseline(baseline_text)?;
    let found_fingerprint = fingerprint(&baseline);
    if found_fingerprint != expected_fingerprint {
        return Err(format!(
            "panic-ratchet: baseline changed (expected {expected_fingerprint:016x}, found {found_fingerprint:016x})"
        ));
    }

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
    let mut all = BTreeMap::new();
    for crate_name in CRATES {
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
        let test_modules = crate::api_surface::cfg_test_module_declarations(&modules)
            .map_err(|error| error.to_string())?;
        let test_only_includes = test_only_include_files(&modules)?;
        let mut counts = Counts::default();
        for (path, module) in modules {
            if is_test_file(&path) {
                continue;
            }
            if test_modules.iter().any(|test_module| {
                module == *test_module || module.starts_with(&format!("{test_module}::"))
            }) {
                continue;
            }
            if test_only_includes.contains(&path.canonicalize().unwrap_or_else(|_| path.clone())) {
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
        all.insert(crate_name.to_owned(), counts);
    }
    Ok(all)
}

fn test_only_include_files(
    modules: &[(std::path::PathBuf, String)],
) -> Result<std::collections::BTreeSet<std::path::PathBuf>, String> {
    let mut test_only = std::collections::BTreeSet::new();
    let mut production = std::collections::BTreeSet::new();
    for (path, _) in modules {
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
        let mut visitor = IncludePathCollector {
            parent: path.parent().unwrap_or(Path::new(".")),
            in_test_module: false,
            test_only: &mut test_only,
            production: &mut production,
        };
        visitor.visit_file(&parsed);
    }
    Ok(test_only.difference(&production).cloned().collect())
}

struct IncludePathCollector<'a> {
    parent: &'a Path,
    in_test_module: bool,
    test_only: &'a mut std::collections::BTreeSet<std::path::PathBuf>,
    production: &'a mut std::collections::BTreeSet<std::path::PathBuf>,
}

impl<'ast> Visit<'ast> for IncludePathCollector<'_> {
    fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
        let previous = self.in_test_module;
        self.in_test_module |= arch_lint::walk::has_cfg_test(&item.attrs);
        syn::visit::visit_item_mod(self, item);
        self.in_test_module = previous;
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
        if arch_lint::walk::has_cfg_test(&file.attrs) {
            return;
        }
        syn::visit::visit_file(self, file);
    }

    fn visit_item(&mut self, item: &'ast syn::Item) {
        if item_attrs(item).is_some_and(arch_lint::walk::has_cfg_test) {
            return;
        }
        syn::visit::visit_item(self, item);
    }

    fn visit_impl_item(&mut self, item: &'ast syn::ImplItem) {
        if impl_item_attrs(item).is_some_and(arch_lint::walk::has_cfg_test) {
            return;
        }
        syn::visit::visit_impl_item(self, item);
    }

    fn visit_trait_item(&mut self, item: &'ast syn::TraitItem) {
        if trait_item_attrs(item).is_some_and(arch_lint::walk::has_cfg_test) {
            return;
        }
        syn::visit::visit_trait_item(self, item);
    }

    fn visit_foreign_item(&mut self, item: &'ast syn::ForeignItem) {
        if foreign_item_attrs(item).is_some_and(arch_lint::walk::has_cfg_test) {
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
        if arch_lint::walk::has_cfg_test(&statement.attrs) {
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

fn fingerprint(baseline: &BTreeMap<&'static str, BTreeMap<String, usize>>) -> u64 {
    baseline
        .iter()
        .fold(0xcbf29ce484222325, |hash, (crate_name, metrics)| {
            let hash = feed(hash, crate_name.as_bytes());
            metrics.iter().fold(hash, |hash, (metric, count)| {
                feed(feed(hash, metric.as_bytes()), count.to_string().as_bytes())
            })
        })
}

fn feed(mut hash: u64, bytes: &[u8]) -> u64 {
    for byte in bytes {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x100000001b3);
    }
    hash
}

#[cfg(test)]
mod tests {
    use super::{
        check_with_baseline, fingerprint, parse_baseline, Counts, SiteCounter, CRATES, METRICS,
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
        for crate_name in CRATES {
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
        let parsed = parse_baseline(&baseline).expect("fixture baseline");
        let result = check_with_baseline(root.path(), &baseline, fingerprint(&parsed));
        let failure = result.expect_err("new site must exceed its baseline");
        assert!(failure.contains(metric), "{failure}");

        let accepted_baseline = one_site_baseline(metric);
        let parsed = parse_baseline(&accepted_baseline).expect("fixture baseline");
        assert!(check_with_baseline(root.path(), &accepted_baseline, fingerprint(&parsed)).is_ok());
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
        let parsed = parse_baseline(&baseline).expect("fixture baseline");
        assert!(check_with_baseline(root.path(), &baseline, fingerprint(&parsed)).is_ok());
    }

    #[test]
    fn out_of_line_cfg_test_modules_do_not_consume_production_budget() {
        let root = fixture("#[cfg(test)] mod test_helpers;");
        let source = root.path().join(CRATES[0]).join("src");
        fs::write(
            source.join("test_helpers.rs"),
            "fn fixture() { panic!(\"test\"); }",
        )
        .expect("test helper source");
        let baseline = zero_baseline();
        let parsed = parse_baseline(&baseline).expect("fixture baseline");
        assert!(check_with_baseline(root.path(), &baseline, fingerprint(&parsed)).is_ok());
    }

    #[test]
    fn committed_baseline_matches_its_frozen_fingerprint() {
        let parsed = parse_baseline(super::BASELINE).expect("committed baseline");
        assert_eq!(fingerprint(&parsed), super::BASELINE_FINGERPRINT);
    }

    #[test]
    fn adding_a_baseline_allowance_without_reviewed_code_change_fails() {
        let changed = super::BASELINE.replace("expect_used = 90", "expect_used = 91");
        assert_ne!(changed, super::BASELINE);
        let result = check_with_baseline(
            std::path::Path::new("."),
            &changed,
            super::BASELINE_FINGERPRINT,
        );
        assert!(result
            .expect_err("baseline change is pinned")
            .contains("baseline changed"));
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
